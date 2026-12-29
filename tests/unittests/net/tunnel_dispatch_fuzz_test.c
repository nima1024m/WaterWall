/*
 * Randomized schedules on managed normal lines, checked against a byte exact shadow of every edge
 * and an independent audit of all dispatcher state at every idle point.
 * Usage: tunnel_dispatch_fuzz_test [first-seed] [runs]
 */
#include "fixtures/failure/tunnel_line_failure_harness.h"
#include "fixtures/managed_lines.h"
#include "tunnel_dispatch_internal.h"
#include "tunnel_flow_advanced.h"
#include "tunnel_progress.h"
#include "wloop_internal.h"

enum
{
    kT      = 5,
    kL      = 4,
    kGrants = 1U << 14
};

/* ---- clock ---- */
static uint64_t clock_us = 1000000000ULL;
uint64_t        __wrap_getHRTimeUs(void);
uint64_t        __wrap_getHRTimeUs(void)
{
    return clock_us;
}

/* ---- dice ---- */
static uint64_t rng;
static uint64_t seed;
static uint32_t roll(uint32_t n)
{
    rng += 0x9E3779B97F4A7C15ULL;
    uint64_t z = rng;
    z          = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z          = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return (uint32_t) ((z ^ (z >> 31)) % n);
}
static bool chance(uint32_t p)
{
    return roll(100) < p;
}

/* ---- shadow edges ---- */
typedef struct
{
    uint8_t  *b;
    size_t    head, len, cap;
    uint32_t *it;
    size_t    ihead, ilen, icap;
} fifo_t;
static fifo_t fifo[kL][kT][2]; // Into receiver.

static void fifoReset(fifo_t *f)
{
    f->head = f->len = f->ihead = f->ilen = 0;
}
static void fifoPush(fifo_t *f, const uint8_t *p, size_t n)
{
    if (f->head + f->len + n > f->cap)
    {
        size_t   cap = (f->len + n) * 2 + 4096;
        uint8_t *b   = malloc(cap);
        if (f->len)
            memcpy(b, f->b + f->head, f->len);
        free(f->b);
        f->b    = b;
        f->cap  = cap;
        f->head = 0;
    }
    if (n && p)
        memcpy(f->b + f->head + f->len, p, n);
    f->len += n;
    if (f->ihead + f->ilen + 1 > f->icap)
    {
        size_t    cap = f->ilen * 2 + 64;
        uint32_t *b   = malloc(cap * sizeof(*b));
        if (f->ilen)
            memcpy(b, f->it + f->ihead, f->ilen * sizeof(*b));
        free(f->it);
        f->it    = b;
        f->icap  = cap;
        f->ihead = 0;
    }
    f->it[f->ihead + f->ilen++] = (uint32_t) n;
}

typedef struct
{
    bool           init, busy, finishing, asked_transparent, transparent, cleaned, eof;
    bool           finish_seen;
    bool           dropping[2];
    int            retry[2]; // 0 none, 1 producer, 2 writer
    bool           draining[2];
    unsigned       finish_dir;
    tunnel_wake_t  wake[2];
    tunnel_drain_t drain;
    unsigned       notify[2], notify_capacity[2];
} st_t;
static st_t             st[kL][kT];
static line_t          *lines[kL];
static bool             open_[kL], datagram[kL], untracked[kL][2], aborted[kL], closed_ok[kL];
static int              creator[kL];
static unsigned         watch[kL][2];
static tunnel_t        *path[kT];
static twf_worker_env_t env;
static int              steps;
static bool             heavy, finishing_all, verbose, stopping, short_deadline;
static buffer_budget_t  shared;
static uint64_t n_lines, n_abort, n_sends, n_queued, n_refused, n_yield, n_audit, n_finish, n_stuck, n_bytes, n_defer,
    n_progress, n_retry, n_resume;
static struct
{
    bool              returned;
    unsigned          commits, settles;
    delivery_result_t answer;
    int               l, r;
    bool              up;
    uint32_t          size;
} grants[kGrants];
static unsigned grant_count;

#define TR(...)                                                                                                        \
    do                                                                                                                 \
    {                                                                                                                  \
        if (verbose)                                                                                                   \
            fprintf(stderr, __VA_ARGS__);                                                                              \
    } while (0)
static void fail_(const char *what, int l, int t)
{
    fprintf(stderr, "SEED %llu line %d slot %c: %s\n", (unsigned long long) seed, l, t < 0 ? '-' : 'A' + t, what);
    twfRequire(false, what);
}
#define CHECK(c, what, l, t)                                                                                           \
    do                                                                                                                 \
    {                                                                                                                  \
        if (! (c))                                                                                                     \
            fail_(what, l, t);                                                                                         \
    } while (0)

static int slotOf(const tunnel_t *t)
{
    for (int i = 0; i < kT; ++i)
        if (path[i] == t)
            return i;
    abort();
}
static int lineOf(const line_t *line)
{
    for (int l = 0; l < kL; ++l)
        if (lines[l] == line)
            return l;
    fail_("callback for a released line", -1, -1);
    return 0;
}

/* bytes and items WW holds at one receiver right now */
static void actual(int l, int r, bool up, size_t *bytes, size_t *items)
{
    line_t         *line                 = lines[l];
    tunnel_input_t *in                   = slotInput(line, path[r], up);
    *bytes                               = tunnelInputBytes(path[r], line, up);
    *items                               = 0;
    const tunnel_dispatch_frame_t *f     = env.worker.dispatch.active;
    const input_storage_t         *store = &in->delivered;
    for (; f; f = f->parent)
        if (f->line == line && f->target == path[r] && f->opened[up])
        {
            store = &f->views[up].delivered;
            *items += f->views[up].arrival.buf != NULL;
            break;
        }
    for (const input_segment_t *s = store->first; s; s = s->next)
        ++*items;
    if (queueHasEntries(&in->queued))
    {
        struct list_node *n;
        list_for_each(n, &in->queued)
        {
            tunnel_dispatch_entry_t *e = list_entry(n, tunnel_dispatch_entry_t, channel);
            if (e->payload)
            {
                *bytes += sbufGetLength(e->payload);
                ++*items;
            }
        }
    }
}

static void noteTransparent(int l)
{
    for (int t = 0; t < kT; ++t)
        if (lineSlotPhase(lines[l], path[t]) == kLineSlotTransparent ||
            (st[l][t].cleaned && st[l][t].asked_transparent && lineSlotPhase(lines[l], path[t]) == kLineSlotRetired))
            st[l][t].transparent = true;
}

static void popBytes(fifo_t *f, size_t n)
{
    f->head += n;
    f->len -= n;
}

/* Move what a transparent predecessor already forwarded into this receiver's shadow, then compare totals. */
static bool relays;
static void syncShadow(int l, int r, bool up)
{
    if (untracked[l][up] || lines[l]->aborting)
        return;
    if (! lineTunnelIsAttached(lines[l], path[r]) && lines[l]->pending_init != path[r])
        return;
    noteTransparent(l);
    size_t bytes, items;
    actual(l, r, up, &bytes, &items);
    fifo_t *f    = &fifo[l][r][up];
    int     prev = up ? r - 1 : r + 1;
    if (st[l][r].transparent && ! relays)
        return; // Its next hop pulls first.
    if (st[l][r].dropping[up])
    {
        if (prev >= 0 && prev < kT && (st[l][prev].transparent || st[l][prev].asked_transparent))
        {
            untracked[l][up] = true;
            return;
        }
        CHECK(f->len >= bytes, "discard created input", l, r);
        popBytes(f, f->len - bytes);
        if (datagram[l])
        {
            while (f->ilen > items)
            {
                ++f->ihead;
                --f->ilen;
            }
        }
        if (! slotInput(lines[l], path[r], up)->discard_payloads)
            st[l][r].dropping[up] = false;
        return;
    }
    TR("   sync %d%c %d ww %zu/%zu shadow %zu/%zu drop %d\n",
       l,
       'A' + r,
       up,
       bytes,
       items,
       f->len,
       f->ilen,
       st[l][r].dropping[up]);
    if (bytes == f->len && (! datagram[l] || items == f->ilen))
        return;
    if (prev >= 0 && prev < kT && st[l][prev].transparent)
    {
        for (int p = prev; p >= 0 && p < kT && st[l][p].transparent; p += up ? -1 : 1)
            if (st[l][p].dropping[up])
            {
                untracked[l][up] = true;
                return;
            }
        // Pull through a possible run of relays, nearest first.
        while (f->len < bytes || (datagram[l] && f->ilen < items))
        {
            int p = prev;
            while (p >= 0 && p < kT && st[l][p].transparent &&
                   ! (datagram[l] ? fifo[l][p][up].ilen : fifo[l][p][up].len))
                p += up ? -1 : 1;
            CHECK(p >= 0 && p < kT && st[l][p].transparent, "receiver holds input nobody sent", l, r);
            fifo_t *g = &fifo[l][p][up];
            size_t  n = datagram[l] ? g->it[g->ihead] : min(g->len, bytes - f->len);
            fifoPush(f, g->b + g->head, n);
            popBytes(g, n);
            if (datagram[l])
            {
                ++g->ihead;
                --g->ilen;
            }
        }
    }
    if (bytes != f->len)
        fprintf(stderr,
                "line %d recv %c up %d: WW has %zu bytes %zu items, sent %zu bytes %zu items\n",
                l,
                'A' + r,
                up,
                bytes,
                items,
                f->len,
                f->ilen);
    CHECK(bytes == f->len, "input bytes lost or duplicated", l, r);
    if (datagram[l])
        CHECK(items == f->ilen, "records lost or duplicated", l, r);
}

static void verify(int l, int r, bool up, const uint8_t *p, size_t n, bool record)
{
    if (untracked[l][up] || lines[l]->aborting)
        return;
    fifo_t *f = &fifo[l][r][up];
    TR("   %d%c takes %zu of %zu\n", l, 'A' + r, n, f->len);
    CHECK(f->len >= n, "consumed more than was sent", l, r);
    if (p && n)
        CHECK(! memcmp(f->b + f->head, p, n), "input bytes out of order", l, r);
    popBytes(f, n);
    n_bytes += n;
    if (record && datagram[l])
    {
        CHECK(f->ilen && f->it[f->ihead] == n, "record boundary changed", l, r);
        ++f->ihead;
        --f->ilen;
    }
}

/* ---- grants ---- */
typedef struct
{
    unsigned id;
} grant_ctx_t;
static void              noteTransparent(int l);
static unsigned          shared_ids[kGrants];
static delivery_result_t commitGrant(void *c)
{
    unsigned id = *(unsigned *) c;
    ++grants[id].commits;
    CHECK(grants[id].commits == 1 && ! grants[id].settles, "commit order", grants[id].l, grants[id].r);
    if (grants[id].answer == kDeliveryDrop && ! untracked[grants[id].l][grants[id].up])
    {
        // Not entered yet, so this record is behind nothing at this receiver.
        fifo_t *f = &fifo[grants[id].l][grants[id].r][grants[id].up];
        noteTransparent(grants[id].l);
        if (st[grants[id].l][grants[id].r].transparent)
        {
            untracked[grants[id].l][grants[id].up] = true;
            return grants[id].answer;
        }
        CHECK(f->ilen, "dropped record unknown", grants[id].l, grants[id].r);
        size_t before = 0;
        CHECK(f->it[f->ihead] == grants[id].size, "granted record out of order", grants[id].l, grants[id].r);
        (void) before;
        popBytes(f, f->it[f->ihead]);
        ++f->ihead;
        --f->ilen;
    }
    return grants[id].answer;
}
static void act(int t, int here, bool cleanup);
static void settleGrant(void *c, bool delivered)
{
    unsigned id = *(unsigned *) c;
    ++grants[id].settles;
    CHECK(grants[id].settles == 1, "grant settled twice", grants[id].l, grants[id].r);
    CHECK(! delivered || (grants[id].commits == 1 && grants[id].answer == kDeliveryAccept),
          "settled as delivered without commit",
          grants[id].l,
          grants[id].r);
    // A settlement can close the sender's slot or another line.
    const tunnel_dispatch_frame_t *f = env.worker.dispatch.active;
    if (! finishing_all && ! stopping && (grants[id].commits || grants[id].returned) && chance(20))
    {
        int s = f ? slotOf(f->target) : grants[id].up ? grants[id].r - 1 : grants[id].r + 1;
        act(s, grants[id].l, true);
    }
}

static void observed(void *c, bool ok)
{
    unsigned *w = c;
    discard   ok;
    CHECK(*w == 1, "Finish observer settled twice", -1, -1);
    *w = 0;
}

/* ---- actions ---- */
static bool canAct(int l, int t)
{
    return open_[l] && lines[l] && lineIsAlive(lines[l]) && ! lines[l]->aborting && st[l][t].init &&
           lineTunnelIsAttached(lines[l], path[t]) && ! tunnelIsTransparentForLine(path[t], lines[l]) &&
           ! dispatchSlot(lines[l], path[t])->cleaning;
}

static size_t randomSize(int l)
{
    uint32_t k = roll(100);
    if (datagram[l])
        return k < 10 ? 0 : k < 80 ? roll(1200) : roll(9000);
    return k < 5    ? 0
           : k < 50 ? 1 + roll(40)
           : k < 90 ? 1 + roll(3000)
           : k < 98 ? 1 + roll(70000)
                    : 1 + roll(kTunnelPayloadHandoffBytes);
}

static bool sendOne(int l, int t, bool up, bool drain_ok)
{
    discard drain_ok;
    line_t *line = lines[l];
    int     r    = up ? t + 1 : t - 1;
    if (r < 0 || r >= kT || (! up && t == creator[l]))
        return false;
    size_t  n   = randomSize(l);
    sbuf_t *buf = bufferpoolGetBestFit(env.pool, n ? n : 1, 0);
    sbufSetLength(buf, (uint32_t) n);
    uint8_t *p = sbufGetMutablePtr(buf);
    uint32_t k = roll(UINT32_MAX);
    for (size_t i = 0; i < n; ++i)
    {
        k    = k * 1664525U + 1013904223U;
        p[i] = (uint8_t) (k >> 24);
    }
    syncShadow(l, r, up);
    fifo_t *f = &fifo[l][r][up];
    fifoPush(f, p, n);
    unsigned                  id = 0;
    tunnel_payload_delivery_t g, *gp = NULL;
    grant_ctx_t               local;
    if (chance(20) && grant_count < kGrants)
    {
        id                 = grant_count++;
        grants[id].commits = grants[id].settles = 0;
        grants[id].returned                     = false;
        grants[id].l                            = l;
        grants[id].r                            = r;
        grants[id].up                           = up;
        grants[id].size                         = (uint32_t) n;
        uint32_t a                              = roll(100);
        grants[id].answer                       = a < 90 || finishing_all ? kDeliveryAccept
                                                  : datagram[l] && a < 98 ? kDeliveryDrop
                                                  : a < 99                ? kDeliveryAccept
                                                                          : kDeliveryFailLine;
        bool copy                               = chance(50);
        local.id                                = id;
        shared_ids[id]                          = id;
        g  = (tunnel_payload_delivery_t) {.context      = copy ? (void *) &local : (void *) &shared_ids[id],
                                          .context_size = copy ? sizeof(local) : 0,
                                          .commit       = commitGrant,
                                          .settle       = settleGrant};
        gp = &g;
    }
    bool admitted = false;
    ++n_sends;
    TR("  %d%c send %s %zu%s\n", l, 'A' + t, up ? "up" : "down", n, gp ? " grant" : "");
    tunnel_payload_result_t res = tunnelSubmitPayload(path[t], line, up, buf, &admitted, gp);
    TR("  %d%c send -> %d\n", l, 'A' + t, res);
    if (gp)
        grants[id].returned = true;
    if (gp && res != kTunnelPayloadQueued)
        CHECK(grants[id].settles == 1, "grant not settled on return", l, t);
    CHECK(admitted == (res != kTunnelPayloadRefused), "marker disagrees with the result", l, t);
    if (res == kTunnelPayloadQueued)
        ++n_queued;
    if (res == kTunnelPayloadRefused)
    {
        ++n_refused;
        if (lines[l] == line && ! line->aborting && lineIsAlive(line) && ! (gp && grants[id].commits))
        {
            CHECK(f->ilen, "shadow", l, r);
            f->len -= n;
            --f->ilen;
        }
    }
    return res != kTunnelPayloadRefused;
}

static void retryHook(tunnel_t *t, line_t *line, bool up);
static void wakeRun(void *arg);
static void drainRun(void *arg);

static void askFlow(int l, int t, bool up)
{
    st_t   *s    = &st[l][t];
    line_t *line = lines[l];
    if (path[t]->next == NULL && up)
        return;
    if (! up && t == creator[l])
        return;
    int  role = s->retry[up] ? s->retry[up] : 1 + (int) roll(2);
    bool pend = tunnelRetryPending(path[t], line, up);
    CHECK(pend == (s->retry[up] != 0) || line->aborting || dispatchSlot(line, path[t])->cancel_drain ||
              ! lineCanStartWork(line, path[t]) || s->finishing,
          "retry vanished",
          l,
          t);
    if (! pend)
    {
        s->retry[up] = 0;
    }
    unsigned k = roll(10);
    // Publish first. Outside a frame the hook can run before return.
    s->retry[up]        = role;
    tunnel_progress_t r = role == 1
                              ? (k < 6 ? tunnelProduce(path[t], line, up) : tunnelYieldProducer(path[t], line, up))
                              : (k < 6   ? tunnelWrite(path[t], line, up)
                                 : k < 8 ? tunnelYieldWriter(path[t], line, up)
                                         : tunnelWriteDrain(path[t], line, up));
    TR("  %d%c flow %s role %d k %u -> %d\n", l, 'A' + t, up ? "up" : "down", role, k, r);
    if (lines[l] != line || ! lineIsAlive(line) || line->aborting)
        return;
    if (r == kTunnelFlowWaiting)
        return;
    if (! tunnelRetryPending(path[t], line, up))
        s->retry[up] = 0;
    if (r == kTunnelFlowProceed)
    {
        CHECK(! tunnelConsumerPaused(path[t], line, up), "Proceed under pressure", l, t);
        CHECK(! tunnelRetryPending(path[t], line, up), "Proceed with a pending retry", l, t);
        sendOne(l, t, up, false);
    }
}

static const unsigned flagset[] = {kNotifyTurn,
                                   kNotifyInit,
                                   kNotifyDelivery,
                                   kNotifyDeliveryOrParked,
                                   kNotifyPressure,
                                   kNotifyGateOpen,
                                   kNotifyWritable,
                                   kNotifyOutputSealed,
                                   kNotifyReaderGone,
                                   kNotifyCapacity,
                                   kNotifyIdle};

static bool askNotify(int l, int t, bool up, unsigned flag, bool drain)
{
    tunnel_t *s    = path[t];
    line_t   *line = lines[l];
    unsigned  cap = 1 + roll(5), old_cap = st[l][t].notify_capacity[up];
    if (flag == kNotifyCapacity)
        st[l][t].notify_capacity[up] = cap;
    st[l][t].notify[up] |= flag;
    TR("  %d%c notify %s %x drain %d\n", l, 'A' + t, up ? "up" : "down", flag, drain);
    bool ok = false;
    switch (flag)
    {
    case kNotifyTurn:
        ok = tunnelRequestTurn(s, line, up, drain);
        break;
    case kNotifyInit:
        ok = tunnelNotifyInit(s, line, up, drain);
        break;
    case kNotifyDelivery:
        ok = tunnelNotifyDelivery(s, line, up, drain);
        break;
    case kNotifyDeliveryOrParked:
        ok = tunnelNotifyDeliveryOrParked(s, line, up, drain);
        break;
    case kNotifyPressure:
        ok = tunnelNotifyPressure(s, line, up, drain);
        break;
    case kNotifyGateOpen:
        ok = tunnelNotifyGateOpen(s, line, up, drain);
        break;
    case kNotifyWritable:
        ok = tunnelNotifyWritable(s, line, up, drain);
        break;
    case kNotifyOutputSealed:
        ok = tunnelNotifyOutputSealed(s, line, up, drain);
        break;
    case kNotifyReaderGone:
        ok = tunnelNotifyReaderGone(s, line, up, drain);
        break;
    case kNotifyCapacity:
        ok = tunnelNotifyCapacity(s, line, up, drain, cap);
        break;
    case kNotifyIdle:
        ok = tunnelNotifyIdle(s, line, up, drain);
        break;
    }
    if (! ok && flag == kNotifyCapacity)
        st[l][t].notify_capacity[up] = old_cap;
    return ok;
}

static void doneHook(tunnel_t *t, line_t *line)
{
    int l = lineOf(line), s = slotOf(t);
    CHECK(lineCanStartWork(line, t), "completion on a closed slot", l, s);
    TR("%d%c released\n", l, 'A' + s);
    if (! finishing_all)
        act(s, l, false);
}

static void doInit(int l, int t)
{
    if (t + 1 >= kT || ! lineCanStartWork(lines[l], path[t]))
        return;
    TR("  %d%c Init next\n", l, 'A' + t);
    tunnelNextUpstreamInit(path[t], lines[l]);
}

static void openLine(int l, int c)
{
    datagram[l] = chance(35);
    creator[l]  = c;
    memset(st[l], 0, sizeof(st[l]));
    for (int t = 0; t < kT; ++t)
    {
        fifoReset(&fifo[l][t][0]);
        fifoReset(&fifo[l][t][1]);
    }
    untracked[l][0] = untracked[l][1] = aborted[l] = closed_ok[l] = false;
    lines[l]                                                      = twfObservedLine(path[c]);
    addresscontextSetOnlyProtocol(&lines[l]->routing_context.dest_ctx, datagram[l] ? IPPROTO_UDP : IPPROTO_TCP);
    *(uint8_t *) lineGetState(lines[l], path[c]) = 1;
    st[l][c].init                                = true;
    open_[l]                                     = true;
    ++n_lines;
    TR("line %d opened by %c %s\n", l, 'A' + c, datagram[l] ? "udp" : "tcp");
}

static bool frameIs(int l, int t)
{
    const tunnel_dispatch_frame_t *f = env.worker.dispatch.active;
    return f && f->line == lines[l] && f->target == path[t] && ! f->cleaning;
}

static void closeSlot(int l, int t, unsigned k)
{
    line_t *line = lines[l];
    st_t   *s    = &st[l][t];
    if (s->finishing)
        return; // The Finish handler decides by returning.
    if (k < 40)
    {
        TR("  %d%c close\n", l, 'A' + t);
        s->asked_transparent = false;
        tunnelCloseFrom(path[t], line);
    }
    else if (k < 65)
    {
        if (t == creator[l] || t == kT - 1 || t == 0)
            return;
        if ((tunnelInputHasItem(path[t], line, 0) || tunnelInputHasItem(path[t], line, 1)) && ! chance(3))
            return;
        if (lineSlotPhase(line, path[t + 1]) == kLineSlotFresh || ! lineCanStartWork(line, path[t]) ||
            dispatchSlot(line, path[t])->finish || s->eof)
            return;
        s->asked_transparent = true;
        TR("  %d%c transparent\n", l, 'A' + t);
        tunnelMakeTransparent(path[t], line);
        if (lines[l] == line)
            noteTransparent(l);
    }
    else if (k < 80)
    {
        bool up = roll(2);
        TR("  %d%c close side %s\n", l, 'A' + t, up ? "up" : "down");
        const bool ok = lineCanStartWork(line, path[t]);
        tunnelCloseSide(path[t], line, up);
        if (ok && lines[l] == line && ! line->aborting && lineIsAlive(line) && tunnelFinishIsDeferred(path[t], line))
            ++n_defer;
    }
    else if (k < 90)
    {
        TR("  %d%c close after input\n", l, 'A' + t);
        if (t == creator[l] || t == kT - 1 || path[t]->next == NULL ||
            (lineSlotPhase(line, path[t + 1]) == kLineSlotFresh && line->pending_init != path[t + 1]))
        {
            s->eof = true;
            tunnelCloseAfterInput(path[t], line, t != creator[l]);
        }
    }
    else if (k < 93)
    {
        TR("  %d%c fail\n", l, 'A' + t);
        tunnelFailLine(path[t], line);
    }
    else if (tunnelFinishIsDeferred(path[t], line))
    {
        TR("  %d%c complete\n", l, 'A' + t);
        tunnelCompleteFinish(path[t], line);
    }
}

/* One tunnel does something. While a frame is active only its own tunnel may act, on any line. */
static void act(int t, int here, bool cleanup)
{
    int budget = 1 + (int) roll(heavy ? 12 : 4);
    while (budget-- && steps > 0)
    {
        --steps;
        int l = here >= 0 && ! chance(20) && ! cleanup ? here : (int) roll(kL);
        if (cleanup && l == here && env.worker.dispatch.active && env.worker.dispatch.active->cleaning)
            continue;
        if (! lines[l])
        {
            // The creator owns a fresh companion.
            if (! open_[l] && ! stopping && t < 2 && chance(50))
            {
                openLine(l, t);
                doInit(l, t);
                if (chance(70))
                    sendOne(l, t, true, false);
            }
            continue;
        }
        if (! canAct(l, t))
            continue;
        line_t *line          = lines[l];
        st_t   *s             = &st[l][t];
        bool    up            = roll(2);
        bool    attached_next = t + 1 < kT;
        switch (roll(20))
        {
        case 0:
        case 1:
        case 2:
        case 3:
            sendOne(l, t, up, false);
            break;
        case 4:
        case 5:
            askFlow(l, t, up);
            break;
        case 6:
            TR("  %d%c hold %s\n", l, 'A' + t, up ? "up" : "down");
            if (chance(80))
                tunnelHoldInput(path[t], line, up);
            else
                tunnelHoldPressure(path[t], line, up);
            break;
        case 7:
        case 8:
            TR("  %d%c release %s\n", l, 'A' + t, up ? "up" : "down");
            if (chance(70))
                tunnelReleaseInput(path[t], line, up);
            else if (up && chance(40))
                tunnelReleaseStartupInputThen(path[t], line, chance(50) ? doneHook : NULL);
            else
                tunnelReleaseInputThen(path[t], line, up, doneHook);
            break;
        case 9:
            discard askNotify(l, t, up, flagset[roll(ARRAY_SIZE(flagset))], chance(30));
            break;
        case 10:
            TR("  %d%c resume %s\n", l, 'A' + t, up ? "up" : "down");
            tunnelResumeInput(path[t], line, up);
            break;
        case 11:
            if (attached_next)
                doInit(l, t);
            break;
        case 12:
            if (chance(50) && lineCanStartWork(line, path[t]) && t != creator[l])
            {
                TR("  %d%c Est\n", l, 'A' + t);
                tunnelPrevDownstreamEst(path[t], line);
            }
            break;
        case 13:
            if (chance(60))
                closeSlot(l, t, roll(100));
            break;
        case 14: {
            int w = (int) roll(2);
            if (tunnelWakePending(&s->wake[w]))
            {
                if (chance(30))
                    tunnelWakeCancel(&s->wake[w]);
                else if (chance(50))
                {
                    bool    r_ = tunnelWakeAllowDrain(&s->wake[w]);
                    discard r_;
                }
                break;
            }
            bool ok = chance(50) ? tunnelDefer(path[t],
                                               line,
                                               &s->wake[w],
                                               chance(50) ? kTunnelWakeDrain : kTunnelWakeOrdinary,
                                               wakeRun,
                                               (void *) (uintptr_t) (l * 100 + t * 10 + w + 1))
                                 : tunnelTimerArm(path[t],
                                                  line,
                                                  &s->wake[w],
                                                  1 + roll(5),
                                                  chance(20),
                                                  chance(50) ? kTunnelWakeDrain : kTunnelWakeOrdinary,
                                                  wakeRun,
                                                  (void *) (uintptr_t) (l * 100 + t * 10 + w + 1));
            TR("  %d%c wake %d armed %d\n", l, 'A' + t, w, ok);
            break;
        }
        case 15:
            if (chance(30))
            {
                TR("  %d%c discard %s\n", l, 'A' + t, up ? "up" : "down");
                syncShadow(l, t, up);
                st[l][t].dropping[up] = true;
                tunnelDiscardInput(path[t], line, up);
                if (lines[l] == line && lineIsAlive(line) && ! line->aborting && lineTunnelIsAttached(line, path[t]))
                    syncShadow(l, t, up);
            }
            break;
        case 16:
            if (t == creator[l])
            {
                bool    own = chance(50);
                bool    r_  = lineTryRebindBudget(path[t],
                                                  line,
                                                  up,
                                                  own ? NULL : &shared,
                                                  own          ? kLinePayloadLimit
                                                  : chance(20) ? roll(200000)
                                                               : SIZE_MAX);
                discard r_;
            }
            else
                tunnelRequireControlInput(path[t], line, up, chance(40));
            break;
        case 17:
            if (chance(30) && ! watch[l][up] && (up ? t + 1 < kT : t != creator[l]))
            {
                watch[l][up] = 1;
                if (! tunnelFinishDelivery(path[t], line, up, observed, &watch[l][up]))
                    watch[l][up] = 0;
            }
            break;
        case 18:
            if (chance(50))
                tunnelSetInputDrainable(path[t], line, up, chance(50));
            else
            {
                TR("  %d%c cancel retry\n", l, 'A' + t);
                tunnelCancelRetry(path[t], line, up);
                s->retry[up] = 0;
            }
            break;
        case 19:
            if (chance(50))
            {
                TR("  %d%c retain drain\n", l, 'A' + t);
                bool    r_ = tunnelRetainDrain(path[t], line, &s->drain);
                discard r_;
            }
            else
            {
                unsigned f = flagset[roll(ARRAY_SIZE(flagset))];
                s->notify[up] &= ~f;
                tunnelCancelNotify(path[t], line, up, f);
            }
            break;
        }
    }
}

/* ---- callbacks ---- */
static int cb_depth;
static int cb_line[64];

static void enterCb(int l, int t, const char *name)
{
    TR("%*s%d%c %s\n", cb_depth, "", l, 'A' + t, name);
    CHECK(! st[l][t].busy, "a slot was entered twice", l, t);
    CHECK(! lines[l]->aborting, "callback after Abort", l, t);
    CHECK(! stopping, "callback after quiescence", l, t);
    CHECK(! cb_depth || cb_line[cb_depth - 1] == l, "two lines ran nested", l, t);
    cb_line[cb_depth++] = l;
    st[l][t].busy       = true;
}
static void leaveCb(int l, int t)
{
    st[l][t].busy = false;
    --cb_depth;
    TR("%*s%d%c return\n", cb_depth, "", l, 'A' + t);
}

static void initUp(tunnel_t *t, line_t *line)
{
    int l = lineOf(line), s = slotOf(t);
    CHECK(! st[l][s].init && ! *(uint8_t *) lineGetState(line, t), "second Init", l, s);
    CHECK(lineTunnelIsAttached(line, path[s - 1]), "Init without a predecessor", l, s);
    st[l][s].init                      = true;
    *(uint8_t *) lineGetState(line, t) = 1;
    enterCb(l, s, "Init");
    if (chance(70))
        doInit(l, s);
    act(s, l, false);
    leaveCb(l, s);
}
static void estDown(tunnel_t *t, line_t *line)
{
    int l = lineOf(line), s = slotOf(t);
    CHECK(st[l][s].init, "Est before Init", l, s);
    enterCb(l, s, "Est");
    if (s != creator[l] && chance(80))
        tunnelPrevDownstreamEst(t, line);
    act(s, l, false);
    leaveCb(l, s);
}

static void forwardItem(int l, int t, bool up, input_t *in)
{
    line_t *line = lines[l];
    int     r    = up ? t + 1 : t - 1;
    size_t  n    = inputLength(in);
    bool    ok   = r >= 0 && r < kT && (up || t != creator[l]);
    if (! ok)
    {
        verify(l, t, up, NULL, n, true);
        inputDrop(in);
        return;
    }
    ok = tunnelOutputOpen(path[t], line, up);
    if (ok && ! line->aborting)
    {
        syncShadow(l, r, up);
        if (! untracked[l][up])
        {
            fifo_t *f = &fifo[l][t][up];
            CHECK(f->len >= n, "forward", l, t);
            uint8_t *tmp = malloc(n + 1);
            memcpy(tmp, f->b + f->head, n);
            fifoPush(&fifo[l][r][up], tmp, n);
            free(tmp);
        }
        else
            fifoPush(&fifo[l][r][up], (const uint8_t *) "", 0);
    }
    verify(l, t, up, NULL, n, true);
    if (untracked[l][up] && ok)
        untracked[l][up] = true;
    TR("  %d%c forward %s %zu\n", l, 'A' + t, up ? "up" : "down", n);
    inputForward(in);
}

/* Read some of the view. Returns with possibly unread stream bytes. */
static void consume(int l, int t, bool up, input_t *in, bool all)
{
    line_t *line = lines[l];
    if (datagram[l])
    {
        while (inputHasItem(in) && ! line->aborting)
        {
            size_t n = inputLength(in);
            if (chance(50) && ! all)
                forwardItem(l, t, up, in);
            else if (chance(50))
            {
                sbuf_t *b = inputTake(in);
                verify(l, t, up, sbufGetRawPtr(b), n, true);
                CHECK(sbufGetLength(b) == n, "length", l, t);
                lineReuseBuffer(line, b);
            }
            else
            {
                verify(l, t, up, NULL, n, true);
                inputDrop(in);
            }
            if (! lineTunnelIsAttached(line, path[t]))
                break;
        }
        // The dispatcher requires a settled record even from a closing slot.
        while (inputHasItem(in))
            inputDrop(in);
        return;
    }
    stream_input_t *st_in = inputStream(in);
    CHECK(st_in != NULL, "stream edge without a stream view", l, t);
    if (chance(30))
        streamDiscardEmpty(st_in);
    unsigned rounds = all ? 100 : roll(6);
    while (rounds-- && ! line->aborting && lineTunnelIsAttached(line, path[t]) &&
           ! tunnelIsTransparentForLine(path[t], line))
    {
        size_t avail = streamAvailable(st_in);
        if (! avail)
        {
            if (inputHasItem(in) && (all || chance(50)))
            {
                verify(l, t, up, NULL, inputLength(in), true);
                inputDrop(in);
                continue;
            }
            break;
        }
        size_t n = all && chance(70) ? avail : 1 + roll((uint32_t) min(avail, (size_t) (chance(50) ? 64 : 100000)));
        switch (roll(6))
        {
        case 0: {
            const uint8_t *p = streamPeek(st_in, n);
            if (! p)
                return;
            if (! untracked[l][up])
                CHECK(! memcmp(p, fifo[l][t][up].b + fifo[l][t][up].head, n), "peek differs", l, t);
            break;
        }
        case 1: {
            sbuf_t *b = streamTakeBytes(st_in, n);
            if (! b)
                return;
            CHECK(sbufGetLength(b) == n, "take length", l, t);
            verify(l, t, up, sbufGetRawPtr(b), n, false);
            lineReuseBuffer(line, b);
            break;
        }
        case 2:
            verify(l, t, up, NULL, n, false);
            streamConsume(st_in, n);
            break;
        case 3:
            forwardItem(l, t, up, in);
            break;
        case 4: {
            bool ok = streamReserveTake(st_in, n);
            if (! ok)
                return;
            if (chance(50))
                streamCancelTake(st_in);
            else
            {
                sbuf_t *b = streamTakeBytes(st_in, n);
                if (! b)
                    return;
                verify(l, t, up, sbufGetRawPtr(b), n, false);
                lineReuseBuffer(line, b);
            }
            break;
        }
        case 5: {
            size_t  len = inputLength(in);
            sbuf_t *b   = inputTake(in);
            verify(l, t, up, sbufGetRawPtr(b), len, false);
            lineReuseBuffer(line, b);
            break;
        }
        }
        if (! all && chance(20))
            act(t, l, false);
    }
}

static input_result_t payload(tunnel_t *t, line_t *line, input_t *in, bool up)
{
    int l = lineOf(line), s = slotOf(t);
    CHECK(st[l][s].init, "Payload before Init", l, s);
    CHECK(! st[l][s].finish_seen || st[l][s].finish_dir != up, "Payload after Finish", l, s);
    CHECK(! inputHeld(slotInput(line, t, up)) || inputIsRetry(in), "Payload passed a closed gate", l, s);
    if (inputIsRetry(in))
        ++n_resume;
    enterCb(l, s, inputIsRetry(in) ? "Resume" : up ? "Payload up" : "Payload down");
    syncShadow(l, s, up);
    if (! finishing_all && chance(40))
        act(s, l, false);
    input_result_t res = kInputReady;
    if (! line->aborting && lineTunnelIsAttached(line, t) && ! tunnelIsTransparentForLine(t, line))
        consume(l, s, up, in, finishing_all);
    else
        while (inputHasItem(in))
            inputDrop(in);
    if (! finishing_all && chance(30))
        act(s, l, false);
    if (! finishing_all && ! line->aborting && canAct(l, s) && chance(25))
    {
        res = kInputBlocked; // Woken by a yield, by chance or by the driver.
        if (chance(40))
            tunnelYieldInput(t, line, up);
        TR("  %d%c blocked\n", l, 'A' + s);
    }
    leaveCb(l, s);
    return res;
}
static input_result_t payloadUp(tunnel_t *t, line_t *l, input_t *in)
{
    return payload(t, l, in, true);
}
static input_result_t payloadDown(tunnel_t *t, line_t *l, input_t *in)
{
    return payload(t, l, in, false);
}

static void finish(tunnel_t *t, line_t *line, bool up)
{
    int l = lineOf(line), s = slotOf(t);
    CHECK(st[l][s].init && ! st[l][s].finish_seen, "second Finish", l, s);
    CHECK(! tunnelReceiverPayloadPending(t, line, up), "Finish passed a Payload", l, s);
    ++n_finish;
    enterCb(l, s, up ? "Finish up" : "Finish down");
    st[l][s].finish_seen       = true;
    st[l][s].finish_dir        = up;
    st[l][s].asked_transparent = false;
    noteTransparent(l);
    syncShadow(l, s, up);
    int prev = up ? s - 1 : s + 1;
    // Every relay that forwarded this Finish has forwarded its input first.
    for (int p = prev; p >= 0 && p < kT && st[l][p].transparent; p += up ? -1 : 1)
        TR("relay %c %zu bytes %zu items\n", 'A' + p, fifo[l][p][up].len, fifo[l][p][up].ilen);
    for (int p = prev; p >= 0 && p < kT && st[l][p].transparent && ! untracked[l][up] && ! st[l][p].dropping[up];
         p += up ? -1 : 1)
        CHECK(st[l][s].eof || ! (datagram[l] ? fifo[l][p][up].ilen : fifo[l][p][up].len),
              "Finish overtook input in a relay",
              l,
              p);
    st[l][s].finishing = true;
    if (tunnelInputHasItem(t, line, up) && chance(70))
        consume(l, s, up, tunnelInput(t, line, up), true);
    for (int i = 0; i < 2; ++i)
        if (! tunnelRetryPending(t, line, i))
            st[l][s].retry[i] = 0;
    if (! line->aborting && ! finishing_all && chance(60))
        act(s, l, false);
    if (! line->aborting && ! finishing_all && chance(40))
    {
        TR("  %d%c defer\n", l, 'A' + s);
        tunnelDeferFinish(t, line);
        ++n_defer;
        if (chance(50))
            act(s, l, false);
    }
    st[l][s].finishing = false;
    leaveCb(l, s);
}
static void finishUp(tunnel_t *t, line_t *l)
{
    finish(t, l, true);
}
static void finishDown(tunnel_t *t, line_t *l)
{
    finish(t, l, false);
}

static void cleanup(tunnel_t *t, line_t *line, line_cleanup_reason_t reason)
{
    int l = lineOf(line), s = slotOf(t);
    TR("%d%c cleanup %d\n", l, 'A' + s, reason);
    CHECK(st[l][s].init && *(uint8_t *) lineGetState(line, t) == 1, "cleanup without Init or twice", l, s);
    CHECK((reason == kLineCleanupAbort) == line->aborting, "cleanup reason", l, s);
    CHECK(! tunnelWakePending(&st[l][s].wake[0]) && ! tunnelWakePending(&st[l][s].wake[1]) && ! st[l][s].drain.line,
          "wake survived revocation",
          l,
          s);
    *(uint8_t *) lineGetState(line, t) = 0;
    st[l][s].init                      = false;
    st[l][s].cleaned                   = true;
    if (line->aborting && ! aborted[l])
    {
        aborted[l] = true;
        ++n_abort;
    }
    if (! finishing_all && ! stopping && chance(30))
        act(s, l, true);
}

static void retryHook(tunnel_t *t, line_t *line, bool up)
{
    int l = lineOf(line), s = slotOf(t);
    CHECK(st[l][s].init, "retry on a closed slot", l, s);
    CHECK(st[l][s].retry[up], "retry nobody asked for", l, s);
    CHECK(! tunnelRetryPending(t, line, up), "retry still pending on entry", l, s);
    ++n_retry;
    if (tunnelOutputOpen(t, line, up))
    {
        CHECK(! tunnelConsumerPaused(t, line, up), "retry under pressure", l, s);
        CHECK(
            st[l][s].retry[up] != 2 || ! tunnelNeighborPayloadBlocked(t, line, up), "writer retry behind a gate", l, s);
    }
    int role           = st[l][s].retry[up];
    st[l][s].retry[up] = 0;
    enterCb(l, s, up ? "Retry up" : "Retry down");
    if (! finishing_all)
    {
        if (chance(60))
        {
            tunnel_progress_t r = role == 1 ? tunnelProduce(t, line, up) : tunnelWrite(t, line, up);
            if (r == kTunnelFlowWaiting)
                st[l][s].retry[up] = role;
            else if (r == kTunnelFlowProceed)
                sendOne(l, s, up, false);
        }
        act(s, l, false);
    }
    leaveCb(l, s);
}
static void retryUp(tunnel_t *t, line_t *l)
{
    retryHook(t, l, true);
}
static void retryDown(tunnel_t *t, line_t *l)
{
    retryHook(t, l, false);
}

static void progress(tunnel_t *t, line_t *line)
{
    int l = lineOf(line), s = slotOf(t);
    CHECK(st[l][s].init, "progress on a closed slot", l, s);
    ++n_progress;
    enterCb(l, s, "Progress");
    unsigned any = 0;
    for (unsigned up = 0; up < 2; ++up)
    {
        unsigned got = 0;
        for (unsigned i = 0; i < ARRAY_SIZE(flagset); ++i)
            if (tunnelNotified(t, line, up, flagset[i]))
                got |= flagset[i];
        any |= got;
        CHECK((got & ~st[l][s].notify[up]) == 0, "notification nobody asked for", l, s);
        CHECK(! tunnelNotifyPending(t, line, up, got), "flag still pending", l, s);
        const bool alive_out = tunnelOutputOpen(t, line, up);
        if (got & kNotifyInit)
            CHECK(! line->pending_init, "Init flag", l, s);
        if (got & kNotifyIdle)
            CHECK(! line->runnable_event_count, "Idle flag", l, s);
        if (got & kNotifyDelivery)
            CHECK(! tunnelDeliveryPending(line, up), "Delivery flag", l, s);
        if ((got & kNotifyWritable) && alive_out)
            CHECK(! tunnelConsumerPaused(t, line, up) && ! tunnelNeighborPayloadBlocked(t, line, up),
                  "Writable flag",
                  l,
                  s);
        if ((got & kNotifyGateOpen) && alive_out)
            CHECK(! tunnelNeighborPayloadBlocked(t, line, up), "GateOpen flag", l, s);
        if (got & kNotifyOutputSealed)
            CHECK(tunnelOutputSealed(t, line, up), "Sealed flag", l, s);
        if (got & kNotifyReaderGone)
            CHECK(tunnelStreamReaderGone(t, line, up), "ReaderGone flag", l, s);
        if (got & kNotifyCapacity)
            CHECK(lineQueuedPayloadCount(line, up) < st[l][s].notify_capacity[up], "Capacity flag", l, s);
        st[l][s].notify[up] &= ~got;
    }
    CHECK(any, "empty progress callback", l, s);
    if (! finishing_all)
        act(s, l, false);
    leaveCb(l, s);
}

static void wakeRun(void *arg)
{
    int v = (int) (uintptr_t) arg - 1, l = v / 100, t = v / 10 % 10;
    CHECK(st[l][t].init, "wake on a closed slot", l, t);
    enterCb(l, t, "Wake");
    if (! finishing_all)
        act(t, l, false);
    if (! finishing_all && canAct(l, t) && tunnelFinishIsDeferred(path[t], lines[l]) && chance(60))
    {
        TR("  %d%c complete\n", l, 'A' + t);
        tunnelCompleteFinish(path[t], lines[l]);
    }
    leaveCb(l, t);
}
static void drainRun(void *arg)
{
    wakeRun(arg);
}

/* ---- audit at an idle point ---- */
static bool idle(void)
{
    tunnel_dispatch_t *d = &env.worker.dispatch;
    return ! wloopDeferPending(&d->wake) && ! queueHasEntries(&d->runnable) && ! queueHasEntries(&d->progress_ready) &&
           ! queueHasEntries(&d->aborts) && ! env.loop->on_boundary;
}

static bool refPause(int l, int r, bool up) // Effective level that receiver r shows to its source.
{
    tunnel_input_t *in = slotInput(lines[l], path[r], up);
    if (in->local_paused || (in->gates & kInputCallback))
        return true;
    if (in->require_control)
        return false;
    int n = up ? r + 1 : r - 1;
    if (n < 0 || n >= kT || (! up && r == creator[l]) || ! lineTunnelIsAttached(lines[l], path[n]) ||
        slotInput(lines[l], path[n], up)->sealed)
        return false;
    return refPause(l, n, up);
}

static void audit(void)
{
    ++n_audit;
    size_t shared_charge = 0;
    bool   due           = false;
    for (int l = 0; l < kL; ++l)
    {
        line_t *line = lines[l];
        if (! line)
            continue;
        if (! lineIsAlive(line))
        {
            CHECK(! line->backlog_count && ! line->dispatch_queue && ! line->close_item, "dead line kept work", l, -1);
            continue;
        }
        if (line->close_item && clock_us / 1000 >= line->close_deadline_ms)
        {
            due = true;
            continue;
        } // The sweep is due, not lost.
        CHECK(! line->aborting && ! line->servicing && line->lifetime_holds == 0, "unsettled line at idle", l, -1);
        CHECK(line->runnable_event_count == 0, "runnable work with no wake", l, -1);
        noteTransparent(l);
        size_t   backlog = 0;
        unsigned blocked = 0, participants = 0;
        size_t   q_charge[2] = {0}, q_bytes[2] = {0}, d_charge[2] = {0}, d_bytes[2] = {0}, dr_charge[2] = {0},
                 dr_bytes[2] = {0}, payloads[2] = {0}, parked[2] = {0};
        bool     progress = false;
        for (int t = 0; t < kT; ++t)
        {
            line_dispatch_slot_t *s        = dispatchSlot(line, path[t]);
            bool                  attached = lineTunnelIsAttached(line, path[t]);
            participants += attached;
            if (! attached && line->pending_init != path[t])
            {
                for (size_t i = 0; i < sizeof(*s); ++i)
                    CHECK(((uint8_t *) s)[i] == 0, "detached slot kept state", l, t);
                continue;
            }
            CHECK(! s->candidate && ! s->action.next && ! s->cleaning, "slot kept eligible work at idle", l, t);
            if (s->transition)
                CHECK(s->pending.next != &s->transition->slot, "first transition is not running", l, t);
            CHECK(! (s->finish == kSlotFinishCompleting && ! s->init_held), "completion is not running", l, t);
            CHECK(! s->init_held || line->pending_init, "waits for an Init that is gone", l, t);
            CHECK(! s->cancel_drain || s->init_held, "both edges sealed and still attached at idle", l, t);
            for (unsigned up = 0; up < 2; ++up)
            {
                tunnel_input_t *in  = &s->input[up];
                size_t          n   = 0;
                bool            fin = false;
                if (queueHasEntries(&in->queued))
                {
                    struct list_node *node;
                    list_for_each(node, &in->queued)
                    {
                        tunnel_dispatch_entry_t *e = list_entry(node, tunnel_dispatch_entry_t, channel);
                        if (! e->payload)
                        {
                            fin = true;
                            continue;
                        }
                        ++n;
                        q_charge[up] += e->cost.charge;
                        q_bytes[up] += e->cost.bytes;
                    }
                }
                CHECK(n == in->payloads && fin == in->finish, "queue counters", l, t);
                CHECK(! n || in->gates || (up && s->hold_uploads) || line->pending_init == path[t],
                      "input parked with an open gate",
                      l,
                      t);
                CHECK(
                    ! fin || n || s->init_held || line->pending_init == path[t], "Finish parked behind nothing", l, t);
                payloads[up] += n;
                parked[up] += in->gates ? n : 0;
                blocked += in->gates != 0;
                size_t c = 0, b = 0;
                for (input_segment_t *g = in->delivered.first; g; g = g->next)
                {
                    c += sizeof(*g) + sbufGetQueueCharge(g->buf);
                    b += sbufGetLength(g->buf);
                }
                CHECK(c == in->delivered.charge && b == in->delivered.bytes, "retained input counters", l, t);
                d_charge[up] += c;
                d_bytes[up] += b;
                if (in->drainable || (in->gates & kInputCallback))
                {
                    dr_charge[up] += c;
                    dr_bytes[up] += b;
                }
                if (attached && ! st[l][t].dropping[up])
                    syncShadow(l, t, up);
                if (! attached)
                    continue;
                /* pressure */
                int  next = up ? t + 1 : t - 1;
                bool want = next >= 0 && next < kT && ! (! up && t == creator[l]) &&
                            lineTunnelIsAttached(line, path[next]) && ! slotInput(line, path[next], up)->sealed &&
                            refPause(l, next, up);
                if (want != in->consumer_paused)
                    fprintf(stderr, "up %u want %d got %d\n", up, want, in->consumer_paused);
                CHECK(want == in->consumer_paused, "stale pressure level", l, t);
                bool rg = in->startup_replay && in->consumer_paused;
                CHECK(((in->gates & kInputReplay) != 0) == rg, "stale startup gate", l, t);
                /* wakes */
                bool active   = lineCanStartWork(line, path[t]);
                bool drain_ok = dispatchMayRun(line, path[t], true);
                bool open     = tunnelOutputOpen(path[t], line, up);
                if (in->notify_resume)
                {
                    progress = true;
                    bool may = in->retry_drain ? drain_ok : active;
                    CHECK(may, "retry kept without permission", l, t);
                    bool nb  = tunnelNeighborPayloadBlocked(path[t], line, up);
                    bool cap = in->capacity_limited;
                    if (cap && ! dispatchProducerHeld(line, up, true))
                        fail_("capacity hold is stale", l, t);
                    if (! (open && (in->consumer_paused || (in->writer ? nb : cap))))
                        fprintf(
                            stderr,
                            "up %u open %d paused %d writer %d nb %d cap %d drain %d phase %d deadline %llu now %llu\n",
                            up,
                            open,
                            in->consumer_paused,
                            in->writer,
                            nb,
                            cap,
                            in->retry_drain,
                            lineSlotPhase(line, path[t]),
                            (unsigned long long) line->close_deadline_ms,
                            (unsigned long long) clock_us / 1000);
                    CHECK(open && (in->consumer_paused || (in->writer ? nb : cap)), "LOST retry wake", l, t);
                }
                if (in->resume_input)
                {
                    progress = true;
                    CHECK(! active || ! (in->gates & kInputCallback), "LOST input resume", l, t);
                }
                if (in->release_pending)
                {
                    progress = true;
                    CHECK(in->payloads || (in->gates & (kInputHold | kInputCallback)) || (up && s->hold_uploads) ||
                              ! drain_ok,
                          "LOST input release",
                          l,
                          t);
                }
                unsigned f = in->notify;
                progress |= f != 0;
                if (! active)
                    f &= drain_ok ? in->drain_notify : 0;
                CHECK(! (f & (kNotifyTurn | kNotifyIdle)), "LOST turn or idle", l, t);
                if (f & kNotifyInit)
                    CHECK(line->pending_init, "LOST Init notification", l, t);
                if (f & (kNotifyDelivery | kNotifyDeliveryOrParked))
                    CHECK(line->directions[up].payloads, "LOST delivery notification", l, t);
                if (f & kNotifyDeliveryOrParked)
                    CHECK(! line->directions[up].parked, "LOST parked notification", l, t);
                if (f & kNotifyPressure)
                    CHECK(open && in->consumer_paused == in->observed_pause, "LOST pressure notification", l, t);
                if (f & kNotifyGateOpen)
                    CHECK(open && tunnelNeighborPayloadBlocked(path[t], line, up), "LOST gate notification", l, t);
                if (f & kNotifyWritable)
                    CHECK(open && (in->consumer_paused || tunnelNeighborPayloadBlocked(path[t], line, up)),
                          "LOST writable notification",
                          l,
                          t);
                if (f & kNotifyOutputSealed)
                    CHECK(! tunnelOutputSealed(path[t], line, up), "LOST seal notification", l, t);
                if (f & kNotifyReaderGone)
                    CHECK(! tunnelStreamReaderGone(path[t], line, up), "LOST reader notification", l, t);
                if (f & kNotifyCapacity)
                    CHECK(line->directions[up].payloads >= in->max_pending ||
                              line->directions[up].queued.bytes >= kTunnelPayloadHandoffBytes ||
                              dispatchProducerHeld(line, up, true),
                          "LOST capacity notification",
                          l,
                          t);
            }
            if (queueHasEntries(&s->pending))
            {
                struct list_node *n;
                list_for_each(n, &s->pending)
                {
                    ++backlog;
                }
            }
        }
        for (int t = 0; t < kT; ++t)
            for (unsigned up = 0; up < 2; ++up)
                if ((st[l][t].dropping[up] || st[l][t].eof) && (up ? t > 0 : t + 1 < kT) &&
                    st[l][up ? t - 1 : t + 1].transparent)
                    untracked[l][up] = true;
        relays = true;
        for (int t = 0; t < kT; ++t)
            for (unsigned up = 0; up < 2; ++up)
                if (st[l][t].transparent && lineTunnelIsAttached(line, path[t]) && ! st[l][t].dropping[up] &&
                    tunnelOutputOpen(path[t], line, up))
                    syncShadow(l, t, up);
        relays = false;
        CHECK(participants == line->participant_count, "participants", l, -1);
        CHECK(backlog == line->backlog_count, "backlog count", l, -1);
        CHECK(blocked == line->blocked_inputs, "blocked inputs", l, -1);
        CHECK(! line->progress_ready && (line->progress_link.next != NULL) == progress, "progress membership", l, -1);
        for (unsigned up = 0; up < 2; ++up)
        {
            line_direction_t *d = &line->directions[up];
            CHECK(d->payloads == payloads[up] && d->parked == parked[up], "direction payload count", l, -1);
            CHECK(d->queued.charge == q_charge[up] && d->queued.bytes == q_bytes[up], "queued cost", l, -1);
            CHECK(d->data.charge == q_charge[up] + d_charge[up] && d->data.bytes == q_bytes[up] + d_bytes[up],
                  "data cost",
                  l,
                  -1);
            if (d->drainable.charge != dr_charge[up] || d->drainable.bytes != dr_bytes[up])
            {
                fprintf(stderr,
                        "up %u WW %zu/%zu want %zu/%zu\n",
                        up,
                        d->drainable.bytes,
                        d->drainable.charge,
                        dr_bytes[up],
                        dr_charge[up]);
                for (int t = 0; t < kT; ++t)
                {
                    tunnel_input_t *in = slotInput(line, path[t], up);
                    fprintf(stderr,
                            " %c gates %d drainable %d delivered %zu/%zu first %d\n",
                            'A' + t,
                            in->gates,
                            in->drainable,
                            in->delivered.bytes,
                            in->delivered.charge,
                            in->delivered.first != NULL);
                }
            }
            CHECK(d->drainable.charge == dr_charge[up] && d->drainable.bytes == dr_bytes[up], "drainable cost", l, -1);
            if (d->budget == &shared)
                shared_charge += d->data.charge;
        }
        size_t own = 0;
        for (unsigned up = 0; up < 2; ++up)
            if (line->directions[up].budget == &line->default_budget)
                own += line->directions[up].data.charge;
        CHECK(own == line->default_budget.used.charge, "line budget", l, -1);
        bool want = line->backlog_count || line->blocked_inputs || line->directions[0].data.charge ||
                    line->directions[1].data.charge;
        CHECK(want == (line->dispatch_queue == &env.worker.dispatch.parked) && (want || ! line->dispatch_queue),
              "parked membership",
              l,
              -1);
        CHECK(! line->pending_init, "queued Init never ran", l, -1);
    }
    CHECK(due || shared_charge == shared.used.charge, "shared budget", -1, -1);
}

/* ---- driver ---- */
static void pollLoop(void)
{
    if (wloopDeferPending(&env.worker.dispatch.wake))
        ++n_yield;
    wloopUpdateTime(env.loop);
    discard wloopProcessEvents(env.loop, 0);
}

static void releaseDead(void)
{
    for (int l = 0; l < kL; ++l)
    {
        if (! lines[l] || lineIsAlive(lines[l]))
            continue;
        for (int t = 0; t < kT; ++t)
            CHECK(! st[l][t].init, "participant never cleaned", l, t);
        CHECK(! watch[l][0] && ! watch[l][1], "Finish observer never settled", l, -1);
        twfReleaseObservedLine(lines[l]);
        lines[l] = NULL;
        open_[l] = false;
    }
}

typedef struct
{
    int l, t;
} root_t;
static void rootAct(void *arg)
{
    root_t *r = arg;
    enterCb(r->l, r->t, "Root");
    act(r->t, r->l, false);
    if (canAct(r->l, r->t) && tunnelFinishIsDeferred(path[r->t], lines[r->l]) && chance(30))
        tunnelCompleteFinish(path[r->t], lines[r->l]);
    leaveCb(r->l, r->t);
}
static void batch(void *arg)
{
    discard  arg;
    unsigned n = 1 + roll(heavy ? 60 : 5);
    while (n--)
    {
        root_t r = {.l = (int) roll(kL), .t = (int) roll(kT)};
        if (lines[r.l] && chance(50) && tunnelDispatchCanStartRoot(lines[r.l]))
            discard tunnelRunRoot(path[r.t], lines[r.l], rootAct, &r);
        else
            act(r.t, r.l, false);
        int l = (int) roll(kL), t = (int) roll(kT);
        if (lines[l] && st[l][t].drain.line)
            discard tunnelRunDrain(&st[l][t].drain, drainRun, (void *) (uintptr_t) (l * 100 + t * 10 + 1));
    }
}

static void settleLoop(void)
{
    for (unsigned i = 0; i < 2000; ++i)
    {
        pollLoop();
        if (idle())
            return;
    }
    CHECK(false, "the dispatcher never went idle", -1, -1);
}

static void finishAll(void)
{
    finishing_all = true;
    for (unsigned round = 0; round < 40; ++round)
    {
        bool any = false;
        for (int l = 0; l < kL; ++l)
            for (int t = 0; t < kT; ++t)
            {
                if (! canAct(l, t))
                    continue;
                any          = true;
                line_t *line = lines[l];
                for (int up = 0; up < 2 && canAct(l, t); ++up)
                {
                    tunnelReleaseInput(path[t], line, up);
                    if (canAct(l, t))
                        tunnelResumeInput(path[t], line, up);
                    if (canAct(l, t))
                        tunnelRequireControlInput(path[t], line, up, false);
                }
                if (canAct(l, t) && tunnelFinishIsDeferred(path[t], line))
                    tunnelCompleteFinish(path[t], line);
            }
        settleLoop();
        if (! short_deadline)
            audit();
        releaseDead();
        if (! any)
            break;
        if (round >= 1)
            for (int l = 0; l < kL; ++l)
            {
                int t = round < 6 ? (int) roll(kT) : creator[l];
                if (canAct(l, t))
                {
                    st[l][t].asked_transparent = false;
                    TR("finish %d%c\n", l, 'A' + t);
                    tunnelCloseFrom(path[t], lines[l]);
                }
            }
        if (round == 20)
            for (int l = 0; l < kL; ++l)
                for (int t = 0; t < kT; ++t)
                    for (int up = 0; up < 2; ++up)
                        if (canAct(l, t) && tunnelInputAwaitingResume(path[t], lines[l], up) &&
                            ! lineCanStartWork(lines[l], path[t]))
                        {
                            if (! n_stuck++)
                                fprintf(stderr,
                                        "seed %llu: slot %c of line %d closes behind its own blocked callback, only "
                                        "the deadline ends it\n",
                                        (unsigned long long) seed,
                                        'A' + t,
                                        l);
                            st[l][t].dropping[up] = true;
                            tunnelDiscardInput(path[t], lines[l], up);
                        }
        settleLoop();
        releaseDead();
    }
    for (int l = 0; l < kL; ++l)
        if (lines[l])
        {
            for (int t = 0; t < kT; ++t)
            {
                line_dispatch_slot_t *s = dispatchSlot(lines[l], path[t]);
                fprintf(stderr,
                        "%c phase %d finish %d transition %d local_eof %d held %d gates %d/%d payloads %zu/%zu fin "
                        "%d/%d sealed %d/%d cancel %d\n",
                        'A' + t,
                        lineSlotPhase(lines[l], path[t]),
                        s->finish,
                        s->transition != NULL,
                        s->local_eof,
                        s->init_held,
                        s->input[0].gates,
                        s->input[1].gates,
                        s->input[0].payloads,
                        s->input[1].payloads,
                        s->input[0].finish,
                        s->input[1].finish,
                        s->input[0].sealed,
                        s->input[1].sealed,
                        s->cancel_drain);
            }
            fail_("a line never ended", l, -1);
        }
    finishing_all = false;
}

static void stopWorker(void)
{
    stopping = true;
    tunnelDispatchQuiesce(&env.worker);
    tunnelDispatchDrain(&env.worker);
    for (int l = 0; l < kL; ++l)
        if (lines[l] && lineIsAlive(lines[l]))
            tunnelCloseFrom(path[creator[l]], lines[l]);
    for (int l = 0; l < kL; ++l)
        CHECK(! lines[l] || ! lineIsAlive(lines[l]), "a line survived drain", l, -1);
    releaseDead();
    stopping              = false;
    env.worker.dispatch   = (tunnel_dispatch_t) {0};
    env.loop->on_boundary = NULL;
}

static void runSeed(uint64_t value)
{
    seed        = value;
    rng         = value * 0x5851F42D4C957F2DULL + 1;
    clock_us    = (clock_us / 1000000 + 1) * 1000000;
    grant_count = 0;
    memset(watch, 0, sizeof(watch));
    short_deadline               = chance(15);
    GSTATE.line_close_timeout_ms = short_deadline ? 1 + roll(20) : 3600U * 1000U;
    unsigned roots               = 5 + roll(60);
    heavy                        = chance(15);
    while (roots--)
    {
        steps = 5 + (int) roll(chance(20) ? 300 : 40) * (heavy ? 12 : 1);
        for (int l = 0; l < kL; ++l)
            if (! lines[l] && chance(30))
            {
                int c = (int) roll(2);
                openLine(l, c);
                doInit(l, c);
            }
        releaseDead();
        if (chance(60))
            wloopInvokeNormalCallback(env.loop, batch, NULL);
        else
            batch(NULL);
        clock_us += roll(3000);
        if (chance(70))
            pollLoop();
        if (chance(50))
        {
            settleLoop();
            audit();
        }
        releaseDead();
    }
    steps = 0;
    if (chance(25))
        stopWorker();
    else
        finishAll();
    twfRequireNoLeakedBuffers();
    CHECK(shared.used.charge == 0 && shared.used.bytes == 0, "shared budget not empty", -1, -1);
    for (unsigned i = 0; i < grant_count; ++i)
        CHECK(grants[i].settles == 1, "a grant was never settled", grants[i].l, grants[i].r);
}

/* ---- fixed cases ---- */
static unsigned       got_x, got_clean[2], turns;
static uint64_t       clean_at;
static line_t        *victim, *other;
static bool           blocked_once;
static input_result_t xPayload(tunnel_t *t, line_t *line, input_t *in)
{
    discard t;
    discard line;
    if (blocked_once && ! inputIsRetry(in))
    {
        inputDrop(in);
        ++got_x;
        return kInputBlocked;
    }
    while (inputHasItem(in))
    {
        inputDrop(in);
        ++got_x;
    }
    return kInputReady;
}
static void xClean(tunnel_t *t, line_t *line, line_cleanup_reason_t reason)
{
    if (line == victim && t == path[2])
    {
        ++got_clean[reason == kLineCleanupAbort];
        clean_at = clock_us;
    }
}
static void xClose(void *arg)
{
    discard arg;
    if (steps == 1)
        tunnelCloseFrom(path[2], victim);
    else
        tunnelCloseAfterInput(path[2], victim, true);
}
static void xNothing(tunnel_t *t, line_t *line)
{
    discard t;
    discard line;
}
static void xPay(tunnel_t *t, line_t *line, const char *text)
{
    sbuf_t *b = bufferpoolGetSmallBuffer(env.pool);
    sbufSetLength(b, 1);
    sbufWrite(b, text, 1);
    tunnelNextUpstreamPayload(t, line, b);
}
static line_t *xLine(int hops)
{
    line_t *line = twfObservedLine(path[0]);
    addresscontextSetOnlyProtocol(&line->routing_context.dest_ctx, IPPROTO_TCP);
    for (int i = 0; i < hops; ++i)
        tunnelNextUpstreamInit(path[i], line);
    return line;
}
static input_result_t xDrop(tunnel_t *t, line_t *line, input_t *in)
{
    discard t;
    discard line;
    while (inputHasItem(in))
        inputDrop(in);
    ++turns;
    return kInputReady;
}
static void xTurn(tunnel_t *t, line_t *line)
{
    ++got_x;
    bool    r_ = tunnelRequestTurn(t, line, true, false);
    discard r_;
}
static void fixedCases(void)
{
    for (int i = 0; i < kT; ++i)
    {
        tunnel_t *t      = path[i];
        t->fnInitU       = xNothing;
        t->fnEstD        = xNothing;
        t->fnPayloadU    = xDrop;
        t->fnPayloadD    = xDrop;
        t->fnFinishU     = xNothing;
        t->fnFinishD     = xNothing;
        t->onLineCleanup = xClean;
    }
    GSTATE.line_close_timeout_ms = 30000;
    for (unsigned hold = 0; hold < 2; ++hold)
        for (steps = 1; steps < 3; ++steps)
        {
            got_x = got_clean[0] = got_clean[1] = 0;
            clean_at                            = 0;
            path[2]->fnPayloadU                 = xPayload;
            blocked_once                        = ! hold;
            victim                              = xLine(2);
            other                               = xLine(2);
            xPay(path[1], victim, "a");
            if (hold)
                tunnelHoldUpstreamInput(path[2], victim);
            xPay(path[1], victim, "b");
            xPay(path[1], victim, "c");
            const uint64_t start = clock_us;
            if (steps == 1)
                discard tunnelRunRoot(path[2], other, xClose, NULL);
            else
                xClose(NULL);
            blocked_once = false;
            if (hold)
                tunnelReleaseUpstreamInput(path[2], victim);
            else
                tunnelResumeInput(path[2], victim, true);
            for (int i = 0; i < 400 && ! clean_at; ++i)
            {
                pollLoop();
                clock_us += 100000;
            }
            printf("%s, %s: read %u of 3 pieces, cleanup normal %u abort %u after %llu ms\n",
                   hold ? "explicit hold then release" : "kInputBlocked then tunnelResumeInput",
                   steps == 1 ? "tunnelCloseFrom from another line" : "tunnelCloseAfterInput",
                   got_x,
                   got_clean[0],
                   got_clean[1],
                   (unsigned long long) (clean_at - start) / 1000);
            if (lineIsAlive(victim))
                tunnelCloseFrom(path[0], victim);
            tunnelCloseFrom(path[0], other);
            pollLoop();
            pollLoop();
            twfReleaseObservedLine(victim);
            twfReleaseObservedLine(other);
        }
    /* 20 lines take a turn on every progress callback, one line has 1000 pieces parked behind a hold. */
    line_t *spin[20];
    got_x = turns               = 0;
    path[2]->fnPayloadU         = xDrop;
    path[1]->onProtocolProgress = xTurn;
    victim                      = xLine(2);
    tunnelHoldUpstreamInput(path[2], victim);
    for (int i = 0; i < 1000; ++i)
        xPay(path[1], victim, "z");
    for (int i = 0; i < 20; ++i)
    {
        spin[i] = xLine(1);
    }
    wloopEnterOperation();
    for (int i = 0; i < 20; ++i)
    {
        bool    r_ = tunnelRequestTurn(path[1], spin[i], true, false);
        discard r_;
    }
    tunnelReleaseUpstreamInput(path[2], victim);
    wloopLeaveOperation(env.loop);
    unsigned passes = 0;
    while (turns < 1000 && passes < 1000)
    {
        pollLoop();
        ++passes;
    }
    printf("endless turns on 20 lines: 1000 parked pieces delivered in %u loop passes, %u turns meanwhile\n",
           passes,
           got_x);
    path[1]->onProtocolProgress = NULL;
    for (int i = 0; i < 20; ++i)
    {
        tunnelCloseFrom(path[0], spin[i]);
    }
    pollLoop();
    pollLoop();
    for (int i = 0; i < 20; ++i)
        twfReleaseObservedLine(spin[i]);
    tunnelCloseFrom(path[0], victim);
    pollLoop();
    twfReleaseObservedLine(victim);
}

int main(int argc, char **argv)
{
    const uint64_t first = argc > 1 ? strtoull(argv[1], NULL, 10) : 1,
                   runs  = argc > 2 ? strtoull(argv[2], NULL, 10) : 1000;
    uint64_t       done  = 0;
    verbose              = argc > 3;
    twfSetCase("random schedules");
    twfWorkerEnvSetup(&env, 65536, 0);
    bufferbudgetInit(&shared, (buffer_budget_cost_t) {SIZE_MAX, 1U << 20});
    static node_t node = {.type = (char *) "DispatchFuzz"};
    for (int i = 0; i < kT; ++i)
    {
        tunnel_t *t = tunnelCreate(&node, 0, 1);
        path[i]     = t;
        if (i)
            tunnelBind(path[i - 1], t);
        t->fnInitU            = initUp;
        t->fnEstD             = estDown;
        t->fnPayloadU         = payloadUp;
        t->fnPayloadD         = payloadDown;
        t->fnFinishU          = finishUp;
        t->fnFinishD          = finishDown;
        t->onLineCleanup      = cleanup;
        t->onRetryUpstream    = retryUp;
        t->onRetryDownstream  = retryDown;
        t->onProtocolProgress = progress;
    }
    tunnel_t       *nodes[] = {path[3], path[0], path[4], path[1], path[2]};
    tunnel_chain_t *chain   = twfChainCreate(nodes, ARRAY_SIZE(nodes), false);
    if (argc > 1 && ! strcmp(argv[1], "cases"))
    {
        fixedCases();
        return 0;
    }
    for (; done < runs && clock() / CLOCKS_PER_SEC < 40; ++done)
        runSeed(first + done);
    printf("seeds %llu lines %llu aborted %llu sends %llu queued %llu refused %llu MiB %llu finish %llu deferred %llu "
           "retry %llu resume %llu progress %llu yields %llu audits %llu stuck %llu\n",
           (unsigned long long) done,
           (unsigned long long) n_lines,
           (unsigned long long) n_abort,
           (unsigned long long) n_sends,
           (unsigned long long) n_queued,
           (unsigned long long) n_refused,
           (unsigned long long) (n_bytes >> 20),
           (unsigned long long) n_finish,
           (unsigned long long) n_defer,
           (unsigned long long) n_retry,
           (unsigned long long) n_resume,
           (unsigned long long) n_progress,
           (unsigned long long) n_yield,
           (unsigned long long) n_audit,
           (unsigned long long) n_stuck);
    twfChainDestroy(chain);
    for (int i = 0; i < kT; ++i)
        tunnelDestroy(path[i]);
    twfWorkerEnvTeardown(&env);
    return 0;
}
