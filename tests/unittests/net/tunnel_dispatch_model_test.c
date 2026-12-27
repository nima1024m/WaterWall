/*
 * Covers: randomized schedules on managed normal lines. Every callback can
 * forward, reply, call itself, act on companion lines, open lines, gate or refuse
 * input, register decisions, defer Finish, close any way or become transparent.
 * Setup: one real worker loop, four lines and a five-tunnel chain with
 * shuffled slot indices. The same program runs on the dispatcher and then on
 * a small reference model. Its next random choice depends only on the seed and
 * the number of steps already recorded, so equal behavior gives equal traces.
 * Checks: each callback, result, readiness query, grant, cleanup and queue cost must
 * match the model. Every participant is cleaned once, no line is stranded
 * and no buffer or line allocation leaks.
 * Limits: one worker, no selected branches, packet lines or closing deadline.
 * The order between ready decisions is free. The model follows the
 * recorded one after checking that the chosen decision is really due.
 * Usage: tunnel_dispatch_model_test [first-seed] [runs]
 * CTest: waterwall.tunnel_dispatch_model_unit
 */
#include "fixtures/failure/tunnel_line_failure_harness.h"
#include "fixtures/managed_lines.h"
#include "tunnel_dispatch.h"
#include "wloop_internal.h"

enum
{
    kTunnels    = 5,
    kLines      = 4,
    kMaxEvents  = 2048,
    kMaxRecords = 1U << 16,
    kMaxItems   = 4096,
    kNone       = -1
};

/* ------------------------------------------------------------------------ */
/* The trace shared by both runs                                            */
/* ------------------------------------------------------------------------ */

typedef enum
{
    kOpFlow, // + tunnel_flow_kind_t
    kOpReturn = kOpFlow + 8,
    kOpResult,
    kOpCleanup,
    kOpCommit,
    kOpSettle,
    kOpPrepare,
    kOpPark,
    kOpCancel,
    kOpImpossible,
    kOpDecision,
    kOpDrain,
    kOpAnswer,
    kOpRequest,
    kOpFinished
} op_t;

typedef struct
{
    uint8_t  op;
    int8_t   line, slot;
    uint8_t  up;
    uint32_t a, b;
} record_t;

/* What the protocol in one slot remembers, separately in each run. */
typedef struct
{
    bool next_init, blocked[2], full[2], parked[2];
    bool finishing, finish_up; // Between Finish entry and cleanup.
} proto_t;

typedef struct
{
    int      creator;
    bool     open, datagram;
    unsigned watched[2]; // Finish observers still waiting for their answer.
    proto_t  slot[kTunnels];
} conn_t;

typedef struct
{
    record_t *trace;
    size_t    count, stop; // Drain has no order between lines after stop.
    conn_t    line[kLines];
    unsigned  steps, items, grants, decisions;
    struct
    {
        uint32_t length;
        bool     large, huge;
    } item[kMaxItems];
    struct
    {
        delivery_result_t answer;
        unsigned          commits, settles;
    } grant[kMaxItems];
} world_t;

static world_t          real, model;
static uint64_t         seed;
static bool             heavy, stopping;
static twf_worker_env_t env;
static tunnel_t        *path[kTunnels];
static uint64_t         total_records, total_lines, total_aborts, total_decisions, total_queued, total_yields;
static size_t           cost_of[2], event_cost, route_cost;

static const char *const op_names[] = {"Init",   "Est",     "Finish",  "Payload", "Pause",      "Resume",
                                       "?",      "?",       "return",  "result",  "clean",      "commit",
                                       "settle", "reserve", "park",    "give up", "impossible", "decision",
                                       "drain",  "answer",  "request", "finished"};

static void printRecord(const char *who, size_t at, const record_t *r)
{
    fprintf(stderr,
            "  %-6s %5zu  line %d slot %c %-4s %-10s %u %u\n",
            who,
            at,
            r->line,
            r->slot < 0 ? '-' : 'A' + r->slot,
            r->up ? "up" : "down",
            op_names[r->op],
            r->a,
            r->b);
}

static void diverged(size_t at, const record_t *got)
{
    fprintf(stderr, "seed %llu, step %zu\n", (unsigned long long) seed, at);
    for (size_t i = at > 40 ? at - 40 : 0; i < at; ++i)
        printRecord("both", i, &real.trace[i]);
    if (at < real.count)
        printRecord("WW", at, &real.trace[at]);
    printRecord("model", at, got);
    twfRequire(false, "the dispatcher and the reference model disagree");
}

static bool sameRecord(const record_t *a, const record_t *b)
{
    return a->op == b->op && a->line == b->line && a->slot == b->slot && a->up == b->up && a->a == b->a && a->b == b->b;
}

static void record(world_t *w, unsigned op, int line, int slot, bool up, uint32_t a, uint32_t b)
{
    const record_t r = {.op = (uint8_t) op, .line = (int8_t) line, .slot = (int8_t) slot, .up = up, .a = a, .b = b};
    if (w == &model && ! stopping && (w->count >= real.count || ! sameRecord(&real.trace[w->count], &r)))
        diverged(w->count, &r);
    twfRequire(w->count < kMaxRecords, "schedule outgrew its trace");
    w->trace[w->count++] = r;
}

/* Choices depend on the recorded position, never on private state. */
typedef struct
{
    uint64_t state;
} dice_t;

static uint32_t roll(dice_t *d, uint32_t n)
{
    uint64_t z = (d->state += 0x9E3779B97F4A7C15ULL);
    z          = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z          = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return (uint32_t) ((z ^ (z >> 31)) >> 32) % n;
}

static bool chance(dice_t *d, uint32_t percent)
{
    return roll(d, 100) < percent;
}

static dice_t diceFor(const world_t *w, uint64_t salt)
{
    return (dice_t) {seed * 0xD1B54A32D192ED03ULL + w->count * 0x2545F4914F6CDD1DULL + salt};
}

/* ------------------------------------------------------------------------ */
/* Reference model. No index, counter or ready list: every question scans   */
/* the line's submissions from the oldest one.                              */
/* ------------------------------------------------------------------------ */

typedef enum
{
    kFresh,
    kActive,
    kRetiring,
    kDeferred,
    kTransparent,
    kRetired
} phase_t;

typedef enum
{
    kAsksNothing,
    kAsksTransparent,
    kAsksClose
} request_t;

enum
{
    kKindRequest = 8 // A queued close or transparency request.
};

typedef struct
{
    int       kind, to, from;
    bool      up, waits; // waits: the receiver refused it for lack of room.
    uint32_t  item, port;
    int       grant;
    size_t    cost;
    request_t request;
} event_t;

typedef struct
{
    bool blocked, full, paused, sealed, withdraw, drop;
} input_t;

typedef struct
{
    phase_t phase;
    input_t in[2];
    enum
    {
        kNoFinish,
        kFinishing,
        kFinished
    } finish;
    bool finish_up, relayed, own_eof, init_held, hold_uploads, peers_gone, cleaning, due;
} slot_t;

typedef struct
{
    bool                   on, up, drain;
    tunnel_decision_kind_t kind;
    int                    companion;
} wait_t;

typedef struct
{
    int      creator, holds, attached, pending_init;
    bool     datagram, aborting, servicing, closing;
    uint32_t port;
    slot_t   slot[kTunnels];
    event_t  q[kMaxEvents];
    int      n, due[kTunnels], due_count;
    size_t   limit, ceiling[2];
    wait_t   wait[kTunnels];
    bool     drain[kTunnels];
    struct
    {
        bool on;
        int  owner; // The sender, then the latest receiver of its Finish.
    } watch[2];
} mline_t;

typedef struct frame_s
{
    struct frame_s *parent;
    int             line, slot;
    bool            up, transparent, cleaning, callback, finishing, deferred, complete, withdrawing;
} frame_t;

static mline_t  ml[kLines];
static int      ready[kLines], ready_count, aborts[kLines], abort_count;
static frame_t *active;
static unsigned operations, decisions_left, granted;
static bool     serving, yielded, driving;

static void onFlow(world_t *w, int line, int slot, tunnel_flow_kind_t kind, bool up, uint32_t item, uint32_t port);
static void onCleanup(world_t *w, int line, int slot, bool aborting);
static void onDecision(world_t *w, int line, int slot, op_t op);
static tunnel_readiness_t roomFor(world_t *w, int line, int slot, bool up, uint32_t item);
static void               onRoom(world_t *w, int line, int slot, bool up, op_t op);
static delivery_result_t  onCommit(world_t *w, int grant);
static void               onSettle(world_t *w, int grant, bool delivered);
static void               onFinished(world_t *w, int line, bool up, bool delivered);

static bool hasRoomCheck(int slot, bool up)
{
    return up ? slot == 1 || slot == 3 : slot == 0 || slot == 2;
}

static bool mAlive(int l)
{
    return ml[l].holds || ml[l].attached;
}

static bool mAttached(int l, int s)
{
    return ml[l].slot[s].phase != kFresh && ml[l].slot[s].phase != kRetired;
}

static bool mCanStart(int l, int s)
{
    return ! ml[l].aborting && ml[l].slot[s].phase == kActive;
}

static int neighbor(int l, int s, bool up)
{
    if (up)
        return s + 1 < kTunnels ? s + 1 : kNone;
    return s == ml[l].creator ? kNone : s - 1;
}

static bool awaitsInit(int l, int s)
{
    return ml[l].pending_init == s && ml[l].slot[s].phase == kFresh && mAttached(l, s - 1);
}

static bool isInput(const event_t *e)
{
    return e->kind == kTunnelFlowPayload || e->kind == kTunnelFlowFinish;
}

static bool isPressure(const event_t *e)
{
    return e->kind == kTunnelFlowPause || e->kind == kTunnelFlowResume;
}

static bool held(const input_t *in)
{
    return in->blocked || in->full;
}

/* Queued events for one receiver. kind and up accept any value with kNone. */
static int queued(int l, int to, int up, int kind)
{
    int count = 0;
    for (int i = 0; i < ml[l].n; ++i)
    {
        const event_t *e = &ml[l].q[i];
        count += (to == kNone || e->to == to) && (up == kNone || e->up == up) && (kind == kNone || e->kind == kind);
    }
    return count;
}

static bool pressureWaits(int l, int s, bool up)
{
    return queued(l, s, up, kTunnelFlowPause) || queued(l, s, up, kTunnelFlowResume);
}

/* A held Payload keeps its place and everything behind it in that input. Finish
 * waits for all Payloads there and a required Init. Controls and the other
 * direction can pass. A close or transparency request waits for all of its receiver. */
static int earliestEligible(int l)
{
    const mline_t *m               = &ml[l];
    bool           any[kTunnels]   = {0};
    bool           in[kTunnels][2] = {0};
    for (int i = 0; i < m->n; ++i)
    {
        const event_t *e = &m->q[i];
        const slot_t  *s = &m->slot[e->to];
        bool           ok;
        if (e->kind == kKindRequest)
            ok = ! any[e->to];
        else if (e->kind == kTunnelFlowPayload)
            ok = ! in[e->to][e->up] && s->phase != kFresh && ! held(&s->in[e->up]) && ! (e->up && s->hold_uploads);
        else if (e->kind == kTunnelFlowFinish)
            ok = ! in[e->to][e->up] && s->phase != kFresh && ! s->init_held;
        else
            ok = true;
        if (ok)
            return i;
        any[e->to] = true;
        if (isInput(e))
            in[e->to][e->up] = true;
    }
    return kNone;
}

static bool inputReady(int l, int s, bool up)
{
    const slot_t *slot = &ml[l].slot[s];
    if (slot->phase == kFresh)
        return false;
    if (queued(l, s, up, kTunnelFlowPayload))
        return ! held(&slot->in[up]) && ! (up && slot->hold_uploads);
    return queued(l, s, up, kTunnelFlowFinish) && ! slot->init_held;
}

static bool mRunnable(int l)
{
    return ml[l].due_count || earliestEligible(l) != kNone;
}

static void removeFrom(int *list, int *count, int value)
{
    for (int i = 0; i < *count; ++i)
        if (list[i] == value)
        {
            --*count;
            memmove(&list[i], &list[i + 1], sizeof(int) * (size_t) (*count - i));
            return;
        }
}

static bool contains(const int *list, int count, int value)
{
    for (int i = 0; i < count; ++i)
        if (list[i] == value)
            return true;
    return false;
}

/* A line takes its place when it first has something to do. */
static void reschedule(int l)
{
    if (ml[l].servicing || ml[l].aborting)
        return;
    if (! mRunnable(l))
        removeFrom(ready, &ready_count, l);
    else if (! contains(ready, ready_count, l))
        ready[ready_count++] = l;
}

static void setDue(int l, int s, bool due)
{
    mline_t *m = &ml[l];
    if (m->slot[s].due == due)
        return;
    m->slot[s].due = due;
    if (due)
        m->due[m->due_count++] = s;
    else
        removeFrom(m->due, &m->due_count, s);
    reschedule(l);
}

/* With both neighbors gone a drain ends once its eligible input has run. */
static void inputChanged(int l, int s)
{
    const slot_t *slot = &ml[l].slot[s];
    if (slot->peers_gone && ! slot->init_held && ! slot->cleaning && ! ml[l].aborting && ! inputReady(l, s, 0) &&
        ! inputReady(l, s, 1))
        setDue(l, s, true);
    reschedule(l);
}

static void mAbort(int l)
{
    if (ml[l].aborting || ! mAlive(l))
        return;
    ml[l].aborting = true;
    ml[l].closing  = false;
    removeFrom(ready, &ready_count, l);
    aborts[abort_count++] = l;
}

static size_t mCost(int l, int up)
{
    size_t cost = 0;
    for (int i = 0; i < ml[l].n; ++i)
        cost += up == kNone || ml[l].q[i].up == up ? ml[l].q[i].cost : 0;
    return cost;
}

static bool enqueue(int l, event_t e)
{
    mline_t *m = &ml[l];
    e.cost = event_cost +
             (e.kind == kTunnelFlowPayload ? cost_of[model.item[e.item].large] + (m->datagram ? route_cost : 0) : 0);
    if (mCost(l, e.up) + e.cost > m->ceiling[e.up] || mCost(l, kNone) + e.cost > m->limit)
    {
        mAbort(l);
        return false;
    }
    twfRequire(m->n < kMaxEvents, "schedule outgrew the model queue");
    e.port       = m->port;
    m->q[m->n++] = e;
    if (e.waits)
        m->slot[e.to].in[e.up].full = true;
    if (e.kind == kTunnelFlowInit)
        m->pending_init = e.to;
    if (isInput(&e))
        inputChanged(l, e.to);
    reschedule(l);
    return true;
}

static event_t unqueue(int l, int i)
{
    mline_t      *m = &ml[l];
    const event_t e = m->q[i];
    --m->n;
    memmove(&m->q[i], &m->q[i + 1], sizeof(e) * (size_t) (m->n - i));
    if (e.waits)
        m->slot[e.to].in[e.up].full = false;
    if (e.kind == kTunnelFlowInit)
        m->pending_init = kNone;
    if (isInput(&e))
        inputChanged(l, e.to);
    reschedule(l);
    return e;
}

/* One observer per direction hears once whether that Finish reached its end. */
static void settleWatch(int l, int owner, bool up, bool delivered)
{
    if (! ml[l].watch[up].on || (owner != kNone && ml[l].watch[up].owner != owner))
        return;
    ml[l].watch[up].on = false;
    onFinished(&model, l, up, delivered && ! ml[l].aborting);
}

/* Remove the whole set first. Then return each room claim and settle each grant. */
static void cancel(int l, int to, int up, bool pressure)
{
    static event_t removed[kMaxEvents];
    int            count = 0;
    for (int i = 0; i < ml[l].n;)
    {
        const event_t *e = &ml[l].q[i];
        if ((to == kNone || e->to == to) &&
            (up == kNone || (e->up == up && (pressure ? isPressure(e) : e->kind == kTunnelFlowPayload))))
            removed[count++] = unqueue(l, i);
        else
            ++i;
    }
    for (int i = 0; i < count; ++i)
    {
        if (removed[i].waits)
            onRoom(&model, l, removed[i].to, removed[i].up, kOpCancel);
        if (removed[i].kind == kTunnelFlowFinish && removed[i].from != kNone && ! ml[l].aborting)
            settleWatch(l, removed[i].from, removed[i].up, false);
        onSettle(&model, removed[i].grant, false);
    }
}

static void enterLine(int l)
{
    ++ml[l].holds;
}

static void leaveLine(int l)
{
    if (--ml[l].holds || ml[l].attached)
        return;
    ++ml[l].holds;
    cancel(l, kNone, kNone, false);
    settleWatch(l, kNone, true, false);
    settleWatch(l, kNone, false, false);
    --ml[l].holds;
    ml[l].closing = false;
    reschedule(l);
}

static void setBlocked(int l, int s, bool up, bool block)
{
    slot_t *slot = &ml[l].slot[s];
    if (slot->in[up].blocked == block)
        return;
    if (up && block && slot->init_held)
        slot->hold_uploads = true;
    slot->in[up].blocked = block;
    inputChanged(l, s);
}

static void revokeWaits(int l, int s, bool keep_drains)
{
    if (! keep_drains || ! ml[l].wait[s].drain)
        ml[l].wait[s].on = false;
    if (! keep_drains)
        ml[l].drain[s] = false;
}

/* The cleanup hook runs once, after canceling what the slot can no longer
 * receive and before it is retired or starts forwarding by default. */
static void retire(int l, int s, bool transparent)
{
    mline_t   *m     = &ml[l];
    slot_t    *slot  = &m->slot[s];
    const bool owed  = slot->phase != kTransparent;
    frame_t    frame = {.parent = active, .line = l, .slot = s, .cleaning = true};
    active           = &frame;
    slot->phase      = kRetiring;
    slot->cleaning   = true;
    revokeWaits(l, s, false);
    if (! transparent)
    {
        setDue(l, s, false);
        cancel(l, s, kNone, false);
        if (slot->peers_gone && slot->relayed && ! m->aborting)
            settleWatch(l, s, slot->finish_up, false);
    }
    for (int up = 0; up < 2; ++up)
    {
        for (int i = 0; transparent && i < m->n; ++i)
            if (m->q[i].to == s && m->q[i].up == up && m->q[i].waits)
            {
                m->q[i].waits     = false;
                slot->in[up].full = false;
                onRoom(&model, l, s, up, kOpCancel);
            }
        if (slot->in[up].blocked)
            setBlocked(l, s, up, false);
        else if (transparent)
            inputChanged(l, s);
    }
    if (owed)
        onCleanup(&model, l, s, m->aborting);
    active         = frame.parent;
    slot->cleaning = false;
    slot->phase    = transparent ? kTransparent : kRetired;
    if (! transparent)
    {
        --m->attached;
        *slot = (slot_t) {.phase = kRetired};
    }
}

/* Borrowers first, along the initialized path, then the creator. */
static void settleAborts(void)
{
    while (abort_count)
    {
        const int l = aborts[0];
        removeFrom(aborts, &abort_count, l);
        if (! mAlive(l))
            continue;
        ++total_aborts;
        enterLine(l);
        frame_t frame = {.line = l, .slot = ml[l].creator, .cleaning = true};
        active        = &frame;
        cancel(l, kNone, kNone, false);
        settleWatch(l, kNone, true, false);
        settleWatch(l, kNone, false, false);
        for (int s = ml[l].creator + 1; s < kTunnels && ml[l].slot[s].phase != kFresh; ++s)
            if (mAttached(l, s))
                retire(l, s, false);
        if (mAttached(l, ml[l].creator))
            retire(l, ml[l].creator, false);
        active = NULL;
        leaveLine(l);
    }
}

static void sealInput(int l, int s, bool up, bool surviving)
{
    slot_t *slot        = &ml[l].slot[s];
    slot->in[up].sealed = true;
    if (pressureWaits(l, s, up))
        cancel(l, s, up, true);
    if (surviving && slot->in[up].paused)
    {
        slot->in[up].withdraw = true;
        setDue(l, s, true);
    }
    if (surviving && slot->in[! up].sealed)
    {
        slot->peers_gone = true;
        setDue(l, s, true);
    }
}

static bool sealEdge(int l, int s, bool up, bool stays)
{
    const int peer = neighbor(l, s, up);
    if (peer == kNone || (! mAttached(l, peer) && ! awaitsInit(l, peer)) || ml[l].slot[s].in[! up].sealed)
        return false;
    sealInput(l, s, ! up, stays);
    sealInput(l, peer, up, true);
    return true;
}

static tunnel_payload_result_t submit(event_t *e, bool *admitted);

static void finishSide(int l, int s, bool up, bool sealed)
{
    const int peer = neighbor(l, s, up);
    if (ml[l].aborting)
        return;
    const slot_t *p = &ml[l].slot[max(peer, 0)];
    if (peer == kNone || (! mAttached(l, peer) && (! sealed || ! awaitsInit(l, peer))) ||
        (! sealed && ! sealEdge(l, s, up, false)) || p->finish != kNoFinish || p->own_eof ||
        queued(l, peer, up, kTunnelFlowFinish))
    {
        settleWatch(l, s, up, false);
        return;
    }
    event_t e = {.kind = kTunnelFlowFinish, .to = peer, .from = s, .up = up, .grant = kNone, .item = (uint32_t) l};
    if (submit(&e, NULL) == kTunnelPayloadRefused)
        settleWatch(l, s, up, false);
}

static void settleRequest(int l, int s, request_t request)
{
    if (! mAttached(l, s) || ml[l].aborting)
        return;
    if (request == kAsksTransparent)
    {
        retire(l, s, true);
        return;
    }
    const bool up   = sealEdge(l, s, true, false);
    const bool down = sealEdge(l, s, false, false);
    retire(l, s, false);
    if (up)
        finishSide(l, s, true, true);
    if (down)
        finishSide(l, s, false, true);
}

static bool completionReady(const slot_t *s)
{
    return s->finish == kFinished && ! s->init_held;
}

static void finishCompleted(int l, int s, frame_t *frame)
{
    slot_t *slot = &ml[l].slot[s];
    slot->finish = kFinished;
    if (slot->phase != kTransparent)
        slot->phase = kRetiring;
    revokeWaits(l, s, false);
    if (! completionReady(slot))
        return;
    if (frame)
        frame->complete = true;
    else
        setDue(l, s, true);
}

/* Pass Finish on in its own direction, then retire. */
static void completeClose(int l, int s)
{
    const slot_t *slot = &ml[l].slot[s];
    if (ml[l].aborting)
        return;
    if (slot->own_eof)
        finishSide(l, s, ! slot->finish_up, true);
    else if (! slot->peers_gone)
    {
        const int peer = neighbor(l, s, slot->finish_up);
        if (peer != kNone && ml[l].slot[peer].phase != kFresh)
            finishSide(l, s, slot->finish_up, false);
        else
            settleWatch(l, s, slot->finish_up, slot->relayed);
    }
    if (! ml[l].aborting)
        retire(l, s, false);
}

static void leaveFrame(frame_t *frame)
{
    if (frame->complete && ! ml[frame->line].aborting)
        completeClose(frame->line, frame->slot);
    active = frame->parent;
}

/* A slot runs one callback at a time. Only the same line and direction may
 * nest, and only into a receiver with nothing older to do there. */
static bool canEnter(int l, const event_t *e)
{
    for (const frame_t *f = active; f && active->line == l; f = f->parent)
        if (f->slot == e->to)
            return false;
    if ((! active || active->callback) && mRunnable(l))
        return false;
    if (active && (active->line != l || active->cleaning || (! active->callback && active->up != e->up)))
        return false;
    const slot_t *s = &ml[l].slot[e->to];
    if (queued(l, e->to, kNone, kKindRequest) || queued(l, e->to, kNone, kTunnelFlowFinish) ||
        queued(l, e->to, e->up, kNone))
        return false;
    if (e->kind == kTunnelFlowFinish)
    {
        const int other = queued(l, e->to, ! e->up, kNone);
        return ! s->init_held && ! s->due &&
               other == (held(&s->in[! e->up]) ? queued(l, e->to, ! e->up, kTunnelFlowPayload) : 0);
    }
    return e->kind != kTunnelFlowPayload || (! held(&s->in[e->up]) && ! (e->up && s->hold_uploads));
}

static void forwardByDefault(int s, const event_t *e)
{
    event_t next = {.kind = e->kind, .from = s, .up = e->up, .grant = kNone, .item = e->item};
    if (e->kind != kTunnelFlowFinish)
        discard submit(&next, NULL);
}

/* at is the event's place in the queue, or kNone for a direct call. */
static tunnel_payload_result_t deliver(int l, event_t *e, int at, bool *admitted)
{
    mline_t   *m    = &ml[l];
    slot_t    *s    = &m->slot[e->to];
    const bool init = e->kind == kTunnelFlowInit;
    bool       valid;
    if (init)
        valid = mAttached(l, e->from) && s->phase == kFresh;
    else
        valid = mAttached(l, e->to) && ! (isPressure(e) && s->in[e->up].sealed);
    if (at != kNone && (! valid || e->kind != kTunnelFlowPayload))
        discard unqueue(l, at);
    if (! valid)
    {
        if (init && s->phase == kFresh)
        {
            cancel(l, e->to, kNone, false);
            *s = (slot_t) {0};
        }
        return kTunnelPayloadRefused;
    }
    if (init)
    {
        s->phase = kActive;
        ++m->attached;
    }
    frame_t frame = {.parent = active, .line = l, .slot = e->to, .up = e->up, .transparent = s->phase == kTransparent};
    active        = &frame;
    tunnel_payload_result_t result = kTunnelPayloadInline;
    if (e->kind == kTunnelFlowFinish)
    {
        if (s->finish != kNoFinish)
            result = kTunnelPayloadRefused;
        else
        {
            if (e->from != kNone && m->watch[e->up].on && m->watch[e->up].owner == e->from)
            {
                m->watch[e->up].owner = e->to;
                s->relayed            = true;
            }
            frame.finishing = true;
            s->finish       = kFinishing;
            s->finish_up    = e->up;
            for (int i = 0; i < m->n; ++i)
                if (m->q[i].to == e->to && m->q[i].kind == kKindRequest)
                {
                    discard unqueue(l, i); // This Finish now owns cleanup.
                    break;
                }
            if (! frame.transparent)
                s->phase = kRetiring;
            revokeWaits(l, e->to, true);
            if (! frame.transparent)
                onFlow(&model, l, e->to, kTunnelFlowFinish, e->up, 0, m->port);
            if (! m->aborting && s->finish == kFinishing && (! frame.deferred || s->peers_gone))
                finishCompleted(l, e->to, &frame);
        }
    }
    else if (e->kind == kTunnelFlowPayload && ! frame.transparent)
    {
        const bool         checked = hasRoomCheck(e->to, e->up);
        tunnel_readiness_t room    = checked ? roomFor(&model, l, e->to, e->up, e->item) : kPayloadReady;
        if (room == kPayloadReady && checked)
            onRoom(&model, l, e->to, e->up, kOpPrepare);
        if (room == kPayloadBlocked)
        {
            e->waits = true;
            if (at != kNone)
            {
                m->q[at].waits    = true;
                s->in[e->up].full = true;
                inputChanged(l, e->to);
            }
            if (at == kNone && ! enqueue(l, *e))
            {
                onRoom(&model, l, e->to, e->up, kOpCancel);
                result = kTunnelPayloadRefused;
            }
            else
            {
                if (admitted)
                    *admitted = true;
                if (! m->aborting)
                    onRoom(&model, l, e->to, e->up, kOpPark);
                result = kTunnelPayloadQueued;
            }
        }
        else if (room == kPayloadImpossible)
        {
            mAbort(l);
            if (at != kNone)
                discard unqueue(l, at);
            onRoom(&model, l, e->to, e->up, kOpImpossible);
            result = kTunnelPayloadRefused;
        }
        else
        {
            if (at != kNone)
                discard unqueue(l, at);
            const delivery_result_t answer = onCommit(&model, e->grant);
            if (answer != kDeliveryAccept)
            {
                if (answer == kDeliveryFailLine)
                    mAbort(l);
                if (checked)
                    onRoom(&model, l, e->to, e->up, kOpCancel);
                result = kTunnelPayloadRefused;
            }
            else
            {
                if (admitted)
                    *admitted = true;
                onFlow(&model, l, e->to, kTunnelFlowPayload, e->up, e->item, m->port);
            }
        }
    }
    else
    {
        if (e->kind == kTunnelFlowPayload)
        {
            if (at != kNone)
                discard unqueue(l, at);
            const delivery_result_t answer = onCommit(&model, e->grant);
            if (answer == kDeliveryFailLine)
                mAbort(l);
            if (answer != kDeliveryAccept)
                result = kTunnelPayloadRefused;
            else if (admitted)
                *admitted = true;
        }
        if (isPressure(e))
            s->in[e->up].paused = e->kind == kTunnelFlowPause;
        if (result == kTunnelPayloadRefused)
            ;
        else if (frame.transparent)
            forwardByDefault(e->to, e);
        else
            onFlow(&model, l, e->to, (tunnel_flow_kind_t) e->kind, e->up, 0, m->port);
    }
    leaveFrame(&frame);
    if (init)
    {
        slot_t *prev = &m->slot[e->from];
        inputChanged(l, e->to);
        if (prev->init_held)
        {
            prev->init_held = prev->hold_uploads = false;
            inputChanged(l, e->from);
            if (completionReady(prev) && ! m->aborting)
                setDue(l, e->from, true);
        }
        reschedule(l);
    }
    return result;
}

/* e->from names the sender. A self-addressed event already has its receiver. */
static tunnel_payload_result_t submitOn(int l, event_t *e, bool self, bool *admitted)
{
    mline_t   *m     = &ml[l];
    const bool local = active && active->line == l;
    if (! mAlive(l) || stopping || m->aborting)
        return kTunnelPayloadRefused;
    if (local && e->kind != kTunnelFlowFinish &&
        (active->cleaning || (! active->transparent && (m->slot[active->slot].phase == kTransparent ||
                                                        m->slot[active->slot].phase == kRetired))))
        return kTunnelPayloadRefused;
    if (e->kind == kTunnelFlowInit)
    {
        e->to = e->from + 1;
        if (e->to == kTunnels || ! mCanStart(l, e->from) || m->pending_init != kNone || m->slot[e->to].phase != kFresh)
            return kTunnelPayloadRefused;
    }
    else if (e->kind != kTunnelFlowFinish)
    {
        if (! self)
        {
            if ((! local || e->from != active->slot) && ! mCanStart(l, e->from))
                return kTunnelPayloadRefused;
            e->to = neighbor(l, e->from, e->up);
            if (e->to == kNone)
                return kTunnelPayloadRefused;
        }
        const input_t *in = &m->slot[e->to].in[e->up];
        if (in->sealed)
            return kTunnelPayloadRefused;
        if (local && active->withdrawing && e->kind == kTunnelFlowResume && active->up == e->up && ! in->paused &&
            ! pressureWaits(l, e->to, e->up))
            return kTunnelPayloadRefused;
    }
    if (! mAttached(l, e->to) && e->kind != kTunnelFlowInit && ! awaitsInit(l, e->to))
        return kTunnelPayloadRefused;
    if ((mAttached(l, e->to) || e->kind == kTunnelFlowInit) && canEnter(l, e))
        return deliver(l, e, kNone, admitted);
    if (! enqueue(l, *e))
        return kTunnelPayloadRefused;
    if (admitted)
        *admitted = true;
    if (e->kind == kTunnelFlowInit)
    {
        slot_t    *prev     = &m->slot[e->from];
        const int  payloads = queued(l, e->from, true, kTunnelFlowPayload);
        const bool parked   = held(&prev->in[true]);
        if (! queued(l, e->from, true, kTunnelFlowFinish) || (payloads && parked))
        {
            prev->init_held    = true;
            prev->hold_uploads = parked;
            inputChanged(l, e->from);
        }
    }
    return kTunnelPayloadQueued;
}

/* Internal submissions continue the current line. */
static tunnel_payload_result_t submit(event_t *e, bool *admitted)
{
    const int l = e->kind == kTunnelFlowFinish ? (int) e->item : active->line;
    enterLine(l);
    tunnel_payload_result_t result = submitOn(l, e, e->kind == kTunnelFlowFinish, admitted);
    leaveLine(l);
    return result;
}

static bool mSealed(int l, int s, bool up)
{
    return ml[l].slot[s].in[! up].sealed;
}

static bool mReaderGone(int l, int s, bool up)
{
    while (! mSealed(l, s, up))
    {
        s = ml[l].closing ? neighbor(l, s, up) : kNone;
        if (s == kNone || ml[l].slot[s].phase != kTransparent)
            return false;
    }
    return true;
}

static bool mNeighborBlocked(int l, int self, bool up)
{
    if (! mAlive(l) || ml[l].aborting)
        return false;
    const bool finishing = active && active->line == l && active->slot == self && active->finishing;
    for (int s = neighbor(l, self, up); s != kNone; s = neighbor(l, s, up))
    {
        if (held(&ml[l].slot[s].in[up]) || (queued(l, s, up, kTunnelFlowPayload) && ! finishing))
            return true;
        if (ml[l].slot[s].phase != kTransparent)
            break;
    }
    return false;
}

static bool mPressurePending(int l, int s, bool up)
{
    if (! mAlive(l) || ml[l].aborting)
        return false;
    for (; s != kNone && mAttached(l, s); s = neighbor(l, s, up))
    {
        const input_t *in = &ml[l].slot[s].in[! up];
        if (in->withdraw || pressureWaits(l, s, ! up))
            return true;
        if (in->sealed)
            break;
    }
    return false;
}

static bool mParked(int l, bool up)
{
    for (int s = 0; s < kTunnels; ++s)
        if (held(&ml[l].slot[s].in[up]) && queued(l, s, up, kTunnelFlowPayload))
            return true;
    return false;
}

static bool mDeliveryPending(int l, bool up)
{
    return mRunnable(l) || queued(l, kNone, up, kTunnelFlowPayload);
}

static bool mMayRun(int l, int s, bool drain)
{
    const slot_t *slot = &ml[l].slot[s];
    if (! mAlive(l) || ml[l].aborting)
        return false;
    if (! drain || mCanStart(l, s))
        return mCanStart(l, s) && ! (drain && (slot->peers_gone || slot->cleaning));
    if (slot->peers_gone || slot->cleaning)
        return false;
    return slot->finish != kNoFinish ? slot->finish == kFinishing : slot->own_eof || queued(l, s, kNone, kKindRequest);
}

static bool decisionDue(int l, int s)
{
    wait_t *w = &ml[l].wait[s];
    // A slot that lost its permission never gets it back. With the event
    // allowance spent, this can be seen ahead of its queued retirement.
    w->on = w->on && mMayRun(l, s, w->drain);
    if (! w->on)
        return false;
    switch (w->kind)
    {
    case kTunnelDecisionReady:
        return true;
    case kTunnelDecisionInit:
        return ml[l].pending_init == kNone;
    case kTunnelDecisionInputDrained:
        return ! queued(l, s, w->up, kTunnelFlowPayload);
    case kTunnelDecisionOutputSealed:
        return mSealed(l, s, w->up);
    case kTunnelDecisionStreamReaderGone:
        return mReaderGone(l, s, w->up);
    case kTunnelDecisionWritable:
        return ! mNeighborBlocked(l, s, w->up) && ! mPressurePending(l, s, w->up);
    case kTunnelDecisionPressure:
        return ! mPressurePending(l, s, w->up);
    case kTunnelDecisionProducer:
        return ! queued(l, kNone, w->up, kTunnelFlowPayload) ||
               mCost(l, w->up) <= min(ml[l].limit, ml[l].ceiling[w->up]) / 4;
    case kTunnelDecisionDeliveryOrParked:
        return mParked(l, w->up) || ! mDeliveryPending(l, w->up);
    case kTunnelDecisionDelivery:
        if (w->companion != kNone)
            return ! mRunnable(l) && ! mDeliveryPending(w->companion, w->up);
        return ! mDeliveryPending(l, w->up);
    }
    return false;
}

static void runCallback(int l, int s, op_t op)
{
    enterLine(l);
    frame_t frame = {.line = l, .slot = s, .callback = true};
    active        = &frame;
    onDecision(&model, l, s, op);
    leaveFrame(&frame);
    leaveLine(l);
}

/* Any due decision may run next. None may be forgotten. */
static bool runDueDecision(void)
{
    const record_t *next = model.count < real.count ? &real.trace[model.count] : NULL;
    if (next && next->op == kOpDecision && next->line >= 0 && next->slot >= 0 && decisionDue(next->line, next->slot))
    {
        ml[next->line].wait[next->slot].on = false;
        ++total_decisions;
        runCallback(next->line, next->slot, kOpDecision);
        return true;
    }
    for (int l = 0; l < kLines; ++l)
        for (int s = 0; s < kTunnels; ++s)
            // Parking a new Payload leaves this one wake to the line's next
            // turn, which can fall in the next pass. It must not need more.
            if (decisionDue(l, s) && ! (ml[l].wait[s].kind == kTunnelDecisionDeliveryOrParked && mRunnable(l)))
                record(&model, kOpDecision, l, s, false, 0, 0); // Reports the lost wake.
    return false;
}

static void serveDue(int l)
{
    const int s    = ml[l].due[0];
    slot_t   *slot = &ml[l].slot[s];
    setDue(l, s, false);
    for (int up = 0; up < 2; ++up)
        if (slot->in[up].drop)
        {
            slot->in[up].drop = false;
            cancel(l, s, up, false);
        }
    if (ml[l].aborting)
        return;
    if (slot->peers_gone && ! slot->init_held &&
        (slot->finish != kNoFinish || (! inputReady(l, s, 0) && ! inputReady(l, s, 1))))
    {
        retire(l, s, false);
        return;
    }
    if (completionReady(slot))
    {
        completeClose(l, s);
        return;
    }
    for (int up = 0; up < 2; ++up)
        if (slot->in[up].withdraw)
        {
            slot->in[up].withdraw = slot->in[up].paused = false;
            if (slot->in[! up].withdraw)
                setDue(l, s, true);
            frame_t frame = {.line = l, .slot = s, .up = up, .withdrawing = true};
            active        = &frame;
            if ((frame.transparent = slot->phase == kTransparent))
                forwardByDefault(s, &(event_t) {.kind = kTunnelFlowResume, .up = up});
            else
                onFlow(&model, l, s, kTunnelFlowResume, up, 0, ml[l].port);
            leaveFrame(&frame);
            return;
        }
}

static size_t serveEvent(int l)
{
    const int at = earliestEligible(l);
    event_t   e  = ml[l].q[at];
    if (e.kind == kKindRequest)
    {
        discard unqueue(l, at);
        settleRequest(l, e.to, e.request);
        return 0;
    }
    // A datagram brings its own endpoints and leaves the line's alone.
    const uint32_t saved  = ml[l].port;
    const bool     routed = ml[l].datagram && e.kind == kTunnelFlowPayload;
    if (routed)
        ml[l].port = e.port;
    const tunnel_payload_result_t result = deliver(l, &e, at, NULL);
    if (routed)
        ml[l].port = saved;
    if (result == kTunnelPayloadQueued)
        return 0;
    if (result == kTunnelPayloadRefused && e.kind == kTunnelFlowFinish && e.from != kNone && ! ml[l].aborting)
        settleWatch(l, e.from, e.up, false);
    onSettle(&model, e.grant, result == kTunnelPayloadInline);
    return result == kTunnelPayloadInline && e.kind == kTunnelFlowPayload ? model.item[e.item].length : 0;
}

/* One turn per ready line. A pass has 64 events or 2 MiB and then waits for
 * the loop. Leaving another callback cannot renew it. From the third pass in a
 * row that uses up its events, each has twice as many, up to a limit. */
static void drive(void)
{
    unsigned events = 0;
    size_t   bytes  = 2U * kTunnelPayloadHandoffBytes;
    bool     spent  = false;
    if (! yielded)
    {
        events         = max(granted, (unsigned) kTunnelDispatchQuantum);
        decisions_left = kTunnelDispatchQuantum;
    }
    for (;;)
    {
        driving = true;
        settleAborts();
        if (stopping)
            break;
        if (events && bytes && ready_count)
        {
            const int l = ready[0];
            --events;
            removeFrom(ready, &ready_count, l);
            enterLine(l);
            ml[l].servicing = true;
            size_t served   = 0;
            if (ml[l].due_count)
                serveDue(l);
            else
                served = serveEvent(l);
            settleAborts();
            ml[l].servicing = false;
            reschedule(l);
            leaveLine(l);
            bytes -= min(bytes, served);
            continue;
        }
        driving = false;
        spent   = ! decisions_left;
        if (spent || ! runDueDecision())
            break;
        --decisions_left;
    }
    driving = false;
    if (stopping)
        return;
    const bool more = ready_count || spent;
    if (! more)
        granted = 0;
    else if (! yielded && ! events)
        granted = granted ? min(2U * granted, (unsigned) kTunnelDispatchCatchUp) : kTunnelDispatchQuantum;
    yielded = yielded || more;
}

static void enterOperation(void)
{
    ++operations;
}

static void leaveOperation(void)
{
    if (--operations || serving)
        return;
    serving = true;
    drive();
    serving = false;
}

/* ------------------------------------------------------------------------ */
/* One program interface over both runs                                     */
/* ------------------------------------------------------------------------ */

static line_t                *lines[kLines];
static buffer_budget_t        budgets[kLines];
static tunnel_feedback_wait_t waits[kLines][kTunnels];
static tunnel_drain_t         drains[kLines][kTunnels];

typedef enum
{
    kAlive,
    kAttached,
    kCanStart,
    kIsDeferred,
    kCanSend,
    kSealed,
    kReaderGone,
    kInputPending,
    kNeighborBlocked,
    kPressure,
    kParked,
    kCharge,
    kPayloads,
    kWaiting,
    kDraining,
    kRunnable, // Between callbacks only. A running Init has not released its queue yet.
    kBatch
} question_t;

static uint32_t ask(world_t *w, int l, int s, question_t question, bool up)
{
    line_t   *line = lines[l];
    tunnel_t *t    = path[s];
    uint32_t  a    = 0;
    if (w == &real)
        switch (question)
        {
        case kAlive:
            a = lineIsAlive(line);
            break;
        case kAttached:
            a = lineTunnelIsAttached(line, t);
            break;
        case kCanStart:
            a = lineCanStartWork(line, t);
            break;
        case kIsDeferred:
            a = tunnelFinishIsDeferred(t, line);
            break;
        case kCanSend:
            a = tunnelCanSend(t, line, up);
            twfRequire(tunnelOutputOpen(t, line, up) == a, "the two readiness checks disagree");
            break;
        case kSealed:
            a = tunnelOutputSealed(t, line, up);
            break;
        case kReaderGone:
            a = tunnelStreamReaderGone(t, line, up);
            break;
        case kInputPending:
            a = tunnelReceiverPayloadPending(t, line, up);
            break;
        case kNeighborBlocked:
            a = tunnelNeighborPayloadBlocked(t, line, up);
            break;
        case kPressure:
            a = tunnelPressurePending(t, line, up);
            break;
        case kParked:
            a = linePayloadParked(line, up);
            break;
        case kCharge:
            a = (uint32_t) lineQueuedCost(line, up).charge;
            break;
        case kPayloads:
            a = (uint32_t) lineQueuedPayloadCount(line, up);
            break;
        case kWaiting:
            a = tunnelFeedbackPending(&waits[l][s]);
            break;
        case kDraining:
            a = drains[l][s].line != NULL;
            break;
        case kRunnable:
            a = tunnelDispatchHasRunnableEntries(line);
            break;
        case kBatch:
            a = tunnelDispatchCanStartBatch(line);
            break;
        }
    else
    {
        const mline_t *m    = &ml[l];
        const int      peer = neighbor(l, s, up);
        switch (question)
        {
        case kAlive:
            a = mAlive(l);
            break;
        case kAttached:
            a = mAttached(l, s);
            break;
        case kCanStart:
            a = mCanStart(l, s);
            break;
        case kIsDeferred:
            a = ! m->aborting && m->slot[s].phase == kDeferred;
            break;
        case kCanSend:
            a = mAlive(l) && ! stopping && ! m->aborting && mAttached(l, s) && ! mSealed(l, s, up) &&
                ! m->slot[s].cleaning && peer != kNone && (mAttached(l, peer) || awaitsInit(l, peer)) &&
                ! m->slot[peer].in[up].sealed;
            break;
        case kSealed:
            a = mSealed(l, s, up);
            break;
        case kReaderGone:
            a = mReaderGone(l, s, up);
            break;
        case kInputPending:
            a = queued(l, s, up, kTunnelFlowPayload) != 0;
            break;
        case kNeighborBlocked:
            a = mNeighborBlocked(l, s, up);
            break;
        case kPressure:
            a = mPressurePending(l, s, up);
            break;
        case kParked:
            a = mParked(l, up);
            break;
        case kCharge:
            a = (uint32_t) mCost(l, up);
            break;
        case kPayloads:
            a = (uint32_t) queued(l, kNone, up, kTunnelFlowPayload);
            break;
        case kWaiting:
            a = m->wait[s].on;
            break;
        case kDraining:
            a = m->drain[s];
            break;
        case kRunnable:
            a = mRunnable(l);
            break;
        case kBatch:
            a = mAlive(l) && ! stopping && ! m->aborting && ! driving && ! mRunnable(l) &&
                (! active || (active->callback && active->line == l));
            break;
        }
    }
    record(w, kOpAnswer, l, s, up, (uint32_t) question, a);
    return a;
}

typedef enum
{
    kClose,
    kGoTransparent,
    kCloseSide,
    kCloseAfterInput,
    kFail,
    kDefer,
    kComplete,
    kBlock,
    kUnblock,
    kWake,
    kDiscard
} request_kind_t;

static void mRequest(int l, int s, request_kind_t what, bool up)
{
    mline_t *m    = &ml[l];
    slot_t  *slot = &m->slot[s];
    frame_t *own  = active && active->line == l && active->slot == s && ! active->cleaning ? active : NULL;
    switch (what)
    {
    case kFail:
        mAbort(l);
        return;
    case kBlock:
    case kUnblock:
        if (! m->aborting)
            setBlocked(l, s, up, what == kBlock);
        return;
    case kWake:
        if (! m->aborting && slot->in[up].full)
        {
            slot->in[up].full = false;
            inputChanged(l, s);
        }
        return;
    case kDiscard:
        if (mAttached(l, s) && ! m->aborting && queued(l, s, up, kTunnelFlowPayload))
        {
            slot->in[up].drop = true;
            setDue(l, s, true);
        }
        return;
    case kDefer:
        if (! m->aborting)
        {
            own->deferred = true;
            slot->phase   = kDeferred;
        }
        return;
    case kComplete:
        if (! m->aborting && slot->phase == kDeferred)
            finishCompleted(l, s, own);
        return;
    case kCloseSide:
    case kCloseAfterInput:
        if (! mCanStart(l, s) || (what == kCloseAfterInput && slot->in[up].sealed))
            return;
        enterLine(l);
        if (stopping)
            mAbort(l);
        else if (what == kCloseSide)
        {
            m->closing      = true;
            slot->finish    = kFinishing;
            slot->finish_up = ! up;
            slot->phase     = kDeferred;
            revokeWaits(l, s, true);
            if (sealEdge(l, s, up, true))
                finishSide(l, s, up, true);
        }
        else
        {
            m->closing    = true;
            slot->own_eof = true;
            slot->phase   = kRetiring;
            revokeWaits(l, s, true);
            discard sealEdge(l, s, ! up, false);
            event_t eof = {
                .kind = kTunnelFlowFinish, .to = s, .from = kNone, .up = up, .grant = kNone, .item = (uint32_t) l};
            discard submit(&eof, NULL);
        }
        leaveLine(l);
        return;
    case kClose:
    case kGoTransparent:
        if (! mAttached(l, s) || slot->phase == kTransparent || m->aborting || slot->cleaning ||
            slot->finish != kNoFinish || slot->own_eof)
            return;
        enterLine(l);
        if (what == kClose && stopping)
            mAbort(l);
        else
        {
            const request_t request = what == kClose ? kAsksClose : kAsksTransparent;
            if (request == kAsksClose)
                m->closing = true;
            slot->phase = kRetiring;
            int at      = 0;
            while (at < m->n && ! (m->q[at].to == s && m->q[at].kind == kKindRequest))
                ++at;
            if (at < m->n)
                m->q[at].request = max(m->q[at].request, request);
            else if ((active && active->line != l) || (slot->init_held && request == kAsksClose))
            {
                revokeWaits(l, s, true);
                discard enqueue(l,
                                (event_t) {.kind    = kKindRequest,
                                           .to      = s,
                                           .from    = kNone,
                                           .up      = s + 1 < kTunnels || s == m->creator,
                                           .grant   = kNone,
                                           .request = request});
            }
            else
                settleRequest(l, s, request);
        }
        leaveLine(l);
        return;
    }
}

static void request(world_t *w, int l, int s, request_kind_t what, bool up)
{
    record(w, kOpRequest, l, s, up, (uint32_t) what, 0);
    line_t   *line = lines[l];
    tunnel_t *t    = path[s];
    if (w == &model)
    {
        enterOperation();
        mRequest(l, s, what, up);
        leaveOperation();
        return;
    }
    switch (what)
    {
    case kClose:
        tunnelCloseFrom(t, line);
        break;
    case kGoTransparent:
        tunnelMakeTransparent(t, line);
        break;
    case kCloseSide:
        tunnelCloseSide(t, line, up);
        break;
    case kCloseAfterInput:
        tunnelCloseAfterInput(t, line, up);
        break;
    case kFail:
        tunnelFailLine(t, line);
        break;
    case kDefer:
        tunnelDeferFinish(t, line);
        break;
    case kComplete:
        tunnelCompleteFinish(t, line);
        break;
    case kBlock:
    case kUnblock:
        tunnelSetPayloadBlocked(t, line, up, what == kBlock);
        break;
    case kWake:
        tunnelWakePayload(t, line, up);
        break;
    case kDiscard:
        tunnelDiscardInput(t, line, up);
        break;
    }
}

static delivery_result_t commitGrant(void *context)
{
    return onCommit(&real, (int) (intptr_t) context - 1);
}

static void settleGrant(void *context, bool delivered)
{
    onSettle(&real, (int) (intptr_t) context - 1, delivered);
}

static void sendItem(world_t *w, int l, int s, bool up, uint32_t item, int grant)
{
    bool                    admitted = false;
    tunnel_payload_result_t result;
    if (w == &real)
    {
        buffer_pool_t *pool = lineGetBufferPool(lines[l]);
        sbuf_t        *buf  = w->item[item].large ? bufferpoolGetLargeBuffer(pool) : bufferpoolGetSmallBuffer(pool);
        sbufSetLength(buf, w->item[item].length);
        memoryCopy(sbufGetMutablePtr(buf), &item, sizeof(item));
        const tunnel_payload_delivery_t delivery = {
            .context = (void *) (intptr_t) (grant + 1), .commit = commitGrant, .settle = settleGrant};
        result = tunnelSubmitPayload(path[s], lines[l], up, buf, &admitted, grant == kNone ? NULL : &delivery);
        total_queued += result == kTunnelPayloadQueued;
    }
    else
    {
        event_t e = {.kind = kTunnelFlowPayload, .from = s, .up = up, .item = item, .grant = grant};
        enterOperation();
        const bool alive = mAlive(l);
        if (alive)
            enterLine(l);
        result = submitOn(l, &e, false, &admitted);
        if (result != kTunnelPayloadQueued)
            onSettle(w, grant, result == kTunnelPayloadInline);
        if (alive)
            leaveLine(l);
        leaveOperation();
    }
    record(w, kOpResult, l, s, up, (uint32_t) result, admitted);
}

static void sendControl(world_t *w, int l, int s, bool up, tunnel_flow_kind_t kind, bool to_self)
{
    record(w, kOpResult, l, s, up, 16U + kind, to_self);
    if (w == &real)
    {
        tunnelDispatchFlow(to_self ? path[s]
                           : up    ? path[s]->next
                                   : path[s]->prev,
                           lines[l],
                           kind,
                           up,
                           NULL,
                           to_self ? NULL : path[s]);
        return;
    }
    event_t e = {.kind = kind, .to = s, .from = s, .up = up, .grant = kNone};
    enterOperation();
    const bool alive = mAlive(l);
    if (alive)
        enterLine(l);
    discard submitOn(l, &e, to_self, NULL);
    if (alive)
        leaveLine(l);
    leaveOperation();
}

static void realDecision(void *userdata)
{
    const int at = (int) (intptr_t) userdata;
    onDecision(&real, at / kTunnels, at % kTunnels, kOpDecision);
}

static void realDrain(void *userdata)
{
    const int at = (int) (intptr_t) userdata;
    onDecision(&real, at / kTunnels, at % kTunnels, kOpDrain);
}

static void decide(world_t *w, int l, int s, bool up, tunnel_decision_kind_t kind, bool drain, int companion)
{
    bool  accepted;
    void *at = (void *) (intptr_t) (l * kTunnels + s);
    if (w == &real)
        accepted = companion != kNone
                       ? tunnelAfterLinkedPayloadFor(
                             path[s], lines[l], lines[companion], up, drain, &waits[l][s], realDecision, at)
                       : tunnelDecide(path[s], lines[l], up, kind, drain, &waits[l][s], realDecision, at);
    else
    {
        accepted = ! stopping && mMayRun(l, s, drain) &&
                   (companion == kNone || (mAlive(companion) && ! ml[companion].aborting));
        enterOperation();
        if (accepted)
            ml[l].wait[s] = (wait_t) {.on = true, .up = up, .drain = drain, .kind = kind, .companion = companion};
        leaveOperation();
    }
    record(w, kOpResult, l, s, up, 32U + kind, accepted);
}

static void retainDrain(world_t *w, int l, int s)
{
    bool accepted;
    if (w == &real)
        accepted = tunnelRetainDrain(path[s], lines[l], &drains[l][s]);
    else
    {
        accepted = ! stopping && mMayRun(l, s, true);
        ml[l].drain[s] |= accepted;
    }
    record(w, kOpResult, l, s, false, 48, accepted);
}

static void realFinished(void *context, bool delivered)
{
    const int at = (int) (intptr_t) context;
    onFinished(&real, at / 2, at % 2, delivered);
}

static void watchFinish(world_t *w, int l, int s, bool up)
{
    bool       accepted;
    const bool can = ask(w, l, s, kCanSend, up);
    if (w == &real)
        accepted = tunnelFinishDelivery(path[s], lines[l], up, realFinished, (void *) (intptr_t) (l * 2 + up));
    else
    {
        accepted = can && ! ml[l].watch[up].on;
        if (accepted)
            ml[l].watch[up].on = true, ml[l].watch[up].owner = s;
    }
    w->line[l].watched[up] += accepted;
    record(w, kOpResult, l, s, up, 50, accepted);
}

/* From a root. Any callback here has an empty stack. */
static void runDrain(world_t *w, int l, int s)
{
    bool ran;
    if (w == &real)
        ran = tunnelRunDrain(&drains[l][s], realDrain, (void *) (intptr_t) (l * kTunnels + s));
    else
    {
        enterOperation();
        ran            = ml[l].drain[s] && ! stopping && mMayRun(l, s, true);
        ml[l].drain[s] = false;
        if (ran)
            runCallback(l, s, kOpDrain);
        leaveOperation();
    }
    record(w, kOpResult, l, s, false, 49, ran);
}

static void setPort(world_t *w, int l, uint16_t port)
{
    if (w == &real)
        lines[l]->routing_context.peer_source_port = port;
    else
        ml[l].port = port;
}

static void openLine(world_t *w, int l, int creator, bool datagram, size_t limit, size_t upload_ceiling)
{
    w->line[l] = (conn_t) {.open = true, .creator = creator, .datagram = datagram};
    record(w, kOpResult, l, creator, datagram, 64, (uint32_t) limit);
    if (w == &real)
    {
        lines[l] = twfObservedLine(path[creator]);
        bufferbudgetInit(&budgets[l], (buffer_budget_cost_t) {SIZE_MAX, limit});
        twfRequire(lineTryRebindBudget(path[creator], lines[l], true, &budgets[l], upload_ceiling) &&
                       lineTryRebindBudget(path[creator], lines[l], false, &budgets[l], SIZE_MAX),
                   "an empty line refused its budget");
        if (datagram)
            addresscontextSetOnlyProtocol(&lines[l]->routing_context.dest_ctx, IPPROTO_UDP);
        *(uint8_t *) lineGetState(lines[l], path[creator]) = 1;
        ++total_lines;
        return;
    }
    mline_t *m = &ml[l];
    twfRequire(m->n == 0 && m->due_count == 0 && ! contains(ready, ready_count, l), "a dead model line kept work");
    memoryZero(m, offsetof(mline_t, q));
    memoryZero(m->wait, sizeof(m->wait));
    memoryZero(m->drain, sizeof(m->drain));
    memoryZero(m->watch, sizeof(m->watch));
    m->creator             = creator;
    m->attached            = 1;
    m->pending_init        = kNone;
    m->datagram            = datagram;
    m->limit               = limit;
    m->ceiling[1]          = upload_ceiling;
    m->ceiling[0]          = SIZE_MAX;
    m->slot[creator].phase = kActive;
}

/* A larger ceiling can wake a producer. WW runs it when the owner's own
 * callback returns, so this change needs an outer operation too. */
static void setCeiling(world_t *w, int l, size_t ceiling)
{
    const int owner = w->line[l].creator;
    bool      ok;
    if (w == &real)
    {
        wloopEnterOperation();
        ok = lineTryRebindBudget(path[owner], lines[l], true, &budgets[l], ceiling);
        wloopLeaveOperation(env.loop);
    }
    else
    {
        enterOperation();
        ok = mAlive(l) && mCost(l, true) <= ceiling;
        if (ok)
            ml[l].ceiling[1] = ceiling;
        leaveOperation();
    }
    record(w, kOpResult, l, owner, true, 65, ok);
}

/* ------------------------------------------------------------------------ */
/* The random program                                                       */
/* ------------------------------------------------------------------------ */

static void sendRandomItem(world_t *w, dice_t *d, int l, int s, bool up)
{
    if (w->items == kMaxItems || w->grants == kMaxItems)
        return;
    const uint32_t item = w->items++;
    const bool     big  = chance(d, heavy ? 60 : 6);
    w->item[item].large = big;
    w->item[item].huge  = chance(d, 1) && chance(d, 30);
    // Empty datagrams travel like any other, but these need their number.
    w->item[item].length = big ? 40000 + roll(d, 25000) : sizeof(uint32_t) + roll(d, 200);
    int grant            = kNone;
    if (chance(d, 20))
    {
        grant                   = (int) w->grants++;
        w->grant[grant].answer  = ! chance(d, 6) ? kDeliveryAccept : chance(d, 80) ? kDeliveryDrop : kDeliveryFailLine;
        w->grant[grant].commits = w->grant[grant].settles = 0;
    }
    if (w->line[l].datagram && chance(d, 60))
        setPort(w, l, (uint16_t) (1 + roll(d, 60000)));
    sendItem(w, l, s, up, item, grant);
}

static void openRandomLine(world_t *w, dice_t *d, int l, int owner)
{
    static const size_t limits[] = {8U << 20, 8U << 20, 200000, 12000};
    const size_t        limit    = heavy ? limits[0] : limits[roll(d, ARRAY_SIZE(limits))];
    const bool          datagram = chance(d, 25);
    const size_t        ceiling  = chance(d, 20) ? limit / 2 : SIZE_MAX;
    openLine(w, l, owner, datagram, limit, ceiling);
    if (chance(d, 90))
    {
        w->line[l].slot[owner].next_init = true;
        sendControl(w, l, owner, true, kTunnelFlowInit, false);
    }
}

/* A slot can act in its own callback or as an independent, admitted root.
 * A deferred slot can still drain. Returns false after its last action. */
static bool actOnce(world_t *w, dice_t *d, int l, int s, bool own)
{
    proto_t   *p        = &w->line[l].slot[s];
    const bool up       = chance(d, 55);
    const bool relay    = s != w->line[l].creator && s + 1 < kTunnels;
    const bool deferred = ask(w, l, s, kIsDeferred, false);
    if (p->finishing && ! deferred)
    {
        // Inside a received Finish only final output remains.
        if (own)
            sendRandomItem(w, d, l, s, p->finish_up);
        return true;
    }
    if (deferred)
    {
        switch (roll(d, 7))
        {
        case 0:
        case 1:
            request(w, l, s, kComplete, false);
            return false;
        case 2:
            retainDrain(w, l, s);
            return true;
        case 3:
            if (w->decisions < 40 && ! ask(w, l, s, kWaiting, false))
            {
                ++w->decisions;
                decide(w, l, s, up, chance(d, 50) ? kTunnelDecisionReady : kTunnelDecisionWritable, true, kNone);
            }
            return true;
        default:
            break;
        }
    }
    else if (! own && ! ask(w, l, s, kCanStart, false))
        return true;

    switch (roll(d, 24))
    {
    default:
        sendRandomItem(w, d, l, s, up);
        return true;
    case 7: {
        unsigned n = 1 + roll(d, heavy ? 90 : 12);
        while (n-- && (own || ask(w, l, s, kCanStart, false)))
            sendRandomItem(w, d, l, s, up);
        return true;
    }
    case 8:
    case 9:
        sendControl(w, l, s, up, chance(d, 60) ? kTunnelFlowPause : kTunnelFlowResume, false);
        return true;
    case 10:
        sendControl(w, l, s, false, kTunnelFlowEst, false);
        return true;
    case 11:
        sendControl(w, l, s, up, chance(d, 50) ? kTunnelFlowPause : kTunnelFlowResume, true);
        return true;
    case 12:
    case 13:
        if (ask(w, l, s, kAttached, false))
        {
            p->blocked[up] = ! p->blocked[up];
            request(w, l, s, p->blocked[up] ? kBlock : kUnblock, up);
        }
        return true;
    case 14:
    case 15:
        p->full[up] = ! p->full[up];
        if (p->parked[up] && (! p->full[up] || chance(d, 20)))
        {
            p->parked[up] = false;
            request(w, l, s, kWake, up);
        }
        return true;
    case 16:
        if (s + 1 < kTunnels && (! p->next_init || chance(d, 10)))
        {
            p->next_init = true;
            sendControl(w, l, s, true, kTunnelFlowInit, false);
            if (p->blocked[true] && ask(w, l, s, kAttached, false))
            {
                // The Payloads held since this slot's own Init now follow it.
                p->blocked[true] = false;
                request(w, l, s, kUnblock, true);
            }
        }
        return true;
    case 17:
    case 18:
        if (w->decisions < 40 && ! ask(w, l, s, kWaiting, false))
        {
            const int companion = (l + 1 + (int) roll(d, kLines - 1)) % kLines;
            ++w->decisions;
            if (chance(d, 20) && w->line[companion].open)
                decide(w, l, s, up, kTunnelDecisionDelivery, chance(d, 30), companion);
            else
                decide(w, l, s, up, (tunnel_decision_kind_t) roll(d, 10), chance(d, 30), kNone);
        }
        return true;
    case 19:
        if (! chance(d, 30))
            return true;
        if (chance(d, 50) && ! deferred)
            request(w, l, s, kCloseSide, up);
        else if (! deferred && (s == w->line[l].creator || s + 1 == kTunnels))
            request(w, l, s, kCloseAfterInput, s != w->line[l].creator);
        else
            return true;
        return false;
    case 20:
        if (! relay || ! chance(d, 40))
            return true;
        request(w, l, s, kGoTransparent, false);
        return false;
    case 21:
        if (! chance(d, 35))
            return true;
        request(w, l, s, kClose, false);
        return false;
    case 22:
        if (chance(d, 5))
        {
            request(w, l, s, kFail, false);
            return false;
        }
        if (chance(d, 40))
            request(w, l, s, kDiscard, up);
        else if (chance(d, 60))
        {
            // Aim at an exact fit for the next few small Payloads.
            const size_t used = ask(w, l, s, kCharge, true);
            setCeiling(w, l, used + roll(d, 4) * (event_cost + cost_of[0]) + roll(d, 3) * event_cost);
        }
        else
            watchFinish(w, l, s, up);
        return true;
    case 23:
        discard ask(w, l, s, (question_t) (kCanSend + roll(d, kPayloads - kCanSend + 1)), up);
        return true;
    }
}

/* here and self are kNone in a root. */
static void act(world_t *w, dice_t *d, int here, int self, bool from_cleanup)
{
    unsigned steps = roll(d, 4);
    bool     own   = here != kNone && ! from_cleanup;
    while (steps-- && w->steps)
    {
        --w->steps;
        int l = here, s = self;
        if (! own || chance(d, 25))
        {
            l = (int) roll(d, kLines);
            // A shared library can report another tunnel's result in here.
            if (self == kNone || (l != here && chance(d, 30)))
                s = (int) roll(d, kTunnels);
        }
        if (l == here && ! own)
            continue;
        if (! w->line[l].open)
        {
            if (chance(d, 50))
                openRandomLine(w, d, l, chance(d, 70) ? 0 : min(s, kTunnels - 2));
        }
        else if (! actOnce(w, d, l, s, l == here) && l == here)
            own = false;
    }
}

static void onFlow(world_t *w, int l, int s, tunnel_flow_kind_t kind, bool up, uint32_t item, uint32_t port)
{
    dice_t   d = diceFor(w, 1);
    proto_t *p = &w->line[l].slot[s];
    record(w, kOpFlow + kind, l, s, up, item, w->line[l].datagram ? port : 0);
    if (kind == kTunnelFlowFinish)
    {
        p->finishing = true;
        p->finish_up = up;
    }
    if (kind == kTunnelFlowInit && s + 1 < kTunnels)
    {
        if (chance(&d, 75))
        {
            p->next_init = true;
            sendControl(w, l, s, true, kTunnelFlowInit, false);
        }
        else if (chance(&d, 50))
        {
            // It opens its next side later, on demand.
            p->blocked[true] = true;
            request(w, l, s, kBlock, true);
        }
    }
    else if (kind == kTunnelFlowPayload && chance(&d, 60))
        sendItem(w, l, s, up, item, kNone);
    else if (kind >= kTunnelFlowPause && chance(&d, 60))
        sendControl(w, l, s, up, kind, false);
    else if (kind == kTunnelFlowFinish && chance(&d, 35))
    {
        // Nothing on this line can settle Abort while the handler still runs.
        request(w, l, s, kDefer, false);
        if (chance(&d, 60))
            retainDrain(w, l, s);
    }
    act(w, &d, l, s, false);
    record(w, kOpReturn, l, s, up, 0, 0);
}

static void onDecision(world_t *w, int l, int s, op_t op)
{
    dice_t d = diceFor(w, 2);
    record(w, op, l, s, false, 0, 0);
    if (op == kOpDecision)
        discard ask(w, l, s, kBatch, false);
    act(w, &d, l, s, false);
    record(w, kOpReturn, l, s, false, 1, 0);
}

static void onCleanup(world_t *w, int l, int s, bool aborting)
{
    dice_t d = diceFor(w, 3);
    record(w, kOpCleanup, l, s, false, aborting, 0);
    w->line[l].slot[s] = (proto_t) {0};
    if (! stopping && chance(&d, 30))
        act(w, &d, l, s, true);
}

static tunnel_readiness_t roomFor(world_t *w, int l, int s, bool up, uint32_t item)
{
    if (w->item[item].huge)
        return kPayloadImpossible;
    return w->line[l].slot[s].full[up] ? kPayloadBlocked : kPayloadReady;
}

static void onRoom(world_t *w, int l, int s, bool up, op_t op)
{
    record(w, op, l, s, up, 0, 0);
    if (op != kOpPrepare)
        w->line[l].slot[s].parked[up] = op == kOpPark;
}

static delivery_result_t onCommit(world_t *w, int grant)
{
    if (grant == kNone)
        return kDeliveryAccept;
    twfRequire(++w->grant[grant].commits == 1 && ! w->grant[grant].settles, "a grant was committed twice");
    record(w, kOpCommit, kNone, kNone, false, (uint32_t) grant, 0);
    return w->grant[grant].answer;
}

static void onSettle(world_t *w, int grant, bool delivered)
{
    if (grant == kNone)
        return;
    twfRequire(++w->grant[grant].settles == 1, "a grant was settled twice");
    twfRequire(! delivered || w->grant[grant].commits, "a delivery skipped its commit");
    record(w, kOpSettle, kNone, kNone, false, (uint32_t) grant, delivered);
}

static void onFinished(world_t *w, int l, bool up, bool delivered)
{
    twfRequire(w->line[l].watched[up]-- == 1, "a Finish observer was settled twice");
    record(w, kOpFinished, l, kNone, up, delivered, 0);
}

/* ------------------------------------------------------------------------ */
/* Dispatcher callbacks                                                     */
/* ------------------------------------------------------------------------ */

static int slotOf(const tunnel_t *t)
{
    int s = 0;
    while (path[s] != t)
        ++s;
    return s;
}

static int lineOf(const line_t *line)
{
    int l = 0;
    while (l < kLines && lines[l] != line)
        ++l;
    twfRequire(l < kLines, "callback for a released line");
    return l;
}

static void realFlow(tunnel_t *t, line_t *line, tunnel_flow_kind_t kind, bool up, uint32_t item)
{
    /* Contracts that hold whatever the model says. */
    static bool busy[kLines][kTunnels];
    const int   l = lineOf(line), s = slotOf(t);
    uint8_t    *state = lineGetState(line, t);
    twfRequire(*state == (kind != kTunnelFlowInit), "callback without prepared state or a second Init");
    twfRequire(! busy[l][s], "a callback entered a slot that is still running");
    twfRequire(! line->aborting, "a flow callback ran after Abort");
    if (kind == kTunnelFlowFinish)
        twfRequire(! tunnelReceiverPayloadPending(t, line, up), "Finish passed an accepted Payload");
    else if (kind == kTunnelFlowPayload)
        twfRequire(! tunnelInputBlocked(t, line, up), "a Payload passed a closed gate");
    *state     = 1;
    busy[l][s] = true;
    onFlow(&real, l, s, kind, up, item, line->routing_context.peer_source_port);
    busy[l][s] = false;
}

static void realPayload(tunnel_t *t, line_t *line, sbuf_t *buf, bool up)
{
    uint32_t item;
    memoryCopy(&item, sbufGetRawPtr(buf), sizeof(item));
    twfRequire(item < real.items && sbufGetLength(buf) == real.item[item].length, "payload changed in the queue");
    lineReuseBuffer(line, buf);
    realFlow(t, line, kTunnelFlowPayload, up, item);
}

#define FLOW_HANDLER(name, kind, up)                                                                                   \
    static void name(tunnel_t *t, line_t *line)                                                                        \
    {                                                                                                                  \
        realFlow(t, line, kind, up, 0);                                                                                \
    }

FLOW_HANDLER(initUp, kTunnelFlowInit, true)
FLOW_HANDLER(estDown, kTunnelFlowEst, false)
FLOW_HANDLER(finishUp, kTunnelFlowFinish, true)
FLOW_HANDLER(finishDown, kTunnelFlowFinish, false)
FLOW_HANDLER(pauseUp, kTunnelFlowPause, true)
FLOW_HANDLER(pauseDown, kTunnelFlowPause, false)
FLOW_HANDLER(resumeUp, kTunnelFlowResume, true)
FLOW_HANDLER(resumeDown, kTunnelFlowResume, false)

static void payloadUp(tunnel_t *t, line_t *line, sbuf_t *buf)
{
    realPayload(t, line, buf, true);
}

static void payloadDown(tunnel_t *t, line_t *line, sbuf_t *buf)
{
    realPayload(t, line, buf, false);
}

static void cleanup(tunnel_t *t, line_t *line, line_cleanup_reason_t reason)
{
    uint8_t *state = lineGetState(line, t);
    twfRequire(*state == 1, "cleanup ran twice or without an Init");
    lineZeroState(state, t->lstate_size);
    onCleanup(&real, lineOf(line), slotOf(t), reason == kLineCleanupAbort);
}

#define ROOM_CHECK(name, up)                                                                                           \
    static tunnel_readiness_t check##name(tunnel_t *t, line_t *line, const sbuf_t *buf, tunnel_payload_plan_t *plan)   \
    {                                                                                                                  \
        uint32_t item;                                                                                                 \
        discard  plan;                                                                                                 \
        memoryCopy(&item, sbufGetRawPtr(buf), sizeof(item));                                                           \
        return roomFor(&real, lineOf(line), slotOf(t), up, item);                                                      \
    }                                                                                                                  \
    static tunnel_readiness_t prepare##name(tunnel_t *t, line_t *line, const sbuf_t *buf, tunnel_payload_plan_t *plan) \
    {                                                                                                                  \
        discard buf;                                                                                                   \
        discard plan;                                                                                                  \
        onRoom(&real, lineOf(line), slotOf(t), up, kOpPrepare);                                                        \
        return kPayloadReady;                                                                                          \
    }                                                                                                                  \
    static void park##name(tunnel_t *t, line_t *line, const tunnel_payload_plan_t *plan)                               \
    {                                                                                                                  \
        discard plan;                                                                                                  \
        onRoom(&real, lineOf(line), slotOf(t), up, kOpPark);                                                           \
    }                                                                                                                  \
    static void cancel##name(tunnel_t *t, line_t *line)                                                                \
    {                                                                                                                  \
        onRoom(&real, lineOf(line), slotOf(t), up, kOpCancel);                                                         \
    }                                                                                                                  \
    static void impossible##name(tunnel_t *t, line_t *line, const tunnel_payload_plan_t *plan)                         \
    {                                                                                                                  \
        discard plan;                                                                                                  \
        onRoom(&real, lineOf(line), slotOf(t), up, kOpImpossible);                                                     \
    }                                                                                                                  \
    static const tunnel_payload_admission_t room##name = {.check      = check##name,                                   \
                                                          .prepare    = prepare##name,                                 \
                                                          .park       = park##name,                                    \
                                                          .cancel     = cancel##name,                                  \
                                                          .impossible = impossible##name};

ROOM_CHECK(Up, true)
ROOM_CHECK(Down, false)

/* ------------------------------------------------------------------------ */
/* Schedules                                                                */
/* ------------------------------------------------------------------------ */

static void rootBody(void *context)
{
    world_t *w = context;
    dice_t   d = diceFor(w, 4);
    act(w, &d, kNone, kNone, false);
}

static bool pollLoop(world_t *w)
{
    bool waiting;
    if (w == &real)
    {
        waiting = wloopDeferPending(&env.worker.dispatch.wake);
        total_yields += waiting;
        discard wloopProcessEvents(env.loop, 0);
    }
    else
    {
        waiting = yielded;
        if (yielded)
        {
            yielded = false;
            enterOperation();
            leaveOperation();
        }
    }
    record(w, kOpAnswer, kNone, kNone, false, 99, waiting);
    return waiting;
}

/* Between roots nothing may keep a dead line or a queued cost on a live one. */
static void releaseDead(world_t *w)
{
    for (int l = 0; l < kLines; ++l)
    {
        if (! w->line[l].open || ask(w, l, 0, kAlive, false))
            continue;
        bool watched = false;
        for (int other = 0; other < kLines; ++other)
            for (int s = 0; s < kTunnels; ++s)
                watched |= w == &real ? waits[other][s].companion == lines[l]
                                      : ml[other].wait[s].on && ml[other].wait[s].companion == l;
        if (watched)
            continue; // This decision keeps the allocation, not the line.
        twfRequire(! w->line[l].watched[0] && ! w->line[l].watched[1], "a Finish observer never got its answer");
        if (w == &real)
        {
            twfReleaseObservedLine(lines[l]);
            lines[l] = NULL;
        }
        w->line[l].open = false;
    }
}

/* Open every gate, finish every drain and close what is left. Each round must
 * bring the lines closer to their end without any further traffic. */
static void finishAll(world_t *w)
{
    for (unsigned round = 0; round < 3U * kTunnels; ++round)
    {
        for (int l = 0; l < kLines; ++l)
            for (int s = 0; s < kTunnels; ++s)
            {
                proto_t *p = &w->line[l].slot[s];
                for (int up = 0; up < 2 && w->line[l].open; ++up)
                {
                    p->full[up] = false;
                    if (p->parked[up])
                    {
                        p->parked[up] = false;
                        request(w, l, s, kWake, up);
                    }
                    if (p->blocked[up])
                    {
                        p->blocked[up] = false;
                        request(w, l, s, kUnblock, up);
                    }
                }
                if (w->line[l].open && ask(w, l, s, kIsDeferred, false))
                    request(w, l, s, kComplete, false);
            }
        while (pollLoop(w))
            ;
        dice_t d = diceFor(w, 5);
        for (int l = 0; l < kLines; ++l)
        {
            const int s = (int) roll(&d, kTunnels);
            if (w->line[l].open && round && ask(w, l, s, kCanStart, false))
                request(w, l, s, kClose, false);
            if (w->line[l].open && round > kTunnels && ask(w, l, w->line[l].creator, kCanStart, false))
                request(w, l, w->line[l].creator, kClose, false);
        }
        while (pollLoop(w))
            ;
        releaseDead(w);
    }
    for (int l = 0; l < kLines; ++l)
        twfRequire(! w->line[l].open, "a closed line was stranded with no work left to finish it");
}

static void stopWorker(world_t *w)
{
    stopping = true;
    w->stop  = w->count;
    if (w == &real)
    {
        tunnelDispatchQuiesce(&env.worker);
        tunnelDispatchDrain(&env.worker);
    }
    else
    {
        for (int l = 0; l < kLines; ++l)
        {
            for (int s = 0; s < kTunnels; ++s)
                ml[l].wait[s].on = false;
            bool gated = false;
            for (int s = 0; s < kTunnels; ++s)
                gated |= ml[l].slot[s].in[0].blocked || ml[l].slot[s].in[1].blocked;
            if (w->line[l].open && (ml[l].closing || ml[l].n || ml[l].due_count || gated))
                mAbort(l);
        }
        enterOperation();
        leaveOperation();
    }
    // A line with nothing queued belongs to its owner's own inventory.
    for (int l = 0; l < kLines; ++l)
        if (w->line[l].open)
            request(w, l, w->line[l].creator, kClose, false);
    for (int l = 0; l < kLines; ++l)
        twfRequire(! w->line[l].open || (w == &real ? ! lineIsAlive(lines[l]) : ! mAlive(l)),
                   "a line survived the worker's drain");
    releaseDead(w);
    stopping = false;
}

static void runProgram(world_t *w)
{
    dice_t d     = {seed};
    w->count     = 0;
    w->items     = 0;
    w->grants    = 0;
    w->decisions = 0;
    memoryZero(w->line, sizeof(w->line));

    unsigned roots = 5 + roll(&d, 40);
    heavy          = chance(&d, 10);
    while (roots--)
    {
        w->steps = 5 + roll(&d, chance(&d, 20) ? 150 : 25);
        if (chance(&d, 60))
        {
            // One loop callback. Nothing queued runs before it returns.
            if (w == &real)
                wloopInvokeNormalCallback(env.loop, rootBody, w);
            else
            {
                enterOperation();
                rootBody(w);
                leaveOperation();
            }
        }
        else
            rootBody(w);
        const int l = (int) roll(&d, kLines);
        const int s = (int) roll(&d, kTunnels);
        if (w->line[l].open)
        {
            runDrain(w, l, s);
            discard ask(w, l, s, kRunnable, false);
            discard ask(w, l, s, kBatch, false);
            discard ask(w, l, s, kCharge, true);
        }
        if (chance(&d, 60))
            discard pollLoop(w);
        releaseDead(w);
    }
    w->steps = 0;
    w->stop  = SIZE_MAX;
    if (chance(&d, 25))
        stopWorker(w);
    else
        finishAll(w);
    for (unsigned i = 0; i < w->grants; ++i)
        twfRequire(w->grant[i].settles == 1, "a grant was never settled");
}

static int byLine(const void *a, const void *b)
{
    const record_t *x = *(const record_t *const *) a, *y = *(const record_t *const *) b;
    return x->line != y->line ? x->line - y->line : x < y ? -1 : x > y;
}

/* Drain promises an outcome per line. Its walk over the lines has no order. */
static void compareDrain(void)
{
    static const record_t *sorted[2][kMaxRecords];
    size_t                 count = 0;
    twfRequire(real.stop == model.stop && real.count == model.count, "drain settled a different amount of work");
    for (size_t i = real.stop; i < real.count; ++i, ++count)
    {
        sorted[0][count] = &real.trace[i];
        sorted[1][count] = &model.trace[i];
    }
    qsort(sorted[0], count, sizeof(sorted[0][0]), byLine);
    qsort(sorted[1], count, sizeof(sorted[1][0]), byLine);
    for (size_t i = 0; i < count; ++i)
        if (sorted[0][i]->line != kNone && ! sameRecord(sorted[0][i], sorted[1][i]))
        {
            printRecord("WW", i, sorted[0][i]);
            diverged(real.stop, sorted[1][i]);
        }
}

static void runSeed(uint64_t value)
{
    seed = value;
    runProgram(&real);
    if (real.stop != SIZE_MAX)
    {
        env.worker.dispatch   = (tunnel_dispatch_t) {0};
        env.loop->on_boundary = NULL;
    }
    twfRequireNoLeakedBuffers();
    runProgram(&model);
    if (real.stop != SIZE_MAX)
        compareDrain();
    else
        twfRequire(real.count == model.count, "the dispatcher did more than the model");
    ready_count = abort_count = 0;
    yielded                   = false;
    granted                   = 0;
    total_records += real.count;
}

static size_t chargeOf(bool large)
{
    sbuf_t *buf = large ? bufferpoolGetLargeBuffer(env.pool) : bufferpoolGetSmallBuffer(env.pool);
    sbufSetLength(buf, 4);
    const size_t charge = bufferbudgetGetCost(buf).charge;
    bufferpoolReuseBuffer(env.pool, buf);
    return charge;
}

int main(int argc, char **argv)
{
    const uint64_t first = argc > 1 ? strtoull(argv[1], NULL, 10) : 1;
    const uint64_t runs  = argc > 2 ? strtoull(argv[2], NULL, 10) : 3000;
    twfSetCase("random schedules against the reference model");
    twfWorkerEnvSetup(&env, 65536, 0);
    node_t node = {.type = (char *) "DispatchModel"};
    for (int i = 0; i < kTunnels; ++i)
    {
        tunnel_t *t = tunnelCreate(&node, 0, 1);
        twfRequire(t != NULL, "fixture tunnel allocation failed");
        path[i] = t;
        if (i)
            tunnelBind(path[i - 1], t);
        t->fnInitU           = initUp;
        t->fnEstD            = estDown;
        t->fnPayloadU        = payloadUp;
        t->fnPayloadD        = payloadDown;
        t->fnFinishU         = finishUp;
        t->fnFinishD         = finishDown;
        t->fnPauseU          = pauseUp;
        t->fnPauseD          = pauseDown;
        t->fnResumeU         = resumeUp;
        t->fnResumeD         = resumeDown;
        t->onLineCleanup     = cleanup;
        t->payloadAdmissionU = hasRoomCheck(i, true) ? &roomUp : NULL;
        t->payloadAdmissionD = hasRoomCheck(i, false) ? &roomDown : NULL;
    }
    tunnel_t       *nodes[] = {path[3], path[0], path[4], path[1], path[2]};
    tunnel_chain_t *chain   = twfChainCreate(nodes, ARRAY_SIZE(nodes), false);

    cost_of[0]  = chargeOf(false);
    cost_of[1]  = chargeOf(true);
    event_cost  = tunnelQueuedEventSize();
    route_cost  = sizeof(routing_context_t);
    real.trace  = memoryAllocate(sizeof(record_t) * kMaxRecords);
    model.trace = memoryAllocate(sizeof(record_t) * kMaxRecords);
    for (uint64_t i = 0; i < runs; ++i)
        runSeed(first + i);
    printf("schedules %llu steps %llu lines %llu aborts %llu queued payloads %llu decisions %llu yields %llu\n",
           (unsigned long long) runs,
           (unsigned long long) total_records,
           (unsigned long long) total_lines,
           (unsigned long long) total_aborts,
           (unsigned long long) total_queued,
           (unsigned long long) total_decisions,
           (unsigned long long) total_yields);
    memoryFree(real.trace);
    memoryFree(model.trace);
    twfChainDestroy(chain);
    for (int i = 0; i < kTunnels; ++i)
        tunnelDestroy(path[i]);
    twfWorkerEnvTeardown(&env);
    return 0;
}
