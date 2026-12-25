#pragma once
// Sufficient conditions in half lengths. A node is a linear inequality or
// a pair of earlier nodes. The two solvers share the same construction definitions.
#include <assert.h>
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    N = ARMS,
    MAX_OUTER = N / 2,
    MAX_CORE = 7,
    MAX_TAILS = N - 5, // four outside, one in the core
    PENULTIMATE = 25,
    ALL = (1 << N) - 1,
    BATCH = 256,
    MAX_H = 1000000,
    MAX_RULES = 32000,
    ARENA = 1800000
};
_Static_assert(N == 13 || N == 14, "expected 13 or 14 arms");
_Static_assert(N + 1 < 31 && MAX_TAILS < 31, "integer masks");
typedef struct {
    int v[N];
} Point;
typedef struct {
    int a[N + 1];
} Form; // constant first
typedef union {
    __m256i bits;
    uint64_t w[4];
} Mask;
typedef struct {
    int outer, core, n, ids[MAX_TAILS], ranks[MAX_TAILS], perm[MAX_TAILS], high[MAX_TAILS];
} Recipe;
enum { NORMAL, PAIR, PIECES, TWOS, DOUBLE, PREFIX, TWOPART, FIXED };
enum { YES = 1, NO, GE, AND, OR };
typedef struct {
    int op, left, right;
    Form f;
    unsigned stamp;
} Node;
static Node nodes[ARENA];
static Mask hits[ARENA];
static int top = NO, root[MAX_RULES], nrules, supplied[ALL + 1];
static int parity[N], minimum[N];
static Form length[N], half[N], domain[N + 2];
static unsigned epoch;
static Point points[BATCH];
static int sample[N][BATCH] __attribute__((aligned(32)));
static const Mask zero = {0};
static inline int count(unsigned m) { return __builtin_popcount(m); }
static inline int first(unsigned m) {
    assert(m);
    return __builtin_ctz(m);
}
static inline int last(unsigned m) {
    assert(m);
    return 31 - __builtin_clz(m);
}
static inline Mask full(void) { return (Mask){.bits = _mm256_set1_epi32(-1)}; }
static inline Mask both(Mask a, Mask b) { return (Mask){.bits = a.bits & b.bits}; }
static inline Mask minus(Mask a, Mask b) {
    return (Mask){.bits = _mm256_andnot_si256(b.bits, a.bits)};
}
static inline int empty(Mask a) { return _mm256_testz_si256(a.bits, a.bits); }
static inline int pop(Mask a) {
    int n = 0;
    for (int i = 0; i < 4; i++)
        n += __builtin_popcountll(a.w[i]);
    return n;
}
static inline int bit(Mask a, int i) { return (a.w[i / 64] >> (i % 64)) & 1; }
static inline Form num(int v) { return (Form){{v}}; }
static inline Form add(Form x, Form y) {
    for (int i = 0; i <= N; i++)
        x.a[i] += y.a[i];
    return x;
}
static inline Form sub(Form x, Form y) {
    for (int i = 0; i <= N; i++)
        x.a[i] -= y.a[i];
    return x;
}
static inline Form mul(int k, Form x) {
    for (int i = 0; i <= N; i++)
        x.a[i] *= k;
    return x;
}
static inline Form inc(Form x, int k) {
    x.a[0] += k;
    return x;
}
static inline Form opposite(Form x) { return inc(mul(-1, x), -1); }
static inline int64_t eval(Form f, Point p) {
    int64_t v = f.a[0];
    for (int i = 0; i < N; i++)
        v += (int64_t)f.a[i + 1] * p.v[i];
    return v;
}
static Form sum(unsigned mask, const Form *v) {
    Form f = num(0);
    for (; mask; mask &= mask - 1)
        f = add(f, v[first(mask)]);
    return f;
}
static int alloc_node(int op, int a, int b, Form f) {
    if (++top == ARENA) {
        fprintf(stderr, "expression capacity reached\n");
        exit(2);
    }
    nodes[top] = (Node){.op = op, .left = a, .right = b, .f = f};
    return top;
}
static int land(int a, int b) {
    if (a == NO || b == NO)
        return NO;
    if (a == YES || a == b)
        return b;
    if (b == YES)
        return a;
    return alloc_node(AND, a, b, num(0));
}
static int lor(int a, int b) {
    if (a == YES || b == YES)
        return YES;
    if (a == NO || a == b)
        return b;
    if (b == NO)
        return a;
    return alloc_node(OR, a, b, num(0));
}
static int gcd(int a, int b) {
    while (b) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}
// Divide out the gcd, rounding the constant down for integer h.
static Form normalize(Form f) {
    int d = 0;
    for (int i = 1; i <= N; i++)
        d = gcd(d, abs(f.a[i]));
    if (d > 1) {
        int adjust = f.a[0] % d < 0;
        for (int i = 0; i <= N; i++)
            f.a[i] /= d;
        f.a[0] -= adjust;
    }
    return f;
}
static int nonneg(Form f) {
    f = normalize(f);
    // h_0 >= 1 and h_i-h_(i-1) >= [odd -> even].
    // Same-sign suffix sums give a one-sided bound on the whole domain.
    int tail = 0, floor = f.a[0], pos = 1, neg = 1, norm = 0;
    for (int i = N - 1; i >= 0; i--) {
        tail += f.a[i + 1];
        norm += abs(f.a[i + 1]);
        pos &= tail >= 0;
        neg &= tail <= 0;
        if (!i || parity[i - 1] > parity[i])
            floor += tail;
    }
    if (pos && floor >= 0)
        return YES;
    if (neg && floor < 0)
        return NO;
    // The sample limit applies only to vector arithmetic, never to exact queries.
    assert((int64_t)norm * MAX_H + abs(f.a[0]) < INT32_MAX);
    return alloc_node(GE, 0, 0, f);
}
static int ge(Form x, Form y) { return nonneg(sub(x, y)); }
static int at_least(int i, int v) { return minimum[i] >= v ? YES : nonneg(inc(length[i], -v)); }
static int at_most(int i, int v) { return minimum[i] > v ? NO : ge(num(v), length[i]); }
static int different(Form f) { return lor(nonneg(inc(f, -1)), nonneg(opposite(f))); }
static int equal(Form f) { return land(nonneg(f), nonneg(mul(-1, f))); }

#include "bank.h"
static const int triples[][3] = {{2, 2, 2}, {2, 2, 3}, {2, 2, 4}, {2, 2, 6}, {2, 3, 3}, {2, 4, 4},
                                 {3, 3, 3}, {3, 4, 4}, {4, 4, 4}, {4, 4, 5}, {4, 4, 6}};
static int supply(unsigned mask) {
    int n = count(mask), j = last(mask);
    if (n == 1)
        return YES;
    if (n == 2)
        return at_least(j, 3);
    if (n > 4) {
        unsigned prior = mask ^ (1u << j);
        int attach = ge(length[j], inc(mul(2, sum(prior, half)), 1));
        int a = land(supplied[prior], attach);
        if (n == 5)
            a = lor(a, GENERAL_FIVE ? at_least(j, 21) :
                    land(at_most(last(prior), 12), at_least(j, 21)));
        if (n == 6)
            a = lor(a, land(at_most(last(prior), 12), at_least(j, 96)));
        return a;
    }
    if (minimum[j] > (n == 3 ? 6 : 12))
        return YES;
    int a = YES, lim = n == 3 ? (int)(sizeof triples / sizeof *triples) : nmiss;
    for (int k = 0; k < lim; k++) {
        const int *row = n == 3 ? triples[k] : missing[k];
        int b = NO, t = 0;
        for (unsigned m = mask; m; m &= m - 1) {
            int i = first(m), v = row[t++];
            if (v < minimum[i] || v % 2 != parity[i]) {
                b = YES;
                break;
            }
            b = lor(b, different(inc(length[i], -v)));
        }
        a = land(a, b);
    }
    return a;
}
static void init_forms(void) {
    for (int i = 0; i < N; i++) {
        half[i].a[i + 1] = 1;
        length[i] = inc(mul(2, half[i]), parity[i]);
        int m = i ? minimum[i - 1] : 2;
        if (i == N - 5 && m < 13)
            m = 13;
        if (i == N - 2 && m < PENULTIMATE)
            m = PENULTIMATE;
        minimum[i] = m + (m % 2 != parity[i]);
        domain[i] = normalize(i ? sub(length[i], length[i - 1]) : inc(length[0], -2));
    }
    domain[N] = normalize(inc(length[N - 5], -13));
    domain[N + 1] = normalize(inc(length[N - 2], -PENULTIMATE));
    for (unsigned m = 1; m <= ALL; m++)
        if (count(m) <= MAX_CORE)
            supplied[m] = supply(m);
}
static int special(int kind) {
    // At its minimum, arm N-6 forces every earlier gap to be minimal.
    // The following arm has its own lower bound. Indices start at zero.
    if (kind == PREFIX)
        return land(at_most(N - 6, minimum[N - 6]), at_most(N - 5, minimum[N - 5]));
    // Select the first N-6 arms and two of the final six. Four remain,
    // including a length >= 13 since only one of the six can be shorter.
    if (kind == TWOS)
        return at_most(N - 7, 2);
    assert(kind == DOUBLE);
    int prefix = 0, rest = 0;
    for (int i = 0; i < N - 6; i++)
        prefix += parity[i];
    for (int i = N - 6; i < N; i++)
        rest += parity[i];
    assert(prefix + (rest > 4 ? rest - 4 : 0) <= 1);
    return at_most(N - 7, 5);
}
// All formulas here are rebuilt from the stored recipes by the checker.
#include "projected.h"
static int region(const Recipe *r, int kind) {
    int n = r->n;
    int a = land(supplied[r->outer], supplied[r->core]);
    Form s = sum(r->core, half);
    if(kind==TWOPART||kind==FIXED)return projected(r,a,s);
    if (kind == PAIR || kind == PIECES) {
        int i = r->ids[0], j = r->ids[1], w = 1 + parity[j];
        Form v = length[i], e = length[j], f = half[j], g = inc(f, parity[j]);
        if (kind == PAIR) {
            a = land(a, at_least(i, parity[i] ? 11 : 6));
            a = land(a, ge(add(e, half[i]), inc(mul(4, s), 3)));
            return land(a, ge(e, inc(add(s, mul(5, half[i])), 3 * parity[i] + 7)));
        }
        Form ve = add(v, e), thrice = mul(3, g);
        a = land(a, ge(inc(ve, -6), mul(4, s)));
        a = land(a, ge(s, inc(sub(ve, thrice), 9 * w - 1)));
        Form z = sub(sub(add(e, mul(9, f)), mul(6, g)), mul(8, v));
        a = land(a, ge(s, inc(z, 18 * w + 36)));
        return land(a, ge(inc(sub(mul(2, ve), thrice), -20), mul(2, s)));
    }
    Form total = sum(r->core, length), w[MAX_TAILS], suffix[MAX_TAILS + 1];
    suffix[n] = num(0);
    for (int j = n - 1; j >= 0; j--) {
        w[j] = inc(length[r->ids[j]], -(r->ranks[j] >= 0));
        suffix[j] = add(w[j], suffix[j + 1]);
    }
    Form lo = inc(s, 1), hi = add(s, suffix[0]);
    for (int j = 0; j < n; j++) {
        int i = r->ids[j], u = r->ranks[j], b = r->high[j];
        Form v = suffix[r->perm[j]];
        if (u >= 0)
            v = inc(sub(add(total, suffix[0]), v), 1 + u);
        if (j == n - 1)
            return land(a, land(ge(v, lo), ge(hi, v)));
        Form rank = b ? sub(hi, v) : sub(v, lo);
        a = land(a, land(nonneg(rank), ge(w[j], inc(mul(2, rank), 1))));
        int e = parity[i] - (u >= 0);
        if (e)
            a = land(a, lor(equal(rank), different(inc(sub(w[j], mul(4, rank)), -1))));
        // e can be -1. In that case floor(-1/2) is -1.
        lo = add(lo, inc(half[i], (e + 1 - b) >> 1));
        hi = sub(hi, inc(half[i], (e + b) >> 1));
    }
    abort();
}
static int holds(int id, Point p) {
    const Node *n = &nodes[id];
    if (id <= NO)
        return id == YES;
    if (n->op == GE)
        return eval(n->f, p) >= 0;
    if (n->op == AND)
        return holds(n->left, p) && holds(n->right, p);
    return holds(n->left, p) || holds(n->right, p);
}
static void transpose(void) {
    epoch++;
    for (int i = 0; i < N; i++)
        for (int j = 0; j < BATCH; j++)
            sample[i][j] = points[j].v[i];
}
// One AVX2 register holds the truth values of an entire batch.
static Mask linear_mask(Form f) {
    __m256i acc[BATCH / 8];
    for (int j = 0; j < BATCH / 8; j++)
        acc[j] = _mm256_set1_epi32(f.a[0]);
    for (int i = 0; i < N; i++)
        if (f.a[i + 1]) {
            __m256i c = _mm256_set1_epi32(f.a[i + 1]);
            for (int j = 0; j < BATCH / 8; j++) {
                __m256i x = _mm256_load_si256((const __m256i *)(sample[i] + 8 * j));
                acc[j] = _mm256_add_epi32(acc[j], _mm256_mullo_epi32(x, c));
            }
        }
    Mask m = zero;
    for (int j = 0; j < BATCH / 8; j++) {
        int b = _mm256_movemask_ps(_mm256_castsi256_ps(acc[j]));
        m.w[j / 8] |= (uint64_t)(255 ^ b) << (8 * (j % 8));
    }
    return m;
}
static Mask mask_for(int id) {
    if (id == YES)
        return full();
    if (id == NO)
        return zero;
    Node *n = &nodes[id];
    if (n->stamp == epoch)
        return hits[id];
    Mask m;
    if (n->op == GE)
        m = linear_mask(n->f);
    else {
        m = mask_for(n->left);
        if (n->op == AND) {
            if (!empty(m))
                m = both(m, mask_for(n->right));
        } else if (!empty(minus(full(), m)))
            m.bits |= mask_for(n->right).bits;
    }
    n->stamp = epoch;
    return hits[id] = m;
}
