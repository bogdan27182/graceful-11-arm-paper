// Certificate checker. The integer search, simplex implementation and its
// pivots are not linked here. The input recipe definitions are shared.
#include "problem.h"

static FILE *certificate;
static int job;
static uint64_t contradictions, roundings, rule_nodes, integer_splits;
static void reject(const char *why) {
    fprintf(stderr, "%s case %d: certificate rejected (%s)\n", word, job, why);
    exit(2);
}
static uint64_t read_number(void) {
    uint64_t a = 0;
    for (int bits = 0; bits <= 56; bits += 7) {
        int c = getc(certificate);
        if (c == EOF)
            reject("truncated");
        a |= (uint64_t)(c & 127) << bits;
        if (c < 128)
            return a;
    }
    reject("oversized integer");
    return 0;
}
static int bounded(int high) {
    uint64_t a = read_number();
    if (a > (uint64_t)high)
        reject("index");
    return (int)a;
}
// Independent expansion. For AND one child has to fail, for OR both
// children must fail. A failure at an atom f is exactly -1-f >= 0.
static int alternatives(int id) {
    static int memo[ARENA];
    if (id == YES)
        return 0;
    if (id == NO || nodes[id].op == GE)
        return 1;
    if (memo[id])
        return memo[id] - 1;
    Node e = nodes[id];
    int a = alternatives(e.left), b = alternatives(e.right);
    int m = e.op == AND ? a + b : a * b;
    if (m > 256)
        reject("formula width");
    memo[id] = m + 1;
    return m;
}
static int failure(int id, int k, int n) {
    Node e = nodes[id];
    if (id == NO)
        return n;
    if (e.op == GE) {
        if (n >= MAX_ROWS || !row_ok(e.f))
            reject("constraint");
        for (int i = 0; i <= N; i++)
            rows[n].a[i] = -e.f.a[i] - (i == 0);
        if (!row_ok(rows[n]))
            reject("complement");
        return n + 1;
    }
    if (e.op == AND) {
        int m = alternatives(e.left);
        return k < m ? failure(e.left, k, n) : failure(e.right, k - m, n);
    }
    int b = alternatives(e.right);
    if (e.op != OR || !b)
        reject("invalid alternative");
    n = failure(e.left, k / b, n);
    return failure(e.right, k % b, n);
}
// Check a weighted sum using wider arithmetic than the stored rows.
// At most 13 terms, weights < 2^63, coefficients bounded by COEFF.
static void combination(int n, int round_down) {
    __int128 a[N + 1] = {0};
    uint64_t d = round_down ? read_number() : 1;
    if (!d)
        reject("zero divisor");
    int count = bounded(N + 1);
    if (!count)
        reject("empty sum");
    for (int i = 0; i < count; i++) {
        int r = bounded(n - 1);
        uint64_t m = read_number();
        if (!m)
            reject("zero weight");
        for (int j = 0; j <= N; j++)
            a[j] += (__int128)m * rows[r].a[j];
    }
    if (!round_down) {
        if (a[0] >= 0)
            reject("nonnegative constant");
        for (int j = 1; j <= N; j++)
            if (a[j])
                reject("uncancelled coefficient");
        contradictions++;
        return;
    }
    for (int j = 0; j <= N; j++) {
        __int128 rem = a[j] % d;
        if (j && rem)
            reject("nonintegral variable coefficient");
        __int128 b = a[j] / d - (rem < 0);
        if (b < -COEFF || b > COEFF)
            reject("cut range");
        rows[n].a[j] = (int)b;
    }
    roundings++;
}
static void verify_tree(int n, int depth) {
    if (n >= MAX_ROWS || depth >= MAX_LEVEL)
        reject("capacity");
    int op = bounded(2 + num_use);
    if (op < 2) {
        combination(n, op);
        if (op)
            verify_tree(n + 1, depth + 1);
    } else if (op == 2) {
        int var = bounded(N - 1), k = bounded(COEFF - 1);
        integer_splits++;
        rows[n] = (Form){{k}};
        rows[n].a[var + 1] = -1;
        verify_tree(n + 1, depth + 1);
        rows[n] = (Form){{-1 - k}};
        rows[n].a[var + 1] = 1;
        verify_tree(n + 1, depth + 1);
    } else {
        int region = root[use_ids[op - 3]];
        rule_nodes++;
        int m = alternatives(region);
        for (int i = 0; i < m; i++)
            verify_tree(failure(region, i, n), depth + 1);
    }
}
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    certificate = fopen(argv[1], "rb");
    if (!certificate)
        return 2;
    load_input();
    int total = integer(), closed = 0, witnesses = 0;
    assert(total >= 0);
    double start = clock_seconds();
    for (job = 0; job < total; job++) {
        int n = read_case();
        int result = fgetc(certificate);
        if (result == COVER) {
            verify_tree(n, 0);
            closed++;
        } else if (result == WITNESS) {
            Point p;
            if (fread(p.v, sizeof(int), N, certificate) != N || !is_witness(p, n))
                reject("bad witness");
            witnesses++;
        } else if (result != OPEN)
            reject("bad result");
    }
    if (fgetc(certificate) != EOF || ferror(certificate))
        reject("trailing data or read failure");
    fclose(certificate);
    printf("%s %d checked %d proofs %d witnesses %d open %.6fs %" PRIu64 " contradictions %" PRIu64
           " cuts %" PRIu64 " splits %" PRIu64 " rules\n",
           word, total, closed, witnesses, total - closed - witnesses, clock_seconds() - start,
           contradictions, roundings, integer_splits, rule_nodes);
    return closed == total ? 0 : 1;
}
