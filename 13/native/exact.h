// Integer branch and cut for twelve half lengths. All inequalities are
// affine forms >= 0. No numerical upper bound is added to the problem.
#include "problem.h"

typedef int64_t I;
typedef __int128 Wide;
#define CAP (INT64_C(1) << 39)
_Static_assert((N + 1) * CAP < INT64_MAX / COEFF, "tableau dot product");

/* A nonnegative basis consists of N active row slacks s_j. Column 0 is
 * the vertex. In this coordinate system,
 * d*h_i = a[i][0] + sum_j a[i][j+1]*s_j.
 * d is the absolute determinant of the basis. Pivoting by exchanging a
 * slack keeps this representation integral. */
typedef struct {
    I d, a[N][N + 1];
    int basis[N];
} Tableau;

static uint64_t visits, pivots, cuts, bisections, conflicts, branches;
static double until;
static Point solution;
static int split_policy, emphasis;
static int cut_budget = 24;
static int too_large;
static unsigned long long max_visits;
static FILE *stream;
static unsigned char *proof;
static size_t size, capacity;
static void emit(uint64_t u) {
    if (!stream)
        return;
    if (size + 12 > capacity) {
        capacity = capacity ? 2 * capacity : 65536;
        proof = realloc(proof, capacity);
        if (!proof)
            abort();
    }
    while (u >= 128) {
        proof[size++] = (unsigned char)(128 | (u & 127));
        u >>= 7;
    }
    proof[size++] = (unsigned char)u;
}
static void identity(Tableau *t) {
    *t = (Tableau){.d = 1};
    for (int i = 0; i < N; i++) {
        t->basis[i] = i;
        t->a[i][0] = (i ? t->a[i - 1][0] : 0) - domain[i].a[0];
        for (int j = 1; j <= i + 1; j++)
            t->a[i][j] = 1;
    }
}
static inline I value(const Tableau *t, Form f) {
    I v = t->d * f.a[0];
    for (int j = 0; j < N; j++)
        v += f.a[j + 1] * t->a[j][0];
    return v;
}
static void transform(const Tableau *t, Form f, I *v) {
    for (int j = 0; j <= N; j++)
        v[j] = 0;
    v[0] = t->d * f.a[0];
    for (int i = 0; i < N; i++)
        if (f.a[i + 1])
            for (int j = 0; j <= N; j++)
                v[j] += f.a[i + 1] * t->a[i][j];
}
// Among positive pivots use the minimum dual ratio for minimizing sum h_i.
// Ties and violated rows use the smallest original slack index.
static int column(const Tableau *t, const I *v) {
    int k = 0;
    I best = 0;
    for (int j = 1; j <= N; j++)
        if (v[j] > 0) {
            I cost = 0;
            for (int i = 0; i < N; i++)
                cost += t->a[i][j];
            if (emphasis)
                cost += 32 * t->a[emphasis - 1][j];
            Wide diff = (Wide)cost * v[k] - (Wide)best * v[j];
            if (!k || diff < 0 || (!diff && t->basis[j - 1] < t->basis[k - 1])) {
                best = cost;
                k = j;
            }
        }
    return k;
}
static int exchange(Tableau *t, const I *v, int k, int r) {
    I d = t->d, b = v[k];
    if (b > CAP)
        return 0;
    // For ordinary small pivots use exact 64-bit arithmetic. Large products
    // are formed in 128 bits. The determinant identity ensures divisibility.
    int small = b <= 1000000;
    for (int j = 0; j <= N; j++)
        if (v[j] < -1000000 || v[j] > 1000000)
            small = 0;
    for (int i = 0; i < N; i++) {
        I *a = t->a[i], c = a[k];
        if (!c && d == b)
            continue;
        for (int j = 0; j <= N; j++)
            if (j != k) {
                if (small) {
                    I p = (b * a[j] - c * v[j]) / d;
                    if (p < -CAP || p > CAP)
                        return 0;
                    a[j] = p;
                } else {
                    Wide p = ((Wide)b * a[j] - (Wide)c * v[j]) / d;
                    if (p < -CAP || p > CAP)
                        return 0;
                    a[j] = (I)p;
                }
            }
    }
    t->d = b;
    t->basis[k - 1] = r;
    return 1;
}
// X: nonnegative integer combination of input rows is a negative constant.
// No integrality assumption or division is needed to verify this step.
static void contradiction(const Tableau *t, int r, const I *v) {
    conflicts++;
    if (!stream)
        return;
    int n = 1;
    for (int j = 1; j <= N; j++)
        n += v[j] != 0;
    emit(0);
    emit(n);
    emit(r);
    emit(t->d);
    for (int j = 1; j <= N; j++)
        if (v[j]) {
            emit(t->basis[j - 1]);
            emit(-v[j]);
        }
}
static int feasible(Tableau *t, int nr, int from) {
    for (int it = 0; it < 512; it++) {
        int r = from;
        while (r < nr && value(t, rows[r]) >= 0)
            r++;
        if (r == nr)
            return 1;
        I v[N + 1];
        transform(t, rows[r], v);
        int k = column(t, v);
        if (!k) {
            contradiction(t, r, v);
            return 0;
        }
        if (!exchange(t, v, k, r)) {
            too_large++;
            return -1;
        }
        pivots++;
        from = 0;
    }
    return -1;
}

static I residue(I x, I d) {
    I a = x % d;
    return a < 0 ? a + d : a;
}
// If two nearly tight rows agree modulo two in their variable coefficients
// and have opposite constant parity, halving their sum removes this vertex.
static int halfcut(const Tableau *t, int n) {
    int key[MAX_ROWS], idx[MAX_ROWS], k = 0;
    I slack[MAX_ROWS];
    for (int i = 0; i < n; i++) {
        I v = value(t, rows[i]);
        if (v >= t->d)
            continue;
        int mask = 0;
        for (int j = 0; j <= N; j++)
            mask |= (rows[i].a[j] & 1) << j;
        for (int a = 0; a < k; a++)
            if ((key[a] ^ mask) == 1 && v + slack[a] < t->d) {
                Form f = add(rows[idx[a]], rows[i]);
                f.a[0]--;
                for (int j = 0; j <= N; j++)
                    f.a[j] /= 2;
                rows[n] = f;
                emit(1);
                emit(2);
                emit(2);
                emit(idx[a]);
                emit(1);
                emit(i);
                emit(1);
                cuts++;
                return 1;
            }
        idx[k] = i;
        key[k] = mask;
        slack[k++] = v;
    }
    return 0;
}
// For a fractional h_i, use nonnegative residues of either sign of its
// tableau row. The variable coefficients of the resulting sum are multiples
// of d. Divide by d and round its constant down. This is valid for integers.
static int rounded(const Tableau *t, int i, int sign, Form *dest) {
    I d = t->d, c[N + 1] = {0}, m[N];
    int terms = 0;
    for (int j = 0; j < N; j++) {
        m[j] = residue(sign * t->a[i][j + 1], d);
        if (!m[j])
            continue;
        terms++;
        for (int v = 0; v <= N; v++)
            c[v] += m[j] * rows[t->basis[j]].a[v];
    }
    for (int j = 0; j <= N; j++) {
        if (j && c[j] % d)
            abort();
        I a = c[j] / d - (c[j] % d < 0);
        if (a < -COEFF || a > COEFF)
            return 0;
        dest->a[j] = (int)a;
    }
    if (!terms || value(t, *dest) >= 0)
        return 0;
    emit(1);
    emit(d);
    emit(terms);
    for (int j = 0; j < N; j++)
        if (m[j]) {
            emit(t->basis[j]);
            emit(m[j]);
        }
    cuts++;
    return 1;
}

// An input region is a positive formula of inequalities. To be outside
// a region, at least one of its CNF clauses must fail. All the atoms in
// that clause must then fail simultaneously.
enum { MAX_CLAUSES = 256, WIDTH = 32 };
typedef struct {
    int n, ids[WIDTH];
} Clause;
typedef struct {
    int n;
    Clause c[MAX_CLAUSES];
} Cnf;
static Cnf covers[MAX_USE];
static int sizes[ARENA];
static int terms(int id) {
    if (id == YES)
        return 0;
    if (id == NO || nodes[id].op == GE)
        return 1;
    if (sizes[id])
        return sizes[id] - 1;
    int a = terms(nodes[id].left), b = terms(nodes[id].right);
    int n = nodes[id].op == AND ? a + b : a * b;
    assert(n <= MAX_CLAUSES);
    sizes[id] = n + 1;
    return n;
}
static void clause(int id, int k, Clause *c) {
    Node *e = &nodes[id];
    if (id == NO)
        return;
    if (e->op == GE) {
        assert(c->n < WIDTH);
        c->ids[c->n++] = id;
    } else if (e->op == AND) {
        int n = terms(e->left);
        if (k < n)
            clause(e->left, k, c);
        else
            clause(e->right, k - n, c);
    } else {
        int n = terms(e->right);
        assert(n > 0 && e->op == OR);
        clause(e->left, k / n, c);
        clause(e->right, k % n, c);
    }
}
static void compile(int k, int id) {
    Cnf *r = &covers[k];
    r->n = terms(id);
    for (int j = 0; j < r->n; j++) {
        r->c[j].n = 0;
        clause(id, j, &r->c[j]);
    }
}
static int choose_rule(Tableau *t, uint64_t choices) {
    int best = -1, n = INT_MAX;
    for (uint64_t a = choices; a; a &= a - 1) {
        int i = __builtin_ctzll(a);
        Cnf *r = &covers[i];
        if (r->n >= n)
            continue;
        int j;
        for (j = 0; j < r->n; j++) {
            Clause *c = &r->c[j];
            int k = 0;
            while (k < c->n && value(t, nodes[c->ids[k]].f) <= -t->d)
                k++;
            if (k == c->n)
                break;
        }
        if (j == r->n) {
            best = i;
            n = j;
        }
    }
    return best;
}
static Result search_tableau(Tableau *t, int n, int from, uint64_t choices, int level, int budget) {
    if (++visits > max_visits || level >= MAX_LEVEL || n + WIDTH >= MAX_ROWS ||
        (stream && size > 64u * 1024 * 1024) || (!(visits & 255) && clock_seconds() >= until))
        return OPEN;
    int sat = feasible(t, n, from);
    if (!sat)
        return COVER;
    if (sat < 0)
        return OPEN;
    int r = choose_rule(t, choices);
    if (r >= 0) {
        emit(3 + r);
        branches++;
        Cnf *rule = &covers[r];
        choices ^= UINT64_C(1) << r;
        for (int k = 0; k < rule->n; k++) {
            Clause *c = &rule->c[k];
            for (int j = 0; j < c->n; j++)
                rows[n + j] = opposite(nodes[c->ids[j]].f);
            Tableau child = *t;
            Result ans = search_tableau(&child, n + c->n, n, choices, level + 1, budget);
            if (ans != COVER)
                return ans;
        }
        return COVER;
    }
    int frac = -1;
    I d = t->d, best = 0;
    for (int i = 0; i < N; i++) {
        I v = residue(t->a[i][0], d);
        if (v > d - v)
            v = d - v;
        if (v && (frac < 0 || split_policy == 1 || (split_policy == 0 && v > best) ||
                  (split_policy == 2 && v < best))) {
            best = v;
            frac = i;
        }
    }
    if (frac < 0) {
        for (int i = 0; i < N; i++) {
            I h = t->a[i][0] / d;
            if (h < 1 || h > INT_MAX)
                return OPEN;
            solution.v[i] = (int)h;
        }
        assert(is_witness(solution, n));
        return WITNESS;
    }
    if (budget > 0) {
        int sign = residue(t->a[frac][0], d) * 2 > d ? -1 : 1;
        if (halfcut(t, n) || rounded(t, frac, sign, &rows[n]) || rounded(t, frac, -sign, &rows[n]))
            return search_tableau(t, n + 1, n, choices, level + 1, budget - 1);
    }
    I h = t->a[frac][0] / d;
    if (h < 1 || h >= COEFF)
        return OPEN;
    emit(2);
    emit(frac);
    emit(h);
    bisections++;
    rows[n] = sub(num((int)h), half[frac]);
    Tableau left = *t;
    Result ans = search_tableau(&left, n + 1, n, choices, level + 1, budget);
    if (ans != COVER)
        return ans;
    rows[n] = opposite(rows[n]);
    return search_tableau(t, n + 1, n, choices, level + 1, budget);
}

static Result decide(int n, double seconds, uint64_t effort) {
    until = clock_seconds() + seconds;
    max_visits = visits + effort;
    size = 0;
    for (int i = 0; i < num_use; i++)
        compile(i, root[use_ids[i]]);
    // On thin, unbounded cells, repeated cuts can move along a ray.
    // Try integer splits earlier before abandoning the same exact query.
    int budgets[] = {cut_budget, 24, 4, 0, 10, 32, 1, 48, 4, 0, 24, 24};
    int nb = sizeof budgets / sizeof *budgets;
    for (int j = 0; j < nb + 4 * N; j++) {
        if (j && (visits >= max_visits || clock_seconds() >= until))
            break;
        size = 0;
        // The largest fractional index often breaks a chain of growing
        // lower bounds that defeat the most-fractional heuristic.
        // Also try the least fractional and the first fractional coordinate.
        // For a stubborn cell vary the positive objective of the simplex.
        split_policy = j >= nb ? (j - nb) % 4 : j >= 10 ? j - 8 : j == 1 || j >= 8;
        emphasis = j >= nb ? 1 + (j - nb) / 4 : 0;
        Tableau t;
        identity(&t);
        Result ans =
            search_tableau(&t, n, N, (UINT64_C(1) << num_use) - 1, 0, j < nb ? budgets[j] : 24);
        if (ans != OPEN)
            return ans;
    }
    return OPEN;
}
