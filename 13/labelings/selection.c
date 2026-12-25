// Choose nine of twelve. Try sufficient constructions and keep every failure.
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "bank.h"
#ifdef NDEBUG
#error "Verification requires assertions"
#endif
enum { MAX_B = 24, MAX_K = 10, STEPS = 8192 };
static int k, bound;
static unsigned choose[MAX_B + 14][14];
static uint8_t four[13][13][13][13];
static int masks[5][256], counts[5];
static int supplied(const int a[], int n) {
    if (n == 4)
        return a[3] >= 13 || four[a[0]][a[1]][a[2]][a[3]];
    if (n == 3 && a[2] <= 6) {
        switch (100 * a[0] + 10 * a[1] + a[2]) {
        case 222:
        case 223:
        case 224:
        case 226:
        case 233:
        case 244:
        case 333:
        case 344:
        case 444:
        case 445:
        case 446:
            return 0;
        }
    }
    return n != 2 || a[1] > 2;
}
typedef struct {
    int n, cut, total, arm[MAX_K], rem[MAX_K], early, extra;
} Test;
static int place(const Test *z, int i, int lo, int hi, unsigned mask) {
    int ranked = z->early == i || z->extra == i, w = z->arm[i] - ranked;
    for (unsigned b = mask; b; b &= b - 1) {
        int j = __builtin_ctz(b);
        int x = ranked ? z->total + z->rem[0] + 1 + (i == z->extra) - z->rem[j] : z->rem[j];
        if (x < lo || x > hi)
            continue;
        if (i + 1 == z->n)
            return 1;
        int t = x - lo;
        if (2 * t < w && (t == 0 || w != 4 * t + 1) &&
            place(z, i + 1, lo + (w + 1) / 2, hi - w / 2, mask ^ (1u << j)))
            return 1;
        t = hi - x;
        if (2 * t < w && (t == 0 || w != 4 * t + 1) &&
            place(z, i + 1, lo + w / 2, hi - (w + 1) / 2, mask ^ (1u << j)))
            return 1;
    }
    return 0;
}
static int next_order(int *a, int n) {
    int i = n - 2, j = n - 1;
    while (i >= 0 && a[i] >= a[i + 1])
        --i;
    if (i < 0)
        return 0;
    while (a[j] <= a[i])
        --j;
    int x = a[i];
    a[i] = a[j];
    a[j] = x;
    for (++i, j = n - 1; i < j; ++i, --j) {
        x = a[i];
        a[i] = a[j];
        a[j] = x;
    }
    return 1;
}
static int attempt(Test *z, int *budget, int cap) {
    int n = z->n;
    do {
        if (z->arm[n - 1] <= z->cut)
            continue;
        for (int e = -1; e < n; ++e)
            for (int f = -1; f < (e < 0 ? 0 : n); ++f) {
                if (f == e && e >= 0)
                    continue;
                z->early = e;
                z->extra = f;
                int v = 0;
                for (int i = n - 1; i >= 0; --i)
                    z->rem[i] = (v += z->arm[i] - (e == i || f == i));
                if (place(z, 0, z->cut + 1, z->cut + v, (1u << n) - 1))
                    return 1;
                --*budget;
                if (!--cap || !*budget)
                    return 0;
            }
    } while (next_order(z->arm, n));
    return 0;
}
static int hub_zero(const int *x, int budget, int cap) {
    if (x[k - 1] <= 12)
        return 1; // independently checked in check_short.c
    for (int n = 4; n > 0; --n)
        for (int j = 0; j < counts[n]; ++j) {
            unsigned mask = masks[n][j];
            int a[4], t = 0, dup = 0;
            Test z = {0};
            for (unsigned b = mask; b; b &= b - 1) {
                int i = __builtin_ctz(b);
                if (i && x[i] == x[i - 1] && !(mask & (1u << (i - 1)))) {
                    dup = 1;
                    break;
                }
                a[t++] = x[i];
                z.cut += x[i] / 2;
                z.total += x[i];
            }
            if (dup || z.cut >= x[k - 1] || !supplied(a, n))
                continue;
            for (int i = 0; i < k; ++i)
                if (!(mask & (1u << i)))
                    z.arm[z.n++] = x[i];
            if (z.arm[z.n - 1] <= z.cut)
                continue;
            if (attempt(&z, &budget, cap))
                return 1;
            if (!budget)
                return 0;
        }
    return 0;
}
// Sorted arms in [2,B] correspond to subsets with entries x_i-2+i.
// Rank by the largest entry, recursively breaking ties on the prefix.
static unsigned rank_list(const int *x, int n) {
    unsigned r = 0;
    for (int i = 0; i < n; ++i)
        r += choose[x[i] - 2 + i][i + 1];
    return r;
}
static void unrank(unsigned r, int *x, int n) {
    int v = bound - 2 + n;
    for (int i = n - 1; i >= 0; --i) {
        do {
            --v;
        } while (choose[v][i + 1] > r);
        x[i] = v - i + 2;
        r -= choose[v][i + 1];
    }
    assert(!r);
}
// A sorted list avoids every good k-sublist exactly when all its
// one-entry deletions do. The deletion of the new last entry is known.
static int avoids(const int *x, int n, const uint8_t *bad) {
    unsigned prefix = 0, r = 0;
    for (int i = 1; i <= n; ++i)
        r += choose[x[i] - 2 + i - 1][i];
    for (int i = 0; i < n; ++i) {
        if (x[i] != x[i + 1] && !bad[prefix + r])
            return 0;
        prefix += choose[x[i] - 2 + i][i + 1];
        r -= choose[x[i + 1] - 2 + i][i + 1];
    }
    return 1;
}
// Try a larger search budget only on k-sublists in a surviving (k+3)-list.
static int refine(const int *x) {
    for (int a = k + 2; a >= 2; --a)
        for (int b = a - 1; b >= 1; --b)
            for (int c = b - 1; c >= 0; --c) {
                int y[MAX_K], t = 0;
                for (int i = 0; i < k + 3; ++i)
                    if (i != a && i != b && i != c)
                        y[t++] = x[i];
                assert(t == k);
                if (hub_zero(y, 100000, 12000))
                    return 1;
            }
    return 0;
}
static void check(void) {
    memset(counts, 0, sizeof counts);
    for (unsigned m = 1; m < (1u << k); ++m) {
        int n = __builtin_popcount(m);
        if (n <= 4) {
            assert(counts[n] < 256);
            masks[n][counts[n]++] = m;
        }
    }
    unsigned size = choose[bound - 2 + k][k], count = 0;
    uint8_t *bad = calloc(size, 1);
    assert(bad);
#pragma omp parallel for reduction(+ : count) schedule(dynamic, 256)
    for (unsigned i = 0; i < size; ++i) {
        int x[MAX_K + 3];
        unrank(i, x, k);
        assert(rank_list(x, k) == i);
        if (!hub_zero(x, STEPS, 1024)) {
            bad[i] = 1;
            count++;
        }
    }
    fprintf(stderr, "%d of %u unresolved %u\n", k, size, count);
    for (int n = k; n < k + 3; ++n) {
        unsigned next_size = choose[bound - 2 + n + 1][n + 1];
        uint8_t *next = calloc(next_size, 1);
        assert(next);
        count = 0;
#pragma omp parallel for reduction(+ : count) schedule(dynamic, 2048)
        for (unsigned i = 0; i < size; ++i)
            if (bad[i]) {
                int x[MAX_K + 3];
                unrank(i, x, n);
                for (x[n] = x[n - 1]; x[n] <= bound; ++x[n])
                    if (avoids(x, n, bad)) {
                        next[rank_list(x, n + 1)] = 1;
                        count++;
                    }
            }
        free(bad);
        bad = next;
        size = next_size;
        fprintf(stderr, "%d of %u unresolved %u\n", n + 1, size, count);
    }
    count = 0;
#pragma omp parallel for reduction(+ : count) schedule(dynamic, 16384)
    for (unsigned i = 0; i < size; ++i)
        if (bad[i]) {
            int x[MAX_K + 3];
            unrank(i, x, k + 3);
            if (refine(x))
                bad[i] = 0;
            else
                ++count;
        }
    fprintf(stderr, "%d after refinement %u\n", k + 3, count);
    for (unsigned i = 0; i < size; ++i)
        if (bad[i]) {
            int x[MAX_K + 3];
            unrank(i, x, k + 3);
            for (int j = 0; j < k + 3; ++j)
                printf("%d%c", x[j], j == k + 2 ? '\n' : ' ');
        }
    free(bad);
}
int main(int argc, char **argv) {
    assert(argc == 2);
    bound = atoi(argv[1]);
    assert(bound >= 13 && bound <= MAX_B);
    memset(four, 1, sizeof four);
    for (int i = 0; i < nmiss; ++i) {
        const int *r = missing[i];
        four[r[0]][r[1]][r[2]][r[3]] = 0;
    }
    for (int i = 0; i <= bound + 11; ++i) {
        choose[i][0] = 1;
        for (int j = 1; j <= i && j <= 13; ++j)
            choose[i][j] = choose[i - 1][j] + choose[i - 1][j - 1];
    }
    k = 9;
    check();
}
