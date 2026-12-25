#pragma once
#include "region.h"
// Numeric input. The verified supply exclusions are fixed at build time.
static char word[N + 1];
static int initial;
static int integer(void) {
    char token[32], *end;
    if (scanf("%31s", token) != 1 || strlen(token) >= 31)
        exit(2);
    long v = strtol(token, &end, 10);
    if (*end || v < INT32_MIN || v > INT32_MAX)
        exit(2);
    return (int)v;
}
static void getlist(int *a, int n) {
    for (int i = 0; i < n; i++)
        a[i] = integer();
}
static void load_input(void) {
    char token[16];
    if (scanf("%15s", token) != 1 || strlen(token) != N || strspn(token, "01") != N)
        exit(2);
    memcpy(word, token, N + 1);
    for (int i = 0; i < N; i++)
        parity[i] = word[i] - '0';
    init_forms();
    initial = nrules = integer();
    assert(nrules >= 0 && nrules <= MAX_RULES);
    for (int i = 0; i < nrules; i++) {
        int kind = integer();
        assert(kind >= NORMAL && kind <= FIXED);
        if (kind >= TWOS && kind <= PREFIX)
            root[i] = special(kind);
        else {
            Recipe r = {0};
            r.outer = integer();
            r.core = integer();
            r.n = integer();
            assert(r.n >= 1 && r.n <= MAX_TAILS);
            assert(!((r.outer | r.core) & ~ALL) && !(r.outer & r.core));
            assert(count(r.outer) >= 4 && count(r.outer) <= MAX_OUTER && count(r.core) >= 1 &&
                   count(r.core) <= MAX_CORE);
            getlist(r.ids, r.n);
            int seen = r.outer | r.core;
            for (int j = 0; j < r.n; j++) {
                int t = r.ids[j];
                assert(t >= 0 && t < N && !(seen & (1 << t)));
                seen |= 1 << t;
            }
            assert(seen == ALL);
            if (kind==TWOPART||kind==FIXED){
                assert(2<=r.n && r.n<=4);
                getlist(r.perm,r.n+1);
                getlist(r.high,r.n);
                unsigned sig=0;
                for(int j=0;j<=r.n;j++){
                    int i=r.perm[j];
                    assert(i>=0&&i<=r.n);
                    sig|=1u<<i;
                    if(j<r.n)assert(r.high[j]==0||r.high[j]==1);
                }
                assert(count(sig)==r.n+1);
                if(kind==FIXED){
                    r.ranks[0]=integer();
                    assert(1<=r.ranks[0] && r.ranks[0]<=10000);
                }
            } else if (kind == NORMAL) {
                getlist(r.ranks, r.n);
                getlist(r.perm, r.n);
                getlist(r.high, r.n);
                int ranks = 0, perm = 0;
                for (int j = 0; j < r.n; j++) {
                    int u = r.ranks[j], p = r.perm[j], b = r.high[j];
                    assert(u >= -1 && u < r.n && p >= 0 && p < r.n && (b == 0 || b == 1));
                    if (u >= 0) {
                        assert(!(ranks & (1 << u)));
                        ranks |= 1 << u;
                    }
                    perm |= 1 << p;
                }
                assert((ranks & (ranks + 1)) == 0 && count(perm) == r.n);
            } else
                assert(r.n == 2 && r.ids[0] < r.ids[1]);
            root[i] = region(&r, kind);
        }
    }
}
