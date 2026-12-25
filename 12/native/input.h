// Read the numeric output of check.py.
static char word[N + 1];
static int initial;
static int integer(void) {
    int v;
    if (scanf("%d", &v) != 1)
        abort();
    return v;
}
static void getlist(int *a, int n) {
    for (int i = 0; i < n; i++)
        a[i] = integer();
}
static void load_input(void) {
    if (scanf("%12[01]", word) != 1 || strlen(word) != N)
        abort();
    for (int i = 0; i < N; i++)
        parity[i] = word[i] - '0';
    nmiss = integer();
    assert(nmiss >= 0 && nmiss <= 128);
    for (int i = 0; i < nmiss; i++) {
        getlist(missing[i], 4);
        for (int j = 0; j < 4; j++)
            assert(missing[i][j] >= 2 && missing[i][j] <= 12);
    }
    init_forms();
    initial = nrules = integer();
    assert(nrules > 0 && nrules < MAX_RULES);
    for (int i = 0; i < nrules; i++) {
        int kind = integer();
        assert(kind >= NORMAL && kind <= WORD8);
        if (kind == WORD8) {
            int mask = integer();
            assert((mask & ~ALL) == 0 && count(mask) == 8);
            int a = at_least(last(ALL ^ mask), 13);
            for (; mask; mask &= mask - 1) {
                int x = integer();
                assert(x >= 2 && x <= 100000);
                a = land(a, equal(inc(length[first(mask)], -x)));
            }
            root[i] = a;
        } else if (kind >= SEVEN)
            root[i] = special(kind);
        else {
            Recipe r = {0};
            r.outer = integer();
            r.core = integer();
            r.n = integer();
            assert(r.n >= 1 && r.n <= 7);
            assert(!((r.outer | r.core) & ~ALL) && !(r.outer & r.core));
            assert(count(r.outer) >= 4 && count(r.outer) <= 6 && count(r.core) >= 1 &&
                   count(r.core) <= 7);
            getlist(r.ids, r.n);
            int seen = r.outer | r.core;
            for (int j = 0; j < r.n; j++) {
                int t = r.ids[j];
                assert(t >= 0 && t < N && !(seen & (1 << t)));
                seen |= 1 << t;
            }
            assert(seen == ALL);
            if (kind == NORMAL) {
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
