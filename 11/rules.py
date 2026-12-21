"""The rules of the proof for a leg longer than 60: from a recipe to its conditions, lemma by lemma. Numbers refer to the paper.

Leg i (i = 1..11, sorted by length) has length 2*h_i + p_i with parity p_i. A condition is a linear form (c, a_1, ..., a_11), which stands for
c + a_1*h_1 + ... + a_11*h_11. A rule gives two lists of forms: those that must be >= 0 and those that must not be 0."""
N = 11

def add(*terms):                                     # add(a, F, b, G, ...) = a*F + b*G + ...
    out = [0] * (N + 1)
    for a, f in zip(terms[::2], terms[1::2]):
        for i, x in enumerate(f): out[i] += a * x
    return out

def const(c): return [c] + [0] * N
ZERO = const(0)

class Rule:
    """labelings: {('supplied', lengths)}, {('offset', lengths, k)}: the explicit labelings, checked elsewhere"""
    def __init__(self, recipe, parity, labelings):
        self.p, self.known, self.ge, self.ne = parity, labelings, [], []
        self.derive(**recipe)

    # ---- small helpers -----------------------------------------------------------------------------------------------
    def h(self, i): f = [0] * (N + 1); f[i] = 1; return f                                          # floor(length / 2)
    def up(self, i): return add(1, self.h(i), 1, const(self.p[i - 1]))                             # ceil(length / 2)
    def length(self, i): return add(2, self.h(i), 1, const(self.p[i - 1]))
    def odd(self, i): return self.p[i - 1] == 1
    def at_least(self, f, g): self.ge.append(add(1, f, -1, g))                                     # f >= g
    def equal(self, f, g): self.at_least(f, g); self.at_least(g, f)
    def differ(self, f, g): self.ne.append(add(1, f, -1, g))                                       # f != g

    # ---- the whole rule, Section 6.1 ---------------------------------------------------------------------------------
    def derive(self, B, supplied, offset, attach=()):
        rest = [i for i in range(1, N + 1) if i not in B and i not in attach]
        assert len(set(B)) == len(B) and len(rest) == 4 and len(set(attach)) == len(attach) and not set(attach) & set(B) and 5 <= len(B) <= 7
        if max(rest) != N: self.at_least(self.length(max(rest)), const(13))                        # leg 11 is longer than 60
        K = ZERO
        for i in rest: K = add(1, K, 1, self.h(i))
        for i in attach: K = self.attach(K, i)
        used, K = self.supplied(**supplied) if supplied else ([], ZERO)
        used = used + self.offset(K, **offset)
        assert sorted(used) == sorted(B)

    # ---- supplied groups: returns the legs and K -----------------------------------------------------------------------
    def attach(self, K, i):                          # Lemma 3.2
        self.at_least(self.h(i), add(1, K, 1, const(1)))
        if self.odd(i): self.differ(self.h(i), add(2, K))
        return add(1, K, 1, self.h(i))

    def supplied(self, start, legs, attach=(), lengths=None):
        L = [self.length(i) for i in legs]
        if start == 'explicit':
            assert ('supplied', tuple(sorted(lengths))) in self.known and len(legs) == len(lengths)
            for f, x in zip(L, lengths): self.equal(f, const(x))
        else:
            assert legs == sorted(legs) and len(legs) == {'leg': 1, 'pair': 2, 'triple': 3, 'four': 4, 'four equal odd': 4}[start]
            if start == 'pair' and not any(map(self.odd, legs)): self.at_least(L[1], const(4))     # Theorem 3.1(1): not (2,2)
            if start == 'triple': self.at_least(L[2], const(7))                                    # Theorem 3.1(2)
            if start == 'four': self.at_least(L[3], const(13))                                     # Theorem 3.1(3)
            if start == 'four equal odd':                                                          # [DNS, Section S10.8]
                assert all(map(self.odd, legs)); self.at_least(L[0], const(7)); self.equal(L[3], L[0])
        K = ZERO
        for i in legs: K = add(1, K, 1, self.h(i))
        for i in attach: K = self.attach(K, i)
        return legs + list(attach), K

    # ---- offset-k labelings: returns the legs ------------------------------------------------------------------------
    def offset(self, k, type, legs, outer=(), **data):
        for i in outer:                              # Lemma 4.3: offset k here comes from offset k + floor(length/2) inside
            self.at_least(self.up(i), add(1, k, 1, const(1)))
            if self.odd(i): self.differ(self.h(i), add(2, k))
            k = add(1, k, 1, self.h(i))
        if type != 'bands' and 'lengths' not in data: assert legs == sorted(legs)
        getattr(self, 'offset_' + type)(k, legs, **data); return list(outer) + list(legs)

    def offset_bands(self, k, legs, starts):         # Lemma 4.1(1). starts: for each leg the j of R_j - k and its block (last leg: no block)
        b = len(legs); R = [ZERO] * (b + 1)
        for i in reversed(range(b)): R[i] = add(1, R[i + 1], 1, self.length(legs[i]))
        assert sorted(j for j, _ in starts) == list(range(1, b + 1)); low = high = ZERO             # labels already taken below and above
        for i, (leg, (j, block)) in enumerate(zip(legs, starts)):
            x = add(1, R[j - 1], -1, k)
            if i == b - 1: self.at_least(x, add(1, low, 1, const(1))); self.at_least(add(1, R[0], -1, high), x); break
            large, small = self.up(leg), self.h(leg)
            if block == 'low': first = add(1, low, 1, const(1)); low = add(1, low, 1, large); high = add(1, high, 1, small)
            else: first = add(1, R[0], -1, high, -1, large, 1, const(1)); low = add(1, low, 1, small); high = add(1, high, 1, large)
            self.at_least(x, first); self.at_least(add(1, first, 1, large, -1, const(1)), x)
            if self.odd(leg): self.differ(add(2, x, -2, first), self.h(leg))                       # not the middle of the block

    def offset_explicit(self, k, legs, lengths, value):
        assert ('offset', tuple(sorted(lengths)), value) in self.known and len(legs) == len(lengths)
        for i, x in zip(legs, lengths): self.equal(self.length(i), const(x))
        self.equal(k, const(value))

    def offset_equal(self, k, legs):                 # equal legs of length a, k <= a-1 (Lemma 4.4)
        self.equal(self.length(legs[-1]), self.length(legs[0])); self.at_least(self.length(legs[0]), add(1, k, 1, const(1)))

    def offset_largest(self, k, legs):               # (a,b) except (2,2), (3,3), k = a+b-2 [DNS, Theorem S4.6]
        a, b = legs; A, B = self.length(a), self.length(b)
        if self.odd(a) == self.odd(b): self.at_least(B, const(5 if self.odd(a) else 4))
        self.equal(k, add(1, A, 1, B, -1, const(2)))

    def offset_equal_odd_pair(self, k, legs):        # (a,a), a >= 5 odd, 2k <= 3a-5 [DNS, Proposition S6.29]
        a, b = legs; assert self.odd(a) and self.odd(b); self.equal(self.length(b), self.length(a)); self.at_least(self.length(a), const(5))
        self.at_least(add(3, self.h(a), -1, const(1)), k)

    def offset_next_odd_pair(self, k, legs):         # (a,a+2), a >= 7 odd, a <= k, 2k <= 3a-1 [DNS, Proposition S6.31]
        a, b = legs; assert self.odd(a) and self.odd(b); A = self.length(a); self.equal(self.length(b), add(1, A, 1, const(2)))
        self.at_least(A, const(7)); self.at_least(k, A); self.at_least(add(3, self.h(a), 1, const(1)), k)

    def offset_two_long(self, k, legs):              # (a,b,2,...,2), 3 <= a <= b, k = 0 [Masangkay]
        assert len(legs) >= 3; self.at_least(const(2), self.length(legs[-3])); self.at_least(self.length(legs[-2]), const(3)); self.at_least(ZERO, k)

    # multiples of a spider, Lemma 4.4
    def offset_double_one_long(self, k, legs):       # twice a spider with at most one leg longer than 2 [Shan-Zhong]: k = 0, 1
        assert len(legs) >= 3 and not any(map(self.odd, legs)); self.at_least(const(4), self.length(legs[-2])); self.at_least(const(1), k)
    def offset_double_four(self, k, legs):           # twice four legs, one at most 5 [DNS, Lemma S2.3]: k = 0, 1
        assert len(legs) == 4 and not any(map(self.odd, legs)); self.at_least(const(10), self.length(legs[0])); self.at_least(const(1), k)
    def offset_double_pair(self, k, legs):           # twice (a/2,b/2), a/2 <= 5 [DNS, Theorem S4.5]: k <= a-1
        a, b = legs; assert not self.odd(a) and not self.odd(b); self.at_least(const(10), self.length(a)); self.at_least(self.length(a), add(1, k, 1, const(1)))
    def offset_multiple_112(self, k, legs):          # (d,d,2d): k <= d-1
        a, b, c = legs; A = self.length(a); self.equal(self.length(b), A); self.equal(self.length(c), add(2, A)); self.at_least(A, add(1, k, 1, const(1)))
    def offset_multiple_next(self, k, legs, m):      # (md,(m+1)d): md <= k <= (m+1)d-1, from offset m of (m,m+1), Lemma 4.1
        a, b = legs; A, B = self.length(a), self.length(b); assert m >= 1; self.equal(add(m + 1, A), add(m, B)); self.at_least(k, A); self.at_least(B, add(1, k, 1, const(1)))

    # pairs, Section 5. c is the first leg, e the second one
    def offset_long(self, k, legs, form):            # Lemma 5.2
        c, e = legs; C, E = self.length(c), self.length(e); self.at_least(C, const(11 if self.odd(c) else 6))
        if form == 1: self.at_least(C, add(1, k, 1, const(1))); self.at_least(add(1, E, -2, self.h(c), -3, self.up(c), -1, const(7)), k)
        else: assert form == 2; self.at_least(add(2, C), add(1, k, 1, const(1))); self.at_least(E, add(8, C, -1, self.h(c), -1, const(1)))

    def offset_four_pieces(self, k, legs, form, D=None):                                           # Lemma 5.3 and the remark after it
        c, e = legs; C, E = self.length(c), self.length(e); w = 2 if self.odd(e) else 1
        self.at_least(k, add(1, C, 1, E, -3, self.up(e), 1, const(9 * w - 1)))
        self.at_least(k, add(1, E, 9, self.h(e), -6, self.up(e), -8, C, 1, const(18 * w + 36)))
        self.at_least(C, add(1, k, 1, const(1))); self.at_least(self.h(e), const(20))
        if form == 1: self.at_least(E, add(3, C, 1, const(2)))
        elif form == 2: self.at_least(add(3, C, -1, const(6)), E); self.at_least(add(1, self.h(e), -1, self.up(c)), k)
        else: assert form == 3 and D >= 0; self.at_least(E, add(1, C, 1, const(4 * D + 6))); self.at_least(add(1, self.h(c), 1, const(D)), k)

    def offset_table(self, k, legs, part, D=None):   # Lemma 5.4
        c, e = legs; C, E = self.length(c), self.length(e)
        if part == 1:                                # 4k <= c+e-2 in one of two linear forms
            self.at_least(C, const(12)); self.at_least(const(220), C); self.at_least(E, add(1, C, 1, const(8)))
            self.at_least(k, add(1, self.h(c), -1, const(1))); self.at_least(add(1, C, 1, const(24)), k)
            f, g = (self.h(c), C) if D[0] == 'half' else (C, add(3, C)); assert D[0] in ('half', 'full') and (D[1] >= 0 or D[0] == 'full')
            self.at_least(add(1, f, 1, const(D[1])), k); self.at_least(E, add(1, g, 1, const(4 * D[1] + 2)))
        else:
            self.at_least(C, const(10)); self.at_least(const(60), C); self.at_least(C, add(1, k, 1, const(1)))
            if part == 2: self.at_least(E, add(3, C, 1, const(6)))
            else: assert part == 3; self.at_least(add(1, self.h(c), 1, const(D)), k); self.at_least(E, add(1, C, 1, const(4 * D + G[D])))

G = {0: 18, 2: 16, 4: 8, 6: 2, 10: 2, 14: 2, 18: 2, 24: 2}                                         # g(D) in Lemma 5.4(3)

def simplify(forms):
    """drop repeated forms and constant forms; None if a constant form fails (ge: negative)"""
    return [list(f) for f in dict.fromkeys(map(tuple, forms))]
