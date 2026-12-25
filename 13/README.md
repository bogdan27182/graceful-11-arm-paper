# Thirteen legs

Computer part for thirteen legs of *Graceful labelings of spiders with twelve or thirteen legs* by Bogdan Dumitru and Mihai Nacu.

The directory contains the finite input, all five-leg families, all four selection proofs for unbounded lengths in Table 2, the index of the 8,192 thirteen-leg parity vectors, one complete thirteen-leg history, and a separate example of a shared region. The remaining 8,191 histories are separate. A row of the index reports an earlier verification. It cannot certify the arithmetic of that history on its own.

Keep the adjacent `12` directory. Its supplied quadruples, short five-leg labelings, eight-leg labelings and affine arithmetic are shared. Use Python 3.11 or later with assertions enabled, GNU make, GCC with AVX2, POPCNT and 128-bit integer support, and the zstd command. The finite selection program also uses OpenMP. All commands below run offline from this directory. They read saved data and do not start a search for new rules.

## A first check

```sh
sha256sum --quiet -c SHA256SUMS
python3 check.py index
bash check_finite.sh --short
python3 five/check.py
python3 test_reader.py
python3 check.py cover
```

The index check requires all binary words of length 13 in order, zero pending nodes and agreement with the ordered history digest. There are 143,078,400 initial leaves and 544,062 continuations. The total is 390,551,642 recorded leaves. Regions can overlap. The original host names are omitted from this copy of the index.

The short checks verify 43,758 eight-leg lists, 92,378 nine-leg lists and 512 shortest prefixes. The five-leg check verifies 101,379 families, 402,436 terminal lists and 4,258 infinite ranges. The tests include one arithmetic example for each row of Table 2, one common proof for 29 branches from Table 4 and rejection of an incomplete tree, a changed inequality and an invalid row index.

The last command checks the complete history of `1100001000011` from its initial 5,145 verified leaves through twelve continuations. It checks the hash chain, derives the formulas again and checks the arithmetic proofs. Expect 13,181 verified leaves and zero open branches. It assumes the mathematical inputs of the manuscript and the selection and supply lemmas below.

## Finite and selection proofs

```sh
bash check_finite.sh
python3 five/replay.py
python3 check.py selection --structure
python3 check.py selection
```

The first command includes the longer nine-out-of-twelve enumeration of Section 4 with one thread by default. It checks 20,160,075 sorted nine-term lists through 24 and extends the misses by deletion. The counts are 107,991, 7,092, 163 and 4. Each of the four survivors contains a directly labeled nine. The twelve-leg complement of 439 direct labelings and other shared inputs are checked by `../12/check_finite.sh`.

For Theorem B, `five/check.py` traces the local parts in `five/grid.json.gz`, checks all permitted repetitions and verifies the reduction to terminal lists. The additional program `five/replay.py` constructs two actual labeled trees from each family. This tests the construction separately. The coverage argument uses `five/check.py`.

The two selection commands use the same compressed JSON lines. The first checks the dimensions, padding, root rows, inner and outer index sets and complete subdivisions. The second additionally checks the formulas and the arithmetic at every leaf. The full arithmetic check is much longer. To select a single case, run for example `python3 check.py selection 0000000000 --choose 9 10`.

| Choose | From | Largest / smallest at most | Parities | Verified leaves in the original run |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 8 | 2 | 256 | 1,775 |
| 8 | 9 | 3 | 512 | 26,886 |
| 9 | 9 | 2 | 512 | 24,193 |
| 9 | 10 | 3 | 1,024 | 613,106 |

In each file the pattern gives the parities of the original positions. The reader appends zero bits to length 13 and independently reconstructs the extra inequalities. Every appended position must be in the supplied outer group. For the two rows selecting eight, first check Theorem B. For each row selecting all but one, first check the row selecting the same number without omission.

## Correspondence with the paper

The formulas are reconstructed in `formulas.py` and compared with the C expressions from `native/region.h` and `native/projected.h`. Indices in the data start at zero. The first three lists of an ordinary rule are the outer group, the inner supplied group and the ordered remaining legs.

| Input | Justification |
| --- | --- |
| Three further lists giving the ranks, permutation and ends | Lemma 3.2 |
| `split` with or without a specified half width | Lemmas 3.5 and 3.6 |
| `pair`, `pieces` | Section 3.2 and the cited pair lemmas |
| Supply tests including a fifth or sixth leg | Theorem B, Lemma 5.1 and Section 6.1 |
| `twos`, `double`, `prefix` | Section 6.2 |
| `nine2`, `ten3`, `windows89` | Proposition 7.3 and Corollary 7.4 |
| Leaf contradictions and integer cuts | Lemma 7.2 and Section 8.1 |
| Continuations and common initial inequalities | Section 8.3 |

The native executables with suffix 5 use the general five-leg theorem. The other versions require the four shortest lengths to be at most twelve for the direct fifth-leg test. Both permit the independent extension from a supplied quadruple. The C certificate reader checks the arithmetic without the simplex implementation. Temporary arithmetic proofs are removed after the check.

## Other original histories

With an original record tree containing `pass02/results` and `pass02/rolling13`, the same reader accepts an individual word or the full index.

```sh
python3 check.py cover 0111111011101 --records "$RECORDS"
python3 check.py cover all --records "$RECORDS"
```

The second command is a large calculation. Adding `--structure` checks the paths, final digest and counts while omitting formula and arithmetic replay. A shared proof may drop constraints only after comparing the prefix with every affected branch. To remove the locally compiled programs run `make -C native clean`.
