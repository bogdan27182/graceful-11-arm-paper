# Twelve legs

Computer part for twelve legs in *Graceful labelings of spiders with twelve or thirteen legs*
by Bogdan Dumitru and Mihai Nacu. The case of at most eleven legs of length
at least two uses the [earlier result](../11/).

## Checking the data

Run these commands from this directory. Use Python 3.11 or later with
assertions enabled. The native checker needs GNU make, GCC and an x86-64
processor with AVX2 and POPCNT. The finite check needs G++ with C++20 and OpenMP.

```sh
sha256sum --quiet -c SHA256SUMS
python3 check.py rules
python3 check.py cover 000000000001
bash check_finite.sh
```

The first two commands check the files, the presence of all 4,096 patterns,
the form and number of the recipes and the completeness of the three
included trees. The third command checks the arithmetic for one whole
pattern. It should report 579 formulas, 2,381 verified leaves and zero open
cases. With no pattern specified, `cover` runs all three examples.

## Finite cases

Write the lengths in increasing order, allowing equality. Suppose all twelve
are at least two. A supplied group has a graceful labeling with hub label
zero in which every edge crosses the same cut. We can glue it to a group
with a graceful labeling with hub label zero.

* If the longest leg has length at most 12, the table supplies 926
  quadruples. Exactly 439 lists of twelve lengths contain none of them.
  Each of these has a labeling in `labelings/direct12.txt`.
* All 43,758 lists of eight lengths between 2 and 12 admit a labeling
  with hub label zero. This also settles the case in which the eighth
  length is at most 12 and the longest is at least 13.
* Among any eleven lengths between 2 and 30 one can select eight with
  hub label zero. If the longest leg has length at least 13, it and the
  three unused legs form a supplied group.

The finite checks use the tables in `labelings/` and the program
`check_selection.cpp`. The latter also checks the 155,584 lists in
the seven-short-legs rule. The selection calculation starts with
30,260,340 sorted lists of eight lengths. The successive numbers of
lists containing no certified eight are 537,659, 166,540, 22,755 and 0.
The script uses one thread by default. Set `OMP_NUM_THREADS` to change it.

## Unbounded lengths

It remains to consider lists with eighth length at least 13 and eleventh
length at least 31. Write the lengths as `2h[i] + p[i]` in their sorted
order. A pattern is the string of twelve bits `p[i]`. There is no upper
bound on the lengths.

The files in `patterns/` are XZ-compressed JSON lines, grouped by the first
four bits, with one line per pattern. They give **all 4,107,642 recipes**
in the order used in the computation. A usual recipe gives the outer
group, the inner supplied group, the order of the other legs, their
early ranks, the permutation of the differences and the choices of ends.
Indices start at zero. The other recipes use the pair constructions,
fixed labelings or the special cases in the paper.

The original computation divided the 4,096 domains into 79,745,484 leaves.
`coverage.tsv` records the counts and the SHA-256 digests of the original
inputs, journals and reports. The counts alone do not prove coverage.
There are two ways to check a pattern.

### From the recipes alone

```sh
python3 check.py smt 111110101111 > case.smt2
```

This works for **any** of the 4,096 patterns. The file asks whether
an integer point in the domain can fail every recipe. The inequalities
are derived by `rules.py`. Give the file to a solver for quantifier-free
linear integer arithmetic. Only `unsat` establishes coverage. Generating
the query does not solve it. A direct query can be much harder than
checking the original tree.

### From a case tree

```sh
python3 check.py cover
```

Three full case trees are included, for `000000000000`, `000000000001`
and `011100110000`. They include a pilot, a production case and a case
repaired in the final run. At a split by an integral affine form f, the
two children require f ≥ 0 and −1 − f ≥ 0. A leaf names the rules to use
there. The reader requires every path to end at a leaf. It compares the
inequalities from the C and Python implementations. For each group of
leaves, `native/bench.c` regenerates arithmetic certificates and
`native/verify.c` checks them. The temporary certificates are discarded.

For the other 4,093 patterns, replay of the original subdivisions needs
the separate run records. If available, set `RECORDS` to the directory
containing `twelve/` and `data/verified/` and run, for example,

```sh
python3 check.py cover 000000000010 --records "$RECORDS"
python3 check.py cover all --records "$RECORDS"
```

This requires GNU tar and zstd. The second command is a large computation.
The reader compares the original checkpoint and journal hashes with the
index and checks that the reconstructed recipes agree with the files here.
