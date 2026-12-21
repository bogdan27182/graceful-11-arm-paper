# Eleven legs

Computer part of the paper *Every spider with eleven legs is graceful*
by Bogdan Dumitru and Mihai Nacu. Lemma and section numbers in the programs refer to that paper.

## What is here

| Folder / file | Contents |
|---|---|
| `patterns/` | The rules for lists with a leg longer than 60: one line per parity vector (2,048 in all, 742,508 rules, 45 vectors with a tree of cases). Each rule is stored as a short recipe. |
| `rules.py` | Derives the conditions of a rule from its recipe, one method per lemma. |
| `check.py` | The checker (see below). |
| `labelings/small.txt` | 12,415 explicit labelings of small spiders. |
| `labelings/more_supplied.txt` | 416 further explicit labelings. |
| `labelings/hub_zero.txt` | 31 hub-zero labelings: 4 spiders with seven legs and 27 with eleven legs, among them the 10 lists the short-legs program leaves over. |
| `tables/` | The two tables of Lemma 5.4 (pairs with lengths 6 to 60 and 10 to 220). |
| `short_legs/short_legs.c` | The program for lists whose longest leg is at most 60. |

A labeling line reads `O n a_1 … a_n k labels` (offset k) or `D n a_1 … a_n d labels`
(alpha-labeling with hub label K − d), with the labels given leg by leg, from the hub outwards.

## Checking

Python 3 is needed, plus `pip install z3-solver` for `cover`.

```
python3 check.py labelings        # every explicit labeling, label by label
python3 check.py rules            # all 2,048 vectors present, every recipe legal, every tree of cases complete
python3 check.py tables           # Lemma 5.4: builds and checks every labeling of the two tables
python3 check.py cover all        # the rules of each vector cover all lists with a leg longer than 60
python3 check.py cover 11000100100 --control   # one vector; --control also drops a rule and expects a gap
```

Options for `cover`: `-p N` processes, `-s SECONDS` limit for one solver question (default 7200),
`--log FILE` keeps results so that a stopped run continues where it was.
The exit code is 0 only if everything was confirmed. `cover all` is long. Run it on a large machine.

## Short legs

Needs gcc with OpenMP and an x86-64 processor with AVX2.

```
gcc -std=gnu23 -O3 -march=native -fopenmp -w short_legs/short_legs.c -o short_legs/short_legs
BANK=labelings/small.txt SATO=1 ./short_legs/short_legs more 7 60 left_60.txt
python3 check.py short left_60.txt   # every list left over has an explicit labeling
```

The run takes about 13 minutes with 64 threads. It writes the lists it cannot settle to `left_60.txt`,
and `check.py short` checks that each of them has a labeling in `labelings/hub_zero.txt`.
