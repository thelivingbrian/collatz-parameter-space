# Can one cycle coexist with exactly one escaping tail?

**The question remains open in this project.** The search found no proof of
`B(a,b,k) = (1,1)` and no proof that it is impossible.

For positive starts, the map divides by `k` whenever possible and otherwise
sends `n` to `a*n + b`. The parameters satisfy `a ≥ 1`, `b ≥ 0`, and `k ≥ 2`.
In [the formal definition](../CollatzParameterSpace/SubmissionSpecV1.lean),
two escaping starts count as one tail if their orbits ever meet, even at
different times. A proof of (1,1) must cover **every positive start** with
one periodic orbit and one escaping orbit.

## How likely is an example?

The AI assistant that ran this search put **about 5%** on the existence
of at least one example anywhere in the domain, and **about 95%** on
nonexistence. These figures express a subjective judgment with considerable
uncertainty. The search supplies no statistical basis for that split.
The triples are related by scaling, the domain is infinite, and a finite
trajectory can leave its eventual behavior undecided.

The main reason for skepticism is the [additive mechanism argument](additive.md).
Suppose an escaping orbit eventually repeats a pattern of affine and division
steps. An expanding return gives infinitely many escaping tails. In the
translation cases, the count formula forces zero cycles whenever there is
exactly one escaping tail. Thus an example would need an escaping orbit
whose branch choices never become periodic, yet every start outside the
cycle's basin would have to meet that orbit.

One possibility remains easy to miss in a finite search. Most starts could
reach a single cycle while a sparse set of starts feeds into one aperiodic
escaping orbit. A useful stronger conjecture to investigate is

> **If e = 1, then c = 0.**

This would rule out coexistence with any positive number of cycles.
The general implication is unproved.

## What Lean rules out

[OneOneSearch.lean](../CollatzParameterSpace/OneOneSearch.lean) proves a
modular obstruction. If `d` divides `b` and both `a^r` and `k^r` are 1
modulo `d`, then `n^r mod d` stays constant along an orbit. Three different
values on positive starts require at least three orbits that never meet.
For example, at `(9,7,2)` the starts 7, 1, and 3 have cubes congruent to
0, 1, and 6 modulo 7. Two representatives cannot cover all three.

The rule applies to any triple. `findPower` proposes `d`, `r` and the third
start, and `power_not_one_one_of_check` turns a witness that passes
`checkPower` into a proof. The atlas tries it at every cell. Finding no
witness gives no conclusion.

[ResidueExclusions.lean](../CollatzParameterSpace/ResidueExclusions.lean)
checks a broader obstruction. Join each residue `r` to `ar+b` and `kr`
modulo `d`. Each step stays inside one graph component. Division
traverses the multiplication edge in reverse. Three positive starts in
different components cannot meet, so two representatives cannot cover
all starts. At `(9,1,8)`, modulo 7, starts 1, 2, and 6 give such a witness.

The search tries the part of `(k-1)b` coprime to `ak`, with no residue
search when `b=0`. Lean checks the labels on every edge and the three
witnesses. No orbit counts are assigned by this test.

| Step in the 1,089-cell atlas | Remaining |
| --- | ---: |
| After the known orbit counts | 146 |
| Exclude 35 cells with a verified lower bound of at least two cycles | 111 |
| Exclude 15 cells with the power rule, six already excluded by a cycle bound | 102 |
| Exclude 41 cells with the residue graph, 14 already excluded by a cycle bound | 75 |
| Group equivalent triples using the two scaling theorems | 34 |

The last step groups cases without deciding them. `forced_scale_iff`
shows that multiplying both `a` and `b` by `k` inserts a forced division
after each affine step. `offset_scale_iff` shows that multiplying just
`b` by a positive divisor of `a` coprime to `k` preserves every finite
pair of counts. The [written filters](single-tail.md) exclude no further cells.
Of the 27 residue exclusions beyond the cycle bounds, seven had only a
written exclusion before this change. The other 20 reduce the open set
from 95 to 75.

In the [atlas](https://thelivingbrian.github.io/collatz-parameter-space/),
choose **Explore (1,1)**. A cell excluded by its orbit counts shows that
reason first. Otherwise Lean evidence takes priority, so **Written
filters** lists only cells that no Lean result excludes. Twenty cells appear
under both **Cycle bounds** and **Modular exclusions**.
**One per group** shows the 34 representatives.
Select a representative to visit its scaled cases. The orbit count
search continues to use the original count evidence.

## Why the start 79 matters

The [search script](one_one_search.py) screened 999,900 triples with
`1 ≤ a ≤ 100`, `0 ≤ b ≤ 100`, and `2 ≤ k ≤ 100`. After the arithmetic
filters, it compared all visited values from starts 1 through 78. It
stopped a path at a repeat, a meeting, a value exceeding 512 bits, or
one million steps. It stopped a triple early on finding two cycles or
two paths reaching the height limit separately.

In this wider sweep, the original power-invariant test excluded 93,465 triples after the
zero-offset, multiplier-one and single-tail filters. This is a Python
tally using the modular criterion. Lean checks the rule's witnesses only
for atlas cells. The atlas build recomputes this tally.

Six triples showed one cycle and one path reaching the height limit.
`equivalent_cases` proves they all pose the same exact-count question.

| Reduced triple | Other triples with the same finite counts |
| --- | --- |
| `(6,4,4)` | `(6,12,4)`, `(6,36,4)`, `(24,16,4)`, `(24,48,4)`, `(96,64,4)` |

**Lean verified** the cycle `1 → 10 → 64 → 16 → 4 → 1` at `(6,4,4)`.
Every start from 1 through 78 reaches either 1 or 274 within 549 steps.
The orbit from 15 reaches 274 in 14 steps.

**Python observed** that 68 of those starts hit 1 first and the other
10 hit 274 first. Extending the screen through start 1,000 produced
two separate paths reaching the height limit in all six cases. At
`(6,4,4)`, the first such starts were 15 and 79. In a separate check
of 100,000 steps from each, neither orbit repeated or visited the cycle,
and the two sets of visited values were disjoint. Later meetings and
returns remain possible.

## Remaining proof for the proposed witnesses

The theorem `six_four_four_iff` gives a conditional reduction.
**Assuming that 15 escapes**, the exact pair at `(6,4,4)` is (1,1) if
and only if every `n ≥ 79` in the following residue classes modulo 48
meets some smaller positive start.

    3, 7, 13, 15, 19, 21, 23, 31, 35, 37, 39, 45, 47

Meeting allows both starts to advance. For example, `24q+5` and
`16q+3` both reach `216q+52`. Lean rules out the other residue classes
as possible minima of new components. Escape from 15 and the required
meetings in these 13 classes both remain unproved.

## Reproduce the results

Run from the repository root with the pinned Lean toolchain, Python 3.9+
and Node 20+. The search reads the local atlas and leaves its labels unchanged.

```sh
lake build
python3 docs/build_atlas.py
node docs/test_atlas.mjs
python3 docs/one_one_search.py --grid --box 100
```

For just the finite checks at `(6,4,4)`, run `python3 docs/one_one_search.py`.
