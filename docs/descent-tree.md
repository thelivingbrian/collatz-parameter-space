# Residue-tree descent certificates

[DescentTree.lean](../CollatzParameterSpace/DescentTree.lean) turns one proof pattern into a checked certificate. The hand proofs for (2,1,3), (3,1,4) and the (3,1,kₘ) family all use it: every start either falls into a trapped residue and escapes, or returns below itself.

## The certificate

Write a class of starts as S·q + T, for all q ≥ 0. At the root, S = 1 and T = 0. Follow the class symbolically while its current value A·q + B has a known residue modulo k, which holds whenever k divides A.

- If B ≡ 0, divide: the value becomes (A/k)·q + B/k.
- If B is a trapped residue, every start in the class escapes.
- Otherwise apply the affine step: the value becomes aA·q + (aB + b).

When k does not divide A, split the class by its next base-k digit into the k classes Sk·q + (Sj + T). A class is a leaf once A < S. Then the current value is below the start for every start above some bound N.

If every branch ends in a leaf within the fuel, each positive start is at most N, drops below itself or reaches a trapped residue. Strong induction gives two outcomes. Every orbit either reaches a trapped residue or meets an orbit from [1, N]. The certificate lists the cycle representatives found below N with their periods. The checker confirms that each listed start returns, that no listed start lies on the cycle of another, and that every start in [1, N] reaches a listed start or a trapped residue.

The theorems give exact counts:

- `descent_cycles_infinite_escape`: with a nonempty trap, the exact pair (c, ∞). The trap supplies the tails through `AffineTrap.infinite`.
- `descent_exact_counts`: without a trap, the v1 statement `HasExactCounts a b k c 0`.

The search `searchCert` is untrusted. It explores the same tree with a node budget, records the bound and depth, and simulates [1, N] to propose cycles. Soundness depends only on `checkCert`. The Atlas evaluates the check at each cell, like the residue trap rule. `two_eight_ten_counts` and `two_eight_eight_counts` check two certificates in the kernel with `decide`.

## Results on the displayed grid

The Atlas tries the search on every cell with a > 1 that is not fully trapped. With a node budget of 2,000 it closes 150 of those 600 cells. Two of them, (2,1,3) and (3,1,4), keep their written proofs as the cited source. The other 148 are new exact pairs:

| Pair | Cells |
| --- | ---: |
| (0, ∞) | 30 |
| (1, ∞) | 90 |
| (2, ∞) | 7 |
| (3, ∞) | 1 |
| (1, 0) | 12 |
| (2, 0) | 7 |
| (3, 0) | 1 |

The largest certificate has a bound of N = 28 and a tree of about 250 nodes, for (2,8,10). Its cycles pass through 1, 4 and 28. The cells that do not close remain partial or unknown in the Atlas, and none of the new pairs is (1,1). The single-tail filters in [what a single escaping tail would require](single-tail.md) now leave 191 candidate cells, 133 of them unresolved by those filters.

## Limits

A tree closes only if every branch contracts before the search budget runs out. Roughly, a must be small compared with the divisions forced along each branch. Classical (3,1,2) never closes: a closed tree would prove the Collatz conjecture. A failed search is budget exhaustion, not evidence of escape or of extra cycles.

For the [benchmark](benchmark.md), this is a deterministic certificate search. It runs under a fixed node budget, and its certificate size is the tree's node count and bound. It finds certificates of this shape only; it says nothing about shortest proofs.
