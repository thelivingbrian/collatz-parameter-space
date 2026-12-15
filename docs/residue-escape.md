# Escaping tails and the neighbors of (3,1,2)

The map divides by k exactly on multiples of k. Otherwise it sends n to an+b. We count cycles and escaping tails as in [the behavior guide](behavior.md). All results here use positive starts, a ≥ 1, b ≥ 0 and k ≥ 2.

## Lean results

### From one residue to infinitely many tails

[ResidueEscape.lean](../CollatzParameterSpace/ResidueEscape.lean) proves `AffineTrap.infinite`. Assume a > 1. It suffices to have a set P that contains all r+ki for i ≥ 0, contains no multiple of k and is closed under n ↦ an+b. Every orbit starting there grows without bound.

To distinguish tails, let C = (a−1)r+b and D = (a−1)k. Both are positive. Choose

    nᵢ = r + k C a i.

Along the orbit the quantity (a−1)n+b is multiplied by a at each step. After t steps it equals

    C aᵗ (1 + a D i).

If two such orbits meet, cancel C and the smaller power of a. Unequal times would leave one side divisible by a and the other congruent to 1 modulo a. Equal times force equal indices. This works for composite a and when a and k share factors.

The Atlas proposes the residues that avoid zero for k successive residue checks. It independently requires a nonempty subset of {1,…,k−1} that is closed under the affine map modulo k. `checked_infinite_escape` proves that these checks suffice. If the set covers every nonzero residue, initial divisions eventually enter it, and `checked_all_escape` gives the exact pair (0,∞). An unsuccessful check leaves the question open.

### The classical multiplier and offset

[Neighbors.lean](../CollatzParameterSpace/Neighbors.lean) proves `three_one_infinite_tails` for **every k > 2**. If k has an odd divisor d > 1, the residue (d−1)/2 is fixed modulo d under 3n+1. Otherwise 4 divides k, and the residues 2 and 3 alternate modulo 4. Each case gives a trap.

All five valid neighbors at Manhattan distance one from (3,1,2) have (0,∞). At k = 2 the four neighbors (2,1,2), (4,1,2), (3,0,2) and (3,2,2) keep odd values odd. At (3,1,3), every affine step lands in residue 1 modulo 3. The Atlas checks all five with the full-coverage rule.

At distance two there are at least two nearest examples with both behaviors.

| Triple | Positive cycle | Trapped residues | Exact result |
| --- | --- | --- | --- |
| (2,1,3) | 1 → 3 → 1 | 2 mod 3 | (1,∞) |
| (3,1,4) | 1 → 4 → 1 | 2 and 3 mod 4 | (1,∞) |

Outside the trapped set, a division decreases the state, and residue 1 takes two steps to (an+1)/k. Here a = k−1, so this also decreases n for n > 1. Strong induction gives either a meeting with 1 or escape. The two count theorems combine this uniqueness argument with the infinite-tail result.

At k = 2, `classical_exact_iff` proves that the v1 statement `HasExactCounts 3 1 2 1 0` is equivalent to every positive start reaching 1. The conjecture remains unresolved. A second positive cycle would give infinitely many starts avoiding 1 by repeatedly doubling any member of that cycle. They all reach the same cycle. This argument leaves open whether a second cycle would imply infinitely many cycles.

## Reproducible grid results

For each k the denominator is 110 triples, with 2 ≤ a ≤ 11 and 0 ≤ b ≤ 10. These counts are lower bounds on the number of triples with infinitely many escaping tails. They say nothing about the probability of escape for a random starting value.

| k | Full trap, (0,∞) | Exact (c,∞), c finite | Only e = ∞ certified | Total e = ∞ |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 55 | 0 | 0 | 55 |
| 3 | 49 | 7 | 21 | 77 |
| 4 | 46 | 11 | 28 | 85 |
| 5 | 40 | 8 | 40 | 88 |
| 6 | 49 | 22 | 22 | 93 |
| 7 | 27 | 18 | 54 | 99 |
| 8 | 42 | 22 | 26 | 90 |
| 9 | 37 | 17 | 29 | 83 |
| 10 | 45 | 25 | 29 | 99 |
| **Total** | **390** | **130** | **249** | **769** |

Run `python3 docs/build_atlas.py` followed by `node docs/test_atlas.mjs`. The tests follow residues until zero or the first repeat, independently of the Lean search. The middle column counts the two Lean proofs (2,1,3) and (3,1,4) and 128 [residue-tree certificates](descent-tree.md), whose finite cycle counts range from 0 to 3. The **Partial (Lean)** search for ∞ tails includes those 249 cells plus 32 from [expanding returns that involve division](additive.md). Use **All proven pairs** for complete counts.

## Written arguments beyond the Lean results

### No uniform multiplier threshold

For any integer r ≥ 0,

    B(kʳa, kʳb, k) = B(a,b,k).

Each original affine step to y becomes a step to kʳy followed by r mandatory divisions. Original divisions are unchanged. Every original forward edge therefore connects two states that meet under the scaled map. Conversely, each new affine edge connects states that meet under the original map, since kʳy divides down to y. Division edges are common to both maps. Transitivity of meeting gives identical component partitions. A cycle in the original map gives a returning orbit after expansion. An escaping orbit remains escaping since each inserted state is at least y. The cycle and escape counts follow.

In particular B(2ʳ,2ʳ,2) = B(1,1,2) = (1,0). For the latter map, every n > 1 decreases after at most two steps and 1 lies on the cycle through 2. Hence no threshold on a alone forces escape across all positive offsets. This example varies b and leaves the fixed-offset question separate.

### Density one as the modulus varies

Fix a > 1 and b > 0. If k has a prime divisor p that does not divide (a−1)b, then −b/(a−1) modulo p is a nonzero fixed residue. Its whole class avoids division by k. The trap theorem gives e = ∞.

Only moduli with all prime factors among the finitely many primes dividing (a−1)b can evade this argument. If there are s such primes, there are at most (1+log₂ K)ˢ such integers up to K, by bounding each exponent. Dividing by K gives a limit of zero. Thus the proportion of moduli 2 ≤ k ≤ K with e = ∞ tends to one. The estimate does not imply monotonicity.

### Arbitrarily long unique cycles

For m ≥ 1 let k = 1+3+⋯+3ᵐ. Then B(3,1,k) = (1,∞). The first moduli are 4, 13, 40 and 121. The cycle through 1 visits the successive partial sums through k, then divides to 1. Its length is m+1.

The affine residue map is a permutation since k is coprime to 3. The cycle containing residue zero runs through the partial sums and back to zero. All other residue cycles avoid zero. Thus any state that eventually divides does so after at most m affine steps, allowing zero steps. The value after that division is at most

    (3ᵐ n + (3ᵐ−1)/2) / k.

For n > 1 this is strictly less than n, since k−3ᵐ = (3ᵐ−1)/2. Every positive cycle must contain a division, so applying the bound to its minimum forces that minimum to be 1. Infinitely many escaping tails follow from the theorem for k > 2.

See [what a single escaping tail would require](single-tail.md) for a necessary condition on any (1,1) candidate, including the cases where a and k share factors.
