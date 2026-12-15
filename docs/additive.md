# When can a finite number of tails escape?

**Conjecture.** For positive starts, a ≥ 1, b ≥ 0 and k ≥ 2, suppose 0 < e < ∞. Then a = 1 or a and k are multiplicatively dependent, meaning aᵘ = kᵛ for positive integers u,v.

**Status.** The general implication remains open here. It holds if even one escaping orbit eventually repeats its sequence of branch choices. We can decide whether such an orbit exists. For dependent parameters we can also count every cycle and tail. A counterexample would require aperiodic escape with only finitely many meeting classes.

A branch sequence records A for an affine step and D for a division. Periodicity of the letters is different from periodicity of the integer values. At (2,8,4), every odd n follows AAD to n+6. The three odd residues modulo six give three tails. At (6,8,4), odd n follows AAD to 9n+14. The same letters now give infinitely many tails. Two such blocks return residue 1 modulo 4 to itself with index multiplier 81.

## Evidence and reproduction

- [ReturnBlock.lean](../CollatzParameterSpace/ReturnBlock.lean) checks a proposed expanding first return and proves infinitely many disjoint escaping tails. The Atlas tries lengths through 16. A missed certificate gives no conclusion.
- [FiniteTails.lean](../CollatzParameterSpace/FiniteTails.lean) proves the exact pair (0,3) at (2,8,4), including coverage and separation at unequal times.
- The general arguments below are written proofs. [additive.py](additive.py) implements two independent tests. Its calculations do not confer a Lean badge.

Run from the repository root with Python 3.9 or later.

```sh
python3 docs/build_atlas.py
node docs/test_atlas.mjs
python3 docs/additive.py --check-grid --check-box 30
python3 docs/additive.py 4 224 16
```

The 1,089 Atlas cells split into 141 cases with a neutral return, 801 with certified infinite escape and 147 where this method leaves escape undecided. A [descent certificate](descent-tree.md) settles (3,9,6) = (2,0) in that last group, leaving 146 cells for the [single-tail filters](single-tail.md#applying-the-necessary-conditions). The first group includes multiplier one and b = 0 identities. Of the 801, the [affine-only test](residue-escape.md) finds 769 and the new checker finds 32 more. The independent comparison covers all 26,071 triples with 2 ≤ a,k ≤ 30 and 0 ≤ b ≤ 30. It compares exact branch calculations, without a trajectory cutoff. The code is intended for small parameters.

## Why a repeated pattern forces the conjectured alternative

Suppose an escaping orbit eventually repeats a word with u affine steps and v divisions. Sample after each word, obtaining x₀,x₁,… . The return is affine with slope m = aᵘ/kᵛ. The difference xᵢ₊₁−xᵢ equals mⁱ times the nonzero integer x₁−x₀. Any prime in the reduced denominator of m would eventually make that impossible. Thus m is a positive integer. A division-only word cannot escape.

If m = 1, the return is a translation and the proposed alternative follows. For m > 1, rotate the word to make every prefix slope integral. To see this, for primes p dividing k put

    ρ = minₚ vₚ(a)/vₚ(k).

A prefix with A affine and D division steps has integral slope exactly when ρA−D ≥ 0. Rotate just after a minimum of this quantity in one word. The total is nonnegative, so the rotated prefixes work even across the cut.

At these word boundaries the return has integer slope and integer intercept. Its residues modulo k eventually repeat. At a recurring residue r the next visit to r, possibly inside the word, gives a first return of length L. Every start r+ki with i ≥ 0 follows the same steps to that return. Indeed its difference from the reference value is a multiple of k times the integral prefix slope. In the independent case this shorter return also has slope greater than one. For dependent parameters, a shorter return with slope one would repeat by itself and force the original long-run slope to be neutral as well.

The index map on the class is now i ↦ c+mi with c ≥ 0 and m > 1, using m for the first-return slope. The positive indices c+1+mj, j ≥ 0, have no predecessors and grow without bound under iteration. Their forward orbits cannot meet by injectivity. The original orbits escape because every intermediate value has positive integral slope in the index. If two original orbits met, advance to the next visit to r. This gives a meeting of index orbits even if the two original times differed. This last certificate argument is formalized in Lean.

## A terminating test and a constraint on any counterexample

Start every residue r = 1,…,k−1 in parallel with (x,m) = (r,1). This represents all values x+kmi for i ≥ 0.

- At a nonmultiple replace (x,m) by (ax+b,am).
- At a multiple divide both coordinates by k. Discard that trial if k does not divide m.
- Stop at the first return to the starting residue of any trial, or when all trials have been discarded.

A surviving return gives an expansion, a positive translation or an identity. A loss of all trials rules out periodic escaping words by the rotation argument. In the neutral cases the classification below shows that an identity cannot mask an escaping word.

**Termination.** In a trial that runs forever the heights ρA−D are nonnegative and lie on a discrete lattice. Infinitely many times attain the minimum of their remaining suffix. Some two such times have the same residue. Their intervening prefix slopes are integral. A suffix minimum cannot start with a division. Conversely, any finite prefix whose successive slopes are integral can be replayed on its entire initial residue class, since changing its start by ki changes each intermediate state by a multiple of k. Thus the trial launched at that nonzero residue returns in finite time, a contradiction to running all trials forever. Parallelism matters because an individual trial can enter a repeating pattern away from its own initial residue.

**Consequence.** In the independent case with finite e, all trials must fail. Let L be the latest failure time, also allowing residue zero with failure time one. Fix a minimizing prime p. From any state, within L steps the p-exponent of the slope drops by at least one. Restart at that time. If two different starts x,y share their first N branch choices, subtract the two affine formulas at the last completed drop. Integrality gives

    p^floor(N/L) divides x−y.

In particular the entire branch sequence determines the start. This controls how soon different starts make different decisions. It does not prohibit a later meeting.

## A second decision procedure using a smaller affine map

The following arithmetic construction gives an independent check of the scan and explains the threshold in the common-power case. Write Aₚ = vₚ(a), Kₚ = vₚ(k), and, for b > 0, Bₚ = vₚ(b), using primes dividing k. Let s₀ be the reduced denominator of ρ. Define λ = r/s in lowest terms by

    λ = min(ρ, min over p and 1 ≤ j ≤ s₀ of floor((Bₚ+(j−1)Aₚ)/Kₚ) / j).

For b = 0 take λ = ρ. The same minimum holds with all j ≥ 1 since increasing j by s₀ increases the numerator after flooring by at least s₀ρ. Consequently for every j ≥ 1,

    k^floor(λj) divides aʲ,       k^ceil(λj) divides b aʲ⁻¹.                 (1)

Set

    G = lcm over 1 ≤ j ≤ s of k^ceil(λj) / gcd(k^ceil(λj), aʲ)
    U = aˢ/kʳ
    C = sum over 1 ≤ j ≤ s of b aʲ⁻¹ / k^floor(λj)
    V = C/G,     d = k/G.

Then G divides k by (1). Each term of C with j < s is a multiple of k since λj is nonintegral. For the last term, multiplying by aᵗ for 1 ≤ t ≤ s gives a multiple of k^ceil(λt) by (1) at j = s+t. Thus G divides C as well.

**Forward construction.** Test y ↦ Uy+V modulo d for a cycle avoiding zero. Start at n = Gy on that cycle. Prescribe exactly ceil(λi) cumulative divisions after i affine steps, 1 ≤ i ≤ s. The schedule gives integer values. The initial term is integral by G, and each offset term uses at most ceil(λj) divisions over its last j affine steps. The block ends at Un+C, since r−ceil(λ(s−j)) = floor(λj). The end is a nonmultiple of k by the residue test.

No extra division is required at any intermediate boundary. If that value were a multiple of k, the remaining slope would be integral by (1), and the remaining offset terms would all be multiples of k. This contradicts the end residue. All prescribed divisions are mandatory because their full product divides the value before them. Iterating gives a periodic branch sequence. For U > 1 take y large enough for escape. For U = 1 this escapes precisely when V > 0.

**Why the test is exhaustive.** If λ < ρ, a minimizing pair p,j has s dividing j. The quantity Bₚ+(j−1)Aₚ−λjKₚ lies in [0,Kₚ) and increases with j. By (1) it is therefore in the same interval at j = s. Thus C has p-exponent less than Kₚ, whereas U is divisible by p. Iterating n ↦ Un+C from zero, every subsequent term has that same p-exponent, so the residues after scaling by G eventually cycle away from zero.

It remains to consider λ = ρ. Starting from any nonmultiple, let Dᵢ be the cumulative number of actual divisions after i affine steps and all ensuing divisions, with D₀ = 0. Then Dᵢ ≥ floor(λi). Inductively, if the target has not been reached already, the value after dividing to that target is integral. Its initial term is integral by (1). The term contributed j affine steps from the end needs at most floor(λi)−floor(λ(i−j)) ≤ ceil(λj) divisions. This proves the bound also from any later nonmultiple.

For a periodic escaping word the mean divisions per affine step is at most ρ by the integer slope argument, and at least λ by this bound. Hence it equals λ. Over the periodic part, Dᵢ−λi is periodic and its range has width less than one, by the bound applied from every later nonmultiple. Start at a minimum. Now Dᵢ = ceil(λi) for every i. Since the offset terms are integral, integrality of the initial terms forces G to divide this starting state. Each block of s affine steps therefore follows the tested residue map and avoids zero. This proves necessity.

## The conjecture holds for injective returns

Let g contain exactly the prime powers of a supported on primes dividing k. On positive nonmultiples of k, consider the map that applies the affine step and strips off every whole factor of k. Assume a > 1 and a,k are multiplicatively independent. An injective return of this kind implies e = ∞.

For b > 0 with g not dividing b, the [missing-predecessor argument](single-tail.md#when-can-s-be-injective) already gives infinitely many tails. For g dividing b but kg not dividing b, the [preimage construction](single-tail.md#all-basins-have-arbitrarily-close-representatives) makes the return noninjective.

It remains to treat kg dividing b, including b = 0. For every p dividing k the offset is divisible by p^(Aₚ+Kₚ). Thus λ = ρ, and every term of C is divisible by k since j Aₚ ≥ floor(ρj) Kₚ. For a minimizing p the exponent of p in G is less than Kₚ, as ceil(ρj)−ρj < 1. So p divides d, and U is a unit modulo p. Since V vanishes modulo d, starting at y = 1 can never reach zero modulo d. The resulting expanding return proves the claim.

Consequently a counterexample to the conjecture would have to combine two properties. Its reduced map has infinitely many predecessors at each value in its image, while no two distinct starts have identical infinite branch sequences.

## Counting in the neutral case

For a > 1 write a = Dᵘ and k = Dᵛ with D ≥ 2 and gcd(u,v) = 1 when possible. This representation exists exactly for multiplicatively dependent a,k by prime factorization. For a = 1 use D = k, u = 0, v = 1.

For b > 0, U = 1 is equivalent to this representation and divisibility by M = D^(u+v−1). Indeed λ must equal ρ = u/v. Condition (1) on the offset then requires the maximum exponent

    max over 1 ≤ j ≤ v of v ceil(uj/v) − u(j−1) = u+v−1,

since the remainders of uj modulo v run through all residues. If divisibility fails for a dependent pair then λ < ρ, so e = ∞ by the construction above. When b = 0, multiplier one has infinitely many fixed points. Dependent pairs have infinitely many cycles and no escape by rotation of the exponents below. Independent pairs have no cycles since a return would force a power equality, and the same periodic branch construction gives e = ∞.

Here G = D^(v−1) by the same remainder calculation, and d = D. Suppose b = Mh > 0. Write any nonmultiple of k as Dʲq, with 0 ≤ j < v and D ∤ q. At j < v−1, one affine step and all forced divisions move j to j+u modulo v and add h D^(v−1−j) to q. Hence every orbit reaches the section j = v−1. There the next affine step replaces q by q+h. Strip w whole factors of D from q+h and set j to v−1+u+w modulo v. Proceed as above until the section returns.

When w = 0, the rotation visits every exponent once. The section return is q ↦ q+H where

    H = h (k−1)/(D−1),      f = gcd(h,D) = gcd(H,D).

The test for w > 0 is D dividing q+H. If f does not divide q it never succeeds. Otherwise w > 0 occurs within D/f returns. At such a return the new coordinate is at most q/D+H. An orbit with infinitely many such reductions is bounded, since between them there are at most D/f−1 translations. Every escape must therefore enter a translation ray.

Rays meet exactly when their coordinates agree modulo H. Equality at any intermediate state would give equality at the next section visit. Of the H residues, exactly H/f are divisible by f. Thus

    e = H − H/f.

On a cycle the largest section value Q satisfies Q ≤ Q/D + (D/f)H by tracing back to the last reduction. Enumerating section values up to floor(D²H/(D−1)) therefore counts all cycles. Each original cycle contributes one section cycle, regardless of how many times it visits the section.

**Exclusion of (1,1).** For e = 1 we must have H = f = 2. Since (k−1)/(D−1) ≥ 3 for v ≥ 2, this forces v = 1, h = 2 and D even. Removing the forced divisions leaves the additive rule (1,2,D). Every odd start escapes, and the next division from an even value after at most D/2−1 additions strictly decreases it. Hence c = 0.

**Example.** At (4,224,16) we have D = 4, u = 1, v = 2, h = 14, H = 70. There are 35 escaping tails. The finite section calculation finds the sole section cycle 18 → 58 → 18. The original cycle is 2 → 232 → 1152 → 72 → 512 → 32 → 2. This example is outside the displayed grid.
