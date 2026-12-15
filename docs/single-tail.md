# What a single escaping tail would require

The domain starts at 1. Zero, if added, would be a separate fixed point for every triple. A tail counts a whole class of starts whose orbits meet, allowing different numbers of steps. A single forward orbit need not visit all those starts.

For example, at (2,4,2) the orbit from 1 visits all odd numbers and the even values 6, 10, 14, … . It misses all multiples of four. Every positive start still meets it.

## A necessary condition for coexistence

**Claim.** Suppose e = 1 and there is at least one positive cycle. For each L ≥ 1 there is one residue class modulo kᴸ containing infinitely many starts from **each** cycle basin and infinitely many escaping starts. None of these starts is divisible by k. Moreover, given any one escaping orbit, infinitely many of the escaping starts in this class lie outside that orbit.

Thus an initial run of cycle-bound values followed by permanent escape is impossible, even if we ignore all multiples of k. A classifier that reads only a fixed number of low base-k digits cannot separate the basins. This is a necessary condition. It establishes neither existence nor a lower bound on general prediction time.

The case analysis and conclusion are written arguments. [Preimages.lean](../CollatzParameterSpace/Preimages.lean) verifies the preimage identity and the orbit calculation used in the last step.

### Remove the forced divisions

Write R for the positive nonmultiples of k and strip(y) for y after dividing out as many whole factors of k as possible. On R the next return map is

    S(x) = strip(ax+b).

All positive starts reach R. Each interval between returns consists of an affine step and then divisions. Two starts in R meet under the original map exactly when they meet under S, since any meeting can be followed to the next visit to R. Periodicity and escape are preserved at returns. In particular, during the intervening divisions no value is smaller than the endpoint.

If S is injective, distinct elements of R with no predecessor under S belong to distinct escaping tails. Indeed, a repeat or a meeting would let us cancel the common number of steps and either give a predecessor to a starting point or identify the two starts. A forward orbit without repeats leaves every finite set.

### When can S be injective?

First exclude b = 0. If an escaping start exists, multiply it by primes not dividing a, k or the start. Each product follows the same branch choices with that extra prime factor forever. Distinct primes give disjoint tails, ruling out e = 1.

For b > 0 factor a = gu, where g contains the full powers in a of primes dividing k, and gcd(u,k) = 1. If distinct x and y have the same image under S, their affine outputs differ by a positive power of k. In one order,

    ay+b = kʲ(ax+b),    j ≥ 1.

Then g divides (kʲ−1)b and is coprime to kʲ−1. Hence g divides b. Writing B = b/g gives u y+B = kʲ(u x+B). If k divides B, this forces k to divide y, which is impossible. So S is injective in each of the following two cases.

**Case 1. The factor g does not divide b.** Choose p dividing k for which the exponent of p in a exceeds its exponent v in b. Every affine output has p-exponent exactly v.

- If k has another prime factor, infinitely many elements of R have p-exponent greater than v. For instance, take powers of p with exponent greater than v. None has a predecessor.
- If k = pʰ, put q = floor(v/h). Every affine output undergoes exactly q divisions. Thus S(x) = A x + D, with A = a/kᑫ divisible by p and D = b/kᑫ. If h > 1, infinitely many elements of R have residue different from D modulo p, including when p = 2. If h = 1 and p > 2, choose a nonzero residue different from D. For h = 1 and p = 2, the possible inputs are odd, so outputs occupy only one residue modulo 2A among the A odd residues, with A ≥ 2.

In all cases there are infinitely many missing predecessors, contradicting e = 1.

**Case 2. The factor g divides b and k divides B = b/g.** Write B = kh with h ≥ 1. Then

    S(x) = M(u x + kh),    M(z) = strip(g z).

The inner argument belongs to R since u is invertible modulo k. The map M permutes R. Injectivity follows by cancelling g in an equality of outputs up to powers of k. For surjectivity, choose t with g dividing kᵗ. For any z in R, the element strip(kᵗz/g) maps to z.

If u > 1, the inner map misses infinitely many elements of R. Among 1+ki, infinitely many differ from kh modulo u. Applying the permutation M preserves the number of omissions. If u = 1, the inner translation misses exactly h(k−1) elements of R. Thus e = 1 requires k = 2 and h = 1. Now g is a power of 2, so M is the identity on odd numbers and S(x) = x+2. This has no cycle.

In particular the only injective single-tail possibility is the translation family (2ʳ, 2ʳ⁺¹, 2) for r ≥ 0. It has (c,e) = (0,1).

### All basins have arbitrarily close representatives

The two cases leave g dividing b and k **not** dividing B. For any x in R choose arbitrarily large t ≥ L with kᵗ ≡ 1 modulo u. Such t exist by invertibility, with every t allowed for u = 1. Put

    d = (kᵗ−1)/u,    z = kᵗx + dB.

Then

    u z+B = kᵗ(u x+B),    z ≡ −B u⁻¹ (mod kᴸ).

The residue is independent of x and nonzero modulo k. Thus z takes an affine step to kᵗ(ax+b) and t divisions to ax+b. In particular S(z) = S(x). The z values grow without bound as t increases.

Choose x on each cycle and on the given escaping orbit, in each case at a visit to R. These lifts produce the claimed starts in the same residue class. The lifts of the escaping x are strictly larger than x. None can occur later on its orbit, since that would repeat ax+b. Only finitely many can occur before x. This proves the claim.

### An independent arithmetic restriction

Let m be the largest divisor of b coprime to ak, with b > 0. The value gcd(n,m) is invariant. Multiplication by a and division by k are invertible modulo m, and b vanishes there. Each divisor of m occurs as gcd(n,m) for some positive n. Consequently c+e is at least the number of divisors of m. For a (1,1) candidate, m must be 1 or a prime. In the prime case, the multiples and nonmultiples of m must be the two basins in some order. This could coexist with the low-digit interleaving above because m is coprime to k.

[InvariantDivisor.lean](../CollatzParameterSpace/InvariantDivisor.lean) checks the prime case and sharpens it. Suppose d > 1 divides b and is coprime to a and k. Multiplying by d maps orbits of (a, b/d, k) onto orbits of the multiples of d, and preserves cycles, escape and meeting (`orbit_scale`, `meets_scale_iff`). Divisibility by d is invariant (`dvd_of_meets`), so 1 and d lie in different components. `one_one_split` proves that if (a,b,k) has the exact pair (1,1), then (a, b/d, k) has the exact pair (1,0) or (0,1). For example, (7,3,2) can be (1,1) only if (7,1,2) is (1,0) or (0,1). Its cycle 3 → 24 → 12 → 6 → 3 lies among the multiples of 3, and no start coprime to 3 reaches it.

## Applying the necessary conditions

Run `python3 docs/build_atlas.py` and then `python3 docs/single_tail_filter.py`. The second script reads the local registry and leaves all Atlas labels unchanged. A conjecture never removes a candidate. A proved coordinate different from 1 suffices for exclusion.

With both [residue-tree descent](descent-tree.md) and the [additive mechanism results](additive.md), 146 of the 1,089 cells remain after registered exclusions, including classical Collatz. The written filters exclude three injective returns and 17 cases with at least three invariant classes. The remaining 126 cells are unresolved by these filters. No existence claim follows from surviving them.

## A concrete sensitivity example

At (3,1,4), choose any positive integer j. The starts 1 and 1+4^(2j) agree in their lowest 2j base-four digits. The first cycles. For the second, each affine step followed by division takes 1+4q to 1+3q. After i such pairs, for 0 ≤ i ≤ 2j, the value is

    1 + 3^i · 4^(2j−i).

At i = 2j this is 2 modulo 4, so it escapes forever. The two starts follow the same branch choices for the first 4j steps. There are also consecutive starts with opposite outcomes since 4^(2j) reduces to 1. This example has infinitely many escaping tails. It demonstrates sensitivity without assuming a (1,1) example exists. The formula predicts the outcome directly, so a long shared prefix alone gives no computational lower bound.
