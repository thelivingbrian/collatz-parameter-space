# What the atlas classifies

For the unaccelerated map, the domain is positive integers, with a ≥ 1, b ≥ 0, and k ≥ 2. A periodic orbit repeats, and an escaping orbit tends to +∞: after some time it stays above any prescribed bound. For a single orbit on the positive integers these outcomes exhaust the possibilities. If an orbit does not tend to +∞, it visits some finite set infinitely often, so a state repeats and determinism makes the rest periodic. Both outcomes can occur at different starts for one parameter triple.

Count finite cycles up to rotation. Count escaping tails, when useful, up to eventual meeting: two starts belong to the same tail class if some iterate of one equals some iterate of the other. If a start n escapes, so do k*n, k²*n, and so on: they all reach n. A nonempty set of escaping starting values is therefore always infinite, even when there are only finitely many tail classes.

## Calibration examples

| Parameters | Behavior | Evidence |
| --- | --- | --- |
| (1,0,k), k ≥ 2 | 1 is a fixed point. Every positive integer not divisible by k is also fixed. | The fixed orbit from 1 and its non-escape are checked in Lean. The general fixed-point observation follows directly from the rule. |
| (1,3,2) | Exactly two positive cycles and no escape. | Lean checks the periods of 1 and 3 and shows every positive orbit visits one of those starts. The cycles 1 → 4 → 2 → 1 and 3 → 6 → 3 are disjoint and exhaust the cycles. |
| (2,1,3) | A positive cycle and an escaping orbit coexist. | Lean checks 1 → 3 → 1 and that every start congruent to 2 mod 3 escapes. The exact pair (1, ∞) follows from the separate argument below. |
| (2,4,2) | Every positive start escapes; there is one escaping tail class. | Lean checks escape for every positive odd start and the two-step identity n → 2n+4 → n+2. The tail-count conclusion follows because the odd states of the orbit from 1 are 1, 3, 5, …, and every positive even start reaches an odd value by halving. |
| (3,1,2) | At least one cycle; all-odd escape is false. | Lean checks the cycle 1 → 4 → 2 → 1. The classical conjecture is stronger than cycle existence: every positive start reaches 1. |

See [Behavior.lean](../CollatzParameterSpace/Behavior.lean) for checked witnesses and coverage. The atlas is not claiming an exhaustive classification of the parameter space. Proof methods and their budgets are recorded separately from the dynamical behavior they certify.

## Exact count certificates

The atlas searches for exact pairs (c, e) inside its displayed grid, where c counts cycles and e counts escaping tail classes. Counts can be countably infinite (∞). A missing match does not rule out a pair. The arguments below go beyond the individual Lean-checked claims above; the count search does not infer anything from simulations or uploaded logs.

### Multiplier 1

If b = 0, division eventually reaches a positive nonmultiple of k, which is fixed. There are infinitely many such fixed points, so the pair is (∞, 0).

If b > 0, let g = gcd(b, k). Starting from n, the affine progression n, n+b, n+2b, … hits a multiple of k exactly when g divides n. In that case the first hit takes at most k/g−1 additions, and the next post-division state is at most (n + (k/g−1)b)/k. Let

    L = floor((k/g−1)b/(k−1)).

A successful block strictly decreases n when n > L and stays in [1,L] when it starts there. Thus a trajectory either eventually starts an addition-only ray or becomes periodic, and every cycle has a state after division in [1,L]. Enumerating the finite return map there (stopping if the next division is impossible) counts each original cycle exactly once: compressing the additions just removes intermediate states between divisions. There is no positive cycle with additions only. For escapes, each residue modulo b not divisible by g gives one tail: arithmetic rays with the same residue meet, and those with different residues cannot. This gives exactly e = b−b/g.

Examples of families (even outside the plotted grid):

- For c ≥ 1, use (1,c,c+1) to get (c,0). Here L=c, and each r in [1,c] first hits a multiple of c+1 after r additions and returns to r.
- For e ≥ 1, use (1,2e,2) to get (0,e). Here L=0.
- For c ≥ 1, use (1,4c+2,2c+2) to get (c,2c+1). Here L=2c, and the returning states in [1,L] are precisely 2,4,…,2c. Each even r first hits a multiple of k after r/2 additions and returns to r.

In particular, e = 1 forces b = 2 and g = 2. Then L = 0 for every even k, so (1,1) is impossible for a = 1.

### A sharp bound when the multiplier is 1

If e > 0 then g > 1. Put m = b/g, so e = (g−1)m. The bound above gives
L = floor(m(k−g)/(k−1)) < m. Every cycle needs a post-division state
divisible by g in [1,L], since otherwise there is no next division.
Distinct cycles cannot share that state. Thus gc ≤ L < m, giving

    e ≥ (g−1)(gc+1) ≥ 2c+1.

The family (1,4c+2,2c+2) above attains equality. For example (1,6,4)
has cycle 2 → 8 → 2 and three escaping tails represented by 1, 3 and 5.
This bound excludes e = 1 and e = 2 whenever c > 0 in this family of maps.

### Reductions preserving both counts

* **Forced division.** For (kA,kB,k), replace each affine step and the
  immediately following division by the single step n → An+B. This gives
  (A,B,k). The two maps have identical meeting classes because every
  compressed edge expands to a path and every inserted state leads to
  the next retained state by division in either map. Escape is equivalent
  along the retained subsequence since each inserted value is k times the
  next retained value. A nonescaping class contains exactly one cycle.
* **Scale the states.** If d > 1 divides both a and b and is coprime to k,
  every positive start enters the multiples of d by its first affine step
  at the latest. That step occurs because repeated division decreases positive
  multiples of k. Since k divides dn exactly when it divides n,
  T(a,b,k;dn) = d T(a,b/d,k;n). Thus this invariant subset has precisely the
  dynamics of (a,b/d,k) after rescaling. Finite prefixes change neither
  escape nor eventual meeting.

The bound above therefore holds for all triples reducing to multiplier 1.
For example (4,24,4) reduces to (1,6,4) and also has counts (1,3).
The reductions and bound are mathematical arguments, not Lean certificates.

### Higher multipliers

If a > 1 and the residue map r ↦ ar+b mod k has a cycle avoiding 0, every start in one of its residues stays forever in the affine branch and grows exponentially. Two such starts can share a tail only if one is a forward iterate of the other: cancel the shorter of the two prefixes by injectivity of the affine map. A single tail class therefore contains at most O(log X) of those starts up to X, while each residue has positive density. This proves e = ∞. It applies, for example, when k = 2 and a+b is odd, or b = 0 and gcd(a,k) = 1. In both cases every start first divides to a nonmultiple of k and then escapes, so c = 0.

For (2,1,3), residue 2 is such a trapped residue. In residue 1, the next affine step and division take n to (2n+1)/3, strictly less than n unless n = 1. Division alone also decreases n. A positive cycle cannot enter residue 2 and cannot strictly decrease at each return, so the cycle through 1 is unique. The exact pair is (1,∞).

For (2,4,2), the odd states starting from 1 are 1,3,5,…, and every even start reaches an odd value by halving. Hence all starts escape and meet this orbit: (0,1).

A search for (1,1) can exclude multiplier 1 and nonzero residue cycles in advance. A bounded orbit run can nominate a candidate, but to certify it one must show that all positive starts reach the nominated cycle or share the nominated escaping tail.

## Mathematical setting

This is arithmetic dynamics. The functional graph has one arrow out of every state; cycles and escaping tails describe different components of its forward dynamics. A related topological model of the shortcut classical map uses the 2-adic integers, in which closeness means agreement modulo large powers of 2. Its binary-shift conjugacy describes parity itineraries but does not settle convergence of positive integer orbits. See [Bernstein and Lagarias, *The 3x + 1 Conjugacy Map*](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13).

For k a positive power of a ≥ 2, see the [power-modulus proof](power-moduli.md) of the same lower bound for finite positive e.
