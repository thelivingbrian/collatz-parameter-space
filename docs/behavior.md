# What the atlas classifies

For the unaccelerated map, the domain is positive integers, with a ≥ 1, b ≥ 0, and k ≥ 2. A periodic orbit repeats, and an escaping orbit tends to +∞: after some time it stays above any prescribed bound. For a single orbit on the positive integers these outcomes exhaust the possibilities. If an orbit does not tend to +∞, it visits some finite set infinitely often, so a state repeats and determinism makes the rest periodic. Both outcomes can occur at different starts for one parameter triple.

Count finite cycles up to rotation. Count escaping tails, when useful, up to eventual meeting: two starts belong to the same tail class if some iterate of one equals some iterate of the other. If a start n escapes, so do k*n, k²*n, and so on: they all reach n. A nonempty set of escaping starting values is therefore always infinite, even when there are only finitely many tail classes.

## Calibration examples

| Parameters | Behavior | Evidence |
| --- | --- | --- |
| (1,0,k), k ≥ 2 | 1 is a fixed point. Every positive integer not divisible by k is also fixed. | The fixed orbit from 1 and its non-escape are checked in Lean. The general fixed-point observation follows directly from the rule. |
| (1,3,2) | Exactly two positive cycles and no escape. | Lean checks the periods of 1 and 3 and shows every positive orbit visits one of those starts. The cycles 1 → 4 → 2 → 1 and 3 → 6 → 3 are disjoint and exhaust the cycles. |
| (2,1,3) | A positive cycle and an escaping orbit coexist. | Lean checks 1 → 3 → 1 and that every start congruent to 2 mod 3 escapes. This does not count all cycles or all tails. |
| (2,4,2) | Every positive start escapes; there is one escaping tail class. | Lean checks escape for every positive odd start and the two-step identity n → 2n+4 → n+2. The tail-count conclusion follows because the odd states of the orbit from 1 are 1, 3, 5, …, and every positive even start reaches an odd value by halving. |
| (3,1,2) | At least one cycle; all-odd escape is false. | Lean checks the cycle 1 → 4 → 2 → 1. The classical conjecture is stronger than cycle existence: every positive start reaches 1. |

See [Behavior.lean](../CollatzParameterSpace/Behavior.lean) for checked witnesses and coverage. The atlas is not claiming an exhaustive classification of the parameter space. Proof methods and their budgets are recorded separately from the dynamical behavior they certify.

## Mathematical setting

This is arithmetic dynamics. The functional graph has one arrow out of every state; cycles and escaping tails describe different components of its forward dynamics. A related topological model of the shortcut classical map uses the 2-adic integers, in which closeness means agreement modulo large powers of 2. Its binary-shift conjugacy describes parity itineraries but does not settle convergence of positive integer orbits. See [Bernstein and Lagarias, *The 3x + 1 Conjugacy Map*](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13).
