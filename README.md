# Collatz Parameter Space

An AI-driven theorem-proving experiment for generalized Collatz maps. The goal is to map which parameter triples yield to which proof techniques, and to measure what an AI proof search adds beyond deterministic baselines. Lean checks the certificates; an AI-generated explanation or a long simulation does not count as a proof.

The experiment uses the unaccelerated map on positive integers:

    T(a,b,k; n) = n / k  if k divides n
                  a*n+b  otherwise

The parameter domain is a ≥ 1, b ≥ 0, and k ≥ 2. The point (3, 1, 2) is the classical Collatz map. The Lean implementation uses natural numbers, so positivity and valid parameters are part of the experiment's domain, not implicit restrictions of the function.

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and run:

```sh
lake build
```

The repository pins Lean in `lean-toolchain` and uses no external Lake packages. The build checks both the proofs and the executable examples.

## First certificate

For k = 2 and an odd start n, the odd residue is invariant whenever a and b have opposite parity. If a > 1 or b > 0, the value at step t is at least n + t, hence the orbit tends to infinity. The identity case (a, b) = (1, 0) is excluded and checked separately. The parity proof does not apply to (3, 1, 2). The separate Lean proof for the 1 → 4 → 2 → 1 cycle refutes universal odd-start divergence at that point, without resolving the classical conjecture.

The separate signed-offset example (2, −2, 2) decreases after every two steps from any positive input. This is checked in Lean but is outside the current atlas grid, which uses nonnegative offsets.

## What the experiment measures

The first tracked claim is **every positive odd start diverges** for the chosen `(a, b, k)`. A checked growth argument can prove that claim; one checked periodic orbit from an odd start can refute it. Refuting it does not show that every orbit converges.

The planned search compares three approaches on the same frozen statements and resource budgets:

1. Deterministic certificate search for simple invariants, cycles, and descent rules.
2. A single AI proof attempt from a fixed prompt.
3. An AI agent that reads Lean's feedback and revises its proof within the budget.

A run records its method, budget, and outcome. We distinguish a verified proof, a verified counterexample, budget exhaustion, and an infrastructure error. This measures which certificates we **find**, not the length of a shortest possible proof. The checked results now in the repo are calibration cases; no comparative sweep has been run.

See [the benchmark protocol](docs/benchmark.md) for how to record and interpret runs.

## Interactive atlas

[Open the live Collatz Proof Atlas](https://thelivingbrian.github.io/collatz-parameter-space/).

Download or check out [`docs/atlas.html`](docs/atlas.html) and open it in a browser. Select a modulus to explore its `(a, b)` slice, then select a cell to inspect the checked result or imported attempts. It works offline and does not send run data anywhere. See the [run-log format](docs/benchmark.md#atlas-run-logs) to load results.
