# Collatz Parameter Space

An AI-driven theorem-proving experiment for generalized Collatz maps. The goal is to map which parameter triples yield to which proof techniques, and to measure what an AI proof search adds beyond deterministic baselines. Lean checks the certificates; an AI-generated explanation or a long simulation does not count as a proof.

The experiment uses the unaccelerated map on positive integers:

    T(a,b,k; n) = n / k  if k divides n
                  a*n+b  otherwise

The parameter domain is a ≥ 1, b ≥ 0, and k ≥ 2. The point (3, 1, 2) is the classical Collatz map. The Lean implementation uses natural numbers, so positivity and valid parameters are part of the experiment's domain, not implicit restrictions of the function.

## Research goal: one cycle and one escaping tail

Find a triple `(a, b, k)` with exactly one positive cycle and exactly one escaping tail class, or prove that no such triple exists in the stated parameter domain. Write this target as `(c, e) = (1, 1)`. Cycles are counted up to rotation. Two escaping starts count as the same tail if some iterate of one equals some iterate of the other, not necessarily at the same step.

A successful existence proof must identify the cycle and an escaping start and show that every positive start eventually meets one of those two orbits. Finding examples of both behaviors, or seeing no others in a finite search, does not establish the exact counts. This is a project target, not a claim that such a triple is known or that the problem is open in the literature.

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and run:

```sh
lake build
```

The repository pins Lean in `lean-toolchain` and uses no external Lake packages. The build checks both the proofs and the executable examples.

## Checked examples

- `(k,0,k)` for every `k ≥ 2`, including `(2,0,2)`: infinitely many positive cycles and no escaping tails. Repeated division reaches some `m` with `k ∤ m`, then the orbit alternates between `m` and `k*m`. Taking `m = k*i + 1` gives pairwise disjoint cycles.
- Opposite parity at `k=2`: if `a+b` is odd, every odd value stays odd, and the orbit escapes unless the affine rule is the identity.
- `(1,3,2)`: exactly two positive cycles. Lean checks both cycles and that every positive start reaches one of them.
- `(2,1,3)`: a positive cycle and escaping orbits coexist. Lean checks the cycle through 1 and escape for residue 2 mod 3.
- `(2,4,2)`: Lean checks that every positive odd orbit escapes. There is only one escaping tail up to eventual meeting.
- `(2,-2,2)`: the separate signed-offset example has strict two-step descent. It is outside the atlas grid.

See the [worked examples and definitions](docs/behavior.md). The classical cycle through 1 answers a cycle-existence question, not the classical conjecture that all starts reach it.

## What the experiment measures

Each triple has multiple proof questions: **does a positive cycle exist, does some positive start escape, does every positive start reach a cycle, and does every positive odd start escape?** Results are attached to a specific question. A periodic witness and an escaping witness can both be valid for the same parameters.

The planned search compares three approaches on the same frozen statements and resource budgets:

1. Deterministic certificate search for simple invariants, cycles, and descent rules.
2. A single AI proof attempt from a fixed prompt.
3. An AI agent that reads Lean's feedback and revises its proof within the budget.

A run records its method, budget, and outcome. We distinguish a verified proof, a verified counterexample, budget exhaustion, and an infrastructure error. This measures which certificates we **find**, not the length of a shortest possible proof. The checked results now in the repo are calibration cases; no comparative sweep has been run.

See [the benchmark protocol](docs/benchmark.md) for how to record and interpret runs.

## Interactive atlas

[Open the live Collatz Proof Atlas](https://thelivingbrian.github.io/collatz-parameter-space/).

Download or check out [`docs/atlas.html`](docs/atlas.html) and open it in a browser. Choose a modulus to explore its `(a, b)` slice. Color by orbit-count status (proven, conjectured, or unevaluated), or switch to a proof-search question. Select a cell to inspect its checked results or imported attempts. Search by exact cycle and escaping-tail counts `(c, e)` across all displayed moduli. The count grid and search share a catalog backed by the [documented count certificates](docs/behavior.md#exact-count-certificates). Proven counts also answer the yes/no questions they imply. Run logs are separate; they never change count status. It works offline and does not send run data anywhere. See the [run-log format](docs/benchmark.md#atlas-run-logs) to load results.
