# Collatz Parameter Space

An AI-driven theorem-proving experiment for generalized Collatz maps. The goal is to map which parameter triples yield to which proof techniques, and to measure what an AI proof search adds beyond deterministic baselines. Lean checks the certificates; an AI-generated explanation or a long simulation does not count as a proof.

The experiment uses the unaccelerated map on positive integers:

    T(a,b,k; n) = n / k  if k divides n
                  a*n+b  otherwise

The parameter domain is a ≥ 1, b ≥ 0, and k ≥ 2. The point (3, 1, 2) is the classical Collatz map. The Lean implementation uses natural numbers, so positivity and valid parameters are part of the experiment's domain, not implicit restrictions of the function.

## Research goal: one cycle and one escaping tail

Find a triple `(a, b, k)` with exactly one positive cycle and exactly one escaping tail class, or prove that no such triple exists in the stated parameter domain. Write this target as `(c, e) = (1, 1)`. Cycles are counted up to rotation. Two escaping starts count as the same tail if some iterate of one equals some iterate of the other, not necessarily at the same step.

A successful existence proof must identify the cycle and an escaping start and show that every positive start eventually meets one of those two orbits. Finding examples of both behaviors, or seeing no others in a finite search, does not establish the exact counts. This is a project target, not a claim that such a triple is known or that the problem is open in the literature.

The [additive mechanism conjecture](docs/additive.md) asks whether finitely many nonzero escaping tails require a translation after grouping steps. Any (1,1) example must have an escaping orbit whose branch choices are never eventually periodic. The general conjecture remains unresolved. The Atlas also searches for expanding returns involving divisions and checks successful certificates in Lean.

The [search for one cycle and one escaping tail](docs/one-one-search.md) reduces the 126 remaining grid cells to 49 triples to investigate. It explains why the finite observations at (6,4,4) leave the exact counts open.

## Proof submission status

The [v1 claim contract](docs/public-submissions-v1.md) is available for review. **Public proof intake is closed.** The ordinary PR build runs repository code. An isolated verifier and a separate launch decision are still required.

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
- `(2,1,3)` and `(3,1,4)`: Lean verifies the exact pair (1,∞) in both cases.
- `(3,1,k)` for every k > 2: infinitely many escaping tails. At k = 2, Lean proves the equivalence between the classical conjecture and the exact pair (1,0). The conjecture remains open.
- `(2,8,4)`: Lean verifies (0,3). Each odd n advances to n+6 in three steps. The same three branches at (6,8,4) give 9n+14 and infinitely many escaping tails.
- `(2,4,2)`: Lean checks that every positive odd orbit escapes. Lean verifies the exact pair (0,1), including coverage of every positive start.
- Residue-tree certificates: Lean checks exact pairs for 148 further grid cells, including `(2,8,10) = (3,∞)` and `(2,8,8) = (3,0)`. Every class of starts either reaches a trapped residue or descends below a bound, and a finite check below the bound finds all cycles. See [the method](docs/descent-tree.md).
- Invariant divisors: if d > 1 divides b and is coprime to a and k, the multiples of d form a copy of `(a, b/d, k)` that no other start meets. A `(1,1)` example of this kind forces `(a, b/d, k)` to be exactly `(1,0)` or `(0,1)`. For `(7,3,2)`, the cycle through 3 lies in the copy of `(7,1,2)`.
- `(2,-2,2)`: the separate signed-offset example has strict two-step descent. It is outside the atlas grid.

See the [residue proof, grid counts and written extensions](docs/residue-escape.md) and the [worked examples and definitions](docs/behavior.md). The classical cycle through 1 answers a cycle-existence question, not the classical conjecture that all starts reach it.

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

Move the vertical slider to change the modulus while keeping the same multiplier and offset. Select a cell to plot an orbit, change its start or step limit, and inspect individual values with the pointer or arrow keys. The browser uses exact integers for the trajectory. A repeated state identifies a cycle for that start. Reaching the step limit leaves escape undecided.

The grid shows `B(a,b,k) = (c,e)`. Expand **Find by orbit counts** to search all slices, or switch to **Proof questions** for individual claims. A Lean-verified answer to a question can coexist with a conjectured pair. [Written count proofs](docs/behavior.md#exact-count-certificates) and implications from counts have separate labels. [Run logs](docs/benchmark.md#atlas-run-logs) stay in the browser and never change count status.

Choose **Explore (1,1)** to see which cells remain open and why others are ruled out. Filter by **Remaining candidates** or **One per group** to browse across moduli. Select **Modular exclusions** to inspect the Lean proofs, or **Inspect (6,4,4)** to plot its cycle and two orbits that may escape. This view keeps exclusions separate from exact counts.

### Build and extend the atlas

With Lean installed, run these commands from the repository root. The build needs Python 3.9+ and the tests use Node 20+.

```sh
python3 docs/build_atlas.py
node docs/test_atlas.mjs
```

Open `_site/index.html` directly for offline use. The build embeds the registry into the [HTML template](docs/atlas.html). GitHub Actions rebuilds and tests this file on pull requests and publishes it to Pages on pushes to main.

Register new proofs in [Atlas.lean](Atlas.lean) under `baseline`. The `checked` function preserves existing certificates and checks the residue trap rule on the remaining cells. Supply evidence at the cell's parameters and the theorem name for the source link. A family rule covers all matching cells in the grid. For example, `diagonal_behavior` supplies the exact pair for every displayed `(k,0,k)`. Use `CountEvidence.claim` for a v1 finite pair or a single coordinate. A partial proof appears as e.g. `(?,∞)` under **Partial (Lean)**. A Lean-verified lower bound on a missing count appears as `≥n`, for example `(≥1,?)` at (7,3,2) and `(≥3,?)` at (5,1,2). `withCycleBound` searches small starts for cycles, and [`atLeastCycles_of_check`](CollatzParameterSpace/CountBounds.lean) proves that the cycles it reports are periodic and pairwise disjoint. A bound never satisfies an exact count search and never replaces a written or conjectured pair. The **All proven pairs** filter requires both counts. `oneOneAnswer` tries the [modular rule](docs/one-one-search.md#what-lean-rules-out) against (1,1) at every cell, so new exclusions of this kind need no registration. `caseStudy` supplies the numbers shown for (6,4,4), each tied to its theorem. Add informal certificates and conjectures separately under `literature`. The exporter evaluates registered rules only. It does not discover unregistered theorems.
