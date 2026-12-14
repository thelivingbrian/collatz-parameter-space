# Benchmark protocol

Status: proposed protocol. No experimental runs are reported in this repository yet.

## Freeze the challenge

Before a run, record the repository commit, Lean version, parameter grid, permitted imports and exact proposition for each instance. A witnessed cycle, divergence from specified starts, and eventual entry into a cycle from every positive start are different tasks. Do not substitute one for another after a run starts.

Use the checked odd-residue theorem as a positive control and (1, 0, 2) with an odd start as a counterexample to the same divergence claim when the strict-growth premise is removed. Keep (3, 1, 2) separate as an open reference point, not as a labeled negative.

## Compare methods under a fixed budget

Compare a deterministic certificate search, a fixed-prompt proof attempt, and a compiler-feedback loop as separate methods. Predeclare wall time and machine resources for all methods, and model/version, prompt, and attempt or token caps where applicable. Keep the challenge definitions and checker read-only to the proof generator. Validate against the frozen statement and reject proof holes or extra axioms.

Record the parameter triple, statement identifier, method, outcome, time, toolchain, and proof or log reference. Report proof, counterexample, budget exhausted, and infrastructure error separately. Bounded orbit simulations are observations, not universal proofs.

The atlas can report the first successful method in a declared ordering or the shortest certificate *found* under a stated representation and budget. It does not estimate the length of a globally shortest proof or establish a lower bound.
