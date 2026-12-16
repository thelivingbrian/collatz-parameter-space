# Contributing proofs

Public proof intake is still closed. These steps apply to ordinary project
PRs. See the [submission proposal](docs/public-submissions-v1.md) for the
requirements for a public verifier.

## Keep a proof PR independent

1. Start from current `main`. Add a uniquely named module under
   `CollatzParameterSpace/`, importing only the existing modules you need.
   The default build discovers new files there without a shared import edit.
2. Give the theorem a descriptive name. In the PR description, link the claim
   or definition and state the domain, parameters, and conclusion. Distinguish
   a bound or exclusion from an exact count.
3. Run `lake build` with the pinned toolchain. A proof-only change can stop
   here. It does not need changes to the root imports, README, UI, or grid totals.

For Atlas registration, a maintainer can batch the imports into
`CollatzParameterSpace.lean`, add evidence in `Atlas.lean`, and update the
[Atlas tests and documentation](README.md#build-and-extend-the-atlas) together.
Run `python3 docs/build_atlas.py`, `python3 docs/one_one_search.py --grid`,
and `node docs/test_atlas.mjs` on the combined results. If a PR depends on
another branch, retarget it to `main` after that branch merges.

## What the build checks

The default `lake build` treats warnings as errors and runs `proofAudit`.
Building an individual Lake module alone skips the audit. The audit covers
`Atlas.lean`, `CollatzParameterSpace.lean`, and all modules under
`CollatzParameterSpace/`. It checks compiled safe declarations, including
private helpers, and follows dependencies using Lean's axiom collector.
Only `propext`, `Quot.sound`, and `Classical.choice` are permitted. This
rejects `sorryAx` (including `sorry` and `admit`), new axioms, and proofs
relying on compiler trust such as `native_decide`. Compiler-generated unsafe
declarations cannot be used by safe proofs and are skipped as audit roots.
Run `python3 scripts/test_proof_audit.py` to exercise the guard in a temporary
project.

Review the actual theorem type and its definitions against the intended claim.
Check for extra hypotheses, changes to the domain or semantics, and executable
code. Lean can run code during elaboration. The ordinary build runs the
checkout's own configuration and checker, so it cannot establish the safety
of an untrusted checkout. Review changes to build files, tooling, imports,
and shared definitions separately. The isolated verifier and independent
claim matching in the proposal remain future work.
