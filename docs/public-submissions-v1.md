# Public proof submissions: v1 proposal

**Public intake is closed.** This proposal defines the mathematical contract and Atlas registration. Merging it does not authorize a pilot, enable uploads, or change permissions. The existing [PR workflow](../.github/workflows/lean.yml) builds checked-out repository code and runs Python and Node. It is unsuitable for processing untrusted submissions.

## Claim contract

The experiment uses the unaccelerated map on positive integers: divide by k if k divides n; otherwise take a·n+b. Valid parameters are natural numbers with a ≥ 1 and k ≥ 2 (so b ≥ 0). A cycle is counted up to rotation. For escaping starts, meeting at unequal iteration numbers still constitutes sharing a tail. Escape means tending to +∞, not merely reaching a large value.

[SubmissionSpecV1.lean](../CollatzParameterSpace/SubmissionSpecV1.lean) proposes a versioned Lean statement for exact **finite** pairs. To prove `HasExactCounts a b k c e`, give:

1. One representative in each of c positive cycles and a positive starting point in each of e escaping tails.
2. Proof that no two distinct representatives ever meet (allowing different numbers of steps).
3. Proof that every positive start eventually meets one of those representatives.

Coverage rules out (0,0). The checked controls establish (0,1) for (2,4,2) and exclude (1,1) for (1,3,2). The diagonal family (k,0,k) exercises both infinite cycles and no escape.

### Claim IDs and expected Lean types

Use the namespace `CollatzParameterSpace.SubmissionSpecV1`. For the first five IDs, a trusted checker validates natural-number metadata and constructs `Claim.statement a b k kind`. Each statement includes the domain bounds. Only the first accepts count fields. The last ID is global and takes no triple or counts. Reject unknown IDs, missing fields, or extra parameters.

| ID | Lean kind or global proposition | Conclusion |
| --- | --- | --- |
| `exact-finite-pair` | `.exactFinitePair c e` | Exact finite pair, including (1,1) |
| `infinite-cycles` | `.infiniteCycles` | c = ∞ |
| `infinite-escape` | `.infiniteEscape` | e = ∞ |
| `unique-cycle` | `.uniqueCycle` | c = 1 |
| `no-escape` | `.noEscape` | e = 0 |
| `no-one-one` | `¬ ExistsOneOne` | No valid triple realizes (1,1) |

For infinity, give a natural-number-indexed family with pairwise nonmeeting orbits. The domain is countable, so this suffices. Infinitely many starts that merge into one tail do not suffice. For uniqueness, exhibit a periodic point and show every periodic point meets it. A global exclusion must cover all valid parameters, including those outside the grid.

A maintainer can register a cell theorem with `CountEvidence.claim` in [Atlas.lean](../Atlas.lean). A single coordinate has its own **Partial (Lean)** status. The other coordinate stays unknown. Exact pairs require evidence for both coordinates. Global and family results can be reviewed in Lean even when the display has no corresponding cell.

## Submission shape

After a separate launch decision, use fork PRs, with the same rules for humans and AI agents. Start with one open submission per contributor and a maintainer-approved queue, not a public execution endpoint.

- State the claim ID and spec revision, the triple and counts (when applicable), a short argument, and any human/AI contribution disclosure.
- Submit Lean source importing only the pinned allowlisted base modules; no new packages, build instructions, changed checker, or changed workflows in the submission. The checker derives the expected type from the claim and metadata, not from a theorem statement supplied by the contributor. Freeze the input to the spec commit, Lean toolchain, submission commit, and source digest.
- Keep observations and incomplete proofs separate. Record the verified statement and reproducibility metadata in a maintainer-reviewed manifest; the static Atlas would show accepted results only. Keep unsolicited proof submissions separate from fixed-budget benchmark runs.

## Hosting and verification

Keep GitHub Pages for the presentation and GitHub for the intake queue. Do not add a compute service, accept uploads on Pages, or have untrusted PRs publish results. For the first pilot, review PRs before dispatching checks from trusted base code. Do not run scripts, build instructions, or workflows supplied by the submission. In particular, do not check out and execute untrusted PR code under a privileged trigger such as `pull_request_target`. See GitHub's [secure Actions guidance](https://docs.github.com/en/actions/reference/security/secure-use) and [fork-run approvals](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/approve-runs-from-forks). Review the existing CI and fork approval settings before advertising the pilot.

The checker must treat Lean source as untrusted code during parsing and elaboration. Run in a fresh, disposable, isolated environment with no network, secrets, or repository write access; use read-only pinned dependencies, bounded scratch space and logs, and hard process, memory, CPU, and wall-clock limits enforced outside Lean. Keep any eventual publishing step separate. A Lean proof check is evidence of mathematical correctness under the trusted assumptions; it is not a sandbox or an intake rate limit.

Require the expected theorem type in the pinned environment, and inspect the theorem's transitive [axiom dependencies](https://lean-lang.org/doc/reference/latest/Axioms). The initial allowlist is `propext`, `Quot.sound`, and `Classical.choice`; reject `sorryAx`, compiler-trust axioms, and unapproved additions. Fail closed on missing checks. A maintainer reviews the proposed result and updates the public manifest only after an independent replay. The isolated verifier and manifest ingestion are proposed work, not implemented here.

## Cost and longer proofs

The public queue and the runner need separate limits. Apply a global cap on scheduled jobs, deduplicate frozen inputs, and do not rerun a job on every new push. Example pilot defaults to calibrate: at most two concurrent checks, 64 KiB of source, 30 seconds wall time, and 1 GiB of RAM per standard attempt. Bound output and set a Lean heartbeat budget as an additional guard, not a substitute for external limits. Pin the policy version and record resource usage so results are reproducible.

A short source file can elaborate into a huge proof; a long but straightforward script can be cheap. A proof that exceeds a budget is **not checked under this budget**, not false or disqualified as mathematics. Provide a separate maintainer-approved budget for promising oversized submissions, using the same theorem and axiom checks. Authors can also factor proofs into independently checkable lemmas. A higher-budget check can add a theorem to the public catalog, but cannot retroactively become a result from the standard benchmark budget.

## Launch gates

Before an invitation, maintainers must:

- Separate the intake queue from ordinary PR builds. Verify fork approval settings and ensure candidate changes cannot trigger the general build or publication.
- Implement the isolated verifier and replay the controls above. Test wrong types, invalid metadata, disallowed axioms, resource exhaustion and failed isolation. A missing or failed check must never produce a verified label.
- Independently replay accepted proofs and review manifest ingestion and source links. Record toolchain, spec, input digests, resource limits, claim and outcome.
- Make an explicit pilot decision. Start with a small batch and measure queue load and review time before expanding.

Consider a dedicated verification service only if those measurements justify one; Pages can still serve the Atlas.
