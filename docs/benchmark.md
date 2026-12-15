# Benchmark protocol

Status: proposed protocol. No experimental runs are reported in this repository yet.

## Freeze the challenge

Before a run, record the repository commit, Lean version, parameter grid, permitted imports and exact proposition for each instance. A witnessed cycle, divergence from specified starts, and eventual entry into a cycle from every positive start are different tasks. Do not substitute one for another after a run starts.

Use the checked odd-residue theorem as a positive control and (1, 0, 2) as a negative control for **universal odd-start escape**. For classical (3, 1, 2), cycle existence is proved, universal odd-start escape is false, and eventual entry into the cycle through 1 from every positive start is open. Keep those labels separate.

## Compare methods under a fixed budget

Compare a deterministic certificate search, a fixed-prompt proof attempt, and a compiler-feedback loop as separate methods. Predeclare wall time and machine resources for all methods, and model/version, prompt, and attempt or token caps where applicable. Keep the challenge definitions and checker read-only to the proof generator. Validate against the frozen statement and reject proof holes or extra axioms.

Record the parameter triple, statement identifier, method, outcome, time, toolchain, and proof or log reference. Report proof, counterexample, budget exhausted, and infrastructure error separately. Bounded orbit simulations are observations, not universal proofs.

The atlas can report the first successful method in a declared ordering or the shortest certificate *found* under a stated representation and budget. It does not estimate the length of a globally shortest proof or establish a lower bound.

## Atlas run logs

The viewer displays one claim over all triples at a time. Supported claim identifiers are `some-positive-cycle-exists`, `some-positive-start-escapes`, `all-positive-starts-eventually-periodic`, and `all-positive-odd-starts-diverge`. The last identifier is unchanged, so existing version-1 logs still load. Importing a log switches to its question; attempts do not spill into other questions. It displays integer parameters `1 ≤ a ≤ 11`, `0 ≤ b ≤ 10`, and `2 ≤ k ≤ 10`. This is the initial viewer range, not a frozen experimental grid. The built-in colors show the Lean parity theorem, cycle witnesses, and selected orbit classifications; they do not represent a parameter sweep.

Use the viewer's template or the following version-1 JSON structure. The record below illustrates the format only and is not a result:

```json
{
  "schemaVersion": 1,
  "claim": "all-positive-odd-starts-diverge",
  "runId": "example-not-a-result",
  "records": [
    {
      "a": 3, "b": 1, "k": 2,
      "method": "compiler-feedback",
      "outcome": "budget-exhausted",
      "budgetSeconds": 30,
      "elapsedSeconds": 30,
      "reference": "optional path to a proof or log"
    }
  ]
}
```

Allowed outcomes are `proof`, `counterexample`, `budget-exhausted`, and `error`. List multiple attempts at the same triple as separate records. Imports are labeled as reported results, never as built-in Lean checks. When multiple reported statuses exist, the grid prioritizes a reported proof or counterexample over a timeout, then an error; the detail view shows every attempt. Keep richer run metadata and evidence alongside the JSON in the experiment repository. A log is limited to 5,000 records and 2 MB.
