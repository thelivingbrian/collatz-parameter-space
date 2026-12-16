"""Classify atlas cells for the (1,1) search and reproduce the search offline.

    python docs/build_atlas.py
    python docs/one_one_search.py --grid --box 100

With no flags, check only the finite observations for (6,4,4).
Hitting a limit never certifies escape, separation, or exact counts.
"""
import argparse
from collections import Counter
import json
from pathlib import Path

from additive import section
from single_tail_filter import classify, coprime_part


def power_witness(a, b, k):
    """Return d, r, x for power_not_one_one in CollatzParameterSpace.OneOneSearch.

    Call after classify, so b > 0 and its part coprime to ak is 1 or prime.
    If the first common exponent gives only 0 and 1, so do its multiples.
    """
    if b == 0:
        return None
    d = coprime_part(b, a * k)
    for r in range(1, d):
        if pow(a, r, d) == pow(k, r, d) == 1:
            for x in range(2, d):
                if pow(x, r, d) not in (0, 1):
                    return d, r, x
            break
    return None


def reduced(a, b, k):
    """Remove forced divisions (residue-escape.md), then use offset_scale_iff."""
    while a % k == 0 and b % k == 0:
        a, b = a // k, b // k
    return a, coprime_part(b, coprime_part(a, k)) if b else 0, k


def atlas_finding(cell):
    """Explain the (1,1) search decision without assigning any orbit counts.

    Lean evidence comes first: a modular proof with its witness, then a cycle
    bound. Python applies the written filters only where Lean excludes nothing,
    and groups the cells that remain.
    Finite orbit screens and conjectured counts play no part in this decision.
    """
    triple = cell["a"], cell["b"], cell["k"]
    pair = cell["counts"] or {}
    if pair.get("status") not in ("verified", "documented", "partial"):
        pair = {}
    proof = cell["oneOne"]
    if pair.get("c") == pair.get("e") == "1":
        if proof:
            raise ValueError(f"Contradictory (1,1) evidence for {triple}")
        return {"kind": "match"}
    if any(pair.get(key) not in (None, "1") for key in ("c", "e")):
        return {"kind": "count"}
    if proof:
        return {"kind": "power", "proof": proof}
    if any(int(pair.get(key) or 0) > 1 for key in ("cMin", "eMin")):
        return {"kind": "bound"}
    reason = classify(*triple)
    if reason != "unresolved":
        result = {"kind": "written", "reason": reason}
        if reason == "three or more invariant classes":
            a, b, k = triple
            result["divisor"] = coprime_part(b, a * k)
        return result
    return {"kind": "open", "representative": reduced(*triple)}


def grid():
    html = Path(__file__).resolve().parents[1] / "_site/index.html"
    data = html.read_text(encoding="utf-8").split('id="registry">', 1)[1]
    cells = json.loads(data.split("</script>", 1)[0])["cells"]
    remaining, bounds, modular, written = set(), set(), set(), set()
    for cell in cells:
        triple = cell["a"], cell["b"], cell["k"]
        pair = cell["counts"] or {}
        if pair.get("status") == "conjectured":
            pair = {}
        if any(pair.get(key) not in (None, "1") for key in ("c", "e")):
            continue
        remaining.add(triple)
        if any(int(pair.get(key) or 0) > 1 for key in ("cMin", "eMin")):
            bounds.add(triple)
        if cell["oneOne"]["kind"] == "power":
            modular.add(triple)
        if classify(*triple) != "unresolved":
            written.add(triple)
        elif bool(power_witness(*triple)) != (
            cell["oneOne"].get("proof", {}).get("source") == "power_not_one_one_of_check"
        ):
            # The wider sweep relies on this criterion.
            raise ValueError(f"Python and Lean disagree on the power rule at {triple}")
    survivors = remaining - bounds - modular - written
    print("After orbit counts", len(remaining))
    print("Excluded by Lean cycle bounds", len(bounds))
    print("Excluded by Lean modular rules", sorted(modular), "overlap", sorted(modular & bounds))
    print("Excluded only by written filters", sorted(written - bounds - modular))
    print("Unresolved", len(survivors), "reduced triples", len({reduced(*p) for p in survivors}))


def screen(a, b, k, starts=78, bits=512, fuel=1_000_000):
    """Follow each start until a meeting, a repeat, or a limit.

    Compare all visited values, even at unequal times. A cutoff path is
    unresolved and can still meet any other path above the height limit.
    The fuel limit is separate, since reaching it can truncate a path
    even below the height limit.
    """
    seen = set()
    cycle = cutoff = False
    for n in range(1, starts + 1):
        if n in seen:
            continue
        path = set()
        x = n
        while x not in seen and x not in path and x.bit_length() <= bits:
            if len(path) >= fuel:
                return "step limit"
            path.add(x)
            x = x // k if x % k == 0 else a * x + b
        if x in path:
            if cycle:
                return "two cycles found"
            cycle = True
        elif x not in seen:
            if cutoff:
                return "two paths reached height limit"
            cutoff = True
        seen.update(path)
    if cycle and cutoff:
        return "one cycle and one cutoff"
    return "cycle only" if cycle else "cutoff only"


def triples(limit):
    """All valid parameters with a, b and k at most the limit."""
    for k in range(2, limit + 1):
        for a in range(1, limit + 1):
            for b in range(limit + 1):
                yield a, b, k


def arithmetic_filter(a, b, k):
    """Name the first arithmetic test that excludes (1,1), or return None."""
    if a == 1 or b == 0:
        return "additive or zero offset"
    if classify(a, b, k) != "unresolved":
        return "single-tail.md"
    if power_witness(a, b, k):
        return "power invariant"
    return None


def modular_sweep(limit=100):
    """Count what the modular rule adds over a wider box. No orbits are run."""
    counts = Counter(arithmetic_filter(*triple) for triple in triples(limit))
    return {"limit": limit, "triples": sum(counts.values()), "excluded": counts["power invariant"]}


def box(limit):
    counts = Counter()
    matches = []
    extend = []
    for a, b, k in triples(limit):
        if reason := arithmetic_filter(a, b, k):
            counts[reason] += 1
        elif section(a, b, k).kind() != "undecided":
            counts["additive.md"] += 1
        else:
            result = screen(a, b, k)
            counts[result] += 1
            if result == "one cycle and one cutoff":
                matches.append((a, b, k))
            elif result == "step limit":
                print("Step limit", (a, b, k))
            if result not in ("two cycles found", "two paths reached height limit"):
                extend.append((a, b, k))
    print("Triples screened", sum(counts.values()), dict(counts))
    print("One observed cycle and one cutoff through start 78", matches)
    print("Reduced triples", sorted({reduced(*p) for p in matches}))
    # Adding starts cannot undo an observed repeat or join two disjoint
    # prefixes before the same height cutoff. Recheck every other case.
    extended = Counter(screen(*p, starts=1000) for p in extend)
    print("Extending the remaining cases to start 1000", dict(extended))


def next_value(a, b, k, n):
    return n // k if n % k == 0 else a * n + b


def values(a, b, k, n, steps):
    yield n
    for _ in range(steps):
        n = next_value(a, b, k, n)
        yield n


def long_run(a, b, k, starts, cycle_start, steps=100_000):
    """Follow two starts and report what was seen. This never certifies escape.

    The cycle start must be periodic, or finding its cycle will not finish.
    """
    left, right = (set(values(a, b, k, n, steps)) for n in starts)
    cycle = {cycle_start}
    x = next_value(a, b, k, cycle_start)
    while x != cycle_start:
        cycle.add(x)
        x = next_value(a, b, k, x)
    return {"starts": list(starts), "steps": steps,
            "distinct": [len(left), len(right)],
            "disjoint": left.isdisjoint(right),
            "avoidCycle": cycle.isdisjoint(left | right)}


def candidate():
    print("Cycle at (6,4,4)", list(values(6, 4, 4, 1, 5)))
    print("Step 14 from 15", list(values(6, 4, 4, 15, 14))[-1])
    hits = Counter()
    for n in range(1, 79):
        hits[next((x for x in values(6, 4, 4, n, 549) if x in (1, 274)), None)] += 1
    print("First hit within 549 steps from starts 1 to 78", dict(hits))
    run = long_run(6, 4, 4, (15, 79), 1)
    print("Distinct states from 15 and 79 including step zero", *run["distinct"])
    print("Disjoint prefixes", run["disjoint"])
    print("Both prefixes avoid the cycle", run["avoidCycle"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", action="store_true", help="read the locally built atlas")
    parser.add_argument("--box", type=int, metavar="N", help="screen 1<=a<=N, 0<=b<=N, 2<=k<=N")
    args = parser.parse_args()
    if args.grid:
        grid()
    if args.box is not None:
        if args.box < 2:
            parser.error("the box limit must be at least 2")
        box(args.box)
    candidate()
