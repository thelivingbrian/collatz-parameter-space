"""Finite tests from additive.md, independent of the Lean Atlas exporter.

Usage: python3 docs/additive.py 4 224 16
       python3 docs/additive.py --check-grid
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import count
import json
from math import gcd, lcm
from pathlib import Path


def factors(n):
    """Prime exponents of a positive integer. Intended for small parameters."""
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def exact(n, d):
    q, rem = divmod(n, d)
    if rem:
        raise ArithmeticError(f"{n} is not divisible by {d}")
    return q


@dataclass(frozen=True)
class Section:
    divisions: int
    affines: int
    scale: int
    multiplier: int
    offset: int
    modulus: int

    def kind(self):
        """A nonzero residue cycle gives a synchronized branch pattern."""
        m, v, d = self.multiplier, self.offset, self.modulus
        if m == 1:
            if not v:
                return "identity"
            return "translation" if gcd(v, d) > 1 else "bounded"
        done = {0}
        for start in range(1, d):
            path = set()
            x = start
            while x not in done:
                if x in path:
                    return "expansion"
                path.add(x)
                x = (m * x + v) % d
            done.update(path)
        return "undecided"


def section(a, b, k):
    """Compute a return schedule using only integer and rational arithmetic."""
    if a < 1 or b < 0 or k < 2:
        raise ValueError("expected a >= 1, b >= 0 and k >= 2")
    A, K = factors(a), factors(k)
    rho = min(Fraction(A.get(p, 0), e) for p, e in K.items())
    rate = rho
    if b:
        B = factors(b)
        for j in range(1, rho.denominator + 1):
            for p, e in K.items():
                allowance = (B.get(p, 0) + (j - 1) * A.get(p, 0)) // e
                rate = min(rate, Fraction(allowance, j))
    r, s = rate.numerator, rate.denominator
    scale, offset = 1, 0
    for j in range(1, s + 1):
        needed = k ** ((j*r + s - 1) // s)
        scale = lcm(scale, needed // gcd(needed, a**j))
        offset += exact(b * a**(j-1), k ** (j*r // s))
    return Section(r, s, scale, exact(a**s, k**r), exact(offset, scale), exact(k, scale))


def finite_counts(a, b, k, block):
    """Count cycles from the original map between successive section visits."""
    if block.multiplier != 1:
        raise ValueError("requires a section with multiplier one")
    if b == 0:
        return "∞", "0"
    d, jump, scale = block.modulus, block.offset, block.scale
    tails = jump - jump // gcd(jump, d)
    limit = d*d*jump // (d-1)
    seen = set()
    cycles = 0
    for q in range(1, limit + 1):
        if q % d == 0 or q in seen:
            continue
        path = set()
        while q <= limit and q not in seen:
            if q in path:
                cycles += 1
                break
            path.add(q)
            n = scale * q
            while True:
                n = n // k if n % k == 0 else a*n+b
                if n % scale == 0 and n % k != 0:
                    break
            q = n // scale
        seen.update(path)
    return str(cycles), str(tails)


def scan(a, b, k):
    """Independent simultaneous search. Stop on first return or all losses."""
    active = {r: (r, 1) for r in range(1, k)}
    for length in count(1):
        for r, (x, m) in list(active.items()):
            if x % k:
                x, m = a*x+b, a*m
            elif m % k:
                del active[r]
                continue
            else:
                x, m = x // k, m // k
            if x % k == r:
                if m > 1:
                    return "expansion", length
                return ("identity" if x == r else "translation"), length
            active[r] = x, m
        if not active:
            return "loss", length


def check_box(stop):
    """Compare the two decisions. A loss is inconclusive about aperiodic escape."""
    totals = Counter()
    for k in range(2, stop + 1):
        for a in range(2, stop + 1):
            for b in range(stop + 1):
                kind = section(a, b, k).kind()
                observed, _ = scan(a, b, k)
                expected = "loss" if kind in ("bounded", "undecided") else kind
                if observed != expected:
                    raise AssertionError((a, b, k, kind, observed))
                totals[kind] += 1
    print("Compared", sum(totals.values()), "triples", dict(totals))


def check_grid():
    html = (Path(__file__).resolve().parents[1] / "_site/index.html").read_text()
    cells = json.loads(html.split('id="registry">', 1)[1].split("</script>", 1)[0])["cells"]
    totals = Counter()
    for cell in cells:
        triple = (cell["a"], cell["b"], cell["k"])
        block = section(*triple)
        kind = block.kind()
        totals[kind] += 1
        pair = cell["counts"] or {}
        if block.multiplier == 1:
            expected = finite_counts(*triple, block)
            if (pair.get("c"), pair.get("e")) != expected:
                raise AssertionError((triple, pair, expected))
        elif kind == "expansion" and pair.get("e") != "∞":
            raise AssertionError((triple, pair))
    print("Checked", len(cells), "Atlas cells", dict(totals))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("triple", nargs="*", type=int)
    parser.add_argument("--check-grid", action="store_true")
    parser.add_argument("--check-box", type=int, metavar="N")
    args = parser.parse_args()
    if args.check_grid:
        check_grid()
    if args.check_box is not None:
        if args.check_box < 2:
            parser.error("N must be at least two")
        check_box(args.check_box)
    if args.triple or not (args.check_grid or args.check_box):
        if len(args.triple) != 3:
            parser.error("supply a b k or a check option")
        try:
            block = section(*args.triple)
        except ValueError as exc:
            parser.error(str(exc))
        print(block)
        print(block.kind())
        if block.multiplier == 1:
            c, e = finite_counts(*args.triple, block)
            print(f"Exact (c,e) = ({c},{e})")
        elif block.kind() == "expansion":
            print("e = ∞")
        else:
            print("No eventually periodic escaping branch sequence. Escape remains undecided.")


if __name__ == "__main__":
    main()
