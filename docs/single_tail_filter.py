"""Reproduce the written (1,1) exclusions. This script does not register proofs."""
from collections import Counter
import json
from math import gcd, isqrt
from pathlib import Path


def coprime_part(n, base):
    """Largest divisor of a positive integer n coprime to base."""
    while (factor := gcd(n, base)) > 1:
        n //= factor
    return n


def classify(a, b, k):
    if b == 0:
        return "zero offset"
    g = a // coprime_part(a, k)
    if b % g or (b // g) % k == 0:
        return "injective return"
    m = coprime_part(b, a * k)
    if any(m % p == 0 for p in range(2, isqrt(m) + 1)):
        return "three or more invariant classes"
    return "unresolved"


def main():
    html = (Path(__file__).resolve().parents[1] / "_site/index.html").read_text()
    registry = html.split('id="registry">', 1)[1].split("</script>", 1)[0]
    cells = json.loads(registry)["cells"]
    totals = Counter()
    for cell in cells:
        pair = cell["counts"]
        # A conjecture never excludes a candidate. Only use a proved
        # coordinate when that coordinate alone is incompatible with 1.
        if pair and pair["status"] != "conjectured":
            if any(pair[key] not in (None, "1") for key in ("c", "e")):
                continue
        totals[classify(cell["a"], cell["b"], cell["k"])] += 1
    print("Before written filters", sum(totals.values()))
    for reason, count in sorted(totals.items()):
        print(reason, count)


if __name__ == "__main__":
    main()
