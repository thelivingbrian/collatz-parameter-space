# A lower bound for power moduli

**Claim.** Let a ≥ 2 and k = a^r with integer r ≥ 1. If the number e of
escaping tails is positive and finite, the number c of cycles is finite
and e ≥ 2c+1. In particular e = 1 forces c = 0. This is a paper proof,
not a Lean certificate. It makes no assertion for general k.

Write S_j = 1+a+…+a^(j−1), with S_0 = 0. If k does not divide b,
then b S_r is nonzero modulo k since S_r is coprime to a. This residue
is fixed by the affine rule since a S_r+1 = S_r+a^r. All its positive
members escape, and one tail contains only O(log X) such members up to X
by injectivity and exponential growth. Hence e is infinite.

Otherwise write b = k B. Consider the map F from a start to its state
immediately after the next division. Put j = max {i ≤ r : a^i divides n}.
Since affine iteration t times gives a^t n + k B S_t, the first division
occurs after exactly r−j affine steps. Thus

    F(n) = n/a^j + B S_(r−j).

This includes j = r. Every block has length at most r+1. Sampling after
divisions preserves meeting classes because a common state has a common
next division. It preserves escape because intermediate affine steps never
decrease the value. Each original cycle has a division, so taking its
post-division states gives exactly one F-cycle and expanding recovers it.

For B = 0, F repeatedly removes powers of a until it reaches a fixed
point, so e = 0. Assume B > 0. Set

    h = B S_r,  D = B S_(r−1) = (h−B)/a,  g = gcd(a,h) = gcd(a,B).

On nonmultiples of a, F adds h. On multiples it is at most n/a + D.
An addition ray never reaches a multiple of a precisely when g does not
divide its start. All other starts hit one in at most a/g−1 additions.
From a start x through those additions and one multiple-of-a step the
result is at most

    (x + (a/g−1)h)/a + D.

This bound is strictly below x for x > L and at most L for x ≤ L, where

    L = ((a/g−1)h + aD)/(a−1).

Thus infinitely many such blocks imply eventual periodicity by boundedness.
The only escaping tails are the rays, one per residue modulo h not divisible
by g. Therefore e = h(g−1)/g. Assume e > 0, so g ≥ 2.

Every F-cycle contains a multiple n of a. Its predecessor block began at
a value at most L (apply the preceding contraction to the largest block
start on the cycle). Thus n ≤ L+(a/g−1)h. Moreover g divides F(n), since
otherwise the cycle escapes. As g divides B, the exact formula for F
implies g divides n/a^j. In particular **ag divides n**, even when j = r.
Different cycles require different such n. Consequently

    c ≤ (L+(a/g−1)h)/(ag)
      = ((a/g−1)h + D)/(g(a−1))
      < ((a/2−1)h + h/2)/(g(a−1))
      = h/(2g) ≤ e/2.

The strict inequality uses D < h/a ≤ h/2. Integrality proves the claim.

For example (2,8,4) has h = 6 and g = 2. The only possible multiple on
a cycle is 4 by the bound, but F(4) = 1 starts an escaping ray. Thus
(c,e) = (0,3). When r = 1 the formula recovers the forced-division
reduction to multiplier one.
