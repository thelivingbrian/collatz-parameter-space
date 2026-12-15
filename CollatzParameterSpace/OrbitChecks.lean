import CollatzParameterSpace.Dynamics

namespace CollatzParameterSpace

-- Check the unaccelerated convention and both branches at k = 3.
example : orbit 3 1 2 1 3 = 1 := by decide
example : step 3 1 3 9 = 3 := by decide
example : step 3 1 3 10 = 31 := by decide

-- Boundary control: without the growth hypothesis, an odd residue can be fixed.
example : orbit 1 0 2 7 40 = 7 := by decide

-- Exercise both ways to satisfy the strict-growth hypothesis.
example : 101 ≤ orbit 1 2 2 1 100 :=
  (odd_orbit_growth 1 2 1 100 (by decide) (by decide) (by decide) (by decide)).2

example : 45 ≤ orbit 3 0 2 5 40 :=
  (odd_orbit_growth 3 0 5 40 (by decide) (by decide) (by decide) (by decide)).2

-- (2, 1, 2) uses the added even-multiplier, odd-offset case.
example : 101 ≤ orbit 2 1 2 1 100 :=
  (odd_orbit_growth_of_sum_odd 2 1 1 100 (by decide) (by decide) (by decide) (by decide)).2

-- The signed-offset example tests odd, even-to-odd, and even-to-even starts.
example : stepTwoMinusTwo (stepTwoMinusTwo 7) = 6 := by decide
example : stepTwoMinusTwo (stepTwoMinusTwo 10) = 8 := by decide
example : stepTwoMinusTwo (stepTwoMinusTwo 8) = 2 := by decide

end CollatzParameterSpace
