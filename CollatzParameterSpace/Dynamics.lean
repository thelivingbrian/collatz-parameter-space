import Lean

namespace CollatzParameterSpace

/-- One unaccelerated step: divide by `k` on residue zero; otherwise apply `a*n+b`.
The experiment uses `a ≥ 1`, `k ≥ 2`, and positive starting values. -/
def step (a b k n : Nat) : Nat :=
  if n % k = 0 then n / k else a * n + b

/-- The value after exactly `t` applications of `step`. -/
def orbit (a b k n : Nat) : Nat → Nat
  | 0 => n
  | t + 1 => step a b k (orbit a b k n t)

/-- At modulus two, opposite-parity coefficients preserve oddness.
If the affine branch is not the identity, the orbit grows by at least one per step. -/
theorem odd_orbit_growth_of_sum_odd (a b n t : Nat)
    (ha : 1 ≤ a) (hab : (a + b) % 2 = 1) (hn : n % 2 = 1)
    (hg : 1 < a ∨ 0 < b) :
    (orbit a b 2 n t) % 2 = 1 ∧ n + t ≤ orbit a b 2 n t := by
  induction t with
  | zero => exact ⟨hn, Nat.le_refl n⟩
  | succ t ih =>
    let m := orbit a b 2 n t
    have hm : m % 2 = 1 := ih.1
    have hmpos : 0 < m := by omega
    have hbound : n + t ≤ m := ih.2
    have hstep : step a b 2 m = a * m + b := by simp [step, hm]
    change step a b 2 m % 2 = 1 ∧ n + (t + 1) ≤ step a b 2 m
    rw [hstep]
    constructor
    · have hmul : (a * m) % 2 = a % 2 := by
        rw [Nat.mul_mod a m 2, hm, Nat.mul_one, Nat.mod_mod]
      rw [Nat.add_mod, hmul, ← Nat.add_mod]
      exact hab
    · rcases hg with h | h
      · have hmul : 2 * m ≤ a * m := Nat.mul_le_mul_right m (by omega)
        omega
      · have hmul : 1 * m ≤ a * m := Nat.mul_le_mul_right m ha
        omega

/-- For every threshold, every sufficiently late iterate is at least that large. -/
theorem odd_orbit_diverges_of_sum_odd (a b n : Nat)
    (ha : 1 ≤ a) (hab : (a + b) % 2 = 1) (hn : n % 2 = 1)
    (hg : 1 < a ∨ 0 < b) :
    ∀ bound : Nat, ∃ start : Nat, ∀ t : Nat, start ≤ t → bound ≤ orbit a b 2 n t := by
  intro bound
  refine ⟨bound, ?_⟩
  intro t ht
  have h := (odd_orbit_growth_of_sum_odd a b n t ha hab hn hg).2
  omega

/-- The original odd-multiplier, even-offset special case. -/
theorem odd_orbit_growth (a b n t : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hn : n % 2 = 1)
    (hg : 1 < a ∨ 0 < b) :
    (orbit a b 2 n t) % 2 = 1 ∧ n + t ≤ orbit a b 2 n t :=
  odd_orbit_growth_of_sum_odd a b n t (by omega) (by omega) hn hg

/-- The original odd-multiplier, even-offset divergence result. -/
theorem odd_orbit_diverges (a b n : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hn : n % 2 = 1)
    (hg : 1 < a ∨ 0 < b) :
    ∀ bound : Nat, ∃ start : Nat, ∀ t : Nat, start ≤ t → bound ≤ orbit a b 2 n t :=
  odd_orbit_diverges_of_sum_odd a b n (by omega) (by omega) hn hg

/-- The separate signed-offset example (2, -2, 2) maps naturals to naturals.
Odd inputs are at least one, so the natural subtraction is exact on that branch. -/
def stepTwoMinusTwo (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 2 * n - 2

/-- Every positive input decreases strictly after two applications. -/
theorem two_minus_two_descent (n : Nat) (hn : 0 < n) :
    stepTwoMinusTwo (stepTwoMinusTwo n) < n := by
  by_cases he : n % 2 = 0
  · simp only [stepTwoMinusTwo, if_pos he]
    by_cases hh : (n / 2) % 2 = 0
    · rw [if_pos hh]
      omega
    · rw [if_neg hh]
      omega
  · have hnext : (2 * n - 2) % 2 = 0 := by omega
    simp only [stepTwoMinusTwo, if_neg he, if_pos hnext]
    omega

/-- The degenerate odd branch is the identity at modulus two. -/
theorem odd_orbit_identity (n t : Nat) (hn : n % 2 = 1) :
    orbit 1 0 2 n t = n := by
  induction t with
  | zero => rfl
  | succ t ih => simp [orbit, ih, step, hn]

/-- Starting from one is a counterexample to divergence for (1, 0, 2). -/
theorem identity_start_one_not_divergent :
    ¬ (∀ bound : Nat, ∃ start : Nat, ∀ t : Nat, start ≤ t → bound ≤ orbit 1 0 2 1 t) := by
  intro h
  obtain ⟨start, hstart⟩ := h 2
  have hbound := hstart start (Nat.le_refl start)
  rw [odd_orbit_identity 1 start (by decide)] at hbound
  omega

/-- The known 1 → 4 → 2 → 1 cycle refutes universal odd-start divergence.
It does not prove that all classical Collatz orbits reach that cycle. -/
theorem classical_start_one_not_divergent :
    ¬ (∀ bound : Nat, ∃ start : Nat, ∀ t : Nat, start ≤ t → bound ≤ orbit 3 1 2 1 t) := by
  have hcycle (t : Nat) :
      orbit 3 1 2 1 t = 1 ∨ orbit 3 1 2 1 t = 4 ∨ orbit 3 1 2 1 t = 2 := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      change step 3 1 2 (orbit 3 1 2 1 t) = 1 ∨
        step 3 1 2 (orbit 3 1 2 1 t) = 4 ∨ step 3 1 2 (orbit 3 1 2 1 t) = 2
      rcases ih with h | h | h <;> rw [h] <;> decide
  intro h
  obtain ⟨start, hstart⟩ := h 5
  have hbound := hstart start (Nat.le_refl start)
  rcases hcycle start with h' | h' | h' <;> omega

end CollatzParameterSpace
