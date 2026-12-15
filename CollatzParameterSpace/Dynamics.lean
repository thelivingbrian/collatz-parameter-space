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

/-- At modulus two, an odd multiplier and even offset preserve oddness.
If the affine branch is not the identity, the orbit grows by at least one per step. -/
theorem odd_orbit_growth (a b n t : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hn : n % 2 = 1)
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
    · rw [Nat.add_mod, Nat.mul_mod a m 2, ha, hb, hm]
    · have ha1 : 1 ≤ a := by omega
      rcases hg with h | h
      · have hmul : 2 * m ≤ a * m := Nat.mul_le_mul_right m (by omega)
        omega
      · have hmul : 1 * m ≤ a * m := Nat.mul_le_mul_right m ha1
        omega

/-- For every threshold, every sufficiently late iterate is at least that large. -/
theorem odd_orbit_diverges (a b n : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hn : n % 2 = 1)
    (hg : 1 < a ∨ 0 < b) :
    ∀ bound : Nat, ∃ start : Nat, ∀ t : Nat, start ≤ t → bound ≤ orbit a b 2 n t := by
  intro bound
  refine ⟨bound, ?_⟩
  intro t ht
  have h := (odd_orbit_growth a b n t ha hb hn hg).2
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

end CollatzParameterSpace
