import CollatzParameterSpace.SubmissionSpecV1

namespace CollatzParameterSpace

/-- After t mandatory divisions the scaled value reaches its original value. -/
theorem strip_power (a b k t y : Nat) (hk : 2 ≤ k) :
    orbit a b k (k^t * y) t = y := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    have h : step a b k (k * (k^t * y)) = k^t * y := by
      simp [step, Nat.mul_div_cancel_left _ (show 0 < k by omega)]
    rw [Nat.pow_succ, Nat.mul_comm (k^t) k, Nat.mul_assoc,
      show t+1 = 1+t by omega, orbit_add]
    change orbit a b k (step a b k (k * (k^t * y))) t = y
    rw [h, ih]

/-- Write a = g*u, b = g*B. If k^t = 1+u*d, then z = k^t*x+d*B
takes one affine step and t divisions to g*(u*x+B). The first equality
locates z in a residue class independent of x when u is invertible mod k.
For k ∤ x the destination is also the next state of x. -/
theorem lifted_preimage (g u B k t d x : Nat) (hk : 2 ≤ k) (ht : 0 < t)
    (hB : B % k ≠ 0) (hpow : k^t = 1 + u*d) :
    let z := k^t*x + d*B
    u*z+B = k^t*(u*x+B) ∧ z%k ≠ 0 ∧
      orbit (g*u) (g*B) k z (1+t) = (g*u)*x+g*B := by
  let z := k^t*x + d*B
  have eq : u*z+B = k^t*(u*x+B) := by
    unfold z
    rw [Nat.mul_add u, Nat.mul_left_comm u, Nat.add_assoc,
      ← Nat.mul_assoc u d, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.add_comm (u*d), ← hpow, Nat.mul_add]
  have hn : z%k ≠ 0 := by
    intro hz
    have dvd : k ∣ k^t := by
      cases t with
      | zero => omega
      | succ j => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    have rem := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans dvd (Nat.dvd_mul_right (k^t) (u*x+B)))
    rw [← eq, Nat.add_mod, Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod,
      Nat.zero_add, Nat.mod_mod] at rem
    exact hB rem
  have first : orbit (g*u) (g*B) k z 1 = k^t*((g*u)*x+g*B) := by
    change step (g*u) (g*B) k z = _
    rw [step, if_neg hn, Nat.mul_assoc, ← Nat.mul_add, eq, Nat.mul_left_comm g,
      Nat.mul_add g, Nat.mul_assoc g]
  refine ⟨eq, hn, ?_⟩
  change orbit (g*u) (g*B) k z (1+t) = _
  rw [orbit_add, first, strip_power _ _ _ _ _ hk]

end CollatzParameterSpace
