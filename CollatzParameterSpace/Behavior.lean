import CollatzParameterSpace.Dynamics

namespace CollatzParameterSpace

/-- The orbit leaves every bounded set for good. -/
def Escapes (a b k n : Nat) : Prop :=
  ∀ bound : Nat, ∃ start : Nat, ∀ t : Nat, start ≤ t → bound ≤ orbit a b k n t

/-- A positive starting point that returns to itself after a positive time. -/
def PeriodicStart (a b k n : Nat) : Prop :=
  0 < n ∧ ∃ period : Nat, 0 < period ∧ orbit a b k n period = n

theorem orbit_add (a b k n s t : Nat) :
    orbit a b k n (s + t) = orbit a b k (orbit a b k n s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step a b k (orbit a b k n (s + t)) = step a b k (orbit a b k (orbit a b k n s) t)
    rw [ih]

theorem identity_periodic (k : Nat) (hk : 2 ≤ k) :
    PeriodicStart 1 0 k 1 := by
  refine ⟨by decide, 1, by decide, ?_⟩
  have hm : 1 % k ≠ 0 := by
    rw [Nat.mod_eq_of_lt (show 1 < k by omega)]
    decide
  simp [orbit, step, hm]

theorem identity_start_one_never_escapes (k : Nat) (hk : 2 ≤ k) :
    ¬ Escapes 1 0 k 1 := by
  have hm : 1 % k ≠ 0 := by
    rw [Nat.mod_eq_of_lt (show 1 < k by omega)]
    decide
  have fixed (t : Nat) : orbit 1 0 k 1 t = 1 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [orbit, ih, step, hm]
  intro h
  obtain ⟨t, ht⟩ := h 2
  have hb := ht t (Nat.le_refl t)
  rw [fixed t] at hb
  omega

theorem classical_periodic : PeriodicStart 3 1 2 1 := by
  exact ⟨by decide, 3, by decide, by decide⟩

theorem one_three_periodic_one : PeriodicStart 1 3 2 1 := by
  exact ⟨by decide, 3, by decide, by decide⟩

theorem one_three_periodic_three : PeriodicStart 1 3 2 3 := by
  exact ⟨by decide, 2, by decide, by decide⟩

theorem one_three_reaches_cycle (n : Nat) (hn : 0 < n) :
    ∃ t : Nat, orbit 1 3 2 n t = 1 ∨ orbit 1 3 2 n t = 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : n ≤ 3
    · have hs : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hs with eq | eq | eq
      · subst n
        exact ⟨0, Or.inl rfl⟩
      · subst n
        exact ⟨1, Or.inl (by decide)⟩
      · subst n
        exact ⟨0, Or.inr rfl⟩
    · by_cases he : n % 2 = 0
      · have hs : orbit 1 3 2 n 1 = n / 2 := by simp [orbit, step, he]
        obtain ⟨t, ht⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨1 + t, ?_⟩
        simpa only [orbit_add, hs] using ht
      · have hs : orbit 1 3 2 n 2 = (n + 3) / 2 := by
          have hm : (n + 3) % 2 = 0 := by omega
          simp [orbit, step, he, hm]
        obtain ⟨t, ht⟩ := ih ((n + 3) / 2) (by omega) (by omega)
        refine ⟨2 + t, ?_⟩
        simpa only [orbit_add, hs] using ht

theorem two_one_three_periodic : PeriodicStart 2 1 3 1 := by
  exact ⟨by decide, 2, by decide, by decide⟩

theorem periodicStart_not_escapes (a b k n : Nat) (h : PeriodicStart a b k n) :
    ¬ Escapes a b k n := by
  obtain ⟨_, p, hp, hreturn⟩ := h
  have repeatPeriod (j : Nat) : orbit a b k n (j * p) = n := by
    induction j with
    | zero => simp [orbit]
    | succ j ih => rw [Nat.succ_mul, orbit_add, ih, hreturn]
  intro he
  obtain ⟨t, ht⟩ := he (n + 1)
  have hle : t ≤ t * p := by
    simpa using Nat.mul_le_mul_left t (show 1 ≤ p by omega)
  have h := ht (t * p) hle
  rw [repeatPeriod t] at h
  omega

/-- An orbit that reaches a positive cycle cannot escape. -/
theorem eventually_periodic_not_escapes (a b k n t : Nat)
    (h : PeriodicStart a b k (orbit a b k n t)) : ¬ Escapes a b k n := by
  intro he
  apply periodicStart_not_escapes a b k (orbit a b k n t) h
  intro bound
  obtain ⟨start, hs⟩ := he bound
  refine ⟨start, ?_⟩
  intro j hj
  rw [← orbit_add]
  exact hs (t + j) (by omega)

theorem one_three_all_eventually_periodic (n : Nat) (hn : 0 < n) :
    ∃ t, PeriodicStart 1 3 2 (orbit 1 3 2 n t) := by
  obtain ⟨t, ht | ht⟩ := one_three_reaches_cycle n hn
  · exact ⟨t, ht.symm ▸ one_three_periodic_one⟩
  · exact ⟨t, ht.symm ▸ one_three_periodic_three⟩

/-- The residue two modulo three is invariant and increases at each step. -/
theorem two_one_three_escape (n : Nat) (hn : n % 3 = 2) : Escapes 2 1 3 n := by
  have growth (t : Nat) : (orbit 2 1 3 n t) % 3 = 2 ∧ n + t ≤ orbit 2 1 3 n t := by
    induction t with
    | zero => exact ⟨hn, Nat.le_refl n⟩
    | succ t ih =>
      let m := orbit 2 1 3 n t
      have hm : m % 3 = 2 := ih.1
      have hl : n + t ≤ m := ih.2
      have hne : m % 3 ≠ 0 := by omega
      change (step 2 1 3 m) % 3 = 2 ∧ n + (t + 1) ≤ step 2 1 3 m
      simp only [step, if_neg hne]
      exact ⟨by omega, by omega⟩
  intro bound
  refine ⟨bound, ?_⟩
  intro t ht
  have h := (growth t).2
  omega

theorem two_four_odd_pair (n : Nat) (hn : n % 2 = 1) :
    orbit 2 4 2 n 2 = n + 2 := by
  have he : (2 * n + 4) % 2 = 0 := by omega
  have hne : n % 2 ≠ 0 := by omega
  simp only [orbit, step, if_neg hne, if_pos he]
  omega

theorem two_four_even_time (n t : Nat) (hn : n % 2 = 1) :
    orbit 2 4 2 n (2 * t) = n + 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 2 by omega, orbit_add, ih,
      two_four_odd_pair (n + 2 * t) (by omega)]
    omega

theorem two_four_odd_escape (n : Nat) (hn : n % 2 = 1) : Escapes 2 4 2 n := by
  intro bound
  refine ⟨bound, ?_⟩
  intro t ht
  by_cases he : t % 2 = 0
  · rw [show t = 2 * (t / 2) by omega, two_four_even_time n (t / 2) hn]
    omega
  · have hodd : (n + 2 * (t / 2)) % 2 ≠ 0 := by omega
    calc
      bound ≤ 2 * (n + 2 * (t / 2)) + 4 := by omega
      _ = orbit 2 4 2 n t := by
        conv => rhs; rw [show t = 2 * (t / 2) + 1 by omega]
        rw [orbit, two_four_even_time n (t / 2) hn]
        simp only [step, if_neg hodd]

end CollatzParameterSpace
