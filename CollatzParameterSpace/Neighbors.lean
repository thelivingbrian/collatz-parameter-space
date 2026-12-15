import CollatzParameterSpace.ResidueEscape

namespace CollatzParameterSpace
open SubmissionSpecV1

-- For an odd divisor d > 1, the class (d-1)/2 is fixed modulo d.
private theorem odd_divisor_trap {k d : Nat} (hd : 1 < d) (odd : d % 2 = 1)
    (dvd : d ∣ k) : AffineTrap 3 1 k (d/2) (fun n => n % d = d/2) := by
  have lt : d/2 < d := by omega
  constructor
  · intro i
    obtain ⟨u, hu⟩ := dvd
    rw [hu, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  · intro n hn h
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dvd (Nat.dvd_of_mod_eq_zero h))
    omega
  · intro n hn
    have eq : (3*n+1)%d = (3*(n%d)+1)%d := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (3*(n%d)) 1, Nat.mul_mod 3 (n%d),
        Nat.mod_mod]
    rw [eq, hn, show 3*(d/2)+1 = d/2+d*1 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

-- The remaining moduli admit the 2 ↔ 3 trap modulo four.
private theorem four_trap {k : Nat} (h : k%4 = 0) :
    AffineTrap 3 1 k 2 (fun n => 2 ≤ n%4) := by
  constructor
  · intro i
    rw [Nat.add_mod, Nat.mul_mod, h]
    simp
  · intro n hn hz
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h)
      (Nat.dvd_of_mod_eq_zero hz))
    omega
  · intro n hn
    rcases show n%4 = 2 ∨ n%4 = 3 by omega with h2 | h3 <;> omega

/-- Every modulus above the classical one admits infinitely many escaping tails. -/
theorem three_one_infinite_tails (k : Nat) (hk : 2 < k) :
    Claim.statement 3 1 k .infiniteEscape := by
  refine ⟨by decide, by omega, ?_⟩
  by_cases h4 : k%4 = 0
  · exact (four_trap h4).infinite (by decide) (by omega)
  by_cases h2 : k%2 = 1
  · exact (odd_divisor_trap (by omega) h2 (Nat.dvd_refl k)).infinite (by decide) (by omega)
  · have dvd : k/2 ∣ k := ⟨2, by omega⟩
    exact (odd_divisor_trap (by omega) (by omega) dvd).infinite (by decide) (by omega)

private theorem eventually_meet_or_escape {a k : Nat}
    (trap : ∀ n, 1 < n → n % k ≠ 0 → n % k ≠ 1 → Escapes a 1 k n)
    (down : ∀ n, 1 < n → n % k = 0 ∨ n % k = 1 →
      ∃ t, 0 < orbit a 1 k n t ∧ orbit a 1 k n t < n)
    (n : Nat) (hn : 0 < n) :
    Meets a 1 k n 1 ∨ Escapes a 1 k n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n; exact Or.inl (meets_refl _ _ _ _)
    by_cases hr : n % k = 0 ∨ n % k = 1
    · obtain ⟨t, hp, hl⟩ := down n (by omega) hr
      rcases ih _ hl hp with h | h
      · obtain ⟨s, u, h⟩ := h
        exact Or.inl ⟨t+s, u, by rw [orbit_add, h]⟩
      · right
        intro bound
        obtain ⟨s, hs⟩ := h bound
        refine ⟨t+s, ?_⟩
        intro j hj
        have he := hs (j-t) (by omega)
        rw [← orbit_add, show t + (j-t) = j by omega] at he
        exact he
    · exact Or.inr (trap n (by omega) (by omega) (by omega))

theorem three_one_four_unique :
    PeriodicStart 3 1 4 1 ∧
    ∀ n, PeriodicStart 3 1 4 n → Meets 3 1 4 n 1 := by
  refine ⟨⟨by decide, 2, by decide, by decide⟩, ?_⟩
  intro n h
  apply Or.resolve_right _ (periodicStart_not_escapes _ _ _ _ h)
  refine eventually_meet_or_escape ?_ ?_ n h.1
  · intro m hm h0 h1
    exact (four_trap (k := 4) rfl).escapes (by decide) (by omega)
  · intro m hm hr
    rcases hr with h0 | h1
    · refine ⟨1, ?_⟩
      simp only [orbit, step, if_pos h0]; omega
    · refine ⟨2, ?_⟩
      have hn : m%4 ≠ 0 := by omega
      have hz : (3*m+1)%4 = 0 := by omega
      simp only [orbit, step, if_neg hn, if_pos hz]; omega

theorem two_one_three_unique :
    PeriodicStart 2 1 3 1 ∧
    ∀ n, PeriodicStart 2 1 3 n → Meets 2 1 3 n 1 := by
  refine ⟨two_one_three_periodic, ?_⟩
  intro n h
  apply Or.resolve_right _ (periodicStart_not_escapes _ _ _ _ h)
  refine eventually_meet_or_escape ?_ ?_ n h.1
  · exact fun m _ h0 h1 => two_one_three_escape m (by omega)
  · intro m hm hr
    rcases hr with h0 | h1
    · refine ⟨1, ?_⟩
      simp only [orbit, step, if_pos h0]; omega
    · refine ⟨2, ?_⟩
      have hn : m%3 ≠ 0 := by omega
      have hz : (2*m+1)%3 = 0 := by omega
      simp only [orbit, step, if_neg hn, if_pos hz]; omega

/-- Two independent v1 claims give the exact pair (1,∞). -/
def OneInfinite (a b k : Nat) : Prop :=
  Claim.statement a b k .uniqueCycle ∧ Claim.statement a b k .infiniteEscape

theorem three_one_four_counts : OneInfinite 3 1 4 :=
  ⟨⟨by decide, by decide, 1, three_one_four_unique⟩, three_one_infinite_tails 4 (by decide)⟩

theorem two_one_three_counts : OneInfinite 2 1 3 :=
  ⟨⟨by decide, by decide, 1, two_one_three_unique⟩,
    checked_infinite_escape (by decide) (by decide) (by decide)⟩

end CollatzParameterSpace

namespace CollatzParameterSpace.SubmissionSpecV1

/-- Equivalence only. Neither direction assumes a resolution of Collatz. -/
theorem classical_exact_iff : HasExactCounts 3 1 2 1 0 ↔
    ∀ n, 0 < n → ∃ t, orbit 3 1 2 n t = 1 := by
  constructor
  · rintro ⟨_, _, rep, _, _, _, covers⟩ n hn
    have hit (m : Nat) (hm : 0 < m) : Meets 3 1 2 m (rep (.inl 0)) := by
      obtain ⟨i, hi⟩ := covers m hm
      cases i with
      | inl i =>
        rw [Subsingleton.elim i 0] at hi
        exact hi
      | inr j => exact Fin.elim0 j
    obtain ⟨s, t, h⟩ := meets_trans (hit n hn) (meets_symm (hit 1 (by decide)))
    have reps (i : Nat) : orbit 3 1 2 1 (3*i) = 1 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Nat.mul_succ, orbit_add, ih]; rfl
    exact ⟨s + 2*t, by rw [orbit_add, h, ← orbit_add, show t + 2*t = 3*t by omega, reps]⟩
  · intro all
    refine ⟨by decide, by decide, fun _ => 1, fun _ => classical_periodic,
      fun i => Fin.elim0 i, ?_, ?_⟩
    · intro i j _
      cases i with
      | inr i => exact Fin.elim0 i
      | inl i =>
        cases j with
        | inr j => exact Fin.elim0 j
        | inl j => congr 1; exact Subsingleton.elim i j
    · intro n hn
      obtain ⟨t, ht⟩ := all n hn
      exact ⟨.inl 0, t, 0, ht⟩
end CollatzParameterSpace.SubmissionSpecV1
