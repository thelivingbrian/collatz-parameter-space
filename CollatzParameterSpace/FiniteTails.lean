import CollatzParameterSpace.SubmissionSpecV1

namespace CollatzParameterSpace
open SubmissionSpecV1

/-- Every positive orbit reaches the odd section. -/
private theorem hitsOdd (n : Nat) (pos : 0 < n) :
    ∃ t, orbit 2 8 4 n t % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n % 2 = 1
    · exact ⟨0, odd⟩
    by_cases h : n % 4 = 0
    · obtain ⟨t, ht⟩ := ih (n/4) (by omega) (by omega)
      refine ⟨1+t, ?_⟩
      rw [orbit_add, show orbit 2 8 4 n 1 = n/4 by simp [orbit, step, h]]
      exact ht
    · refine ⟨2, ?_⟩
      have he : (2*n+8)%4 = 0 := by omega
      simp only [orbit, step, if_neg h, if_pos he]
      omega

theorem two_eight_four_odd (n j : Nat) (odd : n%2 = 1) :
    orbit 2 8 4 n (3*j) = n+6*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (n+6*j)%4 ≠ 0 := by omega
    have h1 : (2*(n+6*j)+8)%4 ≠ 0 := by omega
    have h2 : (2*(2*(n+6*j)+8)+8)%4 = 0 := by omega
    rw [Nat.mul_succ, orbit_add, ih]
    simp only [orbit, step, if_neg h, if_neg h1, if_pos h2]
    omega

private theorem positions (n t : Nat) (odd : n%2 = 1) :
    t ≤ orbit 2 8 4 n t ∧
    (orbit 2 8 4 n t % 2 = 1 → orbit 2 8 4 n t % 6 = n%6) := by
  have h : (n+6*(t/3))%4 ≠ 0 := by omega
  have h1 : (2*(n+6*(t/3))+8)%4 ≠ 0 := by omega
  rcases show t = 3*(t/3) ∨ t = 3*(t/3)+1 ∨ t = 3*(t/3)+2 by omega with h0 | h0 | h0
  · rw [h0, two_eight_four_odd n _ odd]
    omega
  · rw [h0, orbit, two_eight_four_odd n _ odd, step, if_neg h]
    omega
  · rw [h0, orbit, orbit, two_eight_four_odd n _ odd]
    simp only [step, if_neg h, if_neg h1]
    omega

/-- Three odd residue classes modulo six give the three distinct tails. -/
theorem two_eight_four_counts : HasExactCounts 2 8 4 0 3 := by
  let rep : Sum (Fin 0) (Fin 3) → Nat := Sum.elim Fin.elim0 (fun i => 2*i.val+1)
  refine ⟨by decide, by decide, rep, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    change 0 < 2*i.val+1 ∧ Escapes _ _ _ (2*i.val+1)
    exact ⟨by omega, fun bound => ⟨bound, fun t ht =>
      Nat.le_trans ht (positions _ t (by omega : (2*i.val+1)%2 = 1)).1⟩⟩
  · rintro (i|i) (j|j) h
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 j
    change Meets 2 8 4 (2*i.val+1) (2*j.val+1) at h
    obtain ⟨s,t,eq⟩ := h
    have pos : 0 < orbit 2 8 4 (2*i.val+1) s := by
      cases s with
      | zero => simp [orbit]
      | succ s =>
        exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ s)
          (positions _ (s+1) (by omega : (2*i.val+1)%2 = 1)).1
    obtain ⟨u,odd⟩ := hitsOdd _ pos
    have same : orbit 2 8 4 (2*i.val+1) (s+u) = orbit 2 8 4 (2*j.val+1) (t+u) := by
      rw [orbit_add, eq, ← orbit_add]
    rw [← orbit_add] at odd
    have hi := (positions _ _ (by omega : (2*i.val+1)%2 = 1)).2 odd
    rw [same] at odd hi
    have hj := (positions _ _ (by omega : (2*j.val+1)%2 = 1)).2 odd
    have : i = j := Fin.ext (by omega)
    rw [this]
  · intro n pos
    obtain ⟨s,odd⟩ := hitsOdd n pos
    let m := orbit 2 8 4 n s
    have ho : m%2 = 1 := odd
    let i : Fin 3 := ⟨m%6/2, by omega⟩
    refine ⟨.inr i, s, 3*(m/6), ?_⟩
    change m = orbit 2 8 4 (2*i.val+1) _
    rw [two_eight_four_odd _ _ (by omega)]
    simp only [i]
    omega

end CollatzParameterSpace
