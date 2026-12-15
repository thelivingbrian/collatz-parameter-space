import CollatzParameterSpace.Behavior

namespace CollatzParameterSpace

section
variable {k m : Nat}

private theorem diagonal_down (hk : 2 ≤ k) (m : Nat) :
    step k 0 k (k * m) = m := by
  simp [step, Nat.mul_div_cancel_left m (show 0 < k by omega)]

theorem diagonal_periodic (hk : 2 ≤ k) (hm : m % k ≠ 0) :
    PeriodicStart k 0 k m := by
  have hp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  refine ⟨hp, 2, by decide, ?_⟩
  have up : step k 0 k m = k * m := by simp [step, hm]
  simp only [orbit, up, diagonal_down hk]

theorem diagonal_reaches_cycle (hk : 2 ≤ k) (n : Nat) (hn : 0 < n) :
    ∃ t, PeriodicStart k 0 k (orbit k 0 k n t) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % k = 0
    · have he : k * (n / k) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
      have hp : 0 < n / k := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, Nat.mul_zero] at he
        omega
      obtain ⟨t, ht⟩ := ih (n / k) (Nat.div_lt_self hn hk) hp
      refine ⟨1 + t, ?_⟩
      rw [orbit_add, show orbit k 0 k n 1 = n / k by simp [orbit, step, h]]
      exact ht
    · exact ⟨0, diagonal_periodic hk h⟩

private theorem diagonal_values (hk : 2 ≤ k) (hm : m % k ≠ 0) (t : Nat) :
    orbit k 0 k m t = m ∨ orbit k 0 k m t = k * m := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [orbit]
    rcases ih with h | h
    · right
      simp [h, step, hm]
    · left
      rw [h, diagonal_down hk]

/-- Infinitely many positive cycles, distinguished even up to rotation,
and no positive escaping starts. -/
def InfinitelyManyCyclesNoEscape (a b k : Nat) : Prop :=
  (∃ f : Nat → Nat, (∀ i, PeriodicStart a b k (f i)) ∧
    ∀ i j s t, orbit a b k (f i) s = orbit a b k (f j) t → i = j) ∧
  ∀ n, 0 < n → ¬ Escapes a b k n

theorem diagonal_behavior (hk : 2 ≤ k) : InfinitelyManyCyclesNoEscape k 0 k := by
  let f := fun i : Nat => k * i + 1
  have hf (i : Nat) : f i % k ≠ 0 := by
    simp [f, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k from hk)]
  have inj {i j} (h : f i = f j) : i = j :=
    Nat.eq_of_mul_eq_mul_left (show 0 < k by omega) (Nat.add_right_cancel h)
  constructor
  · refine ⟨f, fun i => diagonal_periodic hk (hf i), ?_⟩
    intro i j s t h
    rcases diagonal_values hk (hf i) s with hi | hi <;>
      rcases diagonal_values hk (hf j) t with hj | hj <;> rw [hi, hj] at h
    · exact inj h
    · exact False.elim (hf i (by rw [h, Nat.mul_mod_right]))
    · exact False.elim (hf j (by rw [← h, Nat.mul_mod_right]))
    · exact inj (Nat.eq_of_mul_eq_mul_left (by omega) h)
  · intro n hn
    obtain ⟨t, ht⟩ := diagonal_reaches_cycle hk n hn
    exact eventually_periodic_not_escapes k 0 k n t ht

theorem two_zero_two_behavior : InfinitelyManyCyclesNoEscape 2 0 2 :=
  diagonal_behavior (by decide)

end
end CollatzParameterSpace
