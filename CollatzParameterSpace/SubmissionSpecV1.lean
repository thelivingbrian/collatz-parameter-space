import CollatzParameterSpace.Diagonal

namespace CollatzParameterSpace.SubmissionSpecV1
open CollatzParameterSpace

/-- The two orbits meet, possibly at different times. -/
def Meets (a b k x y : Nat) : Prop :=
  ∃ s t, orbit a b k x s = orbit a b k y t

theorem meets_refl (a b k x : Nat) : Meets a b k x x :=
  ⟨0, 0, rfl⟩

theorem meets_symm {a b k x y : Nat} (h : Meets a b k x y) : Meets a b k y x := by
  obtain ⟨s, t, h⟩ := h
  exact ⟨t, s, h.symm⟩

theorem meets_trans {a b k x y z : Nat}
    (hxy : Meets a b k x y) (hyz : Meets a b k y z) : Meets a b k x z := by
  obtain ⟨s, t, hxy⟩ := hxy
  obtain ⟨u, v, hyz⟩ := hyz
  by_cases h : t ≤ u
  · refine ⟨s + (u - t), v, ?_⟩
    rw [orbit_add, hxy, ← orbit_add, show t + (u - t) = u by omega, hyz]
  · refine ⟨s, v + (t - u), ?_⟩
    rw [orbit_add, ← hyz, ← orbit_add, show u + (t - u) = t by omega, hxy]

/-- Exact finite counts, witnessed by distinct representatives covering every positive start.
The left indices pick positive periodic points; the right indices pick positive escaping starts. -/
def HasExactCounts (a b k c e : Nat) : Prop :=
  1 ≤ a ∧ 2 ≤ k ∧
    ∃ rep : Sum (Fin c) (Fin e) → Nat,
      (∀ i, PeriodicStart a b k (rep (.inl i))) ∧
      (∀ i, 0 < rep (.inr i) ∧ Escapes a b k (rep (.inr i))) ∧
      (∀ i j, Meets a b k (rep i) (rep j) → i = j) ∧
      (∀ n, 0 < n → ∃ i, Meets a b k n (rep i))

/-- The project target. This definition asserts no result by itself. -/
def ExistsOneOne : Prop :=
  ∃ a b k : Nat, HasExactCounts a b k 1 1

/-- Count components by an infinite family of mutually disjoint forward orbits.
Positive starts form a countable set, so an injection suffices. -/
def InfinitelyMany (a b k : Nat) (qualifies : Nat → Prop) : Prop :=
  ∃ f : Nat → Nat, (∀ i, qualifies (f i)) ∧
    ∀ i j, Meets a b k (f i) (f j) → i = j

def InfiniteCycles (a b k : Nat) : Prop :=
  InfinitelyMany a b k (PeriodicStart a b k)

def InfiniteEscape (a b k : Nat) : Prop :=
  InfinitelyMany a b k (fun n => 0 < n ∧ Escapes a b k n)

def UniqueCycle (a b k : Nat) : Prop :=
  ∃ x, PeriodicStart a b k x ∧ ∀ n, PeriodicStart a b k n → Meets a b k n x

def NoEscape (a b k : Nat) : Prop :=
  ∀ n, 0 < n → ¬ Escapes a b k n

/-- Metadata for a claim about one triple. Only finite pairs take count arguments. -/
inductive Claim where
  | exactFinitePair (c e : Nat)
  | infiniteCycles
  | infiniteEscape
  | uniqueCycle
  | noEscape

/-- The verifier supplies the triple and claim. The global no-one-one target is
`¬ ExistsOneOne` and takes no parameters. -/
def Claim.statement (a b k : Nat) : Claim → Prop
  | .exactFinitePair c e => HasExactCounts a b k c e
  | .infiniteCycles => 1 ≤ a ∧ 2 ≤ k ∧ InfiniteCycles a b k
  | .infiniteEscape => 1 ≤ a ∧ 2 ≤ k ∧ InfiniteEscape a b k
  | .uniqueCycle => 1 ≤ a ∧ 2 ≤ k ∧ UniqueCycle a b k
  | .noEscape => 1 ≤ a ∧ 2 ≤ k ∧ NoEscape a b k

/-- Reuse the existing diagonal certificate for both independent claims. -/
theorem diagonal_claims {k : Nat} (hk : 2 ≤ k) :
    Claim.statement k 0 k .infiniteCycles ∧ Claim.statement k 0 k .noEscape := by
  obtain ⟨⟨f, hf, disjoint⟩, bounded⟩ := diagonal_behavior hk
  refine ⟨⟨by omega, hk, f, hf, ?_⟩, ⟨by omega, hk, bounded⟩⟩
  rintro i j ⟨s, t, h⟩
  exact disjoint i j s t h

private theorem two_four_reaches_odd (n : Nat) (hn : 0 < n) :
    ∃ t m, m % 2 = 1 ∧ orbit 2 4 2 n t = m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n % 2 = 1
    · exact ⟨0, n, odd, rfl⟩
    · have even : n % 2 = 0 := by omega
      have next : orbit 2 4 2 n 1 = n / 2 := by simp [orbit, step, even]
      obtain ⟨t, m, hm, h⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨1 + t, m, hm, ?_⟩
      rw [orbit_add, next, h]

/-- Calibration: a single escaping tail and no positive cycle. -/
theorem two_four_exact_counts : HasExactCounts 2 4 2 0 1 := by
  refine ⟨by decide, by decide, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro _
    exact ⟨show 0 < (1 : Nat) by decide, two_four_odd_escape 1 (by decide)⟩
  · intro i j _
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i =>
      cases j with
      | inl j => exact Fin.elim0 j
      | inr j => congr 1; exact Subsingleton.elim i j
  · intro n hn
    obtain ⟨t, m, hm, h⟩ := two_four_reaches_odd n hn
    refine ⟨.inr 0, t, 2 * (m / 2), ?_⟩
    rw [h, two_four_even_time 1 (m / 2) (by decide)]
    omega

/-- Negative control: the checked two-cycle example has no escaping starts. -/
theorem one_three_not_one_one : ¬ HasExactCounts 1 3 2 1 1 := by
  rintro ⟨_, _, rep, _, escapes, _, _⟩
  obtain ⟨pos, escape⟩ := escapes 0
  obtain ⟨t, periodic⟩ := one_three_all_eventually_periodic _ pos
  exact eventually_periodic_not_escapes _ _ _ _ t periodic escape

end CollatzParameterSpace.SubmissionSpecV1
