import CollatzParameterSpace.ResidueEscape

/-!
# Invariant divisors

Let `d` be coprime to `k`. Multiplying by `d` sends orbits of `(a, b, k)` to orbits of
`(a, d*b, k)`: divisibility by `k` is unchanged and `a*(d*n) + d*b = d*(a*n + b)`. If `d` is
also coprime to `a`, divisibility by `d` is invariant under `(a, d*b, k)`, so multiples and
nonmultiples of `d` never meet. The map on multiples of `d` is then a copy of `(a, b, k)`.
-/

namespace CollatzParameterSpace
open SubmissionSpecV1

variable {a b k d : Nat}

/-- Cancel a factor coprime to the divisor. -/
theorem dvd_of_dvd_mul_coprime {d k m : Nat} (h : Nat.gcd d k = 1) (hd : d ∣ k * m) : d ∣ m := by
  have := Nat.dvd_gcd (Nat.dvd_mul_right d m) hd
  rwa [Nat.gcd_mul_right, h, Nat.one_mul] at this

theorem dvd_mul_iff_coprime {d k m : Nat} (h : Nat.gcd d k = 1) : d ∣ k * m ↔ d ∣ m :=
  ⟨dvd_of_dvd_mul_coprime h, fun hm => Nat.dvd_mul_left_of_dvd hm k⟩

/-! ## Multiples of `d` copy `(a, b, k)` -/

theorem step_scale (hdk : Nat.gcd d k = 1) (n : Nat) :
    step a (d*b) k (d*n) = d * step a b k n := by
  have iff : k ∣ d*n ↔ k ∣ n := dvd_mul_iff_coprime (by rw [Nat.gcd_comm]; exact hdk)
  unfold step
  by_cases h : n % k = 0
  · have hd : (d*n) % k = 0 := Nat.mod_eq_zero_of_dvd (iff.mpr (Nat.dvd_of_mod_eq_zero h))
    rw [if_pos hd, if_pos h, Nat.mul_div_assoc d (Nat.dvd_of_mod_eq_zero h)]
  · have hd : ¬ (d*n) % k = 0 := fun hz => h (Nat.mod_eq_zero_of_dvd
      (iff.mp (Nat.dvd_of_mod_eq_zero hz)))
    rw [if_neg hd, if_neg h, Nat.mul_add, Nat.mul_left_comm]

theorem orbit_scale (hdk : Nat.gcd d k = 1) (n t : Nat) :
    orbit a (d*b) k (d*n) t = d * orbit a b k n t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit, ih, step_scale hdk, orbit]

theorem periodic_scale_iff (hd : 0 < d) (hdk : Nat.gcd d k = 1) (n : Nat) :
    PeriodicStart a (d*b) k (d*n) ↔ PeriodicStart a b k n := by
  unfold PeriodicStart
  simp only [orbit_scale hdk]
  constructor
  · rintro ⟨hpos, p, hp, h⟩
    exact ⟨Nat.pos_of_mul_pos_left hpos, p, hp, Nat.eq_of_mul_eq_mul_left hd h⟩
  · rintro ⟨hpos, p, hp, h⟩
    exact ⟨Nat.mul_pos hd hpos, p, hp, by rw [h]⟩

theorem escapes_scale_iff (hd : 0 < d) (hdk : Nat.gcd d k = 1) (n : Nat) :
    Escapes a (d*b) k (d*n) ↔ Escapes a b k n := by
  unfold Escapes
  simp only [orbit_scale hdk]
  constructor
  · intro h bound
    obtain ⟨s, hs⟩ := h (d * bound)
    exact ⟨s, fun t ht => Nat.le_of_mul_le_mul_left (hs t ht) hd⟩
  · intro h bound
    obtain ⟨s, hs⟩ := h bound
    refine ⟨s, fun t ht => Nat.le_trans (hs t ht) ?_⟩
    simpa using Nat.mul_le_mul_right (orbit a b k n t) (show 1 ≤ d from hd)

theorem meets_scale_iff (hd : 0 < d) (hdk : Nat.gcd d k = 1) (x y : Nat) :
    Meets a (d*b) k (d*x) (d*y) ↔ Meets a b k x y := by
  unfold Meets
  simp only [orbit_scale hdk]
  constructor
  · rintro ⟨s, t, h⟩
    exact ⟨s, t, Nat.eq_of_mul_eq_mul_left hd h⟩
  · rintro ⟨s, t, h⟩
    exact ⟨s, t, by rw [h]⟩

/-- Disjoint cycles of `(a, b, k)` give disjoint cycles of `(a, d*b, k)`. -/
theorem infiniteCycles_scale (hd : 0 < d) (hdk : Nat.gcd d k = 1)
    (h : InfiniteCycles a b k) : InfiniteCycles a (d*b) k := by
  obtain ⟨f, hf, disjoint⟩ := h
  refine ⟨fun i => d * f i, fun i => (periodic_scale_iff hd hdk _).mpr (hf i), ?_⟩
  intro i j hm
  exact disjoint i j ((meets_scale_iff hd hdk _ _).mp hm)

/-- Distinct escaping tails of `(a, b, k)` give distinct tails of `(a, d*b, k)`. -/
theorem infiniteEscape_scale (hd : 0 < d) (hdk : Nat.gcd d k = 1)
    (h : InfiniteEscape a b k) : InfiniteEscape a (d*b) k := by
  obtain ⟨f, hf, disjoint⟩ := h
  refine ⟨fun i => d * f i, fun i => ⟨Nat.mul_pos hd (hf i).1,
    (escapes_scale_iff hd hdk _).mpr (hf i).2⟩, ?_⟩
  intro i j hm
  exact disjoint i j ((meets_scale_iff hd hdk _ _).mp hm)

/-! ## Divisibility by `d` is invariant -/

theorem dvd_step_iff (hda : Nat.gcd d a = 1) (hdk : Nat.gcd d k = 1) (hb : d ∣ b) (n : Nat) :
    d ∣ step a b k n ↔ d ∣ n := by
  unfold step
  by_cases h : n % k = 0
  · rw [if_pos h]
    have hn : n = k * (n / k) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
    conv => rhs; rw [hn]
    exact (dvd_mul_iff_coprime hdk).symm
  · rw [if_neg h, Nat.add_comm, ← Nat.dvd_add_iff_right hb]
    exact dvd_mul_iff_coprime hda

theorem dvd_orbit_iff (hda : Nat.gcd d a = 1) (hdk : Nat.gcd d k = 1) (hb : d ∣ b)
    (n t : Nat) : d ∣ orbit a b k n t ↔ d ∣ n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit, dvd_step_iff hda hdk hb, ih]

/-- Orbits that meet agree on divisibility by `d`. -/
theorem dvd_of_meets (hda : Nat.gcd d a = 1) (hdk : Nat.gcd d k = 1) (hb : d ∣ b)
    {x y : Nat} (h : Meets a b k x y) : d ∣ x ↔ d ∣ y := by
  obtain ⟨s, t, h⟩ := h
  rw [← dvd_orbit_iff hda hdk hb x s, ← dvd_orbit_iff hda hdk hb y t, h]

/-- With `d > 1`, the orbits of 1 and `d` never meet, so `c + e ≥ 2`. -/
theorem one_and_divisor_apart (hd : 1 < d) (hda : Nat.gcd d a = 1) (hdk : Nat.gcd d k = 1)
    (hb : d ∣ b) : ¬ Meets a b k 1 d := by
  intro h
  have := (dvd_of_meets hda hdk hb h).mpr (Nat.dvd_refl d)
  have := Nat.le_of_dvd (by decide) this
  omega

/-! ## A single cycle and a single tail -/

private theorem sum_one_one (x y z : Sum (Fin 1) (Fin 1)) (hx : x ≠ z) (hy : y ≠ z) :
    x = y := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    first
    | exact congrArg _ (Subsingleton.elim x y)
    | exact absurd (congrArg _ (Subsingleton.elim x z)) hx
    | exact absurd (congrArg _ (Subsingleton.elim y z)) hy

/-- With an invariant divisor, a `(1,1)` example splits into its multiples of `d`,
a copy of `(a, b, k)`, and the rest. The copy must have exactly one component. -/
theorem one_one_split (hd : 1 < d) (hda : Nat.gcd d a = 1) (hdk : Nat.gcd d k = 1)
    (h : HasExactCounts a (d*b) k 1 1) :
    HasExactCounts a b k 1 0 ∨ HasExactCounts a b k 0 1 := by
  obtain ⟨ha, hk, rep, hper, hesc, _, hcov⟩ := h
  have hb : d ∣ d*b := Nat.dvd_mul_right d b
  have hd0 : 0 < d := by omega
  obtain ⟨i1, h1⟩ := hcov 1 (by decide)
  obtain ⟨id, hdm⟩ := hcov d hd0
  have rep_id : d ∣ rep id := (dvd_of_meets hda hdk hb hdm).mp (Nat.dvd_refl d)
  have rep_i1 : ¬ d ∣ rep i1 := fun h' => by
    have := Nat.le_of_dvd (by decide) ((dvd_of_meets hda hdk hb h1).mpr h')
    omega
  have hne : i1 ≠ id := fun e => rep_i1 (e ▸ rep_id)
  -- Only `id` can hold a multiple of `d`.
  have only (j) (hj : d ∣ rep j) : j = id := by
    apply Classical.byContradiction
    intro hj'
    exact rep_i1 (sum_one_one j i1 id hj' hne ▸ hj)
  obtain ⟨m, hm⟩ := rep_id
  -- Every multiple of `d` meets the representative `d*m`.
  have cover (n : Nat) (hn : 0 < n) : Meets a b k n m := by
    obtain ⟨j, hj⟩ := hcov (d*n) (Nat.mul_pos hd0 hn)
    have := only j ((dvd_of_meets hda hdk hb hj).mp (Nat.dvd_mul_right d n))
    subst this
    rw [hm] at hj
    exact (meets_scale_iff hd0 hdk n m).mp hj
  rcases id with i | i
  · left
    have hp := hper i
    rw [hm, periodic_scale_iff hd0 hdk] at hp
    refine ⟨ha, hk, fun _ => m, fun _ => hp, fun j => j.elim0, ?_, ?_⟩
    · rintro (i | i) (j | j) _
      · exact congrArg _ (Subsingleton.elim i j)
      all_goals first | exact i.elim0 | exact j.elim0
    · intro n hn
      exact ⟨.inl 0, cover n hn⟩
  · right
    obtain ⟨hpos, he⟩ := hesc i
    rw [hm] at hpos he
    rw [escapes_scale_iff hd0 hdk] at he
    refine ⟨ha, hk, fun _ => m, fun i => i.elim0,
      fun _ => ⟨Nat.pos_of_mul_pos_left hpos, he⟩, ?_, ?_⟩
    · rintro (i | i) (j | j) _
      · exact i.elim0
      · exact i.elim0
      · exact j.elim0
      · exact congrArg _ (Subsingleton.elim i j)
    · intro n hn
      exact ⟨.inr 0, cover n hn⟩

/-! ## Example: (7,3,2) -/

/-- The cycle 3 → 24 → 12 → 6 → 3. -/
theorem seven_three_two_periodic : PeriodicStart 7 3 2 3 :=
  ⟨by decide, 4, by decide, by decide⟩

/-- Multiples of 3 follow (7,1,2) scaled by 3. -/
theorem seven_three_two_scale (n t : Nat) :
    orbit 7 3 2 (3*n) t = 3 * orbit 7 1 2 n t :=
  orbit_scale (a := 7) (b := 1) (k := 2) (d := 3) (by decide) n t

/-- No start coprime to 3 reaches the cycle through 3. -/
theorem seven_three_two_apart {n : Nat} (hn : ¬ 3 ∣ n) : ¬ Meets 7 3 2 n 3 :=
  fun h => hn ((dvd_of_meets (d := 3) (by decide) (by decide) (by decide) h).mpr (Nat.dvd_refl 3))

/-- (7,3,2) is a (1,1) example only if (7,1,2) is exactly (1,0) or (0,1). -/
theorem seven_three_two_one_one :
    HasExactCounts 7 3 2 1 1 → HasExactCounts 7 1 2 1 0 ∨ HasExactCounts 7 1 2 0 1 :=
  one_one_split (a := 7) (b := 1) (k := 2) (d := 3) (by decide) (by decide) (by decide)

end CollatzParameterSpace
