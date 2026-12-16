import CollatzParameterSpace.CountBounds
import CollatzParameterSpace.InvariantDivisor

/-!
# Additional exclusions for the exact (1,1) search

Run `lake build` to check the proofs. See `docs/one-one-search.md` for
the search results and `docs/one_one_search.py` to reproduce them.
Nothing here registers an exact pair in the atlas.

If d divides b and a^r and k^r are 1 modulo d, then n^r mod d is
constant along every orbit. Three different values on positive starts
rule out coverage by any two orbits, even at unequal meeting times.
`findPower` proposes such values at any triple and `checkPower` certifies them.

`offset_scale_iff` and `forced_scale_iff` explain the duplicate triples
in the search. For (6,4,4), `six_four_four_prefix` proves finite coverage.
`six_four_four_iff` is conditional on escape from 15, which is unproved.
-/

namespace CollatzParameterSpace.OneOneSearch
open SubmissionSpecV1

variable {a b k d r : Nat}

private theorem pow_congr {x y : Nat} (h : x % d = y % d) (t : Nat) :
    x ^ t % d = y ^ t % d := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, h, ← Nat.mul_mod]

private theorem mul_invariant {u : Nat} (hu : u ^ r % d = 1) (n : Nat) :
    (u * n) ^ r % d = n ^ r % d := by
  rw [Nat.mul_pow, Nat.mul_mod, hu, Nat.one_mul, Nat.mod_mod]

theorem power_step (ha : a ^ r % d = 1) (hb : b % d = 0) (hk : k ^ r % d = 1)
    (n : Nat) : (step a b k n) ^ r % d = n ^ r % d := by
  unfold step
  split
  · next h =>
      have eq := mul_invariant hk (n / k)
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)] at eq
      exact eq.symm
  · have eq : (a * n + b) % d = (a * n) % d := by
      rw [Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod]
    exact (pow_congr eq r).trans (mul_invariant ha n)

theorem power_meets (ha : a ^ r % d = 1) (hb : b % d = 0) (hk : k ^ r % d = 1)
    {x y : Nat} (h : Meets a b k x y) : x ^ r % d = y ^ r % d := by
  have inv (n t : Nat) : (orbit a b k n t) ^ r % d = n ^ r % d := by
    induction t with
    | zero => rfl
    | succ t ih => rw [orbit, power_step ha hb hk, ih]
  obtain ⟨s, t, eq⟩ := h
  rw [← inv x s, ← inv y t, eq]

/-- The witnesses are d, 1 and x. Primality of d is unnecessary. -/
theorem power_not_one_one {x : Nat} (hd : 1 < d) (hr : 0 < r) (hx : 0 < x)
    (ha : a ^ r % d = 1) (hb : b % d = 0) (hk : k ^ r % d = 1)
    (hx0 : x ^ r % d ≠ 0) (hx1 : x ^ r % d ≠ 1) :
    ¬ HasExactCounts a b k 1 1 := by
  rintro ⟨_, _, rep, _, _, _, cover⟩
  let f := fun i => (rep i) ^ r % d
  have two (n : Nat) (hn : 0 < n) :
      n ^ r % d = f (.inl 0) ∨ n ^ r % d = f (.inr 0) := by
    obtain ⟨i, hi⟩ := cover n hn
    have eq := power_meets ha hb hk hi
    rcases i with i | i <;> rw [Subsingleton.elim i (0 : Fin 1)] at eq
    · exact Or.inl eq
    · exact Or.inr eq
  have h0 := two d (by omega)
  have h1 := two 1 (by decide)
  have h2 := two x hx
  have dz : d % d = 0 % d := by rw [Nat.mod_self, Nat.zero_mod]
  rw [pow_congr dz, Nat.zero_pow hr, Nat.zero_mod] at h0
  rw [Nat.one_pow, Nat.mod_eq_of_lt hd] at h1
  omega

/-- A proposed modulus d, exponent r and third start x for `power_not_one_one`. -/
structure PowerWitness where
  d : Nat
  r : Nat
  x : Nat

def checkPower (a b k : Nat) (w : PowerWitness) : Bool :=
  decide (1 < w.d ∧ 0 < w.r ∧ 0 < w.x ∧ b % w.d = 0 ∧
    a ^ w.r % w.d = 1 ∧ k ^ w.r % w.d = 1 ∧
    w.x ^ w.r % w.d ≠ 0 ∧ w.x ^ w.r % w.d ≠ 1)

/-- The modular rule. Any witness that passes the check excludes (1,1). -/
theorem power_not_one_one_of_check {w : PowerWitness} (h : checkPower a b k w = true) :
    ¬ HasExactCounts a b k 1 1 := by
  obtain ⟨hd, hr, hx, hb, ha, hk, hx0, hx1⟩ := of_decide_eq_true h
  exact power_not_one_one hd hr hx ha hb hk hx0 hx1

/-- Search the divisors of b for a witness. Soundness depends only on `checkPower`.
Finding none gives no conclusion about the triple. -/
def findPower (a b k : Nat) : Option PowerWitness :=
  (List.range (b+1)).findSome? fun d =>
    if d < 2 || b % d != 0 then none else
    (List.range d).findSome? fun r => (List.range d).findSome? fun x =>
      if checkPower a b k ⟨d, r, x⟩ then some ⟨d, r, x⟩ else none

-- Two kernel checks. The nonzero cubes modulo 7 are 1 and 6, and the nonzero
-- squares modulo 5 are 1 and 4. Starts divisible by d have the value 0.
example : ¬ HasExactCounts 9 7 2 1 1 :=
  power_not_one_one_of_check (w := ⟨7, 3, 3⟩) (by decide)
example : ¬ HasExactCounts 9 5 4 1 1 :=
  power_not_one_one_of_check (w := ⟨5, 2, 2⟩) (by decide)

/-! ## Removing redundant offsets

If d divides a and is coprime to k, every positive orbit for (a,d*b,k)
enters the scaled copy of (a,b,k). This is a different case from the
invariant divisor split, where d is coprime to both a and k.
-/

private theorem enters_copy (ha : 1 ≤ a) (hk : 2 ≤ k) (hda : d ∣ a)
    (n : Nat) (hn : 0 < n) :
    ∃ m t, 0 < m ∧ orbit a (d*b) k n t = d*m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % k = 0
    · have kn : k ∣ n := Nat.dvd_of_mod_eq_zero h
      have divpos := Nat.div_pos (Nat.le_of_dvd hn kn) (show 0 < k by omega)
      obtain ⟨m, t, hm, he⟩ := ih (n/k) (Nat.div_lt_self hn hk) divpos
      refine ⟨m, 1+t, hm, ?_⟩
      rw [orbit_add, show orbit a (d*b) k n 1 = n/k by simp [orbit, step, h], he]
    · have pos : 0 < a*n + d*b := Nat.add_pos_left (Nat.mul_pos ha hn) _
      obtain ⟨m, hm⟩ := Nat.dvd_add (Nat.dvd_mul_right_of_dvd hda n) (Nat.dvd_mul_right d b)
      rw [hm] at pos
      exact ⟨m, 1, Nat.pos_of_mul_pos_left pos, by simp [orbit, step, h, hm]⟩

/-- Multiplying the offset by d, where d divides a and is coprime to k, preserves
every finite pair, including the search target. -/
theorem offset_scale_iff {c e : Nat} (hd : 0 < d) (hda : d ∣ a) (hdk : Nat.gcd d k = 1) :
    HasExactCounts a (d*b) k c e ↔ HasExactCounts a b k c e := by
  constructor
  · rintro ⟨ha, hk, rep, hp, he, apart, cover⟩
    have pos (i) : 0 < rep i := by
      cases i with
      | inl j => exact (hp j).1
      | inr j => exact (he j).1
    obtain ⟨f, hf⟩ := Classical.skolem.mp fun i => enters_copy (b := b) ha hk hda (rep i) (pos i)
    obtain ⟨t, ht⟩ := Classical.skolem.mp hf
    have hpos (i) := (ht i).1
    have hit (i) := (ht i).2
    have link (i) : Meets a (d*b) k (rep i) (d * f i) := ⟨t i, 0, hit i⟩
    refine ⟨ha, hk, f, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨_, p, hp', ret⟩ := hp i
      apply (periodic_scale_iff hd hdk _).mp
      refine ⟨Nat.mul_pos hd (hpos _), p, hp', ?_⟩
      rw [← hit, ← orbit_add, Nat.add_comm, orbit_add, ret]
    · intro i
      refine ⟨hpos _, (escapes_scale_iff hd hdk _).mp ?_⟩
      rw [← hit]
      intro bound
      obtain ⟨s, hs⟩ := (he i).2 bound
      refine ⟨s, fun j hj => ?_⟩
      rw [← orbit_add]
      exact hs _ (by omega)
    · intro i j h
      exact apart i j (meets_trans (link i) (meets_trans
        ((meets_scale_iff hd hdk _ _).mpr h) (meets_symm (link j))))
    · intro n hn
      obtain ⟨i, hi⟩ := cover (d*n) (Nat.mul_pos hd hn)
      exact ⟨i, (meets_scale_iff hd hdk _ _).mp (meets_trans hi (link i))⟩
  · rintro ⟨ha, hk, rep, hp, he, apart, cover⟩
    refine ⟨ha, hk, fun i => d * rep i, ?_, ?_, ?_, ?_⟩
    · exact fun i => (periodic_scale_iff hd hdk _).mpr (hp i)
    · exact fun i => ⟨Nat.mul_pos hd (he i).1, (escapes_scale_iff hd hdk _).mpr (he i).2⟩
    · exact fun i j h => apart i j ((meets_scale_iff hd hdk _ _).mp h)
    · intro n hn
      obtain ⟨m, t, hm, eq⟩ := enters_copy (b := b) ha hk hda n hn
      obtain ⟨i, hi⟩ := cover m hm
      exact ⟨i, meets_trans ⟨t, 0, eq⟩ ((meets_scale_iff hd hdk _ _).mpr hi)⟩

/-! ## Removing forced divisions

Replacing (a,b) with (k*a,k*b) inserts a single division after every
affine step. A scaled orbit is at an original state or at k times its
next original state. The time bounds below also transfer escape.
-/

private theorem divide (hk : 2 ≤ k) (n : Nat) : step a b k (k*n) = n := by
  simp [step, Nat.mul_div_cancel_left n (show 0 < k by omega)]

private theorem expand (hk : 2 ≤ k) (n t : Nat) :
    ∃ s, t ≤ s ∧ orbit (k*a) (k*b) k n s = orbit a b k n t := by
  induction t with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ t ih =>
    obtain ⟨s, le, eq⟩ := ih
    by_cases h : orbit a b k n t % k = 0
    · exact ⟨s+1, by omega, by simp [orbit, eq, step, h]⟩
    · refine ⟨s+2, by omega, ?_⟩
      have next : orbit (k*a) (k*b) k n (s+1) = k * orbit a b k n (t+1) := by
        simp [orbit, eq, step, h, Nat.mul_add, Nat.mul_assoc]
      rw [orbit, next, divide hk]

private theorem compress (hk : 2 ≤ k) (n s : Nat) :
    ∃ t, s ≤ 2*t ∧ (orbit (k*a) (k*b) k n s = orbit a b k n t ∨
      (s < 2*t ∧ orbit (k*a) (k*b) k n s = k * orbit a b k n t)) := by
  induction s with
  | zero => exact ⟨0, by decide, Or.inl rfl⟩
  | succ s ih =>
    obtain ⟨t, le, eq | ⟨lt, eq⟩⟩ := ih
    · refine ⟨t+1, by omega, ?_⟩
      by_cases h : orbit a b k n t % k = 0
      · exact Or.inl (by simp [orbit, eq, step, h])
      · exact Or.inr ⟨by omega, by simp [orbit, eq, step, h, Nat.mul_add, Nat.mul_assoc]⟩
    · exact ⟨t, by omega, Or.inl (by rw [orbit, eq, divide hk])⟩

private theorem forced_meets (hk : 2 ≤ k) (x y : Nat) :
    Meets (k*a) (k*b) k x y ↔ Meets a b k x y := by
  constructor
  · rintro ⟨s, t, eq⟩
    have link (n u : Nat) : Meets a b k n (orbit (k*a) (k*b) k n u) := by
      obtain ⟨v, _, h | ⟨_, h⟩⟩ := compress (a := a) (b := b) hk n u
      · exact ⟨v, 0, h.symm⟩
      · exact ⟨v, 1, by rw [h]; exact (divide hk _).symm⟩
    have h := link x s
    rw [eq] at h
    exact meets_trans h (meets_symm (link y t))
  · rintro ⟨s, t, eq⟩
    obtain ⟨u, _, hu⟩ := expand (a := a) (b := b) hk x s
    obtain ⟨v, _, hv⟩ := expand (a := a) (b := b) hk y t
    exact ⟨u, v, hu.trans (eq.trans hv.symm)⟩

private theorem forced_escapes (hk : 2 ≤ k) (n : Nat) :
    Escapes (k*a) (k*b) k n ↔ Escapes a b k n := by
  constructor
  · intro h bound
    obtain ⟨start, hs⟩ := h bound
    refine ⟨start, fun t ht => ?_⟩
    obtain ⟨s, le, eq⟩ := expand (a := a) (b := b) hk n t
    rw [← eq]
    exact hs s (by omega)
  · intro h bound
    obtain ⟨start, hs⟩ := h bound
    refine ⟨2*start, fun s hstart => ?_⟩
    obtain ⟨t, le, eq⟩ := compress (a := a) (b := b) hk n s
    have ht := hs t (by omega)
    rcases eq with eq | ⟨_, eq⟩ <;> rw [eq]
    · exact ht
    · exact Nat.le_trans ht (Nat.le_mul_of_pos_left _ (by omega))

/-- Scaling both parameters by the modulus does not change the counts. -/
theorem forced_scale_iff {c e : Nat} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    HasExactCounts (k*a) (k*b) k c e ↔ HasExactCounts a b k c e := by
  constructor
  · rintro ⟨_, _, rep, hp, he, apart, cover⟩
    have pos {n : Nat} (hn : 0 < n) : 0 < step a b k n := by
      unfold step
      split
      · next h => exact Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h)) (by omega)
      · exact Nat.add_pos_left (Nat.mul_pos ha hn) _
    have link (i) : Meets a b k (rep i) (step a b k (rep i)) := ⟨1, 0, rfl⟩
    refine ⟨ha, hk, fun i => step a b k (rep i), ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨hn, p, hp', ret⟩ := hp i
      obtain ⟨t, le, eq⟩ := compress (a := a) (b := b) hk (rep (.inl i)) (p+p)
      rw [orbit_add, ret, ret] at eq
      rcases eq with eq | ⟨lt, eq⟩
      · refine ⟨pos hn, t, by omega, ?_⟩
        change orbit a b k (orbit a b k (rep (.inl i)) 1) t = _
        rw [← orbit_add, Nat.add_comm, orbit_add, ← eq]
        rfl
      · have h : step a b k (rep (.inl i)) = orbit a b k (rep (.inl i)) t := by
          conv => lhs; rw [eq, divide hk]
        refine ⟨pos hn, t-1, by omega, ?_⟩
        change orbit a b k (orbit a b k (rep (.inl i)) 1) (t-1) = _
        rw [← orbit_add, show 1+(t-1) = t by omega]
        exact h.symm
    · intro i
      refine ⟨pos (he i).1, fun bound => ?_⟩
      obtain ⟨s, hs⟩ := (forced_escapes hk _).mp (he i).2 bound
      refine ⟨s, fun t ht => ?_⟩
      change bound ≤ orbit a b k (orbit a b k (rep (.inr i)) 1) t
      rw [← orbit_add]
      exact hs _ (by omega)
    · intro i j h
      exact apart i j ((forced_meets hk _ _).mpr
        (meets_trans (link i) (meets_trans h (meets_symm (link j)))))
    · intro n hn
      obtain ⟨i, hi⟩ := cover n hn
      exact ⟨i, meets_trans ((forced_meets hk _ _).mp hi) (link i)⟩
  · rintro ⟨_, _, rep, hp, he, apart, cover⟩
    refine ⟨Nat.mul_pos (by omega) ha, hk, rep, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨hn, p, hp', ret⟩ := hp i
      obtain ⟨s, le, eq⟩ := expand (a := a) (b := b) hk (rep (.inl i)) p
      exact ⟨hn, s, by omega, eq.trans ret⟩
    · exact fun i => ⟨(he i).1, (forced_escapes hk _).mpr (he i).2⟩
    · exact fun i j h => apart i j ((forced_meets hk _ _).mp h)
    · intro n hn
      obtain ⟨i, hi⟩ := cover n hn
      exact ⟨i, (forced_meets hk _ _).mpr hi⟩

/-! The six triples that passed the finite screen through 78 all
pose the same question, for any proposed finite counts. -/

theorem equivalent_cases (c e : Nat) :
    (HasExactCounts 6 12 4 c e ↔ HasExactCounts 6 4 4 c e) ∧
    (HasExactCounts 6 36 4 c e ↔ HasExactCounts 6 4 4 c e) ∧
    (HasExactCounts 24 16 4 c e ↔ HasExactCounts 6 4 4 c e) ∧
    (HasExactCounts 24 48 4 c e ↔ HasExactCounts 6 4 4 c e) ∧
    (HasExactCounts 96 64 4 c e ↔ HasExactCounts 6 4 4 c e) := by
  have triple (b : Nat) : HasExactCounts 6 (3*b) 4 c e ↔ HasExactCounts 6 b 4 c e :=
    offset_scale_iff (by decide) (by decide) (by decide)
  have four (b : Nat) : HasExactCounts 24 (4*b) 4 c e ↔ HasExactCounts 6 b 4 c e :=
    forced_scale_iff (a := 6) (b := b) (k := 4) (by decide) (by decide)
  have last : HasExactCounts 96 64 4 c e ↔ HasExactCounts 24 16 4 c e :=
    forced_scale_iff (a := 24) (b := 16) (k := 4) (by decide) (by decide)
  exact ⟨triple 4, (triple 12).trans (triple 4), four 4,
    (four 12).trans (triple 4), last.trans (four 4)⟩

/-! ## A finite observation at (6,4,4)

The cycle is 1 → 10 → 64 → 16 → 4 → 1. The orbit from 15 reaches
274 in 14 steps. Checking for 274 lets us certify meetings at unequal
times without assuming anything about the subsequent orbit of 15.
-/

theorem six_four_four_cycle : PeriodicStart 6 4 4 1 :=
  ⟨by decide, 5, by decide, by decide⟩

private def hits : Nat → Nat → Bool
  | 0, n => n == 1 || n == 274
  | t+1, n => n == 1 || n == 274 || hits t (step 6 4 4 n)

private theorem hits_sound {t n : Nat} (h : hits t n = true) :
    ∃ s, s ≤ t ∧ (orbit 6 4 4 n s = 1 ∨ orbit 6 4 4 n s = orbit 6 4 4 15 14) := by
  have eq : orbit 6 4 4 15 14 = 274 := by decide
  rw [eq]
  induction t generalizing n with
  | zero =>
    simp only [hits, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨0, Nat.le_refl _, h⟩
  | succ t ih =>
    simp only [hits, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, h⟩
    obtain ⟨s, hs, hit⟩ := ih h
    refine ⟨1+s, by omega, ?_⟩
    rw [orbit_add]
    exact hit

-- A finite coverage check only. It asserts neither escape nor separation.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked78 :
    CountBounds.idxAll 78 (fun i => hits 549 (i+1)) = true := by decide +kernel

theorem six_four_four_prefix {n : Nat} (hn : 0 < n) (hmax : n ≤ 78) :
    ∃ s, s ≤ 549 ∧ (orbit 6 4 4 n s = 1 ∨ orbit 6 4 4 n s = orbit 6 4 4 15 14) := by
  cases n with
  | zero => omega
  | succ i => exact hits_sound (CountBounds.idxAll_spec checked78 i (by omega))

/-! ## What remains for the proposed witnesses

To use the orbits of 1 and 15 as representatives, it is enough to prove
escape from 15 and show that every remaining possible minimum above 78
meets some smaller start. Meeting allows following either orbit forward.
It need not be the case that the larger start decreases along its own orbit.
-/

def MeetsSmaller (n : Nat) : Prop :=
  ∃ m, 0 < m ∧ m < n ∧ Meets 6 4 4 n m

private theorem odd_three {n : Nat} (h : n % 2 = 1) :
    orbit 6 4 4 n 3 = 9*n+7 := by
  have hn : n % 4 ≠ 0 := by omega
  have h1 : (6*n+4) % 4 ≠ 0 := by omega
  have h2 : (6*(6*n+4)+4) % 4 = 0 := by omega
  simp only [orbit, step, if_neg hn, if_neg h1, if_pos h2]
  omega

private theorem two_mod_four {n : Nat} (h : n % 4 = 2) :
    orbit 6 4 4 n 2 = (3*n+2)/2 := by
  have hn : n % 4 ≠ 0 := by omega
  have h1 : (6*n+4) % 4 = 0 := by omega
  simp only [orbit, step, if_neg hn, if_pos h1]
  omega

/-- An even x can be replaced by a positive start at most (3*x+2)/8.
For x = 4*q+2 the two-step image is 6*q+4. If q is a nonmultiple of
four this is also the one-step image of q. Otherwise divide once more. -/
theorem even_reduction {x : Nat} (hx : 0 < x) (he : x % 2 = 0) :
    ∃ m, 0 < m ∧ 8*m ≤ 3*x+2 ∧ Meets 6 4 4 x m := by
  by_cases h : x % 4 = 0
  · exact ⟨x/4, by omega, by omega, 1, 0, by simp [orbit, step, h]⟩
  let q := x/4
  have eq : x = 4*q+2 := by unfold q; omega
  have hit : orbit 6 4 4 x 2 = 6*q+4 := by rw [two_mod_four (by omega)]; omega
  by_cases hq : q % 4 = 0
  · refine ⟨(6*q+4)/4, by omega, by omega, 3, 0, ?_⟩
    change step 6 4 4 (orbit 6 4 4 x 2) = (6*q+4)/4
    rw [hit]
    simp [step, show (6*q+4) % 4 = 0 by omega]
  · exact ⟨q, by omega, by omega, 2, 1, by rw [hit]; simp [orbit, step, hq]⟩

private theorem via_even {n x : Nat} (hx : 0 < x) (he : x % 2 = 0)
    (lt : 3*x+2 < 8*n) (h : Meets 6 4 4 n x) : MeetsSmaller n := by
  obtain ⟨m, hm, le, hit⟩ := even_reduction hx he
  exact ⟨m, hm, by omega, meets_trans h hit⟩

/-- A new component minimum must lie in one of 13 residues modulo 48.
In the final case the starts 24q+5 and 16q+3 both reach 216q+52. -/
theorem possible_minimum {n : Nat} (hn : 79 ≤ n) (h : ¬ MeetsSmaller n) :
    n % 2 = 1 ∧ n % 8 ≠ 1 ∧ n % 16 ≠ 11 ∧ n % 24 ≠ 5 := by
  have odd : n % 2 = 1 := by
    apply Classical.byContradiction
    intro he
    exact h (via_even (by omega : 0 < n) (by omega) (by omega) (meets_refl _ _ _ _))
  refine ⟨odd, ?_, ?_, ?_⟩
  · intro hr
    apply h
    refine via_even (x := (9*n+7)/4) (by omega) (by omega) (by omega) ⟨4, 0, ?_⟩
    change step 6 4 4 (orbit 6 4 4 n 3) = (9*n+7)/4
    rw [odd_three odd]
    simp [step, show (9*n+7) % 4 = 0 by omega]
  · intro hr
    apply h
    let q := (9*n+5)/4
    have hr' : q % 4 = 2 := by unfold q; omega
    refine via_even (x := q) (by omega) (by omega) (by unfold q; omega) ⟨3+2, 1, ?_⟩
    rw [orbit_add, odd_three odd, two_mod_four (by omega)]
    simp only [orbit, step, if_neg (show q % 4 ≠ 0 by omega)]
    unfold q
    omega
  · intro hr
    apply h
    let m := 16*(n/24)+3
    have heq : n = 24*(n/24)+5 := by omega
    refine ⟨m, by unfold m; omega, by unfold m; omega, 3, 3+2, ?_⟩
    rw [orbit_add, odd_three odd, odd_three (show m % 2 = 1 by unfold m; omega),
      two_mod_four (by unfold m; omega)]
    unfold m
    omega

/-- Conditional reduction only. Neither hypothesis about infinite
orbits is inferred from a finite computation. -/
theorem six_four_four_iff (escape : Escapes 6 4 4 15) :
    HasExactCounts 6 4 4 1 1 ↔
    ∀ n, 79 ≤ n → n % 2 = 1 → n % 8 ≠ 1 → n % 16 ≠ 11 → n % 24 ≠ 5 → MeetsSmaller n := by
  have apart : ¬ Meets 6 4 4 1 15 := by
    rintro ⟨s, t, hit⟩
    apply periodicStart_not_escapes _ _ _ _ six_four_four_cycle
    intro bound
    obtain ⟨u, hu⟩ := escape bound
    refine ⟨s+u, fun j hj => ?_⟩
    rw [show j = s+(j-s) by omega, orbit_add, hit, ← orbit_add]
    exact hu _ (by omega)
  constructor
  · rintro ⟨_, _, rep, _, _, _, cover⟩ n hn _ _ _ _
    obtain ⟨i, hi⟩ := cover 1 (by decide)
    obtain ⟨j, hj⟩ := cover 15 (by decide)
    obtain ⟨u, hu⟩ := cover n (by omega)
    have ne : i ≠ j := by
      rintro rfl
      exact apart (meets_trans hi (meets_symm hj))
    have cases' : u = i ∨ u = j := by
      rcases i with i | i <;> rcases j with j | j <;> rcases u with u | u <;>
        first
        | exact Or.inl (congrArg _ (Subsingleton.elim u i))
        | exact Or.inr (congrArg _ (Subsingleton.elim u j))
        | exact absurd (congrArg _ (Subsingleton.elim i j)) ne
    rcases cases' with rfl | rfl
    · exact ⟨1, by decide, by omega, meets_trans hu (meets_symm hi)⟩
    · exact ⟨15, by decide, by omega, meets_trans hu (meets_symm hj)⟩
  · intro rest
    have cover (n : Nat) (hn : 0 < n) : Meets 6 4 4 n 1 ∨ Meets 6 4 4 n 15 := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases small : n ≤ 78
        · obtain ⟨s, _, h | h⟩ := six_four_four_prefix hn small
          · exact Or.inl ⟨s, 0, h⟩
          · exact Or.inr ⟨s, 14, h⟩
        have lower : MeetsSmaller n := by
          apply Classical.byContradiction
          intro h
          obtain ⟨h2, h8, h16, h24⟩ := possible_minimum (by omega) h
          exact h (rest n (by omega) h2 h8 h16 h24)
        obtain ⟨m, hm, lt, hit⟩ := lower
        exact (ih m lt hm).imp (meets_trans hit) (meets_trans hit)
    refine ⟨by decide, by decide, Sum.elim (fun _ => 1) (fun _ => 15),
      fun _ => six_four_four_cycle, fun _ => ⟨show 0 < 15 by decide, escape⟩, ?_, ?_⟩
    · rintro (i | i) (j | j) hit
      · exact congrArg _ (Subsingleton.elim i j)
      · exact absurd hit apart
      · exact absurd (meets_symm hit) apart
      · exact congrArg _ (Subsingleton.elim i j)
    · intro n hn
      rcases cover n hn with h | h
      · exact ⟨.inl 0, h⟩
      · exact ⟨.inr 0, h⟩

end CollatzParameterSpace.OneOneSearch
