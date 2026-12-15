import CollatzParameterSpace.SubmissionSpecV1

namespace CollatzParameterSpace
open SubmissionSpecV1

/-- An invariant set of nonzero residues containing the entire class of r.
The predicate can also describe a union of classes modulo a divisor of k. -/
structure AffineTrap (a b k r : Nat) (P : Nat → Prop) : Prop where
  start : ∀ i, P (r + k * i)
  avoids : ∀ n, P n → n % k ≠ 0
  closed : ∀ n, P n → P (a * n + b)

variable {a b k r : Nat} {P : Nat → Prop}

theorem AffineTrap.stays (h : AffineTrap a b k r P) {n : Nat} (hn : P n) (t : Nat) :
    P (orbit a b k n t) := by
  induction t with
  | zero => exact hn
  | succ t ih => rw [orbit, step, if_neg (h.avoids _ ih)]; exact h.closed _ ih

theorem AffineTrap.escapes (h : AffineTrap a b k r P) (ha : 1 < a) {n : Nat} (hn : P n) :
    Escapes a b k n := by
  have growth (t : Nat) : t < orbit a b k n t := by
    induction t with
    | zero =>
      have h0 := h.avoids n hn
      change 0 < n
      exact Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
    | succ t ih =>
      rw [orbit, step, if_neg (h.avoids _ (h.stays hn t))]
      have le := Nat.mul_le_mul_right (orbit a b k n t) (show 2 ≤ a from ha)
      omega
  exact fun bound => ⟨bound, fun t ht => Nat.le_trans ht (Nat.le_of_lt (growth t))⟩

-- The affine step multiplies (a-1)n+b by a.
private theorem linearize (ha : 1 < a) (b n : Nat) :
    (a-1) * (a*n+b) + b = a * ((a-1)*n+b) := by
  rw [Nat.mul_add, Nat.mul_left_comm (a-1) a, Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (by omega : 1 ≤ a), Nat.mul_add a]

-- Removing the common powers of a leaves a unit modulo a on one side.
private theorem separate (ha : 1 < a) (x y s t : Nat)
    (h : a^s * (1+a*x) = a^t * (1+a*y)) : x = y := by
  have ne (u v j : Nat) (eq : 1+a*u = a^(j+1) * (1+a*v)) : False := by
    have hm := congrArg (· % a) eq
    dsimp only at hm
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.pow_succ,
        Nat.mul_comm (a^j) a, Nat.mul_assoc, Nat.mul_mod_right] at hm
    contradiction
  induction s generalizing t with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at h
    cases t with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at h
      exact Nat.mul_left_cancel (by omega : 0 < a) (Nat.add_left_cancel h)
    | succ t => exact False.elim (ne x y t h)
  | succ s ih =>
    cases t with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at h
      exact False.elim (ne y x s h.symm)
    | succ t =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (a^s) a, Nat.mul_comm (a^t) a,
          Nat.mul_assoc, Nat.mul_assoc a (a^t)] at h
      exact ih t (Nat.mul_left_cancel (by omega : 0 < a) h)

/-- One trapped residue suffices for infinitely many tails, even when a and k
share factors. The chosen starts have (a-1)n+b = C times a unit modulo a. -/
theorem AffineTrap.infinite (h : AffineTrap a b k r P) (ha : 1 < a) (hk : 2 ≤ k) :
    InfiniteEscape a b k := by
  have hr : 0 < r := by
    have h0 := h.avoids _ (h.start 0)
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
  let C := (a-1)*r+b
  have hc : 0 < C := Nat.add_pos_left (Nat.mul_pos (by omega) hr) _
  let f := fun i => r + k * (C * (a * i))
  let D := (a-1)*k
  have hd : 0 < D := Nat.mul_pos (by omega) (by omega)
  have hf (i : Nat) : P (f i) := h.start _
  have formula (i t : Nat) :
      (a-1) * orbit a b k (f i) t + b = C * (a^t * (1+a*(D*i))) := by
    induction t with
    | zero =>
      simp only [orbit, f, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      rw [Nat.add_right_comm, show (a-1)*r+b = C from rfl]
      unfold D
      ac_rfl
    | succ t ih =>
      rw [orbit, step, if_neg (h.avoids _ (h.stays (hf i) t)), linearize ha, ih, Nat.pow_succ]
      ac_rfl
  refine ⟨f, fun i => ⟨Nat.add_pos_left hr _, h.escapes ha (hf i)⟩, ?_⟩
  rintro i j ⟨s, t, meet⟩
  have eq := formula i s
  rw [meet, formula j t] at eq
  exact Nat.mul_left_cancel hd (separate ha _ _ s t (Nat.mul_left_cancel hc eq.symm))

/- Search only proposes a set of residues. Soundness uses the explicit
nonemptiness, exclusion and closure checks below, independent of search depth. -/
private def survives (a b k : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | t+1, x => x != 0 && survives a b k t ((a*x+b) % k)

def trapSet (a b k : Nat) : List Nat :=
  (List.range k).filter (survives a b k k)

def validTrap (a b k : Nat) (rs : List Nat) : Bool :=
  decide (rs ≠ []) && decide (0 ∉ rs) &&
    rs.all (fun x => decide (x < k) && rs.contains ((a*x+b) % k))

def coversNonzero (k : Nat) (rs : List Nat) : Bool :=
  (List.range k).all (fun x => x == 0 || rs.contains x)

private theorem trap_of_check {rs : List Nat} (ok : validTrap a b k rs = true) :
    ∃ x, AffineTrap a b k x (fun n => n % k ∈ rs) := by
  simp only [validTrap, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff] at ok
  obtain ⟨⟨hne, h0⟩, closed⟩ := ok
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (closed x hx).1]
    exact hx
  · intro n hn hz
    exact h0 (hz ▸ hn)
  · intro n hn
    have eq : (a*n+b)%k = (a*(n%k)+b)%k := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (a*(n%k)) b, Nat.mul_mod a (n%k),
        Nat.mod_mod]
    rw [eq]
    exact (closed _ hn).2

/-- The Atlas evaluates validTrap on its proposed set at each triple. -/
theorem checked_infinite_escape (ha : 1 < a) (hk : 2 ≤ k)
    (ok : validTrap a b k (trapSet a b k) = true) :
    Claim.statement a b k .infiniteEscape := by
  obtain ⟨_, trap⟩ := trap_of_check ok
  exact ⟨by omega, hk, trap.infinite ha hk⟩

/-- If all nonmultiples are trapped, initial divisions are the only other steps. -/
theorem checked_all_escape (ha : 1 < a) (hk : 2 ≤ k)
    (ok : validTrap a b k (trapSet a b k) = true)
    (full : coversNonzero k (trapSet a b k) = true) :
    (∀ n, 0 < n → Escapes a b k n) ∧ InfiniteEscape a b k := by
  obtain ⟨_, trap⟩ := trap_of_check ok
  refine ⟨?_, trap.infinite ha hk⟩
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % k = 0
    · have hp := Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h)
      have esc := ih (n/k) (Nat.div_lt_self hn hk) (Nat.div_pos hp (by omega))
      intro bound
      obtain ⟨s, hs⟩ := esc bound
      refine ⟨1+s, ?_⟩
      intro t ht
      rw [show t = 1+(t-1) by omega, orbit_add,
        show orbit a b k n 1 = n/k by simp [orbit, step, h]]
      exact hs _ (by omega)
    · apply trap.escapes ha
      have mem := List.all_eq_true.mp full (n%k)
        (List.mem_range.mpr (Nat.mod_lt n (by omega)))
      simpa [h] using mem

end CollatzParameterSpace
