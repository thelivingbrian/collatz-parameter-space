import CollatzParameterSpace.SubmissionSpecV1

namespace CollatzParameterSpace
open SubmissionSpecV1

/- On an entire residue class r+k*i, the current value is x+k*(m*i).
A division preserving this form needs k to divide m. The checker below
rejects any earlier loss of divisibility, so truncated quotients are harmless. -/
def blockState (a b k r : Nat) : Nat → Nat × Nat
  | 0 => (r, 1)
  | t+1 =>
    let (x, m) := blockState a b k r t
    if x % k = 0 then (x / k, m / k) else (a*x+b, a*m)

/-- The first return to residue r has index map i ↦ c + m i with m > 1. -/
def expandingBlock (a b k r len : Nat) : Bool :=
  let (x, m) := blockState a b k r len
  decide (0 < r ∧ r < k ∧ 0 < len ∧ x % k = r ∧ 1 < m) &&
    (List.range len).all fun t =>
      let (y, v) := blockState a b k r t
      decide (0 < v ∧ (y % k = 0 → v % k = 0) ∧ (y % k = r → t = 0))

namespace ReturnBlock
variable {a b k r len : Nat}

private theorem prefix_spec (h : expandingBlock a b k r len = true) {t : Nat} (ht : t < len) :
    let (y, v) := blockState a b k r t
    0 < v ∧ (y % k = 0 → v % k = 0) ∧ (y % k = r → t = 0) := by
  simp only [expandingBlock, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2 t (List.mem_range.mpr ht)

private theorem formula (hk : 0 < k) (h : expandingBlock a b k r len = true)
    (i t : Nat) (ht : t ≤ len) :
    orbit a b k (r+k*i) t =
      (blockState a b k r t).1 + k * ((blockState a b k r t).2 * i) := by
  induction t with
  | zero => simp [orbit, blockState]
  | succ t ih =>
    have ok := prefix_spec h ht
    rw [orbit, ih (by omega), step, Nat.add_mul_mod_self_left, blockState]
    generalize blockState a b k r t = z at *
    obtain ⟨x, m⟩ := z
    by_cases hx : x % k = 0
    · simp only [if_pos hx, Nat.add_mul_div_left _ _ hk]
      have hm : m % k = 0 := ok.2.1 hx
      rw [← Nat.mul_assoc k, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]
    · simp only [if_neg hx, Nat.mul_add]
      rw [Nat.add_right_comm, Nat.mul_left_comm a k, Nat.mul_assoc]

private def idx (m c i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => c + m * idx m c i n

private theorem separated {m : Nat} (hm : 1 < m) (c i j s t : Nat)
    (h : idx m c (c + (1+m*i)) s = idx m c (c + (1+m*j)) t) : i = j := by
  have ne (u v : Nat) (eq : c + (1+m*u) = c + m*v) : False := by
    have bad := congrArg (fun x => x % m) (Nat.add_left_cancel eq)
    dsimp only at bad
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm, Nat.mul_mod_right] at bad
    contradiction
  induction s generalizing t with
  | zero =>
    cases t with
    | zero =>
      exact Nat.mul_left_cancel (by omega : 0 < m)
        (Nat.add_left_cancel (Nat.add_left_cancel h))
    | succ t => exact False.elim (ne i _ h)
  | succ s ih =>
    cases t with
    | zero => exact False.elim (ne j _ h.symm)
    | succ t =>
      exact ih t (Nat.mul_left_cancel (by omega : 0 < m) (Nat.add_left_cancel h))

theorem infinite (hk : 2 ≤ k) (h : expandingBlock a b k r len = true) :
    InfiniteEscape a b k := by
  have cert := h
  simp only [expandingBlock, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨hr, hrk, hl, hx, hm⟩ := cert.1
  let c := (blockState a b k r len).1 / k
  let m := (blockState a b k r len).2
  change 1 < m at hm
  have hp : 0 < k := by omega
  have block (i : Nat) : orbit a b k (r+k*i) len = r + k*(c + m*i) := by
    rw [formula hp h i len (Nat.le_refl _), Nat.mul_add, ← Nat.add_assoc]
    have eq := Nat.mod_add_div (blockState a b k r len).1 k
    rw [hx] at eq
    exact congrArg (· + k*(m*i)) eq.symm
  have whole (i n : Nat) :
      orbit a b k (r+k*i) (n*len) = r+k*idx m c i n := by
    induction n with
    | zero => simp [orbit, idx]
    | succ n ih => rw [Nat.succ_mul, orbit_add, ih, block, idx]
  have atReturn (i t : Nat) (hit : orbit a b k (r+k*i) t % k = r) :
      ∃ n, orbit a b k (r+k*i) t = r+k*idx m c i n := by
    have lt := Nat.mod_lt t hl
    have dec : t/len * len + t%len = t := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have eq := orbit_add a b k (r+k*i) (t/len*len) (t%len)
    rw [dec, whole, formula hp h _ _ (Nat.le_of_lt lt)] at eq
    rw [eq, Nat.add_mul_mod_self_left] at hit
    have zero : t%len = 0 := (prefix_spec h lt).2.2 hit
    rw [zero, Nat.add_zero] at dec
    exact ⟨t/len, by rw [← whole, dec]⟩
  let start := fun i => c + (1+m*i)
  refine ⟨fun i => r + k * start i, ?_, ?_⟩
  · intro i
    refine ⟨Nat.add_pos_left hr _, ?_⟩
    have grows (n : Nat) : n+1 ≤ idx m c (start i) n := by
      induction n with
      | zero => exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_left _ c)
      | succ n ih =>
        have := Nat.mul_le_mul_right (idx m c (start i) n) (show 2 ≤ m from hm)
        rw [idx]
        exact Nat.le_trans (by omega : n+1+1 ≤ m * idx m c (start i) n) (Nat.le_add_left _ c)
    intro bound
    refine ⟨bound * len, ?_⟩
    intro t ht
    have lt := Nat.mod_lt t hl
    have dec : t/len * len + t%len = t := by rw [Nat.mul_comm, Nat.div_add_mod]
    have eq := orbit_add a b k (r+k*start i) (t/len*len) (t%len)
    rw [dec, whole, formula hp h _ _ (Nat.le_of_lt lt)] at eq
    rw [eq]
    exact Nat.le_trans ((Nat.le_div_iff_mul_le hl).mpr ht)
      (Nat.le_trans (Nat.le_of_lt (grows _))
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (prefix_spec h lt).1)
          (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_left _ _))))
  · rintro i j ⟨s, t, meet⟩
    -- Advance a meeting to the next return of the first orbit. It must
    -- then be a return of the second orbit too, even for unequal times.
    have le := Nat.le_mul_of_pos_right s hl
    have eq := whole (start i) s
    rw [← Nat.add_sub_of_le le, orbit_add, meet, ← orbit_add] at eq
    have hit := congrArg (fun x => x % k) eq
    dsimp only at hit
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrk] at hit
    obtain ⟨v, hv⟩ := atReturn (start j) _ hit
    exact separated hm c i j s v
      (Nat.mul_left_cancel hp (Nat.add_left_cancel (eq.symm.trans hv)))

end ReturnBlock

/-- A bounded search for the Atlas. An unsuccessful search makes no claim. -/
def hasExpandingBlock (a b k limit : Nat) : Bool :=
  (List.range k).any fun r =>
    (List.range limit).any fun i => expandingBlock a b k r (i+1)

theorem checked_expanding_block {a b k limit : Nat} (ha : 1 ≤ a) (hk : 2 ≤ k)
    (ok : hasExpandingBlock a b k limit = true) :
    Claim.statement a b k .infiniteEscape := by
  obtain ⟨r, _, hit⟩ := List.any_eq_true.mp ok
  obtain ⟨i, _, cert⟩ := List.any_eq_true.mp hit
  exact ⟨ha, hk, ReturnBlock.infinite hk cert⟩

end CollatzParameterSpace
