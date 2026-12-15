import CollatzParameterSpace.SubmissionSpecV1

/-!
# Lower bounds on counts

A lower bound `c ≥ n` needs `n` positive cycles that are pairwise disjoint. It says
nothing about cycles that were not found. A list of representatives with periods is
checked directly: each representative returns after its period, and no representative
lies on the cycle of another. The search that proposes the list is untrusted.
-/

namespace CollatzParameterSpace
open SubmissionSpecV1

/-- At least `n` positive cycles, counted up to rotation. -/
def AtLeastCycles (a b k n : Nat) : Prop :=
  ∃ rep : Fin n → Nat, (∀ i, PeriodicStart a b k (rep i)) ∧
    ∀ i j, Meets a b k (rep i) (rep j) → i = j

/-- At least `n` escaping tails, counted up to eventual meeting. -/
def AtLeastTails (a b k n : Nat) : Prop :=
  ∃ rep : Fin n → Nat, (∀ i, 0 < rep i ∧ Escapes a b k (rep i)) ∧
    ∀ i j, Meets a b k (rep i) (rep j) → i = j

namespace CountBounds

/-- A bounded universal quantifier that reduces in the kernel. -/
def idxAll : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && idxAll n p

theorem idxAll_spec {n : Nat} {p : Nat → Bool} (h : idxAll n p = true) :
    ∀ j, j < n → p j = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [idxAll, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h.2 j hj
    · exact h.1

def boundRep (cs : List (Nat × Nat)) (i : Nat) : Nat := (cs.getD i (0, 0)).1
def boundPeriod (cs : List (Nat × Nat)) (i : Nat) : Nat := (cs.getD i (0, 0)).2

/-- Each listed start is positive and returns after its listed period. Distinct entries
do not lie on each other's cycles. -/
def checkCycles (a b k : Nat) (cs : List (Nat × Nat)) : Bool :=
  idxAll cs.length (fun i =>
    decide (0 < boundRep cs i) && decide (0 < boundPeriod cs i) &&
      orbit a b k (boundRep cs i) (boundPeriod cs i) == boundRep cs i) &&
  idxAll cs.length (fun i => idxAll cs.length (fun j =>
    i == j || idxAll (boundPeriod cs i) (fun t =>
      orbit a b k (boundRep cs i) t != boundRep cs j)))

private theorem orbit_period {a b k x p : Nat} (h : orbit a b k x p = x) (t : Nat) :
    orbit a b k x t = orbit a b k x (t % p) := by
  have rep (j : Nat) : orbit a b k x (p * j) = x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, orbit_add, ih, h]
  conv => lhs; rw [← Nat.div_add_mod t p]
  rw [orbit_add, rep]

/-- A cycle that meets another periodic start passes through it within one period. -/
private theorem meets_periodic {a b k x y p : Nat} (hp : 0 < p)
    (hx : orbit a b k x p = x) (hy : PeriodicStart a b k y) (h : Meets a b k x y) :
    ∃ t, t < p ∧ orbit a b k x t = y := by
  obtain ⟨_, q, hq, hyq⟩ := hy
  obtain ⟨s, t, hst⟩ := h
  have rep (j : Nat) : orbit a b k y (q * j) = y := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, orbit_add, ih, hyq]
  have hle : t ≤ q * t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ q by omega)
  have hy' : orbit a b k x (s + (q*t - t)) = y := by
    rw [orbit_add, hst, ← orbit_add, show t + (q*t - t) = q*t by omega, rep]
  exact ⟨_, Nat.mod_lt _ hp, by rw [← orbit_period hx]; exact hy'⟩

theorem atLeastCycles_of_check {a b k : Nat} {cs : List (Nat × Nat)}
    (h : checkCycles a b k cs = true) : AtLeastCycles a b k cs.length := by
  simp only [checkCycles, Bool.and_eq_true] at h
  obtain ⟨hp, hd⟩ := h
  have per (i : Fin cs.length) :
      0 < boundRep cs i ∧ 0 < boundPeriod cs i ∧
        orbit a b k (boundRep cs i) (boundPeriod cs i) = boundRep cs i := by
    have := idxAll_spec hp i i.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have periodic (i : Fin cs.length) : PeriodicStart a b k (boundRep cs i) :=
    ⟨(per i).1, _, (per i).2.1, (per i).2.2⟩
  refine ⟨fun i => boundRep cs i, periodic, ?_⟩
  intro i j hm
  apply Fin.ext
  have hij := idxAll_spec (idxAll_spec hd i i.isLt) j j.isLt
  simp only [Bool.or_eq_true, beq_iff_eq] at hij
  rcases hij with hij | hav
  · exact hij
  · exfalso
    obtain ⟨t, ht, he⟩ := meets_periodic (per i).2.1 (per i).2.2 (periodic j) hm
    have := idxAll_spec hav t ht
    simp only [bne_iff_ne, ne_eq] at this
    exact this he

/-- Run each small start for `warmup` steps, then look for a return within `window`
steps. Report each cycle found once, by its minimum and period. Untrusted. -/
def findCycles (a b k : Nat) (starts : Nat := 60) (warmup : Nat := 200) (window : Nat := 200)
    (cap : Nat := 10^12) : List (Nat × Nat) := Id.run do
  let mut found : List (Nat × Nat) := []
  for n in [1:starts+1] do
    let mut x := n
    let mut ok := true
    for _ in [0:warmup] do
      if x > cap then ok := false; break
      x := step a b k x
    if !ok || x > cap then continue
    let mut y := step a b k x
    let mut least := x
    let mut period := 0
    for t in [1:window+1] do
      least := min least y
      if y == x then period := t; break
      y := step a b k y
    if period == 0 || found.any (·.1 == least) then continue
    found := found ++ [(least, period)]
  return found

/-- (7,3,2) has the cycle 3 → 24 → 12 → 6 → 3. -/
theorem seven_three_two_cycles : AtLeastCycles 7 3 2 1 :=
  atLeastCycles_of_check (cs := [(3, 4)]) (by decide)

/-- (5,1,2) has cycles through 1, 13 and 17. -/
theorem five_one_two_cycles : AtLeastCycles 5 1 2 3 :=
  atLeastCycles_of_check (cs := [(1, 7), (13, 10), (17, 10)]) (by decide)

end CountBounds
end CollatzParameterSpace
