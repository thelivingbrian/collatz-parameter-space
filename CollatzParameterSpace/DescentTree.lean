import CollatzParameterSpace.ResidueEscape

/-!
# Residue-tree descent certificates

A certificate splits the positive integers into classes `S*q + T` by their low
base-`k` digits and follows each class symbolically. Every leaf of the tree must
either reach a trapped residue, so its orbit escapes, or return below its start
once the start exceeds a bound `N`. Then every orbit escapes or eventually enters
`[1, N]`, and a finite simulation of `[1, N]` determines the exact cycle count.

The search in `searchCert` is untrusted. Soundness depends only on `checkCert`.
-/

namespace CollatzParameterSpace
open SubmissionSpecV1

/-! ## Bounded quantifiers that reduce in the kernel -/

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && allBelow n p

def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n+1, p => p n || anyBelow n p

theorem allBelow_spec {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ j, j < n → p j = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h.2 j hj
    · exact h.1

theorem anyBelow_spec {n : Nat} {p : Nat → Bool} (h : anyBelow n p = true) :
    ∃ j, j < n ∧ p j = true := by
  induction n with
  | zero => simp [anyBelow] at h
  | succ n ih =>
    simp only [anyBelow, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, by omega, h⟩
    · obtain ⟨j, hj, hp⟩ := ih h
      exact ⟨j, by omega, hp⟩

/-! ## The descent tree -/

/-- The least `q` with `N < S*q + T`, when `0 < S`. -/
def firstAbove (N S T : Nat) : Nat :=
  if N < T then 0 else (N - T) / S + 1

/-- The class `S*q + T` has reached `A*q + B`, which is smaller once the start exceeds `N`. -/
def descends (N S T A B : Nat) : Bool :=
  decide (A < S) && decide (A * firstAbove N S T + B < S * firstAbove N S T + T)

theorem descends_spec {N S T A B : Nat} (h : descends N S T A B = true) :
    ∀ q, N < S*q + T → A*q + B < S*q + T := by
  simp only [descends, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlt, hfirst⟩ := h
  intro q hq
  have hle : firstAbove N S T ≤ q := by
    unfold firstAbove
    split
    · omega
    · rename_i hT
      apply Nat.succ_le_of_lt
      apply Nat.lt_of_not_le
      intro hq'
      have h1 : S * q ≤ S * ((N - T) / S) := Nat.mul_le_mul_left S hq'
      have h2 : S * ((N - T) / S) ≤ N - T := Nat.mul_div_le (N - T) S
      omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hd : A * d ≤ S * d := Nat.mul_le_mul_right d (Nat.le_of_lt hlt)
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- Explore the class of starts `S*q + T`, whose orbits have reached `A*q + B`.
Each call consumes one unit of fuel. Splitting refines `q` by one base-`k` digit. -/
def explore (a b k N : Nat) (rs : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, S, T, A, B =>
    descends N S T A B ||
    if A % k = 0 then
      if B % k = 0 then explore a b k N rs fuel S T (A / k) (B / k)
      else rs.contains (B % k) || explore a b k N rs fuel S T (a * A) (a * B + b)
    else allBelow k (fun j => explore a b k N rs fuel (S * k) (S * j + T) (A * k) (A * j + B))

/-- A start is settled if it is at most `N`, later drops below itself or reaches a listed residue. -/
def Settled (a b k N : Nat) (rs : List Nat) (n : Nat) : Prop :=
  n ≤ N ∨ ∃ m, orbit a b k n m < n ∨ orbit a b k n m % k ∈ rs

private theorem mod_of_dvd_coeff {A B k q : Nat} (hA : A % k = 0) :
    (A*q + B) % k = B % k := by
  rw [Nat.add_mod, Nat.mul_mod, hA, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]

private theorem split_start (S T k q j : Nat) : S * (k*q + j) + T = S*k*q + (S*j + T) := by
  rw [Nat.mul_add, Nat.mul_assoc]; omega

theorem explore_sound {a b k N : Nat} {rs : List Nat} (hk : 0 < k) :
    ∀ fuel S T A B, explore a b k N rs fuel S T A B = true →
      (∀ q, ∃ m, orbit a b k (S*q + T) m = A*q + B) →
      ∀ q, Settled a b k N rs (S*q + T) := by
  intro fuel
  induction fuel with
  | zero => intro S T A B h; simp [explore] at h
  | succ fuel ih =>
    intro S T A B h inv q
    simp only [explore, Bool.or_eq_true] at h
    rcases h with hd | h
    · by_cases hN : S*q + T ≤ N
      · exact Or.inl hN
      · obtain ⟨m, hm⟩ := inv q
        exact Or.inr ⟨m, Or.inl (hm ▸ descends_spec hd q (by omega))⟩
    · split at h
      · rename_i hA
        split at h
        · rename_i hB
          apply ih _ _ _ _ h _ q
          intro q'
          obtain ⟨m, hm⟩ := inv q'
          refine ⟨m+1, ?_⟩
          have hz : (A*q' + B) % k = 0 := by rw [mod_of_dvd_coeff hA, hB]
          rw [orbit, hm, step, if_pos hz]
          obtain ⟨α, rfl⟩ := Nat.dvd_of_mod_eq_zero hA
          obtain ⟨β, rfl⟩ := Nat.dvd_of_mod_eq_zero hB
          rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mul_div_cancel_left _ hk,
            Nat.mul_div_cancel_left _ hk, Nat.mul_div_cancel_left _ hk]
        · rename_i hB
          simp only [Bool.or_eq_true] at h
          rcases h with hr | h
          · obtain ⟨m, hm⟩ := inv q
            refine Or.inr ⟨m, Or.inr ?_⟩
            rw [hm, mod_of_dvd_coeff hA]
            simpa using hr
          · apply ih _ _ _ _ h _ q
            intro q'
            obtain ⟨m, hm⟩ := inv q'
            refine ⟨m+1, ?_⟩
            have hz : ¬ (A*q' + B) % k = 0 := by rw [mod_of_dvd_coeff hA]; exact hB
            rw [orbit, hm, step, if_neg hz, Nat.mul_add, Nat.mul_assoc]
            omega
      · have hall := allBelow_spec h
        have hj : q % k < k := Nat.mod_lt _ hk
        have hsub := ih _ _ _ _ (hall (q % k) hj) ?_ (q / k)
        · have heq : S*k*(q/k) + (S*(q%k) + T) = S*q + T := by
            rw [← split_start, Nat.div_add_mod]
          rwa [heq] at hsub
        · intro q'
          obtain ⟨m, hm⟩ := inv (k*q' + q % k)
          refine ⟨m, ?_⟩
          rw [← split_start, hm, Nat.mul_add, Nat.mul_assoc]
          omega

theorem explore_root {a b k N fuel : Nat} {rs : List Nat} (hk : 0 < k)
    (h : explore a b k N rs fuel 1 0 1 0 = true) (n : Nat) : Settled a b k N rs n := by
  have := explore_sound hk fuel 1 0 1 0 h (fun q => ⟨0, by simp [orbit]⟩) n
  simpa using this

/-! ## Finite simulation below the bound -/

/-- Cycle representatives with their periods, read by index. -/
def cycleRep (cs : List (Nat × Nat)) (i : Nat) : Nat := (cs.getD i (0, 0)).1
def cyclePeriod (cs : List (Nat × Nat)) (i : Nat) : Nat := (cs.getD i (0, 0)).2

def isKnown (k : Nat) (rs : List Nat) (cs : List (Nat × Nat)) (x : Nat) : Bool :=
  anyBelow cs.length (fun i => cycleRep cs i == x) || rs.contains (x % k)

/-- Follow the orbit until it hits a listed representative or a listed residue. -/
def reachesKnown (a b k : Nat) (rs : List Nat) (cs : List (Nat × Nat)) : Nat → Nat → Bool
  | 0, x => isKnown k rs cs x
  | f+1, x => isKnown k rs cs x || reachesKnown a b k rs cs f (step a b k x)

theorem reachesKnown_spec {a b k : Nat} {rs : List Nat} {cs : List (Nat × Nat)} :
    ∀ f x, reachesKnown a b k rs cs f x = true →
      ∃ t, (∃ i, i < cs.length ∧ cycleRep cs i = orbit a b k x t) ∨ orbit a b k x t % k ∈ rs := by
  have known {x : Nat} (h : isKnown k rs cs x = true) :
      (∃ i, i < cs.length ∧ cycleRep cs i = orbit a b k x 0) ∨ orbit a b k x 0 % k ∈ rs := by
    simp only [isKnown, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, he⟩ := anyBelow_spec h
      exact Or.inl ⟨i, hi, by simpa using he⟩
    · exact Or.inr (by simpa using h)
  intro f
  induction f with
  | zero => intro x h; exact ⟨0, known h⟩
  | succ f ih =>
    intro x h
    simp only [reachesKnown, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, known h⟩
    · obtain ⟨t, ht⟩ := ih _ h
      refine ⟨1 + t, ?_⟩
      rw [orbit_add]
      exact ht

def cyclesPeriodic (a b k : Nat) (cs : List (Nat × Nat)) : Bool :=
  allBelow cs.length (fun i =>
    decide (0 < cycleRep cs i) && decide (0 < cyclePeriod cs i) &&
      orbit a b k (cycleRep cs i) (cyclePeriod cs i) == cycleRep cs i)

/-- No representative appears on the cycle of another. -/
def cyclesDistinct (a b k : Nat) (cs : List (Nat × Nat)) : Bool :=
  allBelow cs.length (fun i => allBelow cs.length (fun j =>
    i == j || allBelow (cyclePeriod cs i) (fun t => orbit a b k (cycleRep cs i) t != cycleRep cs j)))

/-! ## Certificates -/

structure DescentCert where
  fuel : Nat := 0
  bound : Nat := 0
  traps : List Nat := []
  cycles : List (Nat × Nat) := []
  simFuel : Nat := 0
  deriving Inhabited, Repr

def checkCert (a b k : Nat) (c : DescentCert) : Bool :=
  decide (1 < a) && decide (2 ≤ k) &&
    (c.traps.isEmpty || validTrap a b k c.traps) &&
    explore a b k c.bound c.traps c.fuel 1 0 1 0 &&
    cyclesPeriodic a b k c.cycles &&
    cyclesDistinct a b k c.cycles &&
    allBelow (c.bound + 1) (fun n => n == 0 || reachesKnown a b k c.traps c.cycles c.simFuel n)

/-- Exactly `c` positive cycles, counted up to rotation. -/
def ExactCycles (a b k c : Nat) : Prop :=
  ∃ rep : Fin c → Nat, (∀ i, PeriodicStart a b k (rep i)) ∧
    (∀ i j, Meets a b k (rep i) (rep j) → i = j) ∧
    ∀ n, PeriodicStart a b k n → ∃ i, Meets a b k n (rep i)

/-- The exact pair `(c, ∞)`. -/
def CyclesInfiniteEscape (a b k c : Nat) : Prop :=
  1 ≤ a ∧ 2 ≤ k ∧ ExactCycles a b k c ∧ InfiniteEscape a b k

/-! ## Soundness -/

private theorem orbit_pos {a b k n : Nat} (ha : 1 ≤ a) (hk : 2 ≤ k) (hn : 0 < n) (t : Nat) :
    0 < orbit a b k n t := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [orbit, step]
    split
    · rename_i h
      exact Nat.div_pos (Nat.le_of_dvd ih (Nat.dvd_of_mod_eq_zero h)) (by omega)
    · have := Nat.mul_le_mul_right (orbit a b k n t) ha
      omega

private theorem orbit_period {a b k x p : Nat} (h : orbit a b k x p = x) (t : Nat) :
    orbit a b k x t = orbit a b k x (t % p) := by
  have rep (j : Nat) : orbit a b k x (p * j) = x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, orbit_add, ih, h]
  conv => lhs; rw [← Nat.div_add_mod t p]
  rw [orbit_add, rep]

/-- A cycle that meets another periodic start passes through it. -/
private theorem meets_periodic {a b k x y : Nat} {p : Nat} (hp : 0 < p)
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

private theorem escapes_of_orbit {a b k n t : Nat} (h : Escapes a b k (orbit a b k n t)) :
    Escapes a b k n := by
  intro bound
  obtain ⟨s, hs⟩ := h bound
  refine ⟨t + s, fun j hj => ?_⟩
  have := hs (j - t) (by omega)
  rwa [← orbit_add, show t + (j - t) = j by omega] at this

variable {a b k : Nat} {c : DescentCert}

private theorem check_parts (h : checkCert a b k c = true) :
    1 < a ∧ 2 ≤ k ∧ (c.traps.isEmpty || validTrap a b k c.traps) = true ∧
      explore a b k c.bound c.traps c.fuel 1 0 1 0 = true ∧
      cyclesPeriodic a b k c.cycles = true ∧ cyclesDistinct a b k c.cycles = true ∧
      allBelow (c.bound + 1)
        (fun n => n == 0 || reachesKnown a b k c.traps c.cycles c.simFuel n) = true := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha, hk⟩, ht⟩, he⟩, hp⟩, hd⟩, hb⟩ := h
  exact ⟨ha, hk, ht, he, hp, hd, hb⟩

/-- Every positive start meets a listed cycle or reaches a listed residue. -/
theorem checkCert_dichotomy (h : checkCert a b k c = true) (n : Nat) (hn : 0 < n) :
    (∃ i, i < c.cycles.length ∧ Meets a b k n (cycleRep c.cycles i)) ∨
      ∃ t, orbit a b k n t % k ∈ c.traps := by
  obtain ⟨ha, hk, _, hex, _, _, hsmall⟩ := check_parts h
  have settled := explore_root (by omega) hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases settled n with hle | ⟨m, hm | hm⟩
    · have hr := allBelow_spec hsmall n (by omega)
      simp only [Bool.or_eq_true, beq_iff_eq] at hr
      rcases hr with h0 | hr
      · omega
      obtain ⟨t, ⟨i, hi, he⟩ | ht⟩ := reachesKnown_spec _ _ hr
      · exact Or.inl ⟨i, hi, t, 0, he.symm⟩
      · exact Or.inr ⟨t, ht⟩
    · rcases ih _ hm (orbit_pos (by omega) hk hn m) with ⟨i, hi, s, u, hsu⟩ | ⟨t, ht⟩
      · exact Or.inl ⟨i, hi, m + s, u, by rw [orbit_add, hsu]⟩
      · exact Or.inr ⟨m + t, by rw [orbit_add]; exact ht⟩
    · exact Or.inr ⟨m, hm⟩

private theorem checkCert_cycles (h : checkCert a b k c = true) :
    (∀ i : Fin c.cycles.length, PeriodicStart a b k (cycleRep c.cycles i)) ∧
      ∀ i j : Fin c.cycles.length,
        Meets a b k (cycleRep c.cycles i) (cycleRep c.cycles j) → i = j := by
  obtain ⟨_, _, _, _, hp, hd, _⟩ := check_parts h
  have per (i : Fin c.cycles.length) :
      0 < cycleRep c.cycles i ∧ 0 < cyclePeriod c.cycles i ∧
        orbit a b k (cycleRep c.cycles i) (cyclePeriod c.cycles i) = cycleRep c.cycles i := by
    have := allBelow_spec hp i i.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have periodic (i : Fin c.cycles.length) : PeriodicStart a b k (cycleRep c.cycles i) :=
    ⟨(per i).1, _, (per i).2.1, (per i).2.2⟩
  refine ⟨periodic, ?_⟩
  intro i j hm
  apply Fin.ext
  have hij := allBelow_spec (allBelow_spec hd i i.isLt) j j.isLt
  simp only [Bool.or_eq_true, beq_iff_eq] at hij
  rcases hij with hij | hav
  · exact hij
  · exfalso
    obtain ⟨t, ht, he⟩ := meets_periodic (per i).2.1 (per i).2.2 (periodic j) hm
    have := allBelow_spec hav t ht
    simp only [bne_iff_ne, ne_eq] at this
    exact this he

private theorem checkCert_exactCycles (h : checkCert a b k c = true) :
    ExactCycles a b k c.cycles.length := by
  obtain ⟨ha, hk, htraps, _, _, _, _⟩ := check_parts h
  obtain ⟨periodic, distinct⟩ := checkCert_cycles h
  refine ⟨fun i => cycleRep c.cycles i, periodic, distinct, ?_⟩
  intro n hn
  rcases checkCert_dichotomy h n hn.1 with ⟨i, hi, hm⟩ | ⟨t, ht⟩
  · exact ⟨⟨i, hi⟩, hm⟩
  · exfalso
    cases hE : c.traps.isEmpty
    · rw [hE, Bool.false_or] at htraps
      obtain ⟨_, trap⟩ := trap_of_check htraps
      exact periodicStart_not_escapes _ _ _ _ hn
        (escapes_of_orbit (trap.escapes ha ht))
    · rw [List.isEmpty_iff.mp hE] at ht
      exact List.not_mem_nil ht

/-- A certificate with trapped residues gives the exact pair `(c, ∞)`. -/
theorem descent_cycles_infinite_escape (h : checkCert a b k c = true)
    (traps : c.traps.isEmpty = false) :
    CyclesInfiniteEscape a b k c.cycles.length := by
  obtain ⟨ha, hk, htraps, _, _, _, _⟩ := check_parts h
  rw [traps, Bool.false_or] at htraps
  obtain ⟨_, trap⟩ := trap_of_check htraps
  exact ⟨by omega, hk, checkCert_exactCycles h, trap.infinite ha hk⟩

/-- A certificate without trapped residues gives the exact pair `(c, 0)`. -/
theorem descent_exact_counts (h : checkCert a b k c = true)
    (traps : c.traps.isEmpty = true) :
    HasExactCounts a b k c.cycles.length 0 := by
  obtain ⟨ha, hk, _, _, _, _, _⟩ := check_parts h
  obtain ⟨periodic, distinct⟩ := checkCert_cycles h
  refine ⟨by omega, hk, fun | .inl i => cycleRep c.cycles i | .inr j => j.elim0,
    fun i => periodic i, fun j => j.elim0, ?_, ?_⟩
  · rintro (i | i) (j | j) hm
    · exact congrArg _ (distinct i j hm)
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  · intro n hn
    rcases checkCert_dichotomy h n hn with ⟨i, hi, hm⟩ | ⟨t, ht⟩
    · exact ⟨.inl ⟨i, hi⟩, hm⟩
    · rw [List.isEmpty_iff.mp traps] at ht
      exact absurd ht (List.not_mem_nil)

/-! ## Kernel-checked examples

These certificates came from `searchCert`. Here `decide` checks them in the kernel,
independently of the compiled evaluation that the Atlas uses for the whole grid. -/

/-- Cycles through 1, 4 and 28, and the residues 2 and 7 modulo 10 are trapped. -/
theorem two_eight_ten_counts : CyclesInfiniteEscape 2 8 10 3 :=
  descent_cycles_infinite_escape
    (c := { fuel := 22, bound := 28, traps := [2, 7],
            cycles := [(1, 2), (4, 3), (28, 4)], simFuel := 11 }) (by decide) rfl

/-- Three cycles, through 1, 2 and 6, and no escaping start. -/
theorem two_eight_eight_counts : HasExactCounts 2 8 8 3 0 :=
  descent_exact_counts
    (c := { fuel := 9, bound := 11, traps := [],
            cycles := [(1, 5), (2, 5), (6, 3)], simFuel := 11 }) (by decide) rfl

/-! ## Untrusted search

The search mirrors `explore` with a node budget and records the bound and depth
it needed, then simulates the starts up to the bound to propose cycles. -/

private partial def searchTree (a b k : Nat) (rs : List Nat) (budget : Nat) :
    List (Nat × Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Option (Nat × Nat)
  | [], _, bound, depth => some (bound, depth)
  | (S, T, A, B, d) :: stack, nodes, bound, depth =>
    if nodes ≥ budget then none else
    let depth := max depth (d + 1)
    if A < S then
      -- The least q at which the class has descended, and the start just below it.
      let qd := if B < T then 0 else (B - T) / (S - A) + 1
      let need := if qd = 0 then 0 else S * (qd - 1) + T
      searchTree a b k rs budget stack (nodes + 1) (max bound need) depth
    else if A % k = 0 then
      if B % k = 0 then
        searchTree a b k rs budget ((S, T, A / k, B / k, d + 1) :: stack) (nodes + 1) bound depth
      else if rs.contains (B % k) then
        searchTree a b k rs budget stack (nodes + 1) bound depth
      else
        searchTree a b k rs budget ((S, T, a * A, a * B + b, d + 1) :: stack) (nodes + 1) bound depth
    else
      let children := (List.range k).map (fun j => (S * k, S * j + T, A * k, A * j + B, d + 1))
      searchTree a b k rs budget (children ++ stack) (nodes + 1) bound depth

/-- Walk from `n` until a repeat or a trapped residue; return the cycle (minimum, period). -/
private def findCycle (a b k : Nat) (rs : List Nat) (n limit : Nat) : Option (Nat × Nat) := Id.run do
  let mut seen : Array Nat := #[]
  let mut x := n
  for _ in [0:limit] do
    if rs.contains (x % k) then return none
    match seen.findIdx? (· == x) with
    | some i =>
      let cyc := seen.extract i seen.size
      return some (cyc.foldl min x, cyc.size)
    | none =>
      seen := seen.push x
      x := step a b k x
  return none

/-- Steps until `n` reaches a representative or a trapped residue. -/
private def stepsToKnown (a b k : Nat) (rs : List Nat) (cs : List (Nat × Nat))
    (n limit : Nat) : Nat := Id.run do
  let mut x := n
  for t in [0:limit] do
    if isKnown k rs cs x then return t
    x := step a b k x
  return limit

def searchCert (a b k : Nat) (budget : Nat := 2000) (simLimit : Nat := 10000) :
    Option DescentCert := do
  if a ≤ 1 || k < 2 then none
  let rs := trapSet a b k
  let (bound, fuel) ← searchTree a b k rs budget [(1, 0, 1, 0, 0)] 0 0 0
  let mut cs : List (Nat × Nat) := []
  for n in [1:bound+1] do
    if let some cyc := findCycle a b k rs n simLimit then
      unless cs.contains cyc do cs := cs ++ [cyc]
  let mut simFuel := 0
  for n in [1:bound+1] do
    simFuel := max simFuel (stepsToKnown a b k rs cs n simLimit)
  return { fuel, bound, traps := rs, cycles := cs, simFuel }

/-- The certificate the Atlas checks. A failed search yields one that fails the check. -/
def certFor (a b k : Nat) : DescentCert := (searchCert a b k).getD {}

end CollatzParameterSpace
