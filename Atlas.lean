import CollatzParameterSpace

open Lean CollatzParameterSpace CollatzParameterSpace.SubmissionSpecV1

namespace Atlas

-- Each badge requires evidence at the parameters of the cell being exported.
structure Answer (p : Prop) where
  yes : Bool
  proof : if yes then p else ¬ p
  source : Name

-- Each count, including a single known coordinate, requires evidence at this cell.
inductive CountEvidence (a b k : Nat) where
  | claim (kind : Claim) (proof : Claim.statement a b k kind) (source : Name)
  | oneInfinite (proof : OneInfinite a b k) (source : Name)
  | allEscape (proof : (∀ n, 0 < n → Escapes a b k n) ∧ InfiniteEscape a b k) (source : Name)
  | infiniteCycles (proof : InfinitelyManyCyclesNoEscape a b k) (source : Name)
  | cyclesInfinite (c : Nat) (proof : CyclesInfiniteEscape a b k c) (source : Name)

-- A lower bound on one count, with evidence at this cell.
structure Bound (p : Nat → Prop) where
  value : Nat
  proof : p value
  source : Name

structure Checked (a b k : Nat) where
  counts : Option (CountEvidence a b k) := none
  cycleBound : Option (Bound (AtLeastCycles a b k)) := none
  cycle : Option (Answer (∃ n, PeriodicStart a b k n)) := none
  escape : Option (Answer (∃ n, 0 < n ∧ Escapes a b k n)) := none
  periodic : Option (Answer (∀ n, 0 < n → ∃ t, PeriodicStart a b k (orbit a b k n t))) := none
  odd : Option (Answer (∀ n, n % 2 = 1 → Escapes a b k n)) := none

variable {a b k : Nat}

def loopOne (h : PeriodicStart a b k 1) (src : Name) : Checked a b k where
  cycle := some ⟨true, ⟨1, h⟩, src⟩
  odd := some ⟨false, fun all => periodicStart_not_escapes _ _ _ _ h (all 1 rfl), src⟩

def withEscape (r : Checked a b k) (n : Nat) (hn : 0 < n) (h : Escapes a b k n)
    (src : Name) : Checked a b k :=
  { r with
    escape := some ⟨true, ⟨n, hn, h⟩, src⟩
    periodic := some ⟨false, by
      intro all
      obtain ⟨t, ht⟩ := all n hn
      exact eventually_periodic_not_escapes _ _ _ _ _ ht h, src⟩ }

def oddGrowth (h : ∀ n, n % 2 = 1 → Escapes a b k n) (src : Name) : Checked a b k :=
  withEscape { odd := some ⟨true, h, src⟩ } 1 (by decide) (h 1 rfl) src

def withCoverage (r : Checked a b k)
    (h : ∀ n, 0 < n → ∃ t, PeriodicStart a b k (orbit a b k n t))
    (src : Name) : Checked a b k :=
  { r with
    periodic := some ⟨true, h, src⟩
    escape := some ⟨false, by
      rintro ⟨n, hn, he⟩
      obtain ⟨t, ht⟩ := h n hn
      exact eventually_periodic_not_escapes _ _ _ _ _ ht he, src⟩ }

def baseline : (a b k : Nat) → Checked a b k
  | 1, 0, k =>
    if hk : 2 ≤ k then loopOne (identity_periodic k hk) ``identity_periodic else {}
  | 3, 1, 2 => loopOne classical_periodic ``classical_periodic
  | 6, 4, 4 => loopOne OneOneSearch.six_four_four_cycle ``OneOneSearch.six_four_four_cycle
  | 1, 3, 2 => withCoverage (loopOne one_three_periodic_one ``one_three_periodic_one)
      one_three_all_eventually_periodic ``one_three_all_eventually_periodic
  | 2, 1, 3 =>
    { withEscape (loopOne two_one_three_periodic ``two_one_three_periodic)
        2 (by decide) (two_one_three_escape 2 rfl) ``two_one_three_escape with
      counts := some (.oneInfinite two_one_three_counts ``two_one_three_counts) }
  | 3, 1, 4 =>
    { loopOne three_one_four_unique.1 ``three_one_four_unique with
      counts := some (.oneInfinite three_one_four_counts ``three_one_four_counts) }
  | 2, 8, 4 =>
    { counts := some (.claim (.exactFinitePair 0 3) two_eight_four_counts ``two_eight_four_counts) }
  | 2, 4, 2 =>
    { oddGrowth two_four_odd_escape ``two_four_odd_escape with
      counts := some (.claim (.exactFinitePair 0 1) two_four_exact_counts ``two_four_exact_counts) }
  | a, b, k =>
    if hd : a = k ∧ b = 0 ∧ 2 ≤ k then by
      obtain ⟨rfl, rfl, hk⟩ := hd
      have h : PeriodicStart a 0 a 1 :=
        diagonal_periodic hk (by rw [Nat.mod_eq_of_lt hk]; decide)
      exact { withCoverage (loopOne h ``diagonal_periodic)
          (diagonal_reaches_cycle hk) ``diagonal_reaches_cycle with
        counts := some (.infiniteCycles (diagonal_behavior hk) ``diagonal_behavior) }
    else if hp : k = 2 ∧ 1 ≤ a ∧ (a+b) % 2 = 1 ∧ (1 < a ∨ 0 < b) then by
      obtain ⟨rfl, ha, hab, hg⟩ := hp
      exact oddGrowth (fun n hn => odd_orbit_diverges_of_sum_odd a b n ha hab hn hg)
        ``odd_orbit_diverges_of_sum_odd
    else {}

-- A residue-tree certificate gives exact counts. The search only proposes it.
def descent (r : Checked a b k) : Option (Checked a b k) :=
  let cert := certFor a b k
  if ok : checkCert a b k cert = true then
    if traps : cert.traps.isEmpty = true then
      some { r with counts := some (.claim (.exactFinitePair cert.cycles.length 0)
        (descent_exact_counts ok traps) ``descent_exact_counts) }
    else
      some { r with counts := some (.cyclesInfinite cert.cycles.length
        (descent_cycles_infinite_escape ok (by simpa using traps))
        ``descent_cycles_infinite_escape) }
  else none

-- Whether the evidence fixes the cycle count, so a lower bound adds nothing.
def knowsCycles : Option (CountEvidence a b k) → Bool
  | some (.claim .infiniteEscape _ _) | some (.claim .noEscape _ _) | none => false
  | some _ => true

-- Bound the cycle count from below when no evidence fixes it. The search proposes
-- cycles; the check proves they are periodic and pairwise disjoint.
def withCycleBound (r : Checked a b k) : Checked a b k :=
  if knowsCycles r.counts then r else
  let cs := CountBounds.findCycles a b k
  if h : cs.length > 0 ∧ CountBounds.checkCycles a b k cs = true then
    { r with cycleBound := some ⟨cs.length, CountBounds.atLeastCycles_of_check h.2,
        ``CountBounds.atLeastCycles_of_check⟩ }
  else r

-- Retain individual answers and prefer exact certificates over partial counts.
def exact (a b k : Nat) : Checked a b k :=
  let r := baseline a b k
  if r.counts.isSome then r
  else if h : 1 < a ∧ 2 ≤ k ∧ validTrap a b k (trapSet a b k) = true then
    if full : coversNonzero k (trapSet a b k) = true then
      { r with counts := some (.allEscape (checked_all_escape h.1 h.2.1 h.2.2 full)
          ``checked_all_escape) }
    else (descent r).getD
      { r with counts := some (.claim .infiniteEscape
          (checked_infinite_escape h.1 h.2.1 h.2.2) ``checked_infinite_escape) }
  else if let some exactCounts := descent r then exactCounts
  else if h : 1 < a ∧ 2 ≤ k ∧ hasExpandingBlock a b k 16 = true then
    { r with counts := some (.claim .infiniteEscape
        (checked_expanding_block (Nat.le_of_lt h.1) h.2.1 h.2.2) ``checked_expanding_block) }
  else r

def checked (a b k : Nat) : Checked a b k := withCycleBound (exact a b k)

-- Executable calculations from docs/behavior.md. These are never marked checked.
def additiveCycles (b k g : Nat) : Nat := Id.run do
  let limit := (k / g - 1) * b / (k - 1)
  let mut seen := #[]
  let mut cycles := 0
  for start in [1:limit+1] do
    let mut path := #[]
    let mut n := start
    for _ in [0:limit+1] do
      if path.contains n then
        cycles := cycles + 1
        break
      if seen.contains n || n % g != 0 then break
      path := path.push n
      for _ in [0:k/g] do
        if n % k == 0 then break
        n := n + b
      n := n / k
    seen := seen ++ path
  return cycles

def pair (c e : String) (status note : String) : Json :=
  -- Count implications use the dichotomy in docs/behavior.md. Keep them
  -- separate from proof-bearing answers, and never infer from a conjecture.
  let implications := if status == "conjectured" then Json.null else
    Json.mkObj [("cycle", toJson (c != "0")), ("escape", toJson (e != "0")),
      ("periodic", toJson (e == "0")),
      ("odd", if c == "0" then toJson true else if e == "0" then toJson false else Json.null)]
  Json.mkObj [("c", toJson c), ("e", toJson e), ("status", toJson status),
    ("proof", toJson note), ("implied", implications)]

-- Written common-power classification in docs/additive.md. These calculations
-- cannot confer a Lean badge. Visit the section n = d^(s-1)*q with d ∤ q.
def sectionNext (d r s h q : Nat) : Nat := Id.run do
  let mut x := q+h
  let mut j := (s-1+r)%s
  for _ in [0:x.log2] do
    if x%d != 0 then break
    x := x/d
    j := (j+1)%s
  for _ in [0:s] do
    if j == s-1 then break
    x := x + h*d^(s-1-j)
    j := (j+r)%s
  return x

-- Every section cycle lies below this bound. Leaving the interval
-- suffices to stop this search since all its elements are tried as starts.
def sectionCycles (d r s h jump : Nat) : Nat := Id.run do
  let limit := d*d*jump/(d-1)
  let mut seen := #[]
  let mut count := 0
  for start in [1:limit+1] do
    if start%d == 0 then continue
    let mut q := start
    let mut path := #[]
    for _ in [0:limit+1] do
      if q > limit || seen.contains q then break
      if path.contains q then
        count := count+1
        break
      path := path.push q
      q := sectionNext d r s h q
    seen := seen ++ path
  return count

def powerPair (a b k : Nat) : Json := Id.run do
  for d in [2:min a k + 1] do
    for r in [1:a.log2+1] do
      if d^r != a then continue
      for s in [1:k.log2+1] do
        if d^s != k || Nat.gcd r s != 1 then continue
        if b == 0 then
          return pair "∞" "0" "documented"
            "A full rotation of the powers of the common base restores every reduced start."
        let scale := d^(r+s-1)
        if b%scale != 0 then return Json.null
        let h := b/scale
        let jump := h*((k-1)/(d-1))
        let tails := jump - jump/(Nat.gcd h d)
        return pair (toString (sectionCycles d r s h jump)) (toString tails) "documented"
          "The common-power return map counts cycles in a bounded interval and tails by translation."
  return Json.null

def literature (a b k : Nat) : Json :=
  if a = 1 ∧ b = 0 then
    pair "∞" "0" "documented" "Every nonmultiple is fixed. Division takes every other start to one."
  else if a = 1 then
    let g := Nat.gcd b k
    pair (toString (additiveCycles b k g)) (toString (b - b/g)) "documented"
      "The finite return map counts cycles. Residues modulo b outside the multiples of gcd(b,k) give the escaping tails."
  else if a = 3 ∧ b = 1 ∧ k = 2 then
    pair "1" "0" "conjectured" "The cycle through 1 is verified. Whether every positive start reaches it remains open."
  else powerPair a b k

-- Unknown coordinates and unanswered questions are JSON null, never zero.
def partialCount (c e : Option String) (note : String) : Json :=
  let implied := Json.mkObj [
    ("cycle", toJson (c.map (· != "0"))), ("escape", toJson (e.map (· != "0"))),
    ("periodic", toJson (e.map (· == "0"))),
    ("odd", if e == some "0" then toJson false else Json.null)]
  Json.mkObj [("c", toJson c), ("e", toJson e), ("status", "partial"),
    ("proof", note), ("implied", implied)]

def countResult (kind : Claim) : Json :=
  match kind with
  | .exactFinitePair c e => pair (toString c) (toString e) "verified"
      "Distinct cycle and escape representatives cover every positive start."
  | .infiniteCycles => partialCount (some "∞") none "Infinitely many disjoint positive cycles."
  | .uniqueCycle => partialCount (some "1") none "Every periodic start belongs to one known cycle."
  | .infiniteEscape => partialCount none (some "∞") "Infinitely many disjoint escaping tails."
  | .noEscape => partialCount none (some "0") "No positive start escapes."

def answer {p : Prop} (item : Option (Answer p)) : Json :=
  match item with
  | none => Json.null
  | some h => Json.mkObj [("yes", toJson h.yes), ("source", toJson h.source.getString!)]

-- Excluding one proposed pair need not determine either coordinate.
-- Try the modular rule at every cell and keep its evidence separate from the counts.
def oneOneAnswer (a b k : Nat) : Json :=
  match OneOneSearch.findPower a b k with
  | none =>
    match OneOneSearch.findResidue a b k with
    | none => Json.null
    | some w =>
      if h : OneOneSearch.checkResidue a b k w = true then
        let found : Answer (HasExactCounts a b k 1 1) :=
          ⟨false, OneOneSearch.residue_not_one_one_of_check h,
            ``OneOneSearch.residue_not_one_one_of_check⟩
        let obj := (answer (some found)).setObjVal! "witness" (toJson [w.d, w.x, w.y, w.z])
        obj.setObjVal! "labels" (toJson w.labels)
      else Json.null
  | some w =>
    if h : OneOneSearch.checkPower a b k w = true then
      let found : Answer (HasExactCounts a b k 1 1) :=
        ⟨false, OneOneSearch.power_not_one_one_of_check h, ``OneOneSearch.power_not_one_one_of_check⟩
      (answer (some found)).setObjVal! "witness" (toJson [w.d, w.r, w.x])
    else Json.null

-- A partial result toward (1,1). The proofs tie every number the page shows to a
-- theorem, so a stale limit, step count or residue condition fails the build.
structure CaseStudy (a b k : Nat) where
  cycleStart : Nat
  limit : Nat
  steps : Nat
  tail : Nat
  hitStep : Nat
  modulus : Nat
  remaining : Nat → Bool
  coverage : ∀ n, 0 < n → n ≤ limit → ∃ s, s ≤ steps ∧
    (orbit a b k n s = cycleStart ∨ orbit a b k n s = orbit a b k tail hitStep)
  reduction : Escapes a b k tail → (HasExactCounts a b k 1 1 ↔
    ∀ n, limit < n → remaining (n % modulus) = true → ∃ m, 0 < m ∧ m < n ∧ Meets a b k n m)
  coverageSource : Name
  reductionSource : Name

def caseStudy : (a b k : Nat) → Option (CaseStudy a b k)
  | 6, 4, 4 => some {
      cycleStart := 1, limit := 78, steps := 549, tail := 15, hitStep := 14, modulus := 48
      remaining := fun r => decide (r % 2 = 1 ∧ r % 8 ≠ 1 ∧ r % 16 ≠ 11 ∧ r % 24 ≠ 5)
      coverage := fun _ => OneOneSearch.six_four_four_prefix
      reduction := fun escape => (OneOneSearch.six_four_four_iff escape).trans (by
        constructor
        · intro h n hn hr
          have hr := of_decide_eq_true hr
          exact h n hn (by omega) (by omega) (by omega) (by omega)
        · intro h n hn h2 h8 h16 h24
          exact h n hn (decide_eq_true (by omega)))
      coverageSource := ``OneOneSearch.six_four_four_prefix
      reductionSource := ``OneOneSearch.six_four_four_iff }
  | _, _, _ => none

def studyJson (s : CaseStudy a b k) : Json :=
  Json.mkObj [("cycleStart", toJson s.cycleStart), ("limit", toJson s.limit),
    ("steps", toJson s.steps), ("tail", toJson s.tail), ("hitStep", toJson s.hitStep),
    ("hitValue", toJson (orbit a b k s.tail s.hitStep)), ("modulus", toJson s.modulus),
    ("residues", toJson ((List.range s.modulus).filter s.remaining)),
    ("coverageSource", toJson s.coverageSource.getString!),
    ("reductionSource", toJson s.reductionSource.getString!)]

def cell (a b k : Nat) : Json :=
  let r := checked a b k
  let counts := match r.counts with
    | some (.claim kind _ src) => (countResult kind).setObjVal! "source" (toJson src.getString!)
    | some (.oneInfinite _ src) => (pair "1" "∞" "verified"
        "One positive cycle and infinitely many distinct escaping tails.").setObjVal!
          "source" (toJson src.getString!)
    | some (.cyclesInfinite c _ src) => (pair (toString c) "∞" "verified"
        "A residue-tree certificate: every class of starts reaches a trapped residue or descends below a bound. Simulation below the bound finds every cycle.").setObjVal!
          "source" (toJson src.getString!)
    | some (.allEscape _ src) => (pair "0" "∞" "verified"
        "All nonzero residues are trapped. Every start escapes after any initial divisions.").setObjVal!
          "source" (toJson src.getString!)
    | none => literature a b k
    | some (.infiniteCycles _ src) => (pair "∞" "0" "verified"
        "Division reaches a nonmultiple m. Each pair m and km forms a cycle. Taking m = ki + 1 gives infinitely many disjoint cycles.").setObjVal! "source" (toJson src.getString!)
  -- A Lean lower bound fills a missing cycle count. Written or conjectured pairs keep
  -- their own status; the cycle question still shows the Lean answer.
  let counts := match r.cycleBound with
    | some bound =>
      if counts == Json.null || (counts.getObjValD "status" == toJson "partial" &&
          counts.getObjValD "c" == Json.null) then
        let base := if counts == Json.null then
          (partialCount none none "No exact count is known.").setObjVal!
            "source" (toJson bound.source.getString!) else counts
        let implied := (base.getObjValD "implied").setObjVal! "cycle" (toJson true)
        ((base.setObjVal! "cMin" (toJson (toString bound.value))).setObjVal!
          "boundSource" (toJson bound.source.getString!)).setObjVal! "implied" implied
      else counts
    | none => counts
  Json.mkObj [("a", toJson a), ("b", toJson b), ("k", toJson k), ("counts", counts),
    ("oneOne", oneOneAnswer a b k),
    ("study", ((caseStudy a b k).map studyJson).getD Json.null),
    ("cycle", answer r.cycle), ("escape", answer r.escape),
    ("periodic", answer r.periodic), ("odd", answer r.odd)]

end Atlas

def main : IO Unit := do
  let mut cells := #[]
  for k in [2:11] do
    for a in [1:12] do
      for b in [0:11] do
        cells := cells.push (Atlas.cell a b k)
  IO.println (Lean.toJson cells).compress
