import CollatzParameterSpace.OneOneSearch

namespace CollatzParameterSpace.OneOneSearch
open SubmissionSpecV1

/-- A proposed partition of the residue graph and three positive starts. -/
structure ResidueWitness where
  d : Nat
  labels : List Nat
  x : Nat
  y : Nat
  z : Nat

def residueLabel (w : ResidueWitness) (n : Nat) : Nat :=
  (w.labels[n % w.d]?).getD 0

def checkResidue (a b k : Nat) (w : ResidueWitness) : Bool :=
  decide (0 < w.d ∧ w.labels.length = w.d ∧
    0 < w.x ∧ 0 < w.y ∧ 0 < w.z ∧
    residueLabel w w.x ≠ residueLabel w w.y ∧
    residueLabel w w.x ≠ residueLabel w w.z ∧
    residueLabel w w.y ≠ residueLabel w w.z) &&
  CountBounds.idxAll w.d (fun r => decide (
    residueLabel w (a*r+b) = residueLabel w r ∧
    residueLabel w (k*r) = residueLabel w r))

private theorem mul_residue (u n d : Nat) :
    (u * (n % d)) % d = (u*n) % d := by
  calc
    _ = (u % d * (n % d)) % d := by rw [Nat.mul_mod, Nat.mod_mod]
    _ = _ := (Nat.mul_mod u n d).symm

private theorem affine_residue (a b n d : Nat) :
    (a*(n % d)+b) % d = (a*n+b) % d := by
  calc
    _ = ((a*(n % d)) % d + b % d) % d := Nat.add_mod _ _ _
    _ = _ := by rw [mul_residue, ← Nat.add_mod]

theorem residue_step {a b k : Nat} {w : ResidueWitness}
    (h : checkResidue a b k w = true) (n : Nat) :
    residueLabel w (step a b k n) = residueLabel w n := by
  simp only [checkResidue, Bool.and_eq_true] at h
  obtain ⟨data, localCheck⟩ := h
  have hd : 0 < w.d := (of_decide_eq_true data).1
  have all (x : Nat) :=
    of_decide_eq_true (CountBounds.idxAll_spec localCheck (x % w.d) (Nat.mod_lt _ hd))
  have ha (x : Nat) : residueLabel w (a*x+b) = residueLabel w x := by
    have eq := (all x).1
    unfold residueLabel at eq ⊢
    rwa [affine_residue, Nat.mod_mod] at eq
  have hk (x : Nat) : residueLabel w (k*x) = residueLabel w x := by
    have eq := (all x).2
    unfold residueLabel at eq ⊢
    rwa [mul_residue, Nat.mod_mod] at eq
  unfold step
  split
  · next hdiv =>
      have eq := hk (n/k)
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)] at eq
      exact eq.symm
  · exact ha n

theorem residue_meets {a b k : Nat} {w : ResidueWitness}
    (h : checkResidue a b k w = true) {x y : Nat} (meet : Meets a b k x y) :
    residueLabel w x = residueLabel w y := by
  have inv (n t : Nat) : residueLabel w (orbit a b k n t) = residueLabel w n := by
    induction t with
    | zero => rfl
    | succ t ih => rw [orbit, residue_step h, ih]
  obtain ⟨s,t,eq⟩ := meet
  rw [← inv x s, ← inv y t, eq]

/-- Three distinct labels rule out coverage by just two orbit representatives.
The certificate need not be produced by a trusted search program. -/
theorem residue_not_one_one_of_check {a b k : Nat} {w : ResidueWitness}
    (h : checkResidue a b k w = true) : ¬ HasExactCounts a b k 1 1 := by
  have hdata := h
  simp only [checkResidue, Bool.and_eq_true] at hdata
  obtain ⟨_, _, hx, hy, hz, hxy, hxz, hyz⟩ := of_decide_eq_true hdata.1
  rintro ⟨_, _, rep, _, _, _, cover⟩
  have two (n : Nat) (hn : 0 < n) :
      residueLabel w n = residueLabel w (rep (.inl 0)) ∨
      residueLabel w n = residueLabel w (rep (.inr 0)) := by
    obtain ⟨i, hi⟩ := cover n hn
    have eq := residue_meets h hi
    rcases i with i | i <;> rw [Subsingleton.elim i (0 : Fin 1)] at eq
    · exact Or.inl eq
    · exact Or.inr eq
  have h1 := two w.x hx
  have h2 := two w.y hy
  have h3 := two w.z hz
  omega

/-- Select the coprime part of (k-1)b. Search completeness is not needed
for soundness: only certificates that pass checkResidue are exported. -/
def residueSearchModulus (a b k : Nat) : Nat := Id.run do
  let mut d := (k-1)*b
  if d = 0 then return 1
  for _ in [0:d.log2+1] do
    let g := Nat.gcd d (a*k)
    if g ≤ 1 then break
    d := d/g
  return d

/-- The untrusted search joins labels along both types of graph edges. -/
def findResidue (a b k : Nat) : Option ResidueWitness := Id.run do
  let d := residueSearchModulus a b k
  if d < 3 then return none
  let mut labels := (List.range d).toArray
  for r in [0:d] do
    for s in [(a*r+b)%d, (k*r)%d] do
      let old := labels[s]!
      let replacement := labels[r]!
      if old != replacement then
        labels := labels.map fun v => if v == old then replacement else v
  let mut seen : Array Nat := #[]
  let mut starts : Array Nat := #[]
  for n in [1:d+1] do
    let label := labels[n%d]!
    if !seen.contains label then
      seen := seen.push label
      starts := starts.push n
    if starts.size == 3 then
      return some ⟨d, labels.toList, starts[0]!, starts[1]!, starts[2]!⟩
  return none

theorem residue_excludes_5_3_4 : ¬ HasExactCounts 5 3 4 1 1 :=
  residue_not_one_one_of_check (w := ⟨9,
    [0, 1, 1, 0, 1, 1, 6, 1, 1], 1, 3, 6⟩) (by decide)

theorem residue_excludes_5_7_4 : ¬ HasExactCounts 5 7 4 1 1 :=
  residue_not_one_one_of_check (w := ⟨21,
    [0, 1, 2, 1, 1, 2, 1, 0, 2, 9, 9, 2, 1, 9, 14, 9, 1, 2, 9, 9, 2], 1, 2, 7⟩) (by decide)

theorem residue_excludes_7_5_6 : ¬ HasExactCounts 7 5 6 1 1 :=
  residue_not_one_one_of_check (w := ⟨25,
    [0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 20, 1, 1, 1, 1], 1, 5, 20⟩) (by decide)

theorem residue_excludes_8_3_7 : ¬ HasExactCounts 8 3 7 1 1 :=
  residue_not_one_one_of_check (w := ⟨9,
    [0, 1, 1, 0, 1, 1, 6, 1, 1], 1, 3, 6⟩) (by decide)

theorem residue_excludes_8_5_7 : ¬ HasExactCounts 8 5 7 1 1 :=
  residue_not_one_one_of_check (w := ⟨15,
    [0, 1, 2, 2, 1, 0, 2, 1, 2, 2, 10, 2, 2, 1, 2], 1, 2, 5⟩) (by decide)

theorem residue_excludes_8_6_7 : ¬ HasExactCounts 8 6 7 1 1 :=
  residue_not_one_one_of_check (w := ⟨9,
    [0, 1, 1, 3, 1, 1, 0, 1, 1], 1, 3, 6⟩) (by decide)

theorem residue_excludes_8_10_7 : ¬ HasExactCounts 8 10 7 1 1 :=
  residue_not_one_one_of_check (w := ⟨15,
    [0, 1, 2, 1, 1, 5, 1, 1, 2, 1, 0, 2, 1, 1, 2], 1, 2, 5⟩) (by decide)

theorem residue_excludes_5_3_8 : ¬ HasExactCounts 5 3 8 1 1 :=
  residue_not_one_one_of_check (w := ⟨21,
    [0, 1, 2, 0, 2, 2, 0, 2, 1, 0, 2, 2, 0, 2, 2, 15, 2, 2, 0, 2, 2], 1, 2, 3⟩) (by decide)

theorem residue_excludes_5_7_8 : ¬ HasExactCounts 5 7 8 1 1 :=
  residue_not_one_one_of_check (w := ⟨49,
    [0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 35, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1], 1, 7, 35⟩) (by decide)

theorem residue_excludes_9_1_8 : ¬ HasExactCounts 9 1 8 1 1 :=
  residue_not_one_one_of_check (w := ⟨7,
    [0, 0, 2, 0, 2, 2, 6], 1, 2, 6⟩) (by decide)

theorem residue_excludes_9_3_8 : ¬ HasExactCounts 9 3 8 1 1 :=
  residue_not_one_one_of_check (w := ⟨7,
    [0, 1, 0, 0, 4, 1, 1], 1, 2, 4⟩) (by decide)

theorem residue_excludes_9_5_8 : ¬ HasExactCounts 9 5 8 1 1 :=
  residue_not_one_one_of_check (w := ⟨35,
    [0, 1, 2, 3, 3, 0, 3, 1, 1, 2, 10, 3, 1, 3, 1, 0, 2, 3, 3, 1, 10, 1, 1, 2, 3, 10, 1, 3, 1, 1, 30, 3, 3, 1, 3], 1, 2, 3⟩) (by decide)

theorem residue_excludes_9_9_8 : ¬ HasExactCounts 9 9 8 1 1 :=
  residue_not_one_one_of_check (w := ⟨7,
    [0, 1, 0, 1, 1, 5, 0], 1, 2, 5⟩) (by decide)

theorem residue_excludes_7_1_9 : ¬ HasExactCounts 7 1 9 1 1 :=
  residue_not_one_one_of_check (w := ⟨8,
    [0, 0, 2, 3, 4, 4, 3, 2], 1, 2, 3⟩) (by decide)

theorem residue_excludes_7_2_9 : ¬ HasExactCounts 7 2 9 1 1 :=
  residue_not_one_one_of_check (w := ⟨16,
    [0, 1, 0, 3, 4, 5, 6, 3, 8, 1, 8, 3, 6, 5, 4, 3], 1, 2, 3⟩) (by decide)

theorem residue_excludes_7_5_9 : ¬ HasExactCounts 7 5 9 1 1 :=
  residue_not_one_one_of_check (w := ⟨40,
    [0, 1, 2, 3, 4, 0, 6, 6, 8, 1, 10, 2, 1, 13, 6, 15, 13, 4, 2, 2, 20, 8, 22, 6, 13, 20, 3, 3, 1, 8, 15, 22, 8, 4, 3, 10, 4, 13, 22, 22], 1, 2, 3⟩) (by decide)

theorem residue_excludes_7_7_9 : ¬ HasExactCounts 7 7 9 1 1 :=
  residue_not_one_one_of_check (w := ⟨8,
    [0, 1, 2, 3, 3, 2, 1, 0], 1, 2, 3⟩) (by decide)

theorem residue_excludes_11_1_10 : ¬ HasExactCounts 11 1 10 1 1 :=
  residue_not_one_one_of_check (w := ⟨9,
    [0, 0, 2, 0, 0, 2, 0, 0, 8], 1, 2, 8⟩) (by decide)

theorem residue_excludes_11_3_10 : ¬ HasExactCounts 11 3 10 1 1 :=
  residue_not_one_one_of_check (w := ⟨27,
    [0, 1, 1, 0, 1, 1, 6, 1, 1, 0, 1, 1, 0, 1, 1, 6, 1, 1, 0, 1, 1, 0, 1, 1, 24, 1, 1], 1, 3, 6⟩) (by decide)

theorem residue_excludes_11_7_10 : ¬ HasExactCounts 11 7 10 1 1 :=
  residue_not_one_one_of_check (w := ⟨63,
    [0, 1, 2, 1, 1, 5, 1, 0, 5, 1, 1, 2, 1, 1, 14, 1, 1, 5, 1, 1, 2, 0, 1, 5, 1, 1, 5, 1, 0, 2, 1, 1, 5, 1, 1, 14, 1, 1, 2, 1, 1, 5, 0, 1, 5, 1, 1, 2, 1, 0, 5, 1, 1, 5, 1, 1, 56, 1, 1, 5, 1, 1, 5], 1, 2, 5⟩) (by decide)

end CollatzParameterSpace.OneOneSearch
