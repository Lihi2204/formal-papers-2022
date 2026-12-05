module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Sandi Klavzar, R. Prabha,
   Andrew Arokiaraj, "The geodesic cover problem for butterfly networks", arXiv:2210.12675v3,
   https://arxiv.org/abs/2210.12675, DOI: https://doi.org/10.46298/fi.10201. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ButterflyGraph
public import PaperLib.Combinatorics.SimpleGraph.GeodesicCover

/-!
# Normal Representation, Boundary Colorings, and Diametral Midpoints

This module formalizes the boundary vertex parametrizations, two-colorings, and unique
opposite-color diametral walks in butterfly networks from Sections 3.1–3.2 of Paul Manuel,
Sandi Klavžar, R. Prabha, and Andrew Arokiaraj, *The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0):

1. **Normal representation, bipartitions, and vertex coloring**: level-`0` and level-`r` normal
   vertex maps `normalU` and `normalW` via `SimpleGraph.butterflyFinEquiv`, bipartitions
   `normalPartA` / `normalPartB` of level `0` and `normalPartC` / `normalPartD` of level `r`, and
   `ButterflyColor` (`red | blue`) with coloring functions `uColor`, `wColor`, `levelZeroColor`,
   and `levelLastColor` linked to the boundary-bit lemmas for `butterflyFinEquiv`.
2. **Unique diametral walks through a boundary midpoint**: construction
   of `diametralWalkThroughU` and `diametralWalkThroughW` from `butterflyCrossWalk`, together with
   existence, uniqueness, length `2 * r`, maximality, and sharpness counterexamples when endpoints
   share the same color.

## Main declarations

* `normalU`, `normalW`, `normalPartA`, `normalPartB`, `normalPartC`, `normalPartD`,
  `ButterflyColor`, `uColor`, `wColor`, `levelZeroColor`, `levelLastColor`.
* `diametralWalkThroughU`, `diametralWalkThroughW`, `isGeodesic_diametralWalkThroughU`,
  `isMaximalGeodesic_diametralWalkThroughU`, `existsUnique_diametralWalkThroughU`,
  `isGeodesic_diametralWalkThroughW`, `isMaximalGeodesic_diametralWalkThroughW`,
  `existsUnique_diametralWalkThroughW`, `not_isGeodesic_diametralWalkThroughU_of_same_color`,
  `not_isGeodesic_diametralWalkThroughW_of_same_color`.

## Source correspondence

Corresponds to the normal representation, coloring, and  in
 of
`geodesic_cover_problem.tex`:
* Normal representation, bipartitions, and vertex coloring: `normalU`, `normalW`, `normalPartA`,
  `normalPartB`, `normalPartC`, `normalPartD`, `ButterflyColor`, `uColor`, `wColor`,
  `levelZeroColor`, `levelLastColor`.
* : `diametralWalkThroughU`, `diametralWalkThroughW`,
  `existsUnique_diametralWalkThroughU`, `existsUnique_diametralWalkThroughW`,
  `not_isGeodesic_diametralWalkThroughU_of_same_color`,
  `not_isGeodesic_diametralWalkThroughW_of_same_color`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Normal Representation, Bipartitions, and Vertex Coloring -/

section NormalAndColoring

/-- The level-`0` vertex `normalU r k = (0, butterflyFinEquiv r k)` in `butterflyGraph r`. -/
def normalU (r : ℕ) (k : Fin (2 ^ r)) : Fin (r + 1) × (Fin r → Bool) :=
  (0, butterflyFinEquiv r k)

/-- The level-`r` vertex `normalW r k = (Fin.last r, butterflyFinEquiv r k)` in
`butterflyGraph r`. -/
def normalW (r : ℕ) (k : Fin (2 ^ r)) : Fin (r + 1) × (Fin r → Bool) :=
  (Fin.last r, butterflyFinEquiv r k)

/-- Definitional expansion of `normalU`. -/
theorem normalU_def (r : ℕ) (k : Fin (2 ^ r)) :
    normalU r k = (0, butterflyFinEquiv r k) := by rfl

/-- Definitional expansion of `normalW`. -/
theorem normalW_def (r : ℕ) (k : Fin (2 ^ r)) :
    normalW r k = (Fin.last r, butterflyFinEquiv r k) := by rfl

@[simp] theorem normalU_fst (r : ℕ) (k : Fin (2 ^ r)) : (normalU r k).1 = 0 := by rfl

@[simp] theorem normalU_snd (r : ℕ) (k : Fin (2 ^ r)) :
    (normalU r k).2 = butterflyFinEquiv r k := by rfl

@[simp] theorem normalW_fst (r : ℕ) (k : Fin (2 ^ r)) : (normalW r k).1 = Fin.last r := by rfl

@[simp] theorem normalW_snd (r : ℕ) (k : Fin (2 ^ r)) :
    (normalW r k).2 = butterflyFinEquiv r k := by rfl

/-- `normalU r` is injective. -/
theorem normalU_injective (r : ℕ) : Function.Injective (normalU r) := fun _ _ h ↦
  (butterflyFinEquiv r).injective (congrArg Prod.snd h)

/-- `normalW r` is injective. -/
theorem normalW_injective (r : ℕ) : Function.Injective (normalW r) := fun _ _ h ↦
  (butterflyFinEquiv r).injective (congrArg Prod.snd h)

@[simp] theorem normalU_inj (r : ℕ) {k₁ k₂ : Fin (2 ^ r)} :
    normalU r k₁ = normalU r k₂ ↔ k₁ = k₂ :=
  (normalU_injective r).eq_iff

@[simp] theorem normalW_inj (r : ℕ) {k₁ k₂ : Fin (2 ^ r)} :
    normalW r k₁ = normalW r k₂ ↔ k₁ = k₂ :=
  (normalW_injective r).eq_iff

/-- Every level-`0` vertex of `butterflyGraph r` has the form `normalU r k`. -/
theorem exists_normalU_eq_of_level_zero {r : ℕ} {v : Fin (r + 1) × (Fin r → Bool)}
    (hv : v.1 = 0) : ∃ k : Fin (2 ^ r), v = normalU r k :=
  ⟨(butterflyFinEquiv r).symm v.2, Prod.ext hv ((butterflyFinEquiv r).apply_symm_apply v.2).symm⟩

/-- Every level-`r` vertex of `butterflyGraph r` has the form `normalW r k`. -/
theorem exists_normalW_eq_of_level_last {r : ℕ} {v : Fin (r + 1) × (Fin r → Bool)}
    (hv : v.1 = Fin.last r) : ∃ k : Fin (2 ^ r), v = normalW r k :=
  ⟨(butterflyFinEquiv r).symm v.2, Prod.ext hv ((butterflyFinEquiv r).apply_symm_apply v.2).symm⟩

/-- The first half `A` of level `0` in normal order (`k.1 < 2 ^ (r - 1)`). -/
def normalPartA (r : ℕ) : Set (Fin (r + 1) × (Fin r → Bool)) :=
  {v | ∃ k : Fin (2 ^ r), k.1 < 2 ^ (r - 1) ∧ v = normalU r k}

/-- The second half `B` of level `0` in normal order (`2 ^ (r - 1) ≤ k.1`). -/
def normalPartB (r : ℕ) : Set (Fin (r + 1) × (Fin r → Bool)) :=
  {v | ∃ k : Fin (2 ^ r), 2 ^ (r - 1) ≤ k.1 ∧ v = normalU r k}

/-- The first half `C` of level `r` in normal order (`k.1 < 2 ^ (r - 1)`). -/
def normalPartC (r : ℕ) : Set (Fin (r + 1) × (Fin r → Bool)) :=
  {v | ∃ k : Fin (2 ^ r), k.1 < 2 ^ (r - 1) ∧ v = normalW r k}

/-- The second half `D` of level `r` in normal order (`2 ^ (r - 1) ≤ k.1`). -/
def normalPartD (r : ℕ) : Set (Fin (r + 1) × (Fin r → Bool)) :=
  {v | ∃ k : Fin (2 ^ r), 2 ^ (r - 1) ≤ k.1 ∧ v = normalW r k}

/-- Definitional expansion of `normalPartA`. -/
theorem normalPartA_def (r : ℕ) :
    normalPartA r = {v | ∃ k : Fin (2 ^ r), k.1 < 2 ^ (r - 1) ∧ v = normalU r k} := by rfl

/-- Definitional expansion of `normalPartB`. -/
theorem normalPartB_def (r : ℕ) :
    normalPartB r = {v | ∃ k : Fin (2 ^ r), 2 ^ (r - 1) ≤ k.1 ∧ v = normalU r k} := by rfl

/-- Definitional expansion of `normalPartC`. -/
theorem normalPartC_def (r : ℕ) :
    normalPartC r = {v | ∃ k : Fin (2 ^ r), k.1 < 2 ^ (r - 1) ∧ v = normalW r k} := by rfl

/-- Definitional expansion of `normalPartD`. -/
theorem normalPartD_def (r : ℕ) :
    normalPartD r = {v | ∃ k : Fin (2 ^ r), 2 ^ (r - 1) ≤ k.1 ∧ v = normalW r k} := by rfl

@[simp, grind =] theorem mem_normalPartA_iff {r : ℕ} {v : Fin (r + 1) × (Fin r → Bool)} :
    v ∈ normalPartA r ↔ ∃ k : Fin (2 ^ r), k.1 < 2 ^ (r - 1) ∧ v = normalU r k := Iff.rfl

@[simp, grind =] theorem mem_normalPartB_iff {r : ℕ} {v : Fin (r + 1) × (Fin r → Bool)} :
    v ∈ normalPartB r ↔ ∃ k : Fin (2 ^ r), 2 ^ (r - 1) ≤ k.1 ∧ v = normalU r k := Iff.rfl

@[simp, grind =] theorem mem_normalPartC_iff {r : ℕ} {v : Fin (r + 1) × (Fin r → Bool)} :
    v ∈ normalPartC r ↔ ∃ k : Fin (2 ^ r), k.1 < 2 ^ (r - 1) ∧ v = normalW r k := Iff.rfl

@[simp, grind =] theorem mem_normalPartD_iff {r : ℕ} {v : Fin (r + 1) × (Fin r → Bool)} :
    v ∈ normalPartD r ↔ ∃ k : Fin (2 ^ r), 2 ^ (r - 1) ≤ k.1 ∧ v = normalW r k := Iff.rfl

/-- Membership of `normalU r k` in `normalPartA r`. -/
theorem normalU_mem_normalPartA_iff {r : ℕ} {k : Fin (2 ^ r)} :
    normalU r k ∈ normalPartA r ↔ k.1 < 2 ^ (r - 1) :=
  ⟨fun ⟨_, hk', h⟩ ↦ (normalU_injective r h) ▸ hk', fun hk ↦ ⟨k, hk, rfl⟩⟩

/-- Membership of `normalU r k` in `normalPartB r`. -/
theorem normalU_mem_normalPartB_iff {r : ℕ} {k : Fin (2 ^ r)} :
    normalU r k ∈ normalPartB r ↔ 2 ^ (r - 1) ≤ k.1 :=
  ⟨fun ⟨_, hk', h⟩ ↦ (normalU_injective r h) ▸ hk', fun hk ↦ ⟨k, hk, rfl⟩⟩

/-- Membership of `normalW r k` in `normalPartC r`. -/
theorem normalW_mem_normalPartC_iff {r : ℕ} {k : Fin (2 ^ r)} :
    normalW r k ∈ normalPartC r ↔ k.1 < 2 ^ (r - 1) :=
  ⟨fun ⟨_, hk', h⟩ ↦ (normalW_injective r h) ▸ hk', fun hk ↦ ⟨k, hk, rfl⟩⟩

/-- Membership of `normalW r k` in `normalPartD r`. -/
theorem normalW_mem_normalPartD_iff {r : ℕ} {k : Fin (2 ^ r)} :
    normalW r k ∈ normalPartD r ↔ 2 ^ (r - 1) ≤ k.1 :=
  ⟨fun ⟨_, hk', h⟩ ↦ (normalW_injective r h) ▸ hk', fun hk ↦ ⟨k, hk, rfl⟩⟩

/-- `normalPartA r` and `normalPartB r` cover level `0`. -/
theorem normalPartA_union_normalPartB (r : ℕ) :
    normalPartA r ∪ normalPartB r = {v | v.1 = 0} := by
  ext v
  simp only [Set.mem_union, mem_normalPartA_iff, mem_normalPartB_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨k, -, rfl⟩ | ⟨k, -, rfl⟩) <;> exact normalU_fst r k
  · intro hv; obtain ⟨k, rfl⟩ := exists_normalU_eq_of_level_zero hv
    rcases lt_or_ge k.1 (2 ^ (r - 1)) with hk | hk
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩

/-- `normalPartA r` and `normalPartB r` are disjoint. -/
theorem disjoint_normalPartA_normalPartB (r : ℕ) :
    Disjoint (normalPartA r) (normalPartB r) := by
  rw [Set.disjoint_left]
  rintro v ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, h⟩
  obtain rfl : k₁ = k₂ := normalU_injective r h
  omega

/-- `normalPartC r` and `normalPartD r` cover level `r`. -/
theorem normalPartC_union_normalPartD (r : ℕ) :
    normalPartC r ∪ normalPartD r = {v | v.1 = Fin.last r} := by
  ext v
  simp only [Set.mem_union, mem_normalPartC_iff, mem_normalPartD_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨k, -, rfl⟩ | ⟨k, -, rfl⟩) <;> exact normalW_fst r k
  · intro hv; obtain ⟨k, rfl⟩ := exists_normalW_eq_of_level_last hv
    rcases lt_or_ge k.1 (2 ^ (r - 1)) with hk | hk
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩

/-- `normalPartC r` and `normalPartD r` are disjoint. -/
theorem disjoint_normalPartC_normalPartD (r : ℕ) :
    Disjoint (normalPartC r) (normalPartD r) := by
  rw [Set.disjoint_left]
  rintro v ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, h⟩
  obtain rfl : k₁ = k₂ := normalW_injective r h
  omega

/-- Two-color palette (`red` and `blue`) for boundary vertices of `butterflyGraph r`. -/
inductive ButterflyColor : Type
  | red
  | blue
  deriving DecidableEq, Repr

/-- Color of the level-`0` normal vertex `normalU r k`: `red` iff `Odd k.1` (matching 1-based even
indices) and `blue` iff `Even k.1`. -/
def uColor (r : ℕ) (k : Fin (2 ^ r)) : ButterflyColor :=
  if Odd k.1 then .red else .blue

/-- Color of the level-`r` normal vertex `normalW r k`: `red` iff `k.1 < 2 ^ (r - 1)` (part `C`)
and `blue` iff `2 ^ (r - 1) ≤ k.1` (part `D`). -/
def wColor (r : ℕ) (k : Fin (2 ^ r)) : ButterflyColor :=
  if k.1 < 2 ^ (r - 1) then .red else .blue

/-- Color of a level-`0` bit string `s : Fin r → Bool` (`1 ≤ r`), determined by bit `r - 1`. -/
def levelZeroColor {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) : ButterflyColor :=
  if s ⟨r - 1, Nat.sub_lt hr one_pos⟩ then .red else .blue

/-- Color of a level-`r` bit string `s : Fin r → Bool` (`1 ≤ r`), determined by bit `0`. -/
def levelLastColor {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) : ButterflyColor :=
  if s ⟨0, hr⟩ then .blue else .red

/-- Definitional expansion of `uColor`. -/
theorem uColor_def (r : ℕ) (k : Fin (2 ^ r)) :
    uColor r k = if Odd k.1 then .red else .blue := by rfl

/-- Definitional expansion of `wColor`. -/
theorem wColor_def (r : ℕ) (k : Fin (2 ^ r)) :
    wColor r k = if k.1 < 2 ^ (r - 1) then .red else .blue := by rfl

/-- Definitional expansion of `levelZeroColor`. -/
theorem levelZeroColor_def {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    levelZeroColor hr s = if s ⟨r - 1, Nat.sub_lt hr one_pos⟩ then .red else .blue := by rfl

/-- Definitional expansion of `levelLastColor`. -/
theorem levelLastColor_def {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    levelLastColor hr s = if s ⟨0, hr⟩ then .blue else .red := by rfl

@[simp, grind =] theorem uColor_eq_red_iff (r : ℕ) (k : Fin (2 ^ r)) :
    uColor r k = .red ↔ Odd k.1 := by simp [uColor_def]

@[simp, grind =] theorem uColor_eq_blue_iff (r : ℕ) (k : Fin (2 ^ r)) :
    uColor r k = .blue ↔ Even k.1 := by simp [uColor_def, Nat.not_odd_iff_even]

@[simp, grind =] theorem wColor_eq_red_iff (r : ℕ) (k : Fin (2 ^ r)) :
    wColor r k = .red ↔ k.1 < 2 ^ (r - 1) := by simp [wColor_def]

@[simp, grind =] theorem wColor_eq_blue_iff (r : ℕ) (k : Fin (2 ^ r)) :
    wColor r k = .blue ↔ 2 ^ (r - 1) ≤ k.1 := by simp [wColor_def]

/-- Characterization of `levelZeroColor hr s = .blue` via bit `r - 1`. -/
theorem levelZeroColor_eq_blue_iff {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    levelZeroColor hr s = .blue ↔ s ⟨r - 1, Nat.sub_lt hr one_pos⟩ = false := by
  simp [levelZeroColor_def]

/-- Characterization of `levelZeroColor hr s = .red` via bit `r - 1`. -/
theorem levelZeroColor_eq_red_iff {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    levelZeroColor hr s = .red ↔ s ⟨r - 1, Nat.sub_lt hr one_pos⟩ = true := by
  simp [levelZeroColor_def]

/-- Characterization of `levelLastColor hr s = .blue` via bit `0`. -/
theorem levelLastColor_eq_blue_iff {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    levelLastColor hr s = .blue ↔ s ⟨0, hr⟩ = true := by
  simp [levelLastColor_def]

/-- Characterization of `levelLastColor hr s = .red` via bit `0`. -/
theorem levelLastColor_eq_red_iff {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    levelLastColor hr s = .red ↔ s ⟨0, hr⟩ = false := by
  simp [levelLastColor_def]

/-- Equivalence between `wColor r k = .red` and membership in `normalPartC r`. -/
theorem wColor_eq_red_iff_mem_normalPartC (r : ℕ) (k : Fin (2 ^ r)) :
    wColor r k = .red ↔ normalW r k ∈ normalPartC r :=
  (wColor_eq_red_iff r k).trans normalW_mem_normalPartC_iff.symm

/-- Equivalence between `wColor r k = .blue` and membership in `normalPartD r`. -/
theorem wColor_eq_blue_iff_mem_normalPartD (r : ℕ) (k : Fin (2 ^ r)) :
    wColor r k = .blue ↔ normalW r k ∈ normalPartD r :=
  (wColor_eq_blue_iff r k).trans normalW_mem_normalPartD_iff.symm

/-- Connecting `uColor` to bit `r - 1` of `butterflyFinEquiv r k` when `k.1` is even. -/
theorem levelZeroColor_butterflyFinEquiv_of_even {r : ℕ} (hr : 1 ≤ r) {k : Fin (2 ^ r)}
    (hk : Even k.1) :
    levelZeroColor hr (butterflyFinEquiv r k) = .blue ∧
      butterflyFinEquiv r k ⟨r - 1, Nat.sub_lt hr one_pos⟩ = false := by
  have hbit := butterflyFinEquiv_bit_last_of_even hr hk
  exact ⟨by simp [levelZeroColor_def, hbit], hbit⟩

/-- Connecting `uColor` to bit `r - 1` of `butterflyFinEquiv r k` when `k.1` is odd. -/
theorem levelZeroColor_butterflyFinEquiv_of_odd {r : ℕ} (hr : 1 ≤ r) {k : Fin (2 ^ r)}
    (hk : Odd k.1) :
    levelZeroColor hr (butterflyFinEquiv r k) = .red ∧
      butterflyFinEquiv r k ⟨r - 1, Nat.sub_lt hr one_pos⟩ = true := by
  have hbit := butterflyFinEquiv_bit_last_of_odd hr hk
  exact ⟨by simp [levelZeroColor_def, hbit], hbit⟩

/-- Connecting `wColor` to bit `0` of `butterflyFinEquiv r k` when `k.1 < 2 ^ (r - 1)`. -/
theorem levelLastColor_butterflyFinEquiv_of_lt {r : ℕ} (hr : 1 ≤ r) {k : Fin (2 ^ r)}
    (hk : k.1 < 2 ^ (r - 1)) :
    levelLastColor hr (butterflyFinEquiv r k) = .red ∧
      butterflyFinEquiv r k ⟨0, hr⟩ = false := by
  have hbit := butterflyFinEquiv_bit_zero_of_lt hr hk
  exact ⟨by simp [levelLastColor_def, hbit], hbit⟩

/-- Connecting `wColor` to bit `0` of `butterflyFinEquiv r k` when `2 ^ (r - 1) ≤ k.1`. -/
theorem levelLastColor_butterflyFinEquiv_of_le {r : ℕ} (hr : 1 ≤ r) {k : Fin (2 ^ r)}
    (hk : 2 ^ (r - 1) ≤ k.1) :
    levelLastColor hr (butterflyFinEquiv r k) = .blue ∧
      butterflyFinEquiv r k ⟨0, hr⟩ = true := by
  have hbit := butterflyFinEquiv_bit_zero_of_le hr hk
  exact ⟨by simp [levelLastColor_def, hbit], hbit⟩

@[simp, grind =] theorem levelZeroColor_butterflyFinEquiv {r : ℕ} (hr : 1 ≤ r)
    (k : Fin (2 ^ r)) : levelZeroColor hr (butterflyFinEquiv r k) = uColor r k := by
  rcases Nat.even_or_odd k.1 with hk | hk
  · rw [(levelZeroColor_butterflyFinEquiv_of_even hr hk).1, (uColor_eq_blue_iff r k).mpr hk]
  · rw [(levelZeroColor_butterflyFinEquiv_of_odd hr hk).1, (uColor_eq_red_iff r k).mpr hk]

@[simp, grind =] theorem levelLastColor_butterflyFinEquiv {r : ℕ} (hr : 1 ≤ r)
    (k : Fin (2 ^ r)) : levelLastColor hr (butterflyFinEquiv r k) = wColor r k := by
  rcases lt_or_ge k.1 (2 ^ (r - 1)) with hk | hk
  · rw [(levelLastColor_butterflyFinEquiv_of_lt hr hk).1, (wColor_eq_red_iff r k).mpr hk]
  · rw [(levelLastColor_butterflyFinEquiv_of_le hr hk).1, (wColor_eq_blue_iff r k).mpr hk]

@[simp] theorem levelZeroColor_ne_iff {r : ℕ} (hr : 1 ≤ r) {s t : Fin r → Bool} :
    levelZeroColor hr s ≠ levelZeroColor hr t ↔
      s ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ t ⟨r - 1, Nat.sub_lt hr one_pos⟩ := by
  simp only [levelZeroColor_def]
  cases s ⟨r - 1, Nat.sub_lt hr one_pos⟩ <;> cases t ⟨r - 1, Nat.sub_lt hr one_pos⟩ <;> decide

@[simp] theorem levelLastColor_ne_iff {r : ℕ} (hr : 1 ≤ r) {s t : Fin r → Bool} :
    levelLastColor hr s ≠ levelLastColor hr t ↔ s ⟨0, hr⟩ ≠ t ⟨0, hr⟩ := by
  simp only [levelLastColor_def]
  cases s ⟨0, hr⟩ <;> cases t ⟨0, hr⟩ <;> decide

end NormalAndColoring

/-! ### 2. Unique Diametral Walks Through a Boundary Midpoint -/

section DiametralMidpoint

/-- Walk in `butterflyGraph r` from `u` to `w` (both at level `r`) passing through the level-`0`
midpoint `v`, built from `(butterflyCrossWalk v.2 u.2).reverse` and `butterflyCrossWalk v.2 w.2`. -/
def diametralWalkThroughU (r : ℕ) (v u w : Fin (r + 1) × (Fin r → Bool))
    (hv : v.1 = 0) (hu : u.1 = Fin.last r) (hw : w.1 = Fin.last r) :
    (butterflyGraph r).Walk u w :=
  ((butterflyCrossWalk v.2 u.2).reverse.copy (Prod.ext hu.symm rfl) (Prod.ext hv.symm rfl)).append
    ((butterflyCrossWalk v.2 w.2).copy (Prod.ext hv.symm rfl) (Prod.ext hw.symm rfl))

/-- Walk in `butterflyGraph r` from `u` to `w` (both at level `0`) passing through the level-`r`
midpoint `v`, built from `butterflyCrossWalk u.2 v.2` and `(butterflyCrossWalk w.2 v.2).reverse`. -/
def diametralWalkThroughW (r : ℕ) (v u w : Fin (r + 1) × (Fin r → Bool))
    (hv : v.1 = Fin.last r) (hu : u.1 = 0) (hw : w.1 = 0) :
    (butterflyGraph r).Walk u w :=
  ((butterflyCrossWalk u.2 v.2).copy (Prod.ext hu.symm rfl) (Prod.ext hv.symm rfl)).append
    ((butterflyCrossWalk w.2 v.2).reverse.copy (Prod.ext hv.symm rfl) (Prod.ext hw.symm rfl))

/-- Definitional expansion of `diametralWalkThroughU`. -/
theorem diametralWalkThroughU_def (r : ℕ) (v u w : Fin (r + 1) × (Fin r → Bool))
    (hv : v.1 = 0) (hu : u.1 = Fin.last r) (hw : w.1 = Fin.last r) :
    diametralWalkThroughU r v u w hv hu hw =
      ((butterflyCrossWalk v.2 u.2).reverse.copy (Prod.ext hu.symm rfl)
        (Prod.ext hv.symm rfl)).append
        ((butterflyCrossWalk v.2 w.2).copy (Prod.ext hv.symm rfl) (Prod.ext hw.symm rfl)) := by
  rfl

/-- Definitional expansion of `diametralWalkThroughW`. -/
theorem diametralWalkThroughW_def (r : ℕ) (v u w : Fin (r + 1) × (Fin r → Bool))
    (hv : v.1 = Fin.last r) (hu : u.1 = 0) (hw : w.1 = 0) :
    diametralWalkThroughW r v u w hv hu hw =
      ((butterflyCrossWalk u.2 v.2).copy (Prod.ext hu.symm rfl) (Prod.ext hv.symm rfl)).append
        ((butterflyCrossWalk w.2 v.2).reverse.copy (Prod.ext hv.symm rfl)
          (Prod.ext hw.symm rfl)) := by rfl

@[simp] theorem length_diametralWalkThroughU (r : ℕ) (v u w : Fin (r + 1) × (Fin r → Bool))
    (hv : v.1 = 0) (hu : u.1 = Fin.last r) (hw : w.1 = Fin.last r) :
    (diametralWalkThroughU r v u w hv hu hw).length = 2 * r := by
  simp [diametralWalkThroughU, two_mul]

@[simp] theorem length_diametralWalkThroughW (r : ℕ) (v u w : Fin (r + 1) × (Fin r → Bool))
    (hv : v.1 = Fin.last r) (hu : u.1 = 0) (hw : w.1 = 0) :
    (diametralWalkThroughW r v u w hv hu hw).length = 2 * r := by
  simp [diametralWalkThroughW, two_mul]

/-- Support membership characterization for `diametralWalkThroughU`. -/
theorem mem_support_diametralWalkThroughU_iff (r : ℕ) (v u w x : Fin (r + 1) × (Fin r → Bool))
    (hv : v.1 = 0) (hu : u.1 = Fin.last r) (hw : w.1 = Fin.last r) :
    x ∈ (diametralWalkThroughU r v u w hv hu hw).support ↔
      x ∈ (butterflyCrossWalk v.2 u.2).support ∨
        x ∈ (butterflyCrossWalk v.2 w.2).support := by
  rcases v with ⟨jv, sv⟩; rcases u with ⟨ju, su⟩; rcases w with ⟨jw, sw⟩
  dsimp at hv hu hw; subst hv hu hw
  simp [diametralWalkThroughU, Walk.mem_support_append_iff, Walk.support_reverse]

/-- Support membership characterization for `diametralWalkThroughW`. -/
theorem mem_support_diametralWalkThroughW_iff (r : ℕ) (v u w x : Fin (r + 1) × (Fin r → Bool))
    (hv : v.1 = Fin.last r) (hu : u.1 = 0) (hw : w.1 = 0) :
    x ∈ (diametralWalkThroughW r v u w hv hu hw).support ↔
      x ∈ (butterflyCrossWalk u.2 v.2).support ∨
        x ∈ (butterflyCrossWalk w.2 v.2).support := by
  rcases v with ⟨jv, sv⟩; rcases u with ⟨ju, su⟩; rcases w with ⟨jw, sw⟩
  dsimp at hv hu hw; subst hv hu hw
  simp [diametralWalkThroughW, Walk.mem_support_append_iff, Walk.support_reverse]

/-- `diametralWalkThroughU` passes through its midpoint `v`. -/
theorem mem_support_diametralWalkThroughU_mid (r : ℕ) (v u w : Fin (r + 1) × (Fin r → Bool))
    (hv : v.1 = 0) (hu : u.1 = Fin.last r) (hw : w.1 = Fin.last r) :
    v ∈ (diametralWalkThroughU r v u w hv hu hw).support := by
  rw [mem_support_diametralWalkThroughU_iff]
  right
  have hv_eq : v = (0, v.2) := Prod.ext hv rfl
  rw [hv_eq]
  exact Walk.start_mem_support _

/-- `diametralWalkThroughW` passes through its midpoint `v`. -/
theorem mem_support_diametralWalkThroughW_mid (r : ℕ) (v u w : Fin (r + 1) × (Fin r → Bool))
    (hv : v.1 = Fin.last r) (hu : u.1 = 0) (hw : w.1 = 0) :
    v ∈ (diametralWalkThroughW r v u w hv hu hw).support := by
  rw [mem_support_diametralWalkThroughW_iff]
  left
  have hv_eq : v = (Fin.last r, v.2) := Prod.ext hv rfl
  rw [hv_eq]
  exact Walk.end_mem_support _

/-- Any level-`k` vertex along the left leg of `diametralWalkThroughU` lies in its support. -/
theorem getVert_left_mem_support_diametralWalkThroughU {r : ℕ}
    (v u w : Fin (r + 1) × (Fin r → Bool)) (hv : v.1 = 0) (hu : u.1 = Fin.last r)
    (hw : w.1 = Fin.last r) {k : ℕ} (hk : k ≤ r) :
    ((⟨k, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)), fun i : Fin r ↦ if i.1 < k then u.2 i else v.2 i) ∈
      (diametralWalkThroughU r v u w hv hu hw).support := by
  rw [mem_support_diametralWalkThroughU_iff]
  left; rw [← getVert_butterflyCrossWalk v.2 u.2 hk]; exact Walk.getVert_mem_support _ k

/-- Any level-`k` vertex along the right leg of `diametralWalkThroughU` lies in its support. -/
theorem getVert_right_mem_support_diametralWalkThroughU {r : ℕ}
    (v u w : Fin (r + 1) × (Fin r → Bool)) (hv : v.1 = 0) (hu : u.1 = Fin.last r)
    (hw : w.1 = Fin.last r) {k : ℕ} (hk : k ≤ r) :
    ((⟨k, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)), fun i : Fin r ↦ if i.1 < k then w.2 i else v.2 i) ∈
      (diametralWalkThroughU r v u w hv hu hw).support := by
  rw [mem_support_diametralWalkThroughU_iff]
  right; rw [← getVert_butterflyCrossWalk v.2 w.2 hk]; exact Walk.getVert_mem_support _ k

/-- Any level-`k` vertex along the left leg of `diametralWalkThroughW` lies in its support. -/
theorem getVert_left_mem_support_diametralWalkThroughW {r : ℕ}
    (v u w : Fin (r + 1) × (Fin r → Bool)) (hv : v.1 = Fin.last r) (hu : u.1 = 0)
    (hw : w.1 = 0) {k : ℕ} (hk : k ≤ r) :
    ((⟨k, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)), fun i : Fin r ↦ if i.1 < k then v.2 i else u.2 i) ∈
      (diametralWalkThroughW r v u w hv hu hw).support := by
  rw [mem_support_diametralWalkThroughW_iff]
  left; rw [← getVert_butterflyCrossWalk u.2 v.2 hk]; exact Walk.getVert_mem_support _ k

/-- Any level-`k` vertex along the right leg of `diametralWalkThroughW` lies in its support. -/
theorem getVert_right_mem_support_diametralWalkThroughW {r : ℕ}
    (v u w : Fin (r + 1) × (Fin r → Bool)) (hv : v.1 = Fin.last r) (hu : u.1 = 0)
    (hw : w.1 = 0) {k : ℕ} (hk : k ≤ r) :
    ((⟨k, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)), fun i : Fin r ↦ if i.1 < k then v.2 i else w.2 i) ∈
      (diametralWalkThroughW r v u w hv hu hw).support := by
  rw [mem_support_diametralWalkThroughW_iff]
  right; rw [← getVert_butterflyCrossWalk w.2 v.2 hk]; exact Walk.getVert_mem_support _ k

private lemma isMaximalGeodesic_of_length_eq_two_mul {r : ℕ} {u w : Fin (r + 1) × (Fin r → Bool)}
    {p : (butterflyGraph r).Walk u w} (hp : p.IsGeodesic) (hlen : p.length = 2 * r) :
    p.IsMaximalGeodesic := by
  refine (Walk.isMaximalGeodesic_def p).mpr ⟨hp, fun x y q hq _ ↦ ?_⟩
  rw [Walk.isGeodesic_iff.mp hq, hlen]
  exact dist_butterflyGraph_le_two_mul r x y

/-- Two level-`r` vertices of opposite colors have distance `2 * r` (equal to the diameter of
`butterflyGraph r`). -/
theorem dist_eq_two_mul_of_levelLastColor_ne {r : ℕ} (hr : 1 ≤ r)
    {u w : Fin (r + 1) × (Fin r → Bool)} (hu : u.1 = Fin.last r) (hw : w.1 = Fin.last r)
    (hcol : levelLastColor hr u.2 ≠ levelLastColor hr w.2) :
    (butterflyGraph r).dist u w = 2 * r ∧
      (butterflyGraph r).dist u w = (butterflyGraph r).diam := by
  have hbit : u.2 ⟨0, hr⟩ ≠ w.2 ⟨0, hr⟩ := (levelLastColor_ne_iff hr).mp hcol
  have hlow := add_level_le_dist_of_bit_zero_ne hr hbit
  rw [hu, hw, Fin.val_last] at hlow
  have hup := dist_butterflyGraph_le_two_mul r u w
  have hdist : (butterflyGraph r).dist u w = 2 * r := by omega
  exact ⟨hdist, hdist.trans (diam_butterflyGraph r).symm⟩

/-- Two level-`0` vertices of opposite colors have distance `2 * r` (equal to the diameter of
`butterflyGraph r`). -/
theorem dist_eq_two_mul_of_levelZeroColor_ne {r : ℕ} (hr : 1 ≤ r)
    {u w : Fin (r + 1) × (Fin r → Bool)} (hu : u.1 = 0) (hw : w.1 = 0)
    (hcol : levelZeroColor hr u.2 ≠ levelZeroColor hr w.2) :
    (butterflyGraph r).dist u w = 2 * r ∧
      (butterflyGraph r).dist u w = (butterflyGraph r).diam := by
  have hbit : u.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ w.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ :=
    (levelZeroColor_ne_iff hr).mp hcol
  have hlow := sub_level_add_le_dist_of_bit_last_ne hr hbit
  rw [hu, hw, Fin.val_zero, Nat.sub_zero] at hlow
  have hup := dist_butterflyGraph_le_two_mul r u w
  have hdist : (butterflyGraph r).dist u w = 2 * r := by omega
  exact ⟨hdist, hdist.trans (diam_butterflyGraph r).symm⟩

/-- Whenever `1 ≤ r` and `u, w` at level `r` have opposite colors, `diametralWalkThroughU` is a
geodesic of `butterflyGraph r`. -/
theorem isGeodesic_diametralWalkThroughU {r : ℕ} (hr : 1 ≤ r)
    {v u w : Fin (r + 1) × (Fin r → Bool)} (hv : v.1 = 0) (hu : u.1 = Fin.last r)
    (hw : w.1 = Fin.last r) (hcol : levelLastColor hr u.2 ≠ levelLastColor hr w.2) :
    (diametralWalkThroughU r v u w hv hu hw).IsGeodesic := by
  rw [Walk.isGeodesic_iff, length_diametralWalkThroughU]
  exact (dist_eq_two_mul_of_levelLastColor_ne hr hu hw hcol).1.symm

/-- Whenever `1 ≤ r` and `u, w` at level `r` have opposite colors, `diametralWalkThroughU` is a
maximal geodesic of `butterflyGraph r`. -/
theorem isMaximalGeodesic_diametralWalkThroughU {r : ℕ} (hr : 1 ≤ r)
    {v u w : Fin (r + 1) × (Fin r → Bool)} (hv : v.1 = 0) (hu : u.1 = Fin.last r)
    (hw : w.1 = Fin.last r) (hcol : levelLastColor hr u.2 ≠ levelLastColor hr w.2) :
    (diametralWalkThroughU r v u w hv hu hw).IsMaximalGeodesic :=
  isMaximalGeodesic_of_length_eq_two_mul (isGeodesic_diametralWalkThroughU hr hv hu hw hcol)
    (length_diametralWalkThroughU r v u w hv hu hw)

/-- Whenever `1 ≤ r` and `u, w` at level `0` have opposite colors, `diametralWalkThroughW` is a
geodesic of `butterflyGraph r`. -/
theorem isGeodesic_diametralWalkThroughW {r : ℕ} (hr : 1 ≤ r)
    {v u w : Fin (r + 1) × (Fin r → Bool)} (hv : v.1 = Fin.last r) (hu : u.1 = 0)
    (hw : w.1 = 0) (hcol : levelZeroColor hr u.2 ≠ levelZeroColor hr w.2) :
    (diametralWalkThroughW r v u w hv hu hw).IsGeodesic := by
  rw [Walk.isGeodesic_iff, length_diametralWalkThroughW]
  exact (dist_eq_two_mul_of_levelZeroColor_ne hr hu hw hcol).1.symm

/-- Whenever `1 ≤ r` and `u, w` at level `0` have opposite colors, `diametralWalkThroughW` is a
maximal geodesic of `butterflyGraph r`. -/
theorem isMaximalGeodesic_diametralWalkThroughW {r : ℕ} (hr : 1 ≤ r)
    {v u w : Fin (r + 1) × (Fin r → Bool)} (hv : v.1 = Fin.last r) (hu : u.1 = 0)
    (hw : w.1 = 0) (hcol : levelZeroColor hr u.2 ≠ levelZeroColor hr w.2) :
    (diametralWalkThroughW r v u w hv hu hw).IsMaximalGeodesic :=
  isMaximalGeodesic_of_length_eq_two_mul (isGeodesic_diametralWalkThroughW hr hv hu hw hcol)
    (length_diametralWalkThroughW r v u w hv hu hw)

/-- Any geodesic from `u` to `w` (both at level `r`) passing through `v` at level `0` equals
`diametralWalkThroughU r v u w hv hu hw`. -/
theorem eq_diametralWalkThroughU_of_isGeodesic {r : ℕ}
    {v u w : Fin (r + 1) × (Fin r → Bool)} (hv : v.1 = 0) (hu : u.1 = Fin.last r)
    (hw : w.1 = Fin.last r) {p : (butterflyGraph r).Walk u w} (hp : p.IsGeodesic)
    (hvm : v ∈ p.support) : p = diametralWalkThroughU r v u w hv hu hw := by
  rcases v with ⟨jv, sv⟩; rcases u with ⟨ju, su⟩; rcases w with ⟨jw, sw⟩
  dsimp at hv hu hw; subst hv hu hw
  obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hvm
  have heq₁ : q₁ = (butterflyCrossWalk sv su).reverse := by
    rw [← q₁.reverse_reverse, eq_butterflyCrossWalk_of_isGeodesic hp.of_append_left.reverse]
  have heq₂ : q₂ = butterflyCrossWalk sv sw :=
    eq_butterflyCrossWalk_of_isGeodesic hp.of_append_right
  rw [heq₁, heq₂]; rfl

/-- Any geodesic from `u` to `w` (both at level `0`) passing through `v` at level `r` equals
`diametralWalkThroughW r v u w hv hu hw`. -/
theorem eq_diametralWalkThroughW_of_isGeodesic {r : ℕ}
    {v u w : Fin (r + 1) × (Fin r → Bool)} (hv : v.1 = Fin.last r) (hu : u.1 = 0)
    (hw : w.1 = 0) {p : (butterflyGraph r).Walk u w} (hp : p.IsGeodesic)
    (hvm : v ∈ p.support) : p = diametralWalkThroughW r v u w hv hu hw := by
  rcases v with ⟨jv, sv⟩; rcases u with ⟨ju, su⟩; rcases w with ⟨jw, sw⟩
  dsimp at hv hu hw; subst hv hu hw
  obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hvm
  have heq₁ : q₁ = butterflyCrossWalk su sv := eq_butterflyCrossWalk_of_isGeodesic hp.of_append_left
  have heq₂ : q₂ = (butterflyCrossWalk sw sv).reverse := by
    rw [← q₂.reverse_reverse, eq_butterflyCrossWalk_of_isGeodesic hp.of_append_right.reverse]
  rw [heq₁, heq₂]; rfl

/-- **Unique diametral walk through a level-`0` midpoint**: whenever `1 ≤ r`, `v` is at level `0`,
and `u, w` at level `r` have opposite colors, there exists a unique geodesic walk in
`butterflyGraph r` from `u` to `w` passing through `v`. -/
theorem existsUnique_diametralWalkThroughU {r : ℕ} (hr : 1 ≤ r)
    {v u w : Fin (r + 1) × (Fin r → Bool)} (hv : v.1 = 0) (hu : u.1 = Fin.last r)
    (hw : w.1 = Fin.last r) (hcol : levelLastColor hr u.2 ≠ levelLastColor hr w.2) :
    ∃! p : (butterflyGraph r).Walk u w, p.IsGeodesic ∧ v ∈ p.support :=
  ⟨diametralWalkThroughU r v u w hv hu hw,
    ⟨isGeodesic_diametralWalkThroughU hr hv hu hw hcol,
      mem_support_diametralWalkThroughU_mid r v u w hv hu hw⟩,
    fun _ ⟨hp, hvm⟩ ↦ eq_diametralWalkThroughU_of_isGeodesic hv hu hw hp hvm⟩

/-- **Unique diametral walk through a level-`r` midpoint**: whenever `1 ≤ r`, `v` is at level `r`,
and `u, w` at level `0` have opposite colors, there exists a unique geodesic walk in
`butterflyGraph r` from `u` to `w` passing through `v`. -/
theorem existsUnique_diametralWalkThroughW {r : ℕ} (hr : 1 ≤ r)
    {v u w : Fin (r + 1) × (Fin r → Bool)} (hv : v.1 = Fin.last r) (hu : u.1 = 0)
    (hw : w.1 = 0) (hcol : levelZeroColor hr u.2 ≠ levelZeroColor hr w.2) :
    ∃! p : (butterflyGraph r).Walk u w, p.IsGeodesic ∧ v ∈ p.support :=
  ⟨diametralWalkThroughW r v u w hv hu hw,
    ⟨isGeodesic_diametralWalkThroughW hr hv hu hw hcol,
      mem_support_diametralWalkThroughW_mid r v u w hv hu hw⟩,
    fun _ ⟨hp, hvm⟩ ↦ eq_diametralWalkThroughW_of_isGeodesic hv hu hw hp hvm⟩

/-- Sharpness of the opposite-color condition for `diametralWalkThroughU`: when `1 ≤ r` and
`u, w` at level `r` share the same color, `diametralWalkThroughU` is not a geodesic. -/
theorem not_isGeodesic_diametralWalkThroughU_of_same_color {r : ℕ} (hr : 1 ≤ r)
    {v u w : Fin (r + 1) × (Fin r → Bool)} (hv : v.1 = 0) (hu : u.1 = Fin.last r)
    (hw : w.1 = Fin.last r) (hcol : levelLastColor hr u.2 = levelLastColor hr w.2) :
    ¬ (diametralWalkThroughU r v u w hv hu hw).IsGeodesic := by
  have hbit : u.2 ⟨0, hr⟩ = w.2 ⟨0, hr⟩ := by
    by_contra hne; exact (levelLastColor_ne_iff hr).mpr hne hcol
  rcases u with ⟨ju, su⟩; rcases w with ⟨jw, sw⟩
  dsimp at hu hw hbit; subst hu hw
  have hdist := dist_butterflyGraph_last_le_of_zero_bit_eq hr hbit
  intro hgeo; rw [Walk.isGeodesic_iff, length_diametralWalkThroughU] at hgeo; omega

/-- Sharpness of the opposite-color condition for `diametralWalkThroughW`: when `1 ≤ r` and
`u, w` at level `0` share the same color, `diametralWalkThroughW` is not a geodesic. -/
theorem not_isGeodesic_diametralWalkThroughW_of_same_color {r : ℕ} (hr : 1 ≤ r)
    {v u w : Fin (r + 1) × (Fin r → Bool)} (hv : v.1 = Fin.last r) (hu : u.1 = 0)
    (hw : w.1 = 0) (hcol : levelZeroColor hr u.2 = levelZeroColor hr w.2) :
    ¬ (diametralWalkThroughW r v u w hv hu hw).IsGeodesic := by
  have hbit : u.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ = w.2 ⟨r - 1, Nat.sub_lt hr one_pos⟩ := by
    by_contra hne; exact (levelZeroColor_ne_iff hr).mpr hne hcol
  rcases u with ⟨ju, su⟩; rcases w with ⟨jw, sw⟩
  dsimp at hu hw hbit; subst hu hw
  have hdist := dist_butterflyGraph_zero_le_of_last_bit_eq hr hbit
  intro hgeo; rw [Walk.isGeodesic_iff, length_diametralWalkThroughW] at hgeo; omega

end DiametralMidpoint

end Papers.arxiv_2210_12675
