module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Balister, Béla Bollobás, Robert Morris,
   Julian Sahasrabudhe, and Marius Tiba, "Erdős covering systems", arXiv:2211.01417v1
   (Acta Math. Hungar. 161 (2020), 540-549), https://arxiv.org/abs/2211.01417. Original paper
   copyright (c) 2020-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Data.Fintype.BigOperators

/-!
# Hyperplanes in Finite Product Boxes

Formalization of the geometric setting of Section 2 (and Section 3–4 hyperplane restriction and
intersection operations) from Balister, Bollobás, Morris, Sahasrabudhe, and Tiba,
*Erdős covering systems* (`arXiv:2211.01417v1`):

- Finite product boxes `Q = (i : Fin n) → S i` where each `S i` is a finite type with at least
  two elements (`2 ≤ Fintype.card (S i)`).
- Hyperplanes `Papers.«arxiv-2211.01417».BoxCover.Hyperplane S` modeled directly by coordinate
  specifications `coord : (i : Fin n) → Option (S i)` (`none` representing the full fiber
  `S i`, `some y` representing the singleton `{y}`), proved equivalent to product subsets
  `Y_1 × ⋯ × Y_n ⊆ Q` (`BoxCover.Hyperplane.toSet_injective`).
- Fixed-coordinate sets `fixedCoords`, parallelism (`Parallel`), restriction `A^U` (`restrict`),
  prefix restriction `A^{[k]}` (`prefixRestrict`), compatibility and hyperplane intersection
  (`Compatible`, `interRaw`), prefix-splitting equivalences via `prefixInit` / `prefixSnoc`, and
  unique-fiber characterization for hyperplanes active in round `k`.
- Covering (`CoversBox`), non-parallelism (`NoParallel`), and concrete positive and negative
  witnesses on `Fin 2 → Fin 2`.

## Main declarations

- `Papers.«arxiv-2211.01417».BoxCover.Hyperplane`, `Hyperplane.fiberSet`, `Hyperplane.toSet`,
  `Hyperplane.toFinset`, `Hyperplane.toSet_injective`
- `Hyperplane.fixedCoords`, `Hyperplane.Parallel`, `Hyperplane.univ`, `Hyperplane.restrict`,
  `Hyperplane.prefixCoords`, `Hyperplane.prefixRestrict`, `Hyperplane.Compatible`,
  `Hyperplane.interRaw`
- `BoxCover.PrefixBox`, `BoxCover.prefixSplitEquiv`, `BoxCover.projPrefix`,
  `Hyperplane.toPrefix`, `Hyperplane.existsUnique_snoc_mem_toPrefix_iff`
- `BoxCover.CoversBox`, `BoxCover.NoParallel`, `BoxCover.coversBox_finTwo_witness`,
  `BoxCover.noParallel_finTwo_witness`, `BoxCover.not_coversBox_finTwo_single`

## Source correspondence

- `main.tex` (`arXiv:2211.01417v1`, Section 2, lines 102–106;
  Section 3, lines 144–159; Section 4, lines 248–250, 276–285).
-/

@[expose] public section

namespace Papers.arxiv_2211_01417

namespace BoxCover

/-! ### 1. Hyperplanes in Finite Product Boxes -/

/-- A hyperplane in the product box `(i : Fin n) → S i`, where each coordinate `i` is either
free (`coord i = none`, representing `S i`) or fixed to a singleton (`coord i = some y`,
representing `{y}`). -/
@[ext]
structure Hyperplane {n : ℕ} (S : Fin n → Type*) where
  /-- Coordinate specification of the hyperplane: `none` for `S i`, `some y` for `{y}`. -/
  coord : (i : Fin n) → Option (S i)

namespace Hyperplane

section Basic

variable {n : ℕ} {S : Fin n → Type*}

instance instDecidableEq [∀ i, DecidableEq (S i)] : DecidableEq (Hyperplane S) :=
  fun A B ↦
    if h : A.coord = B.coord then isTrue (Hyperplane.ext h)
    else isFalse fun hAB ↦ h (congrArg Hyperplane.coord hAB)

instance instNonempty : Nonempty (Hyperplane S) := ⟨⟨fun _ ↦ none⟩⟩

/-- Equiv between `Hyperplane S` and `(i : Fin n) → Option (S i)`. -/
def equivPiOption : Hyperplane S ≃ ((i : Fin n) → Option (S i)) where
  toFun A := A.coord
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype [∀ i, Fintype (S i)] : Fintype (Hyperplane S) :=
  Fintype.ofEquiv ((i : Fin n) → Option (S i)) equivPiOption.symm

/-- The `i`-th factor `Y_i ⊆ S i` of a hyperplane `A = Y_1 × ⋯ × Y_n`. -/
def fiberSet (A : Hyperplane S) (i : Fin n) : Set (S i) :=
  Option.elim (A.coord i) Set.univ ({·})

/-- Definitional unfolding of `BoxCover.Hyperplane.fiberSet`. -/
lemma fiberSet_def (A : Hyperplane S) (i : Fin n) :
    A.fiberSet i = Option.elim (A.coord i) Set.univ ({·}) := rfl

lemma fiberSet_none {A : Hyperplane S} {i : Fin n} (h : A.coord i = none) :
    A.fiberSet i = Set.univ := by
  simp [fiberSet, h]

lemma fiberSet_some {A : Hyperplane S} {i : Fin n} {y : S i} (h : A.coord i = some y) :
    A.fiberSet i = {y} := by
  simp [fiberSet, h]

instance instMembership : Membership ((i : Fin n) → S i) (Hyperplane S) :=
  ⟨fun A x ↦ ∀ i : Fin n, ∀ y ∈ A.coord i, x i = y⟩

/-- Definitional characterization of point membership in a hyperplane. -/
lemma mem_def (A : Hyperplane S) (x : (i : Fin n) → S i) :
    (x ∈ A) = (∀ i : Fin n, ∀ y ∈ A.coord i, x i = y) := rfl

/-- Pointwise characterization of membership in a hyperplane. -/
@[simp, grind =]
lemma mem_iff (A : Hyperplane S) (x : (i : Fin n) → S i) :
    x ∈ A ↔ ∀ i : Fin n, ∀ y ∈ A.coord i, x i = y := Iff.rfl

/-- Membership in `A` is equivalent to every coordinate lying in `A.fiberSet i`. -/
lemma mem_iff_forall_mem_fiberSet (A : Hyperplane S) (x : (i : Fin n) → S i) :
    x ∈ A ↔ ∀ i : Fin n, x i ∈ A.fiberSet i := by
  refine ⟨fun h i ↦ ?_, fun h i y hy ↦ ?_⟩
  · cases hci : A.coord i with
    | none => simp [fiberSet, hci]
    | some y =>
      rw [fiberSet_some hci, Set.mem_singleton_iff]
      exact h i y hci
  · have hi := h i
    rw [fiberSet_some hy, Set.mem_singleton_iff] at hi
    exact hi

/-- The subset of `(i : Fin n) → S i` cut out by `A`. -/
def toSet (A : Hyperplane S) : Set ((i : Fin n) → S i) :=
  {x | x ∈ A}

/-- Definitional unfolding of `BoxCover.Hyperplane.toSet`. -/
lemma toSet_def (A : Hyperplane S) : A.toSet = {x | x ∈ A} := rfl

@[simp, grind =]
lemma mem_toSet_iff (A : Hyperplane S) (x : (i : Fin n) → S i) :
    x ∈ A.toSet ↔ x ∈ A := Iff.rfl

instance instDecidableMem [∀ i, DecidableEq (S i)] (A : Hyperplane S)
    (x : (i : Fin n) → S i) : Decidable (x ∈ A) :=
  let (i : Fin n) : Decidable (match A.coord i with | none => True | some y => x i = y) :=
    match A.coord i with
    | none => isTrue trivial
    | some y => inferInstanceAs (Decidable (x i = y))
  decidable_of_iff (∀ i : Fin n, match A.coord i with | none => True | some y => x i = y) (by
    constructor <;> intro h i
    · intro y hy
      have hi := h i
      rw [Option.mem_def] at hy
      rw [hy] at hi
      exact hi
    · cases hci : A.coord i with
      | none => trivial
      | some y => exact h i y hci)

/-- Finite subset of `(i : Fin n) → S i` cut out by `A`. -/
def toFinset [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (A : Hyperplane S) :
    Finset ((i : Fin n) → S i) :=
  Finset.univ.filter fun x ↦ x ∈ A

/-- Definitional unfolding of `BoxCover.Hyperplane.toFinset`. -/
lemma toFinset_def [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (A : Hyperplane S) :
    A.toFinset = Finset.univ.filter fun x ↦ x ∈ A := rfl

@[simp, grind =]
lemma mem_toFinset_iff [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (A : Hyperplane S)
    (x : (i : Fin n) → S i) : x ∈ A.toFinset ↔ x ∈ A := by
  simp [toFinset]

private lemma exists_mem_of_forall_nonempty [∀ i, Nonempty (S i)] (A : Hyperplane S) :
    ∃ x : (i : Fin n) → S i, x ∈ A := by
  refine ⟨fun i ↦ Option.elim (A.coord i) (Classical.arbitrary (S i)) id, fun i y hy ↦ ?_⟩
  rw [Option.mem_def] at hy
  simp [hy]

/-- When every factor `S i` has at least two elements, `A ↦ A.toSet` is injective: two hyperplanes
cut out the same subset of `Q` if and only if they have the same coordinate specification. -/
theorem toSet_injective [∀ i, Fintype (S i)] (hS : ∀ i, 2 ≤ Fintype.card (S i)) :
    Function.Injective (toSet (S := S)) := by
  classical
  have hneS : ∀ i, Nonempty (S i) := fun i ↦ Fintype.card_pos_iff.mp (by have := hS i; omega)
  intro A B hAB
  ext i
  by_contra hne
  have diff_pt : ∀ (C D : Hyperplane S) (y : S i), C.coord i = some y → D.coord i ≠ some y →
      ∃ x, x ∈ D ∧ x ∉ C := by
    rintro C D y hCy hDy
    have hcard : 1 < Fintype.card (S i) := by have := hS i; omega
    obtain ⟨z, hz⟩ : ∃ z : S i, z ≠ y := by
      by_contra hno; push Not at hno
      have hsub : Subsingleton (S i) := ⟨fun a b ↦ (hno a).trans (hno b).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    let base : (j : Fin n) → S j := fun j ↦
      Option.elim (D.coord j) (Classical.arbitrary (S j)) id
    cases hDci : D.coord i with
    | some w =>
      refine ⟨base, fun j u hu ↦ ?_, fun hx ↦ hDy ?_⟩
      · rw [Option.mem_def] at hu; simp [base, hu]
      · have h1 := hx i y hCy
        have h2 : base i = w := by simp [base, hDci]
        rw [hDci, (h1.symm.trans h2)]
    | none =>
      let x : (j : Fin n) → S j := Function.update base i z
      refine ⟨x, fun j u hu ↦ ?_, fun hx ↦ hz ?_⟩
      · by_cases hji : j = i
        · subst hji; rw [Option.mem_def, hDci] at hu; cases hu
        · rw [Option.mem_def] at hu; simp [x, base, Function.update_of_ne hji, hu]
      · simpa [x] using hx i y hCy
  cases hAi : A.coord i with
  | none =>
    cases hBi : B.coord i with
    | none => exact hne (by simp [hAi, hBi])
    | some yB =>
      obtain ⟨x, hxA, hxB⟩ := diff_pt B A yB hBi (by simp [hAi])
      have : x ∈ B.toSet := by rw [← hAB]; exact hxA
      exact hxB this
  | some yA =>
    have hBi : B.coord i ≠ some yA := fun h ↦ hne (by simp [hAi, h])
    obtain ⟨x, hxB, hxA⟩ := diff_pt A B yA hAi hBi
    have : x ∈ A.toSet := by rw [hAB]; exact hxB
    exact hxA this

end Basic

/-! ### 2. Fixed Coordinates, Parallelism, Restrictions, and Intersections -/

section Operations

variable {n : ℕ} {S : Fin n → Type*}

/-- The set `F(A) = { i : Y_i ≠ S_i }` of fixed coordinates of `A`. -/
def fixedCoords (A : Hyperplane S) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (A.coord i).isSome

/-- Definitional unfolding of `BoxCover.Hyperplane.fixedCoords`. -/
lemma fixedCoords_def (A : Hyperplane S) :
    A.fixedCoords = Finset.univ.filter fun i ↦ (A.coord i).isSome := rfl

@[simp, grind =]
lemma mem_fixedCoords_iff {A : Hyperplane S} {i : Fin n} :
    i ∈ A.fixedCoords ↔ (A.coord i).isSome := by
  simp [fixedCoords]

/-- When `2 ≤ Fintype.card (S i)`, `i ∈ A.fixedCoords` holds iff `A.fiberSet i ≠ Set.univ`. -/
lemma mem_fixedCoords_iff_fiberSet_ne_univ [∀ i, Fintype (S i)]
    (hS : ∀ i, 2 ≤ Fintype.card (S i)) {A : Hyperplane S} {i : Fin n} :
    i ∈ A.fixedCoords ↔ A.fiberSet i ≠ Set.univ := by
  rw [mem_fixedCoords_iff]
  cases hci : A.coord i with
  | none => simp [fiberSet, hci]
  | some y =>
    simp only [Option.isSome_some, fiberSet_some hci, ne_eq, true_iff]
    intro huniv
    have hsub : Subsingleton (S i) := ⟨fun a b ↦ by
      have ha : a ∈ ({y} : Set (S i)) := huniv.symm ▸ Set.mem_univ a
      have hb : b ∈ ({y} : Set (S i)) := huniv.symm ▸ Set.mem_univ b
      rw [Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    have := hS i
    omega

/-- Two hyperplanes `A` and `B` are parallel if they have the same set of fixed coordinates. -/
def Parallel (A B : Hyperplane S) : Prop :=
  A.fixedCoords = B.fixedCoords

/-- Definitional unfolding of `BoxCover.Hyperplane.Parallel`. -/
lemma parallel_def (A B : Hyperplane S) : A.Parallel B = (A.fixedCoords = B.fixedCoords) := rfl

@[simp, grind =]
lemma parallel_iff (A B : Hyperplane S) : A.Parallel B ↔ A.fixedCoords = B.fixedCoords := Iff.rfl

theorem parallel_refl (A : Hyperplane S) : A.Parallel A := rfl

theorem parallel_symm {A B : Hyperplane S} (h : A.Parallel B) : B.Parallel A := h.symm

theorem parallel_trans {A B C : Hyperplane S} (h₁ : A.Parallel B) (h₂ : B.Parallel C) :
    A.Parallel C := h₁.trans h₂

/-- The universal hyperplane `Q = S_1 × ⋯ × S_n` with no fixed coordinates (`F(Q) = ∅`). -/
def univ (S : Fin n → Type*) : Hyperplane S where
  coord _ := none

@[simp, grind =]
lemma univ_coord (i : Fin n) : (univ S).coord i = none := rfl

lemma mem_univ (x : (i : Fin n) → S i) : x ∈ univ S := fun _ _ h ↦ by cases h

@[simp, grind =]
lemma fixedCoords_univ : (univ S).fixedCoords = ∅ := by
  ext i; simp

/-- The hyperplane `A^U` obtained from `A` by keeping fixed coordinates in `U` and freeing all
other coordinates (`Y_i^U = Y_i` if `i ∈ U`, else `S_i`). -/
def restrict (A : Hyperplane S) (U : Finset (Fin n)) : Hyperplane S where
  coord i := by classical exact if i ∈ U then A.coord i else none

/-- Definitional unfolding of `BoxCover.Hyperplane.restrict`. -/
lemma restrict_def (A : Hyperplane S) (U : Finset (Fin n)) :
    A.restrict U = ⟨fun i ↦ by classical exact if i ∈ U then A.coord i else none⟩ := rfl

@[simp, grind =]
lemma restrict_coord (A : Hyperplane S) (U : Finset (Fin n)) (i : Fin n) :
    (A.restrict U).coord i = by classical exact if i ∈ U then A.coord i else none := rfl

lemma mem_restrict_iff (A : Hyperplane S) (U : Finset (Fin n)) (x : (i : Fin n) → S i) :
    x ∈ A.restrict U ↔ ∀ i ∈ U, ∀ y ∈ A.coord i, x i = y := by
  classical
  simp only [mem_iff, restrict_coord]
  constructor
  · intro h i hi y hy
    exact h i y (by simp [hi, hy])
  · intro h i y hy
    split_ifs at hy with hi
    · exact h i hi y hy
    · cases hy

lemma mem_restrict_of_mem {A : Hyperplane S} {U : Finset (Fin n)} {x : (i : Fin n) → S i}
    (hx : x ∈ A) : x ∈ A.restrict U :=
  (mem_restrict_iff A U x).mpr fun i _ y hy ↦ hx i y hy

@[simp, grind =]
lemma fixedCoords_restrict (A : Hyperplane S) (U : Finset (Fin n)) :
    (A.restrict U).fixedCoords = A.fixedCoords ∩ U := by
  classical
  ext i
  simp only [mem_fixedCoords_iff, restrict_coord, Finset.mem_inter]
  split_ifs with hi
  · simp [hi]
  · simp [hi]

lemma restrict_restrict (A : Hyperplane S) (U W : Finset (Fin n)) :
    (A.restrict U).restrict W = A.restrict (U ∩ W) := by
  classical
  ext i
  simp only [restrict_coord, Finset.mem_inter]
  split_ifs with h1 h2 <;> simp_all

@[simp]
lemma restrict_univ (A : Hyperplane S) : A.restrict Finset.univ = A := by
  classical
  ext i; simp

@[simp]
lemma restrict_empty (A : Hyperplane S) : A.restrict ∅ = univ S := by
  classical
  ext i; simp

lemma restrict_eq_self_of_subset {A : Hyperplane S} {U : Finset (Fin n)}
    (h : A.fixedCoords ⊆ U) : A.restrict U = A := by
  classical
  ext i
  rw [restrict_coord]
  split_ifs with hi
  · rfl
  · cases hci : A.coord i with
    | none => simp
    | some y =>
      have him : i ∈ A.fixedCoords := mem_fixedCoords_iff.mpr (by simp [hci])
      exact absurd (h him) hi

/-- The coordinate prefix `{i : Fin n | i.1 < k}`. -/
def prefixCoords (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 < k

/-- Definitional unfolding of `BoxCover.Hyperplane.prefixCoords`. -/
lemma prefixCoords_def (n k : ℕ) :
    prefixCoords n k = Finset.univ.filter fun i : Fin n ↦ i.1 < k := rfl

@[simp, grind =]
lemma mem_prefixCoords_iff {n k : ℕ} {i : Fin n} :
    i ∈ prefixCoords n k ↔ i.1 < k := by
  simp [prefixCoords]

@[simp, grind =]
lemma prefixCoords_zero (n : ℕ) : prefixCoords n 0 = ∅ := by
  ext i; simp

lemma prefixCoords_of_le {n k : ℕ} (hk : n ≤ k) : prefixCoords n k = Finset.univ := by
  ext i; simp; omega

lemma prefixCoords_succ {n k : ℕ} (hk : k < n) :
    prefixCoords n (k + 1) = insert ⟨k, hk⟩ (prefixCoords n k) := by
  ext i
  simp only [mem_prefixCoords_iff, Finset.mem_insert, Fin.ext_iff]
  omega

lemma prefixCoords_mono {n : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    prefixCoords n k₁ ⊆ prefixCoords n k₂ := fun _ hi ↦ by
  simp only [mem_prefixCoords_iff] at hi ⊢; omega

/-- Restriction `A^{[k]}` to the first `k` coordinates `{i : Fin n | i.1 < k}`. -/
def prefixRestrict (A : Hyperplane S) (k : ℕ) : Hyperplane S :=
  A.restrict (prefixCoords n k)

/-- Definitional unfolding of `BoxCover.Hyperplane.prefixRestrict`. -/
lemma prefixRestrict_def (A : Hyperplane S) (k : ℕ) :
    A.prefixRestrict k = A.restrict (prefixCoords n k) := rfl

@[simp, grind =]
lemma fixedCoords_prefixRestrict (A : Hyperplane S) (k : ℕ) :
    (A.prefixRestrict k).fixedCoords = A.fixedCoords ∩ prefixCoords n k :=
  fixedCoords_restrict A (prefixCoords n k)

lemma prefixRestrict_prefixRestrict (A : Hyperplane S) (k₁ k₂ : ℕ) :
    (A.prefixRestrict k₁).prefixRestrict k₂ = A.prefixRestrict (min k₁ k₂) := by
  rw [prefixRestrict_def, prefixRestrict_def, restrict_restrict, prefixRestrict_def]
  congr 1
  ext i
  simp

lemma prefixRestrict_eq_self_of_subset {A : Hyperplane S} {k : ℕ}
    (h : A.fixedCoords ⊆ prefixCoords n k) : A.prefixRestrict k = A :=
  restrict_eq_self_of_subset h

/-- Two hyperplanes are compatible if they never assign distinct values to the same coordinate. -/
def Compatible (A B : Hyperplane S) : Prop :=
  ∀ i : Fin n, ∀ y₁ y₂ : S i, A.coord i = some y₁ → B.coord i = some y₂ → y₁ = y₂

/-- Definitional unfolding of `BoxCover.Hyperplane.Compatible`. -/
lemma compatible_def (A B : Hyperplane S) :
    A.Compatible B =
      (∀ i : Fin n, ∀ y₁ y₂ : S i, A.coord i = some y₁ → B.coord i = some y₂ → y₁ = y₂) :=
  rfl

lemma compatible_iff_not_disjoint [∀ i, Nonempty (S i)] (A B : Hyperplane S) :
    A.Compatible B ↔ (A.toSet ∩ B.toSet).Nonempty := by
  constructor
  · intro h
    let x : (i : Fin n) → S i := fun i ↦
      match A.coord i, B.coord i with
      | some y₁, _ => y₁
      | none, some y₂ => y₂
      | none, none => Classical.arbitrary (S i)
    refine ⟨x, fun i y₁ hy₁ ↦ ?_, fun i y₂ hy₂ ↦ ?_⟩
    · rw [Option.mem_def] at hy₁; dsimp [x]; rw [hy₁]
    · rw [Option.mem_def] at hy₂; dsimp [x]
      cases hAi : A.coord i with
      | none => rw [hAi] at *; simp [hy₂]
      | some y₁ => exact h i y₁ y₂ hAi hy₂
  · rintro ⟨x, hxA, hxB⟩ i y₁ y₂ hy₁ hy₂
    exact (hxA i y₁ hy₁).symm.trans (hxB i y₂ hy₂)

/-- Coordinatewise merge of two hyperplanes (`A.coord i <|> B.coord i`). When `A` and `B` are
compatible, `A.interRaw B` represents their set-theoretic intersection `A ∩ B`. -/
def interRaw (A B : Hyperplane S) : Hyperplane S where
  coord i := A.coord i <|> B.coord i

/-- Definitional unfolding of `BoxCover.Hyperplane.interRaw`. -/
lemma interRaw_def (A B : Hyperplane S) :
    A.interRaw B = ⟨fun i ↦ A.coord i <|> B.coord i⟩ := rfl

@[simp, grind =]
lemma interRaw_coord (A B : Hyperplane S) (i : Fin n) :
    (A.interRaw B).coord i = (A.coord i <|> B.coord i) := rfl

@[simp, grind =]
lemma fixedCoords_interRaw (A B : Hyperplane S) :
    (A.interRaw B).fixedCoords = A.fixedCoords ∪ B.fixedCoords := by
  ext i
  simp only [mem_fixedCoords_iff, interRaw_coord, Finset.mem_union]
  cases A.coord i <;> cases B.coord i <;> simp

lemma mem_interRaw_iff_of_compatible {A B : Hyperplane S} (h : A.Compatible B)
    (x : (i : Fin n) → S i) : x ∈ A.interRaw B ↔ x ∈ A ∧ x ∈ B := by
  constructor
  · intro hx
    refine ⟨fun i y hy ↦ ?_, fun i y hy ↦ ?_⟩
    · rw [Option.mem_def] at hy
      exact hx i y (by simp [hy])
    · rw [Option.mem_def] at hy
      cases hAi : A.coord i with
      | none => exact hx i y (by simp [hAi, hy])
      | some y₁ =>
        have heq := h i y₁ y hAi hy
        exact (hx i y₁ (by simp [hAi])).trans heq
  · rintro ⟨hxA, hxB⟩ i y hy
    rw [Option.mem_def, interRaw_coord] at hy
    cases hAi : A.coord i with
    | none =>
      rw [hAi] at hy
      have hBy : B.coord i = some y := by simpa using hy
      exact hxB i y hBy
    | some y₁ =>
      rw [hAi] at hy
      have hy₁ : y₁ = y := by simpa using hy
      subst hy₁
      exact hxA i y₁ hAi

end Operations

end Hyperplane

/-! ### 3. Prefix Product Boxes, Projections, and Splitting Equivalences -/

section PrefixSplit

variable {n : ℕ} (S : Fin n → Type*)

/-- The `k`-dimensional prefix product box `Q_k = S_1 × ⋯ × S_k` (`0 ≤ k ≤ n`). -/
abbrev PrefixBox (k : ℕ) (hk : k ≤ n) : Type _ :=
  (i : Fin k) → S (Fin.castLE hk i)

/-- Projection `Q → Q_k` onto the first `k` coordinates. -/
def projPrefix {S : Fin n → Type*} (k : ℕ) (hk : k ≤ n) (x : (i : Fin n) → S i) :
    PrefixBox S k hk :=
  fun i ↦ x (Fin.castLE hk i)

/-- Definitional unfolding of `BoxCover.projPrefix`. -/
lemma projPrefix_def {S : Fin n → Type*} (k : ℕ) (hk : k ≤ n) (x : (i : Fin n) → S i) :
    projPrefix k hk x = fun i ↦ x (Fin.castLE hk i) := rfl

@[simp, grind =]
lemma projPrefix_apply {S : Fin n → Type*} (k : ℕ) (hk : k ≤ n) (x : (i : Fin n) → S i)
    (i : Fin k) : projPrefix k hk x i = x (Fin.castLE hk i) := rfl

/-- Step projection `Q_{k+1} → Q_k` dropping the last coordinate. -/
def prefixInit {S : Fin n → Type*} {k : ℕ} (hk : k < n) (x : PrefixBox S (k + 1) hk) :
    PrefixBox S k (Nat.le_of_lt hk) :=
  fun i ↦ x (Fin.castSucc i)

@[simp, grind =]
lemma prefixInit_apply {S : Fin n → Type*} {k : ℕ} (hk : k < n) (x : PrefixBox S (k + 1) hk)
    (i : Fin k) : prefixInit hk x i = x (Fin.castSucc i) := rfl

/-- Extension of `x : Q_k` by `y : S_k` to `Q_{k+1}`. -/
def prefixSnoc {S : Fin n → Type*} {k : ℕ} (hk : k < n)
    (x : PrefixBox S k (Nat.le_of_lt hk)) (y : S ⟨k, hk⟩) : PrefixBox S (k + 1) hk :=
  fun i ↦
    if h : i.1 < k then
      cast (congrArg S (Fin.ext rfl)) (x ⟨i.1, h⟩)
    else
      cast (congrArg S (Fin.ext (by have := i.2; change k = i.1; omega))) y

@[simp, grind =]
lemma prefixSnoc_castSucc {S : Fin n → Type*} {k : ℕ} (hk : k < n)
    (x : PrefixBox S k (Nat.le_of_lt hk)) (y : S ⟨k, hk⟩) (i : Fin k) :
    prefixSnoc hk x y (Fin.castSucc i) = x i := by
  simp [prefixSnoc, i.2]

@[simp, grind =]
lemma prefixSnoc_last {S : Fin n → Type*} {k : ℕ} (hk : k < n)
    (x : PrefixBox S k (Nat.le_of_lt hk)) (y : S ⟨k, hk⟩) :
    prefixSnoc hk x y (Fin.last k) = y := by
  simp [prefixSnoc]

@[simp, grind =]
lemma prefixInit_prefixSnoc {S : Fin n → Type*} {k : ℕ} (hk : k < n)
    (x : PrefixBox S k (Nat.le_of_lt hk)) (y : S ⟨k, hk⟩) :
    prefixInit hk (prefixSnoc hk x y) = x := by
  ext i; simp

@[simp]
lemma prefixSnoc_prefixInit_last {S : Fin n → Type*} {k : ℕ} (hk : k < n)
    (x : PrefixBox S (k + 1) hk) :
    prefixSnoc hk (prefixInit hk x) (x (Fin.last k)) = x := by
  ext i
  by_cases hi : i.1 < k
  · have hcs : Fin.castSucc ⟨i.1, hi⟩ = i := Fin.ext rfl
    rw [← hcs, prefixSnoc_castSucc, prefixInit_apply]
  · have hlast : i = Fin.last k := Fin.ext (by have := i.2; change i.1 = k; omega)
    subst hlast
    exact prefixSnoc_last hk _ _

@[simp]
lemma prefixInit_projPrefix {S : Fin n → Type*} {k : ℕ} (hk : k < n)
    (x : (i : Fin n) → S i) :
    prefixInit hk (projPrefix (k + 1) hk x) = projPrefix k (Nat.le_of_lt hk) x := by
  ext i; rfl

lemma projPrefix_succ_eq_snoc {S : Fin n → Type*} {k : ℕ} (hk : k < n)
    (x : (i : Fin n) → S i) :
    projPrefix (k + 1) hk x = prefixSnoc hk (projPrefix k (Nat.le_of_lt hk) x) (x ⟨k, hk⟩) := by
  rw [← prefixInit_projPrefix hk x]
  exact (prefixSnoc_prefixInit_last hk (projPrefix (k + 1) hk x)).symm

/-- Equivalence `Q_{k+1} ≃ Q_k × S_k`. -/
def prefixSplitEquiv {k : ℕ} (hk : k < n) :
    PrefixBox S (k + 1) hk ≃ PrefixBox S k (Nat.le_of_lt hk) × S ⟨k, hk⟩ where
  toFun x := (prefixInit hk x, x (Fin.last k))
  invFun p := prefixSnoc hk p.1 p.2
  left_inv x := prefixSnoc_prefixInit_last hk x
  right_inv p := Prod.ext (prefixInit_prefixSnoc hk p.1 p.2) (prefixSnoc_last hk p.1 p.2)

@[simp, grind =]
lemma prefixSplitEquiv_apply {k : ℕ} (hk : k < n) (x : PrefixBox S (k + 1) hk) :
    prefixSplitEquiv S hk x = (prefixInit hk x, x (Fin.last k)) := rfl

@[simp, grind =]
lemma prefixSplitEquiv_symm_apply {k : ℕ} (hk : k < n)
    (p : PrefixBox S k (Nat.le_of_lt hk) × S ⟨k, hk⟩) :
    (prefixSplitEquiv S hk).symm p = prefixSnoc hk p.1 p.2 := rfl

/-- Equivalence `PrefixBox S n le_rfl ≃ ((i : Fin n) → S i)`. -/
def prefixFullEquiv : PrefixBox S n le_rfl ≃ ((i : Fin n) → S i) where
  toFun x i := x i
  invFun x i := x i
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma prefixFullEquiv_apply (x : PrefixBox S n le_rfl) (i : Fin n) :
    prefixFullEquiv S x i = x i := rfl

@[simp, grind =]
lemma prefixFullEquiv_symm_apply (x : (i : Fin n) → S i) :
    (prefixFullEquiv S).symm x = projPrefix n le_rfl x := rfl

private lemma cast_apply {n : ℕ} {S : Fin n → Type*} (f : (i : Fin n) → S i)
    {i j : Fin n} (h : i = j) : cast (congrArg S h) (f i) = f j := by
  subst h; rfl

private lemma cast_apply_sub {n k : ℕ} {S : Fin n → Type*}
    (g : (j : Fin (n - k)) → S ⟨k + j.1, by omega⟩) {i j : Fin (n - k)}
    (h : i = j) (hfin : (⟨k + i.1, by omega⟩ : Fin n) = ⟨k + j.1, by omega⟩) :
    cast (congrArg S hfin) (g i) = g j := by
  subst h; rfl

/-- Equivalence splitting `Q = (i : Fin n) → S i` into `Q_k × ((j : Fin (n - k)) → S (k + j))`. -/
def prefixTailEquiv (k : ℕ) (hk : k ≤ n) :
    ((i : Fin n) → S i) ≃
      PrefixBox S k hk × ((j : Fin (n - k)) → S ⟨k + j.1, by omega⟩) where
  toFun x := (projPrefix k hk x, fun j ↦ x ⟨k + j.1, by omega⟩)
  invFun p i :=
    if hi : i.1 < k then
      cast (congrArg S (Fin.ext rfl)) (p.1 ⟨i.1, hi⟩)
    else
      cast (congrArg S (Fin.ext (by have hi2 := i.2; change k + (i.1 - k) = i.1; omega)))
        (p.2 ⟨i.1 - k, by omega⟩)
  left_inv x := by
    ext i
    by_cases hi : i.1 < k
    · simp [hi, projPrefix]
    · simp only [hi, ↓reduceDIte]
      exact cast_apply x (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext i
    · simp [projPrefix, i.2]
    · simp only [show ¬ k + i.1 < k by omega, ↓reduceDIte]
      have hid : (⟨k + i.1 - k, by omega⟩ : Fin (n - k)) = i := Fin.ext (by dsimp; omega)
      exact cast_apply_sub p.2 hid (Fin.ext (by dsimp; omega))

lemma card_prefixBox [∀ i, Fintype (S i)] (k : ℕ) (hk : k ≤ n) :
    Fintype.card (PrefixBox S k hk) = ∏ i : Fin k, Fintype.card (S (Fin.castLE hk i)) :=
  Fintype.card_pi

lemma card_tail_factor [∀ i, Fintype (S i)] (k : ℕ) (hk : k ≤ n) :
    (∏ j : Fin (n - k), Fintype.card (S ⟨k + j.1, by omega⟩)) =
      ∏ i ∈ (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1), Fintype.card (S i) := by
  refine Finset.prod_bij (fun j _ ↦ (⟨k + j.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro j _; simp
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp at hv
      omega)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro j _; rfl

/-- A set `X ⊆ Q` is `Q_k`-measurable if membership in `X` depends only on `projPrefix k hk x`. -/
def IsPrefixMeasurable {S : Fin n → Type*} (k : ℕ) (hk : k ≤ n)
    (X : Set ((i : Fin n) → S i)) : Prop :=
  ∀ x y : (i : Fin n) → S i, projPrefix k hk x = projPrefix k hk y → (x ∈ X ↔ y ∈ X)

/-- Projection of a hyperplane `A` onto `PrefixBox S k hk`. -/
def Hyperplane.toPrefix {S : Fin n → Type*} (A : Hyperplane S) (k : ℕ) (hk : k ≤ n) :
    Hyperplane (fun i : Fin k ↦ S (Fin.castLE hk i)) where
  coord i := A.coord (Fin.castLE hk i)

@[simp, grind =]
lemma Hyperplane.toPrefix_coord {S : Fin n → Type*} (A : Hyperplane S) (k : ℕ) (hk : k ≤ n)
    (i : Fin k) : (A.toPrefix k hk).coord i = A.coord (Fin.castLE hk i) := rfl

lemma Hyperplane.mem_toPrefix_iff_of_subset {S : Fin n → Type*} {A : Hyperplane S} {k : ℕ}
    (hk : k ≤ n) (hsub : A.fixedCoords ⊆ Hyperplane.prefixCoords n k)
    (x : (i : Fin n) → S i) :
    projPrefix k hk x ∈ A.toPrefix k hk ↔ x ∈ A := by
  constructor
  · intro h i y hy
    have him : i ∈ A.fixedCoords :=
      Hyperplane.mem_fixedCoords_iff.mpr (by simp [Option.mem_def.mp hy])
    have hik : i.1 < k := (Hyperplane.mem_prefixCoords_iff).mp (hsub him)
    exact h ⟨i.1, hik⟩ y hy
  · intro h i y hy
    exact h (Fin.castLE hk i) y hy

lemma Hyperplane.isPrefixMeasurable_of_subset {S : Fin n → Type*} {A : Hyperplane S} {k : ℕ}
    (hk : k ≤ n) (hsub : A.fixedCoords ⊆ Hyperplane.prefixCoords n k) :
    IsPrefixMeasurable k hk A.toSet := by
  intro x y hxy
  rw [Hyperplane.mem_toSet_iff, Hyperplane.mem_toSet_iff,
    ← Hyperplane.mem_toPrefix_iff_of_subset hk hsub x,
    ← Hyperplane.mem_toPrefix_iff_of_subset hk hsub y, hxy]

/-- Fiber membership equivalence (line 280 of `main.tex`): for a hyperplane `A` with
`k ∈ F(A)`, a point `x : Q_k` admits a fiber witness `y : S_k` with
`(x, y) ∈ A^{[k+1]}` if and only if `x ∈ A^{[k]}`, and that `y` is unique. -/
theorem Hyperplane.existsUnique_snoc_mem_toPrefix_iff {S : Fin n → Type*} {A : Hyperplane S}
    {k : ℕ} (hk : k < n) (hmem : ⟨k, hk⟩ ∈ A.fixedCoords)
    (x : PrefixBox S k (Nat.le_of_lt hk)) :
    (∃ y : S ⟨k, hk⟩, prefixSnoc hk x y ∈ A.toPrefix (k + 1) hk) ↔
      x ∈ (A.prefixRestrict k).toPrefix k (Nat.le_of_lt hk) := by
  rw [Hyperplane.mem_fixedCoords_iff] at hmem
  cases hck : A.coord ⟨k, hk⟩ with
  | none => simp [hck] at hmem
  | some y₀ =>
    constructor
    · rintro ⟨y, hy⟩ i z hz
      rw [Hyperplane.toPrefix_coord, Hyperplane.prefixRestrict_def,
        Hyperplane.restrict_coord] at hz
      have hi : i.1 < k := i.2
      have hin : Fin.castLE (Nat.le_of_lt hk) i ∈ Hyperplane.prefixCoords n k := by
        simp [hi]
      rw [ite_eq_left hin] at hz
      have hsn := hy (Fin.castSucc i) z hz
      simpa using hsn
    · intro hx
      refine ⟨y₀, fun i z hz ↦ ?_⟩
      by_cases hi : i.1 < k
      · have hstep := hx ⟨i.1, hi⟩ z (by
          rw [Hyperplane.toPrefix_coord, Hyperplane.prefixRestrict_def,
            Hyperplane.restrict_coord]
          have hin : Fin.castLE (Nat.le_of_lt hk) ⟨i.1, hi⟩ ∈ Hyperplane.prefixCoords n k := by
            simp [hi]
          rw [ite_eq_left hin]
          exact hz)
        dsimp [prefixSnoc]
        rw [dite_eq_left hi]
        exact hstep
      · have hlast : i = Fin.last k := Fin.ext (by have := i.2; change i.1 = k; omega)
        subst hlast
        rw [prefixSnoc_last]
        rw [Hyperplane.toPrefix_coord] at hz
        change A.coord ⟨k, hk⟩ = some z at hz
        rw [hck] at hz
        exact Option.some.inj hz

/-- Uniqueness of the fiber witness `y : S_k` when `⟨k, hk⟩ ∈ A.fixedCoords`. -/
theorem Hyperplane.unique_snoc_mem_toPrefix {S : Fin n → Type*} {A : Hyperplane S}
    {k : ℕ} (hk : k < n) (hmem : ⟨k, hk⟩ ∈ A.fixedCoords)
    (x : PrefixBox S k (Nat.le_of_lt hk)) {y₁ y₂ : S ⟨k, hk⟩}
    (hy₁ : prefixSnoc hk x y₁ ∈ A.toPrefix (k + 1) hk)
    (hy₂ : prefixSnoc hk x y₂ ∈ A.toPrefix (k + 1) hk) : y₁ = y₂ := by
  rw [Hyperplane.mem_fixedCoords_iff] at hmem
  cases hck : A.coord ⟨k, hk⟩ with
  | none => simp [hck] at hmem
  | some y₀ =>
    have h1 : y₁ = y₀ := by
      have := hy₁ (Fin.last k) y₀ (by rw [Hyperplane.toPrefix_coord]; exact hck)
      simpa using this
    have h2 : y₂ = y₀ := by
      have := hy₂ (Fin.last k) y₀ (by rw [Hyperplane.toPrefix_coord]; exact hck)
      simpa using this
    exact h1.trans h2.symm

end PrefixSplit

/-! ### 4. Covering Predicates, Non-Parallelism, and Concrete Witnesses -/

section Covering

variable {n : ℕ} {S : Fin n → Type*}

/-- A finite collection `𝒜` of hyperplanes covers the product box `(i : Fin n) → S i` if every
point belongs to at least one hyperplane in `𝒜`. -/
def CoversBox (𝒜 : Finset (Hyperplane S)) : Prop :=
  ∀ x : (i : Fin n) → S i, ∃ A ∈ 𝒜, x ∈ A

/-- Definitional unfolding of `BoxCover.CoversBox`. -/
lemma coversBox_def (𝒜 : Finset (Hyperplane S)) :
    CoversBox 𝒜 = ∀ x : (i : Fin n) → S i, ∃ A ∈ 𝒜, x ∈ A := rfl

@[simp, grind =]
lemma coversBox_iff (𝒜 : Finset (Hyperplane S)) :
    CoversBox 𝒜 ↔ ∀ x : (i : Fin n) → S i, ∃ A ∈ 𝒜, x ∈ A := Iff.rfl

lemma coversBox_iff_iUnion_eq_univ (𝒜 : Finset (Hyperplane S)) :
    CoversBox 𝒜 ↔ (⋃ A ∈ 𝒜, A.toSet) = Set.univ := by
  simp [CoversBox, Set.eq_univ_iff_forall]

/-- A collection `𝒜` of hyperplanes contains no two distinct parallel hyperplanes. -/
def NoParallel (𝒜 : Finset (Hyperplane S)) : Prop :=
  ∀ A₁ ∈ 𝒜, ∀ A₂ ∈ 𝒜, A₁ ≠ A₂ → ¬ A₁.Parallel A₂

/-- Definitional unfolding of `BoxCover.NoParallel`. -/
lemma noParallel_def (𝒜 : Finset (Hyperplane S)) :
    NoParallel 𝒜 = ∀ A₁ ∈ 𝒜, ∀ A₂ ∈ 𝒜, A₁ ≠ A₂ → ¬ A₁.Parallel A₂ := rfl

lemma noParallel_iff_injOn_fixedCoords (𝒜 : Finset (Hyperplane S)) :
    NoParallel 𝒜 ↔ Set.InjOn Hyperplane.fixedCoords (𝒜 : Set (Hyperplane S)) := by
  constructor
  · intro h A₁ h₁ A₂ h₂ hfeq
    by_contra hne
    exact h A₁ h₁ A₂ h₂ hne hfeq
  · intro h A₁ h₁ A₂ h₂ hne hpar
    exact hne (h h₁ h₂ hpar)

/-- Hyperplane `{x₀ = 0}` in `Fin 2 → Fin 2`. -/
def hpFinTwoA : Hyperplane (fun _ : Fin 2 ↦ Fin 2) :=
  ⟨fun i ↦ if i = 0 then some 0 else none⟩

/-- Coordinate `1` is not fixed in `hpFinTwoA`. -/
lemma notMem_fixedCoords_hpFinTwoA_one : (1 : Fin 2) ∉ hpFinTwoA.fixedCoords := by
  decide

/-- Hyperplane `{x₁ = 0}` in `Fin 2 → Fin 2`. -/
def hpFinTwoB : Hyperplane (fun _ : Fin 2 ↦ Fin 2) :=
  ⟨fun i ↦ if i = 1 then some 0 else none⟩

/-- Hyperplane `{(1, 1)}` in `Fin 2 → Fin 2`. -/
def hpFinTwoC : Hyperplane (fun _ : Fin 2 ↦ Fin 2) :=
  ⟨fun _ ↦ some 1⟩

/-- Concrete positive witness: three pairwise non-parallel hyperplanes cover `Fin 2 → Fin 2`
(`{x₀ = 0}`, `{x₁ = 0}`, and `{(1, 1)}`). -/
def finTwoWitnessSet : Finset (Hyperplane (fun _ : Fin 2 ↦ Fin 2)) :=
  { hpFinTwoA, hpFinTwoB, hpFinTwoC }

theorem coversBox_finTwo_witness : CoversBox finTwoWitnessSet := by
  intro x
  by_cases h0 : x 0 = 0
  · refine ⟨hpFinTwoA, by simp [finTwoWitnessSet], fun i y hy ↦ ?_⟩
    rw [Option.mem_def] at hy
    by_cases hi : i = 0
    · subst hi; simp only [hpFinTwoA, ↓reduceIte, Option.some.injEq] at hy; exact h0.trans hy
    · simp [hpFinTwoA, hi] at hy
  · by_cases h1 : x 1 = 0
    · refine ⟨hpFinTwoB, by simp [finTwoWitnessSet], fun i y hy ↦ ?_⟩
      rw [Option.mem_def] at hy
      by_cases hi : i = 1
      · subst hi; simp only [hpFinTwoB, ↓reduceIte, Option.some.injEq] at hy; exact h1.trans hy
      · simp [hpFinTwoB, hi] at hy
    · refine ⟨hpFinTwoC, by simp [finTwoWitnessSet], fun i y hy ↦ ?_⟩
      rw [Option.mem_def] at hy
      simp only [hpFinTwoC, Option.some.injEq] at hy
      have hxi : x i = 1 := by
        by_cases hi : i = 0
        · subst hi
          exact Fin.ext (by
            have hlt := (x 0).2
            have hne0 : (x 0).1 ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
            omega)
        · have hi1 : i = 1 := Fin.ext (by
            have hlt := i.2
            have hne0 : i.1 ≠ 0 := fun hv ↦ hi (Fin.ext hv)
            omega)
          subst hi1
          exact Fin.ext (by
            have hlt := (x 1).2
            have hne0 : (x 1).1 ≠ 0 := fun hv ↦ h1 (Fin.ext hv)
            omega)
      exact hxi.trans hy

theorem noParallel_finTwo_witness : NoParallel finTwoWitnessSet := by
  intro A₁ h₁ A₂ h₂ hne hpar
  simp only [finTwoWitnessSet, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
  · exact hne rfl
  · exact absurd (congrArg (fun s ↦ (0 : Fin 2) ∈ s) hpar) (by decide)
  · exact absurd (congrArg (fun s ↦ (1 : Fin 2) ∈ s) hpar) (by decide)
  · exact absurd (congrArg (fun s ↦ (0 : Fin 2) ∈ s) hpar) (by decide)
  · exact hne rfl
  · exact absurd (congrArg (fun s ↦ (0 : Fin 2) ∈ s) hpar) (by decide)
  · exact absurd (congrArg (fun s ↦ (1 : Fin 2) ∈ s) hpar) (by decide)
  · exact absurd (congrArg (fun s ↦ (0 : Fin 2) ∈ s) hpar) (by decide)
  · exact hne rfl

/-- Concrete negative witness: a single fixed-coordinate hyperplane `{x₀ = 0}` does not cover
`Fin 2 → Fin 2`. -/
theorem not_coversBox_finTwo_single :
    ¬ CoversBox ({hpFinTwoA} : Finset (Hyperplane (fun _ : Fin 2 ↦ Fin 2))) := by
  intro h
  obtain ⟨A, hA, hx⟩ := h (fun _ ↦ 1)
  rw [Finset.mem_singleton] at hA
  subst hA
  have h1 := hx 0 0 rfl
  simp at h1

end Covering

end BoxCover

end Papers.arxiv_2211_01417
