module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Alston, Hamidreza Validi, Illya V.
   Hicks, "Mixed integer linear optimization formulations for learning optimal binary
   classification trees", arXiv:2206.04857 (v2), https://arxiv.org/abs/2206.04857. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04857.Formulations
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.EquitableBicoloring
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total Unimodularity of `BASE`, Refutation for `BASE+q`, and Integrality of `BASE+q`

This module formalizes Section 5 ("Total Unimodularity (TU) Properties", `main.tex:634-729`),
Appendix A.4 (`main.tex:1884-1899`), and the Discussion integrality remark (`main.tex:1045`) of
Alston, Validi, and Hicks (`arXiv:2206.04857v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_04857.pathMatrix`, `Papers.arxiv_2206_04857.baseMatrix`,
  `Papers.arxiv_2206_04857.baseQMatrix`: standard-form integer constraint matrices of `BASE`
  and `BASE+q` (`main.tex:637-675`).
- `Papers.arxiv_2206_04857.basePolytopeVec`, `Papers.arxiv_2206_04857.baseQPolytopeVec`,
  `Papers.arxiv_2206_04857.mem_basePolytopeVec_iff`,
  `Papers.arxiv_2206_04857.mem_baseQPolytopeVec_iff`: coordinate bridges to
  `basePolytope` and `baseQPolytope`.
- `Papers.arxiv_2206_04857.IsOneHotEncoded`,
  `Papers.arxiv_2206_04857.baseQMatrix_not_isTotallyUnimodular_of_cyclic`,
  `Papers.arxiv_2206_04857.oneHotCounterexample_not_tu`,
  `Papers.arxiv_2206_04857.baseQ_tu_literal_disproof`,
  `Papers.arxiv_2206_04857.oneHotCounterexample_standingHypotheses_nonempty`:
  formal refutation of Section 5's claim that the `BASE+q` matrix is totally unimodular (and
  admits equitable column bicolorings via `Matrix.HasEquitableColBicoloringOn`), even on one-hot
  encoded datasets for all tree heights `h ≥ 1`.
- `Papers.arxiv_2206_04857.pathMatrix_hasEquitableColBicoloringOn`,
  `Papers.arxiv_2206_04857.pathMatrix_isTotallyUnimodular`,
  `Papers.arxiv_2206_04857.baseMatrix_isTotallyUnimodular`,
  `Papers.arxiv_2206_04857.baseMatrix_hasEquitableColBicoloringOn`:
  total unimodularity and equitable column bicoloring of `pathMatrix` and `baseMatrix`.
- `Papers.arxiv_2206_04857.basePolytopeVec_extremePoints_isBinary`,
  `Papers.arxiv_2206_04857.basePolytopeVec_eq_convexHull_binary`,
  `Papers.arxiv_2206_04857.basePolytopeVec_integerHull_eq`,
  `Papers.arxiv_2206_04857.baseQPolytopeVec_extremePoints_isBinary`,
  `Papers.arxiv_2206_04857.baseQPolytopeVec_eq_convexHull_binary`,
  `Papers.arxiv_2206_04857.baseQPolytopeVec_integerHull_eq`:
  extreme-point binary integrality, convex-hull-of-binary-points, and `integerHull` exactness for
  both `BASE` and `BASE+q`.

## Formalization notes

The paper's Section 5 claim (`main.tex:635, 676-729`) that the constraint matrix of `BASE+q` is
totally unimodular (and admits an equitable column bicoloring) is false for every tree height
`h ≥ 1`, even under one-hot feature encoding (`IsOneHotEncoded`); see `baseQ_tu_literal_disproof`.
Nevertheless, the `BASE` matrix is totally unimodular (`baseMatrix_isTotallyUnimodular`), and the
`BASE+q` relaxation polytope itself still has purely binary extreme points and coincides with its
integer hull (`baseQPolytopeVec_extremePoints_isBinary`, `baseQPolytopeVec_eq_convexHull_binary`,
`baseQPolytopeVec_integerHull_eq`), validating the Discussion integrality remark (`main.tex:1045`).
-/

public section

namespace Papers.arxiv_2206_04857

open scoped Matrix

section StandardFormMatrices

/-- Vertex index subtype of `G_h`. -/
abbrev Vtx (h : ℕ) : Type := {v : ℕ // v ∈ vertexSet h}

/-- Branching-vertex index subtype of `G_h`. -/
abbrev Br (h : ℕ) : Type := {v : ℕ // v ∈ branchSet h}

/-- Leaf-vertex index subtype of `G_h`. -/
abbrev Lf (h : ℕ) : Type := {v : ℕ // v ∈ leafSet h}

/-- Column index type of the standard-form `BASE` matrix (`p`, `w`, `b`, `s`). -/
abbrev BaseCol (h : ℕ) (I F K : Type*) : Type _ :=
  Vtx h ⊕ (Vtx h × K) ⊕ (Vtx h × F) ⊕ (Vtx h × I)

/-- Column index type of the standard-form `BASE+q` matrix (`BASE` columns plus non-root `q`). -/
abbrev BaseQCol (h : ℕ) (I F K : Type*) : Type _ :=
  BaseCol h I F K ⊕ (Br h × I × Bool)

/-- Row index type of the standard-form `BASE` matrix (`(1c)`, `(1d)`, `(1e)`, `(1f)`). -/
abbrev BaseRow (h : ℕ) (I F : Type*) : Type _ :=
  Vtx h ⊕ Vtx h ⊕ (Lf h × F) ⊕ (Vtx h × I)

/-- Row index type of the standard-form `BASE+q` matrix (`BASE` rows plus `(4e)`/`(mcf14)`). -/
abbrev BaseQRow (h : ℕ) (I F : Type*) : Type _ :=
  BaseRow h I F ⊕ (Br h × I × Bool)

/-- Root-to-vertex path incidence matrix $\bar{P}$ (`main.tex:637`). -/
def pathMatrix (h : ℕ) : Matrix (Vtx h) (Vtx h) ℤ :=
  Matrix.of fun v u ↦ if u.1 ∈ pathToRoot v.1 then 1 else 0

lemma pathMatrix_def (h : ℕ) :
    pathMatrix h = Matrix.of fun v u ↦ if u.1 ∈ pathToRoot v.1 then 1 else 0 := by rfl

@[simp]
lemma pathMatrix_apply (h : ℕ) (v u : Vtx h) :
    pathMatrix h v u = if u.1 ∈ pathToRoot v.1 then 1 else 0 := by rfl

/-- Standard-form integer constraint matrix of `BASE` (`main.tex:650-661`). -/
def baseMatrix (h : ℕ) {I F K : Type*} [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (y : I → K) : Matrix (BaseRow h I F) (BaseCol h I F K) ℤ :=
  Matrix.of fun (r : BaseRow h I F) (c : BaseCol h I F K) ↦
    match r, c with
    | Sum.inl v, Sum.inl u => if u = v then 1 else 0
    | Sum.inl v, Sum.inr (Sum.inl (u, _)) => if u = v then -1 else 0
    | Sum.inl _, Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inl v), Sum.inl u => pathMatrix h v u
    | Sum.inr (Sum.inl v), Sum.inr (Sum.inr (Sum.inl (u, _))) => if u = v then 1 else 0
    | Sum.inr (Sum.inl _), _ => 0
    | Sum.inr (Sum.inr (Sum.inl (v, f))), Sum.inr (Sum.inr (Sum.inl (u, f'))) =>
        if u.1 = v.1 ∧ f' = f then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl _)), _ => 0
    | Sum.inr (Sum.inr (Sum.inr (v, i))), Sum.inr (Sum.inl (u, k)) =>
        if u = v ∧ k = y i then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (v, i))), Sum.inr (Sum.inr (Sum.inr (u, i'))) =>
        if u = v ∧ i' = i then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr _)), _ => 0

lemma baseMatrix_def (h : ℕ) {I F K : Type*} [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (y : I → K) :
    baseMatrix h y = Matrix.of fun (r : BaseRow h I F) (c : BaseCol h I F K) ↦
      match r, c with
      | Sum.inl v, Sum.inl u => if u = v then 1 else 0
      | Sum.inl v, Sum.inr (Sum.inl (u, _)) => if u = v then -1 else 0
      | Sum.inl _, Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inl v), Sum.inl u => pathMatrix h v u
      | Sum.inr (Sum.inl v), Sum.inr (Sum.inr (Sum.inl (u, _))) => if u = v then 1 else 0
      | Sum.inr (Sum.inl _), _ => 0
      | Sum.inr (Sum.inr (Sum.inl (v, f))), Sum.inr (Sum.inr (Sum.inl (u, f'))) =>
          if u.1 = v.1 ∧ f' = f then 1 else 0
      | Sum.inr (Sum.inr (Sum.inl _)), _ => 0
      | Sum.inr (Sum.inr (Sum.inr (v, i))), Sum.inr (Sum.inl (u, k)) =>
          if u = v ∧ k = y i then -1 else 0
      | Sum.inr (Sum.inr (Sum.inr (v, i))), Sum.inr (Sum.inr (Sum.inr (u, i'))) =>
          if u = v ∧ i' = i then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr _)), _ => 0 := by rfl

/-- Standard-form integer constraint matrix of `BASE+q` (`main.tex:646-668`). -/
def baseQMatrix (h : ℕ) {I F K : Type*} [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) : Matrix (BaseQRow h I F) (BaseQCol h I F K) ℤ :=
  Matrix.of fun (r : BaseQRow h I F) (c : BaseQCol h I F K) ↦
    match r, c with
    | Sum.inl r₀, Sum.inl c₀ => baseMatrix h y r₀ c₀
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (v, i, dir), Sum.inl (Sum.inr (Sum.inr (Sum.inl (u, f)))) =>
        if u.1 = v.1 ∧ x i f = dir then -1 else 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr (v, i, dir), Sum.inr (v', i', dir') =>
        if (v', i', dir') = (v, i, dir) then 1 else 0

lemma baseQMatrix_def (h : ℕ) {I F K : Type*} [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) :
    baseQMatrix h x y = Matrix.of fun (r : BaseQRow h I F) (c : BaseQCol h I F K) ↦
      match r, c with
      | Sum.inl r₀, Sum.inl c₀ => baseMatrix h y r₀ c₀
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr (v, i, dir), Sum.inl (Sum.inr (Sum.inr (Sum.inl (u, f)))) =>
          if u.1 = v.1 ∧ x i f = dir then -1 else 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr (v, i, dir), Sum.inr (v', i', dir') =>
          if (v', i', dir') = (v, i, dir) then 1 else 0 := by rfl

@[simp]
lemma baseQMatrix_inl_inl (h : ℕ) {I F K : Type*} [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) (r₀ : BaseRow h I F) (c₀ : BaseCol h I F K) :
    baseQMatrix h x y (Sum.inl r₀) (Sum.inl c₀) = baseMatrix h y r₀ c₀ := by rfl

@[simp]
lemma baseQMatrix_inl_inr (h : ℕ) {I F K : Type*} [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) (r₀ : BaseRow h I F) (q₀ : Br h × I × Bool) :
    baseQMatrix h x y (Sum.inl r₀) (Sum.inr q₀) = 0 := by rfl

@[simp]
lemma baseQMatrix_inr_b (h : ℕ) {I F K : Type*} [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) (v : Br h) (i : I) (dir : Bool) (u : Vtx h) (f : F) :
    baseQMatrix h x y (Sum.inr (v, i, dir)) (Sum.inl (Sum.inr (Sum.inr (Sum.inl (u, f))))) =
      if u.1 = v.1 ∧ x i f = dir then -1 else 0 := by rfl

@[simp]
lemma baseQMatrix_inr_inr (h : ℕ) {I F K : Type*} [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) (q q' : Br h × I × Bool) :
    baseQMatrix h x y (Sum.inr q) (Sum.inr q') = if q' = q then 1 else 0 := by rfl

end StandardFormMatrices

section FaithfulnessBridge

/-- Coordinate embedding from `BasePoint I F K` into `BaseCol h I F K → ℝ`. -/
def basePointToVec (h : ℕ) {I F K : Type*} (pt : BasePoint I F K) : BaseCol h I F K → ℝ
  | Sum.inl v => pt.p v.1
  | Sum.inr (Sum.inl (v, k)) => pt.w v.1 k
  | Sum.inr (Sum.inr (Sum.inl (v, f))) => pt.b v.1 f
  | Sum.inr (Sum.inr (Sum.inr (v, i))) => pt.s i v.1

lemma basePointToVec_def (h : ℕ) {I F K : Type*} (pt : BasePoint I F K) :
    basePointToVec h pt = fun c ↦
      match c with
      | Sum.inl v => pt.p v.1
      | Sum.inr (Sum.inl (v, k)) => pt.w v.1 k
      | Sum.inr (Sum.inr (Sum.inl (v, f))) => pt.b v.1 f
      | Sum.inr (Sum.inr (Sum.inr (v, i))) => pt.s i v.1 := by
  ext c; rcases c with v | ⟨v, k⟩ | ⟨v, f⟩ | ⟨v, i⟩ <;> rfl

@[simp]
lemma basePointToVec_b (h : ℕ) {I F K : Type*} (pt : BasePoint I F K) (v : Vtx h) (f : F) :
    basePointToVec h pt (Sum.inr (Sum.inr (Sum.inl (v, f)))) = pt.b v.1 f := by rfl

/-- Reconstruction of a `BasePoint I F K` supported on `vertexSet h` from `BaseCol h I F K → ℝ`. -/
def vecToBasePoint (h : ℕ) {I F K : Type*} (vec : BaseCol h I F K → ℝ) : BasePoint I F K where
  b v f := if hv : v ∈ vertexSet h then vec (Sum.inr (Sum.inr (Sum.inl (⟨v, hv⟩, f)))) else 0
  w v k := if hv : v ∈ vertexSet h then vec (Sum.inr (Sum.inl (⟨v, hv⟩, k))) else 0
  p v := if hv : v ∈ vertexSet h then vec (Sum.inl ⟨v, hv⟩) else 0
  s i v := if hv : v ∈ vertexSet h then vec (Sum.inr (Sum.inr (Sum.inr (⟨v, hv⟩, i)))) else 0

lemma vecToBasePoint_def (h : ℕ) {I F K : Type*} (vec : BaseCol h I F K → ℝ) :
    vecToBasePoint h vec =
      { b := fun v f ↦
          if hv : v ∈ vertexSet h then vec (Sum.inr (Sum.inr (Sum.inl (⟨v, hv⟩, f)))) else 0
        w := fun v k ↦
          if hv : v ∈ vertexSet h then vec (Sum.inr (Sum.inl (⟨v, hv⟩, k))) else 0
        p := fun v ↦ if hv : v ∈ vertexSet h then vec (Sum.inl ⟨v, hv⟩) else 0
        s := fun i v ↦ if hv : v ∈ vertexSet h then
          vec (Sum.inr (Sum.inr (Sum.inr (⟨v, hv⟩, i)))) else 0 } := by rfl

/-- Coordinate embedding from `CutPoint I F K` into `BaseQCol h I F K → ℝ`. -/
def cutPointToBaseQVec (h : ℕ) {I F K : Type*} (pt : CutPoint I F K) : BaseQCol h I F K → ℝ
  | Sum.inl c => basePointToVec h pt.toBase c
  | Sum.inr (v, i, false) => pt.q i (leftChild v.1)
  | Sum.inr (v, i, true) => pt.q i (rightChild v.1)

lemma cutPointToBaseQVec_def (h : ℕ) {I F K : Type*} (pt : CutPoint I F K) :
    cutPointToBaseQVec h pt = fun c ↦
      match c with
      | Sum.inl c₀ => basePointToVec h pt.toBase c₀
      | Sum.inr (v, i, false) => pt.q i (leftChild v.1)
      | Sum.inr (v, i, true) => pt.q i (rightChild v.1) := by
  ext c; rcases c with c₀ | ⟨v, i, b⟩ <;> [rfl; cases b <;> rfl]

@[simp]
lemma cutPointToBaseQVec_inl (h : ℕ) {I F K : Type*} (pt : CutPoint I F K)
    (c : BaseCol h I F K) :
    cutPointToBaseQVec h pt (Sum.inl c) = basePointToVec h pt.toBase c := by rfl

@[simp]
lemma cutPointToBaseQVec_inr_false (h : ℕ) {I F K : Type*} (pt : CutPoint I F K)
    (v : Br h) (i : I) :
    cutPointToBaseQVec h pt (Sum.inr (v, i, false)) = pt.q i (leftChild v.1) := by rfl

@[simp]
lemma cutPointToBaseQVec_inr_true (h : ℕ) {I F K : Type*} (pt : CutPoint I F K)
    (v : Br h) (i : I) :
    cutPointToBaseQVec h pt (Sum.inr (v, i, true)) = pt.q i (rightChild v.1) := by rfl

/-- Reconstruction of a `CutPoint I F K` from `BaseQCol h I F K → ℝ` and root values `q1`. -/
def baseQVecToCutPoint (h : ℕ) {I F K : Type*} (q1 : I → ℝ)
    (vec : BaseQCol h I F K → ℝ) : CutPoint I F K :=
  let bp := vecToBasePoint h (vec ∘ Sum.inl)
  { b := bp.b, w := bp.w, p := bp.p, s := bp.s
    q := fun i v ↦
      if hv : v ∈ nonRootSet h then
        vec (Sum.inr (⟨parent v, parent_mem_branchSet hv⟩, i, decide (v % 2 = 1)))
      else if v = 1 then q1 i else 0 }

lemma baseQVecToCutPoint_def (h : ℕ) {I F K : Type*} (q1 : I → ℝ)
    (vec : BaseQCol h I F K → ℝ) :
    baseQVecToCutPoint h q1 vec =
      let bp := vecToBasePoint h (vec ∘ Sum.inl)
      { b := bp.b, w := bp.w, p := bp.p, s := bp.s
        q := fun i v ↦
          if hv : v ∈ nonRootSet h then
            vec (Sum.inr (⟨parent v, parent_mem_branchSet hv⟩, i, decide (v % 2 = 1)))
          else if v = 1 then q1 i else 0 } := by rfl

/-- Standard-form LP relaxation predicate of `BASE`. -/
def IsBasePolytopeVec (h : ℕ) {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (y : I → K) (vec : BaseCol h I F K → ℝ) : Prop :=
  (∀ j, vec j ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ v : Vtx h, ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inl v) = 0) ∧
  (∀ v : Vtx h, ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr (Sum.inl v)) = 1) ∧
  (∀ vf : Lf h × F,
    ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr (Sum.inr (Sum.inl vf))) = 0) ∧
  (∀ vi : Vtx h × I,
    ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr (Sum.inr (Sum.inr vi))) ≤ 0)

/-- Standard-form polytope of `BASE` in `BaseCol h I F K → ℝ`. -/
def basePolytopeVec (h : ℕ) {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I] (y : I → K) : Set (BaseCol h I F K → ℝ) :=
  {vec | IsBasePolytopeVec h y vec}

/-- Standard-form LP relaxation predicate of `BASE+q`. -/
def IsBaseQPolytopeVec (h : ℕ) {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) (vec : BaseQCol h I F K → ℝ) : Prop :=
  (∀ j, vec j ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ v : Vtx h,
    ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inl (Sum.inl v)) = 0) ∧
  (∀ v : Vtx h,
    ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inl (Sum.inr (Sum.inl v))) = 1) ∧
  (∀ vf : Lf h × F,
    ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec)
      (Sum.inl (Sum.inr (Sum.inr (Sum.inl vf)))) = 0) ∧
  (∀ vi : Vtx h × I,
    ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec)
      (Sum.inl (Sum.inr (Sum.inr (Sum.inr vi)))) ≤ 0) ∧
  (∀ r : Br h × I × Bool,
    ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr r) ≤ 0)

/-- Standard-form polytope of `BASE+q` in `BaseQCol h I F K → ℝ`. -/
def baseQPolytopeVec (h : ℕ) {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) : Set (BaseQCol h I F K → ℝ) :=
  {vec | IsBaseQPolytopeVec h x y vec}

lemma isBasePolytopeVec_def (h : ℕ) {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (y : I → K) (vec : BaseCol h I F K → ℝ) :
    IsBasePolytopeVec h y vec =
      ((∀ j, vec j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v : Vtx h, ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inl v) = 0) ∧
      (∀ v : Vtx h,
        ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr (Sum.inl v)) = 1) ∧
      (∀ vf : Lf h × F,
        ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr (Sum.inr (Sum.inl vf))) = 0) ∧
      (∀ vi : Vtx h × I,
        ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec)
          (Sum.inr (Sum.inr (Sum.inr vi))) ≤ 0)) := by rfl

@[simp]
lemma mem_basePolytopeVec {h : ℕ} {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I] {y : I → K} {vec : BaseCol h I F K → ℝ} :
    vec ∈ basePolytopeVec h y ↔ IsBasePolytopeVec h y vec := by rfl

lemma isBaseQPolytopeVec_def (h : ℕ) {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) (vec : BaseQCol h I F K → ℝ) :
    IsBaseQPolytopeVec h x y vec =
      ((∀ j, vec j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v : Vtx h,
        ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inl (Sum.inl v)) = 0) ∧
      (∀ v : Vtx h,
        ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec)
          (Sum.inl (Sum.inr (Sum.inl v))) = 1) ∧
      (∀ vf : Lf h × F,
        ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec)
          (Sum.inl (Sum.inr (Sum.inr (Sum.inl vf)))) = 0) ∧
      (∀ vi : Vtx h × I,
        ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec)
          (Sum.inl (Sum.inr (Sum.inr (Sum.inr vi)))) ≤ 0) ∧
      (∀ r : Br h × I × Bool,
        ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr r) ≤ 0)) := by rfl

@[simp]
lemma mem_baseQPolytopeVec {h : ℕ} {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I] {x : I → F → Bool} {y : I → K}
    {vec : BaseQCol h I F K → ℝ} :
    vec ∈ baseQPolytopeVec h x y ↔ IsBaseQPolytopeVec h x y vec := by rfl

private lemma baseMatrix_mulVec_base1 {h : ℕ} {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (y : I → K) (vec : BaseCol h I F K → ℝ) (v : Vtx h) :
    ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inl v) =
      vec (Sum.inl v) - ∑ k : K, vec (Sum.inr (Sum.inl (v, k))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, baseMatrix_def,
    Matrix.of_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v (fun u _ hne ↦ by simp [hne]) (by simp),
    Finset.sum_eq_single v (fun u _ hne ↦ by simp [hne]) (by simp)]
  simp [Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma sum_pathMatrix_mul_eq_sum_pathToRoot (h : ℕ) (v : Vtx h) (f : ℕ → ℝ) :
    ∑ u : Vtx h, ((pathMatrix h v u : ℤ) : ℝ) * f u.1 = ∑ u ∈ pathToRoot v.1, f u := by
  rw [show (∑ u : Vtx h, ((pathMatrix h v u : ℤ) : ℝ) * f u.1) =
      ∑ u ∈ Finset.univ.filter (fun u : Vtx h ↦ u.1 ∈ pathToRoot v.1), f u.1 by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun u _ ↦ by simp [pathMatrix_apply]]
  exact Finset.sum_nbij Subtype.val (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ hab ↦ Subtype.ext hab)
    (fun x hx ↦ ⟨⟨x, pathToRoot_subset_vertexSet v.2 hx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma baseMatrix_mulVec_base2 {h : ℕ} {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (y : I → K) (vec : BaseCol h I F K → ℝ) (v : Vtx h) :
    ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr (Sum.inl v)) =
      (∑ u : Vtx h, ((pathMatrix h v u : ℤ) : ℝ) * vec (Sum.inl u)) +
        ∑ f : F, vec (Sum.inr (Sum.inr (Sum.inl (v, f)))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, baseMatrix_def,
    Matrix.of_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fintype.sum_prod_type]; simp

private lemma baseMatrix_mulVec_base3 {h : ℕ} {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (y : I → K) (vec : BaseCol h I F K → ℝ) (vf : Lf h × F) :
    ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr (Sum.inr (Sum.inl vf))) =
      vec (Sum.inr (Sum.inr (Sum.inl (⟨vf.1.1, leafSet_subset_vertexSet h vf.1.2⟩, vf.2)))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, baseMatrix_def,
    Matrix.of_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single (⟨vf.1.1, leafSet_subset_vertexSet h vf.1.2⟩, vf.2)
    (fun ⟨u, f'⟩ _ hne ↦ by
      have : ¬ (u.1 = vf.1.1 ∧ f' = vf.2) := fun ⟨hu, hf⟩ ↦ hne (Prod.ext (Subtype.ext hu) hf)
      simp [this]) (by simp)]; simp

private lemma baseMatrix_mulVec_base4 {h : ℕ} {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (y : I → K) (vec : BaseCol h I F K → ℝ) (vi : Vtx h × I) :
    ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr (Sum.inr (Sum.inr vi))) =
      vec (Sum.inr (Sum.inr (Sum.inr vi))) - vec (Sum.inr (Sum.inl (vi.1, y vi.2))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, baseMatrix_def,
    Matrix.of_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single (vi.1, y vi.2) (fun ⟨u, k⟩ _ hne ↦ by
      have : ¬ (u = vi.1 ∧ k = y vi.2) := fun ⟨hu, hk⟩ ↦ hne (Prod.ext hu hk)
      simp [this]) (by simp),
    Finset.sum_eq_single vi (fun ⟨u, i'⟩ _ hne ↦ by
      have : ¬ (u = vi.1 ∧ i' = vi.2) := fun ⟨hu, hi⟩ ↦ hne (Prod.ext hu hi)
      simp [this]) (by simp)]
  simp [add_comm, sub_eq_add_neg]

private lemma baseQMatrix_mulVec_inl {h : ℕ} {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) (vec : BaseQCol h I F K → ℝ) (r : BaseRow h I F) :
    ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inl r) =
      ((baseMatrix h y).map (Int.cast : ℤ → ℝ) *ᵥ (vec ∘ Sum.inl)) r := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma baseQMatrix_mulVec_inr {h : ℕ} {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (x : I → F → Bool) (y : I → K) (vec : BaseQCol h I F K → ℝ) (c : Br h × I × Bool) :
    ((baseQMatrix h x y).map (Int.cast : ℤ → ℝ) *ᵥ vec) (Sum.inr c) =
      vec (Sum.inr c) -
        ∑ f with x c.2.1 f = c.2.2,
          vec (Sum.inl (Sum.inr (Sum.inr (Sum.inl
            (⟨c.1.1, branchSet_subset_vertexSet h c.1.2⟩, f))))) := by
  rcases c with ⟨v, i, dir⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, baseQMatrix_def,
    Matrix.of_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single (v, i, dir) (fun q' _ hne ↦ by simp [hne]) (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single (⟨v.1, branchSet_subset_vertexSet h v.2⟩ : Vtx h)
      (fun u _ huv ↦ by have : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h); simp [this]) (by simp)]
  simp only [↓reduceIte, Int.cast_one, one_mul]
  rw [Finset.sum_filter, add_comm, sub_eq_add_neg]; congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun f _ ↦ by by_cases hxf : x i f = dir <;> simp [hxf]

/-- Faithfulness bridge between `basePointToVec` and `basePolytope` for points supported on
`vertexSet h`. -/
theorem mem_basePolytopeVec_iff (h : ℕ) {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I] {y : I → K} {pt : BasePoint I F K}
    (hsupp : (∀ v ∉ vertexSet h, ∀ f, pt.b v f = 0) ∧
      (∀ v ∉ vertexSet h, ∀ k, pt.w v k = 0) ∧
      (∀ v ∉ vertexSet h, pt.p v = 0) ∧
      (∀ i, ∀ v ∉ vertexSet h, pt.s i v = 0)) :
    basePointToVec h pt ∈ basePolytopeVec h y ↔ pt ∈ basePolytope h y := by
  rw [mem_basePolytopeVec, isBasePolytopeVec_def, mem_basePolytope, isBasePoint_def]
  simp only [baseMatrix_mulVec_base1, baseMatrix_mulVec_base2, baseMatrix_mulVec_base3,
    baseMatrix_mulVec_base4, basePointToVec_def, sum_pathMatrix_mul_eq_sum_pathToRoot]
  refine ⟨fun ⟨hbox, h1, h2, h3, h4⟩ ↦ ⟨hsupp.1, hsupp.2.1, hsupp.2.2.1, hsupp.2.2.2,
      fun v hv f ↦ hbox (Sum.inr (Sum.inr (Sum.inl (⟨v, hv⟩, f)))),
      fun v hv k ↦ hbox (Sum.inr (Sum.inl (⟨v, hv⟩, k))), fun v hv ↦ hbox (Sum.inl ⟨v, hv⟩),
      fun i v hv ↦ hbox (Sum.inr (Sum.inr (Sum.inr (⟨v, hv⟩, i)))),
      fun v hv ↦ sub_eq_zero.mp (h1 ⟨v, hv⟩), fun v hv ↦ by linarith [h2 ⟨v, hv⟩],
      fun v hv f ↦ h3 (⟨v, hv⟩, f), fun i v hv ↦ by linarith [h4 (⟨v, hv⟩, i)]⟩,
    fun ⟨_, _, _, _, hb, hw, hp, hs, h1, h2, h3, h4⟩ ↦ ⟨fun j ↦ by
        rcases j with v | ⟨v, k⟩ | ⟨v, f⟩ | ⟨v, i⟩
        · exact hp v.1 v.2
        · exact hw v.1 v.2 k
        · exact hb v.1 v.2 f
        · exact hs i v.1 v.2,
      fun v ↦ sub_eq_zero.mpr (h1 v.1 v.2), fun v ↦ by linarith [h2 v.1 v.2],
      fun ⟨v, f⟩ ↦ h3 v.1 v.2 f, fun ⟨v, i⟩ ↦ by linarith [h4 i v.1 v.2]⟩⟩

private lemma basePointToVec_vecToBasePoint (h : ℕ) {I F K : Type*}
    (vec : BaseCol h I F K → ℝ) :
    basePointToVec h (vecToBasePoint h vec) = vec := by
  ext c; rcases c with v | ⟨v, k⟩ | ⟨v, f⟩ | ⟨v, i⟩ <;>
    (simp only [basePointToVec_def, vecToBasePoint_def]; split_ifs with hv <;>
      [rfl; exact absurd v.2 hv])

/-- Reverse faithfulness bridge: `vecToBasePoint` embeds `basePolytopeVec` into `basePolytope`. -/
theorem vecToBasePoint_mem_basePolytope_iff (h : ℕ) {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K] [DecidableEq I]
    (y : I → K) (vec : BaseCol h I F K → ℝ) :
    vecToBasePoint h vec ∈ basePolytope h y ↔ vec ∈ basePolytopeVec h y := by
  have hsupp : (∀ v ∉ vertexSet h, ∀ f, (vecToBasePoint h vec).b v f = 0) ∧
      (∀ v ∉ vertexSet h, ∀ k, (vecToBasePoint h vec).w v k = 0) ∧
      (∀ v ∉ vertexSet h, (vecToBasePoint h vec).p v = 0) ∧
      (∀ i, ∀ v ∉ vertexSet h, (vecToBasePoint h vec).s i v = 0) := by
    simp only [vecToBasePoint_def]
    exact ⟨fun _ hv _ ↦ dite_eq_right_iff.mpr fun h ↦ (hv h).elim,
      fun _ hv _ ↦ dite_eq_right_iff.mpr fun h ↦ (hv h).elim,
      fun _ hv ↦ dite_eq_right_iff.mpr fun h ↦ (hv h).elim,
      fun _ _ hv ↦ dite_eq_right_iff.mpr fun h ↦ (hv h).elim⟩
  rw [← mem_basePolytopeVec_iff h hsupp, basePointToVec_vecToBasePoint]

/-- Faithfulness bridge between `cutPointToBaseQVec` and `baseQPolytope` for points supported on
`vertexSet h` with `q i 1 ∈ [0, 1]`. -/
theorem mem_baseQPolytopeVec_iff (h : ℕ) {I F K : Type*} [Fintype I] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] [DecidableEq I] {x : I → F → Bool} {y : I → K}
    {pt : CutPoint I F K}
    (hsupp : (∀ v ∉ vertexSet h, ∀ f, pt.b v f = 0) ∧
      (∀ v ∉ vertexSet h, ∀ k, pt.w v k = 0) ∧
      (∀ v ∉ vertexSet h, pt.p v = 0) ∧
      (∀ i, ∀ v ∉ vertexSet h, pt.s i v = 0) ∧
      (∀ i, ∀ v ∉ vertexSet h, pt.q i v = 0) ∧
      (∀ i, pt.q i 1 ∈ Set.Icc (0 : ℝ) 1)) :
    cutPointToBaseQVec h pt ∈ baseQPolytopeVec h x y ↔ pt ∈ baseQPolytope h x y := by
  rw [mem_baseQPolytopeVec, isBaseQPolytopeVec_def, mem_baseQPolytope, isBaseQ_def,
    ← mem_basePolytope]
  have hbase : (cutPointToBaseQVec h pt) ∘ Sum.inl = basePointToVec h pt.toBase :=
    funext (cutPointToBaseQVec_inl h pt)
  rw [← mem_basePolytopeVec_iff h ⟨hsupp.1, hsupp.2.1, hsupp.2.2.1, hsupp.2.2.2.1⟩,
    mem_basePolytopeVec, isBasePolytopeVec_def]
  simp only [baseQMatrix_mulVec_inl, hbase, baseQMatrix_mulVec_inr, cutPointToBaseQVec_inl,
    basePointToVec_b, CutPoint.toBase_b]
  have hqIcc_iff : (∀ q : Br h × I × Bool,
      cutPointToBaseQVec h pt (Sum.inr q) ∈ Set.Icc (0 : ℝ) 1) ↔ IsValidQ h pt.q := by
    rw [isValidQ_def]
    refine ⟨fun hq ↦ ⟨hsupp.2.2.2.2.1, fun i v hv ↦ ?_⟩, fun ⟨_, hq⟩ ⟨v, i, b⟩ ↦ by
        cases b <;> [rw [cutPointToBaseQVec_inr_false]; rw [cutPointToBaseQVec_inr_true]] <;>
        first | exact hq i _ (leftChild_mem_vertexSet v.2)
              | exact hq i _ (rightChild_mem_vertexSet v.2)⟩
    rw [← insert_one_nonRootSet h, Finset.mem_insert] at hv; rcases hv with rfl | hvNR
    · exact hsupp.2.2.2.2.2 i
    · rcases eq_leftChild_or_rightChild_parent v with hL | hR
      · have h' := hq (⟨parent v, parent_mem_branchSet hvNR⟩, i, false)
        rwa [cutPointToBaseQVec_inr_false, ← hL] at h'
      · have h' := hq (⟨parent v, parent_mem_branchSet hvNR⟩, i, true)
        rwa [cutPointToBaseQVec_inr_true, ← hR] at h'
  have hsat_iff : (∀ r : Br h × I × Bool,
      cutPointToBaseQVec h pt (Sum.inr r) - ∑ f with x r.2.1 f = r.2.2, pt.b r.1.1 f ≤ 0) ↔
      SatisfiesQBranching h x pt.b pt.q := by
    rw [satisfiesQBranching_def]
    exact ⟨fun hr i v hv ↦ ⟨sub_nonpos.mp (hr (⟨v, hv⟩, i, false)),
        sub_nonpos.mp (hr (⟨v, hv⟩, i, true))⟩,
      fun hsat ⟨v, i, b⟩ ↦ sub_nonpos.mpr (by
        cases b <;> [exact (hsat i v.1 v.2).1; exact (hsat i v.1 v.2).2])⟩
  exact ⟨fun ⟨hbox, h1, h2, h3, h4, hm⟩ ↦ ⟨⟨fun j ↦ hbox (Sum.inl j), h1, h2, h3, h4⟩,
      hqIcc_iff.mp fun q ↦ hbox (Sum.inr q), hsat_iff.mp hm⟩,
    fun ⟨⟨hbox, h1, h2, h3, h4⟩, hvalidQ, hsat⟩ ↦
      ⟨fun | Sum.inl j => hbox j | Sum.inr q => hqIcc_iff.mpr hvalidQ q,
        h1, h2, h3, h4, hsat_iff.mpr hsat⟩⟩

end FaithfulnessBridge

section BaseQRefutation

private def cyclicOnes3 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 1, 0, 1; 0, 1, 1]

private lemma cyclicOnes3_entry_eq (r c : Fin 3) :
    cyclicOnes3 r c = if r.1 + c.1 ≠ 2 then 1 else 0 := by fin_cases r <;> fin_cases c <;> decide

private lemma neg_cyclicOnes3_det : (-cyclicOnes3).det = 2 := by rw [Matrix.det_fin_three]; decide

private lemma not_isTotallyUnimodular_neg_cyclicOnes3 : ¬ (-cyclicOnes3).IsTotallyUnimodular := by
  intro hTU; obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff (-cyclicOnes3)).mp hTU 3 id id
  rw [Matrix.submatrix_id_id, neg_cyclicOnes3_det] at hs; cases s <;> norm_num at hs

private lemma not_hasEquitableColBicoloringOn_neg_cyclicOnes3 :
    ¬ (-cyclicOnes3).HasEquitableColBicoloringOn Finset.univ := by
  intro hEq; rw [Matrix.hasEquitableColBicoloringOn_iff] at hEq
  obtain ⟨σ, hσ, _, hrow⟩ := hEq
  have hc : (-cyclicOnes3) 0 0 = -1 ∧ (-cyclicOnes3) 0 1 = -1 ∧ (-cyclicOnes3) 0 2 = 0 ∧
      (-cyclicOnes3) 1 0 = -1 ∧ (-cyclicOnes3) 1 1 = 0 ∧ (-cyclicOnes3) 1 2 = -1 ∧
      (-cyclicOnes3) 2 0 = 0 ∧ (-cyclicOnes3) 2 1 = -1 ∧ (-cyclicOnes3) 2 2 = -1 := by decide
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
  simp only [Fin.sum_univ_three, hc, abs_le] at h0 h1 h2
  rcases hσ 0 (Finset.mem_univ 0) with s0 | s0 <;> rcases hσ 1 (Finset.mem_univ 1) with s1 | s1 <;>
    rcases hσ 2 (Finset.mem_univ 2) with s2 | s2 <;> omega

/-- One-hot encoding predicate `IsOneHotEncoded Ω x` (`main.tex:689`): each original feature
`a : H` maps to a block `Ω⁻¹(a) ⊆ F` in which every datapoint `i : I` observes a unique `f`. -/
def IsOneHotEncoded {I F H : Type*} (Ω : F → H) (x : I → F → Bool) : Prop :=
  ∀ i : I, ∀ a : H, ∃! f : F, Ω f = a ∧ x i f = true

lemma isOneHotEncoded_def {I F H : Type*} (Ω : F → H) (x : I → F → Bool) :
    IsOneHotEncoded Ω x = (∀ i : I, ∀ a : H, ∃! f : F, Ω f = a ∧ x i f = true) := by rfl

@[simp]
lemma isOneHotEncoded_iff {I F H : Type*} {Ω : F → H} {x : I → F → Bool} :
    IsOneHotEncoded Ω x ↔ ∀ i : I, ∀ a : H, ∃! f : F, Ω f = a ∧ x i f = true := by rfl

/-- Any dataset containing the `3 × 3` cyclic pattern `!![1, 1, 0; 1, 0, 1; 0, 1, 1]` makes
`baseQMatrix h x y` non-TU and devoid of equitable column bicolorings for every height `h ≥ 1`. -/
theorem baseQMatrix_not_isTotallyUnimodular_of_cyclic {h : ℕ} (hh : 1 ≤ h)
    {I F K : Type*} [DecidableEq I] [DecidableEq F] [DecidableEq K]
    {x : I → F → Bool} {y : I → K}
    (hcyc : ∃ (i : Fin 3 → I) (f : Fin 3 → F),
      ∀ r c : Fin 3, x (i r) (f c) = decide (r.1 + c.1 ≠ 2)) :
    ¬ (baseQMatrix h x y).IsTotallyUnimodular ∧
      ¬ ∀ J : Finset (BaseQCol h I F K), (baseQMatrix h x y).HasEquitableColBicoloringOn J := by
  obtain ⟨i, f, hif⟩ := hcyc
  let v₁B : Br h := ⟨1, one_mem_branchSet hh⟩; let v₁V : Vtx h := ⟨1, one_mem_vertexSet h⟩
  let rowIdx : Fin 3 → BaseQRow h I F := fun r ↦ Sum.inr (v₁B, i r, true)
  let colIdx : Fin 3 → BaseQCol h I F K := fun c ↦ Sum.inl (Sum.inr (Sum.inr (Sum.inl (v₁V, f c))))
  have hf_inj : Function.Injective f := fun c₁ c₂ hfc ↦ by
    have h0 := hif 0 c₁; have h1 := hif 1 c₁; have h2 := hif 2 c₁
    rw [hfc, hif 0 c₂] at h0; rw [hfc, hif 1 c₂] at h1; rw [hfc, hif 2 c₂] at h2
    fin_cases c₁ <;> fin_cases c₂ <;> simp_all
  have hcol_inj : Function.Injective colIdx := fun c₁ c₂ hc ↦ hf_inj
    (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hc)))))
  have hsub : (baseQMatrix h x y).submatrix rowIdx colIdx = -cyclicOnes3 := by
    ext r c; simp only [Matrix.submatrix_apply, rowIdx, colIdx, baseQMatrix_inr_b, v₁V, v₁B,
      hif r c, true_and, Matrix.neg_apply, cyclicOnes3_entry_eq]
    fin_cases r <;> fin_cases c <;> decide
  exact ⟨fun htu ↦ not_isTotallyUnimodular_neg_cyclicOnes3 (hsub ▸ htu.submatrix rowIdx colIdx),
    fun heq ↦ not_hasEquitableColBicoloringOn_neg_cyclicOnes3
      (hsub ▸ (heq (Finset.univ.map ⟨colIdx, hcol_inj⟩)).submatrix rowIdx hcol_inj)⟩

/-- Explicit one-hot encoded `3 × (3 × 2)` counterexample feature matrix built from
`cyclicOnes3` (`F = Fin 3 × Bool`, `H = Fin 3`, `Ω = Prod.fst`). -/
def oneHotCounterexampleX : Fin 3 → (Fin 3 × Bool) → Bool :=
  fun i fb ↦ fb.2 == decide (i.1 + fb.1.1 ≠ 2)

lemma oneHotCounterexampleX_def : oneHotCounterexampleX =
    fun i fb ↦ fb.2 == decide (i.1 + fb.1.1 ≠ 2) := by rfl

@[simp]
lemma oneHotCounterexampleX_apply (i : Fin 3) (fb : Fin 3 × Bool) : oneHotCounterexampleX i fb =
    (fb.2 == decide (i.1 + fb.1.1 ≠ 2)) := by rfl

/-- Surjective two-class labels (`Fin 3 → Fin 2`) for the one-hot counterexample. -/
def oneHotCounterexampleY : Fin 3 → Fin 2 := fun i ↦ if i.1 = 0 then 0 else 1

lemma oneHotCounterexampleY_def : oneHotCounterexampleY =
    fun i : Fin 3 ↦ if i.1 = 0 then (0 : Fin 2) else 1 := by rfl

@[simp]
lemma oneHotCounterexampleY_apply (i : Fin 3) :
    oneHotCounterexampleY i = if i.1 = 0 then (0 : Fin 2) else 1 := by rfl

lemma oneHotCounterexampleY_surjective : Function.Surjective oneHotCounterexampleY := by
  intro k; fin_cases k
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- `oneHotCounterexampleX` is a genuine surjective one-hot encoding (`|F_a| = 2` for all `a`). -/
theorem oneHotCounterexample_isOneHotEncoded : IsOneHotEncoded Prod.fst oneHotCounterexampleX := by
  intro i a; refine ⟨(a, decide (i.1 + a.1 ≠ 2)), ⟨rfl, by simp⟩, ?_⟩
  rintro ⟨a', b⟩ ⟨ha, hb⟩; simp only [oneHotCounterexampleX_apply, beq_iff_eq] at hb
  subst ha; exact Prod.ext rfl hb

/-- For every tree height `h ≥ 1`, `baseQMatrix h oneHotCounterexampleX oneHotCounterexampleY` is
neither totally unimodular nor equitably column-bicolorable. -/
theorem oneHotCounterexample_not_tu {h : ℕ} (hh : 1 ≤ h) :
    ¬ (baseQMatrix h oneHotCounterexampleX oneHotCounterexampleY).IsTotallyUnimodular ∧
      ¬ ∀ J : Finset (BaseQCol h (Fin 3) (Fin 3 × Bool) (Fin 2)),
        (baseQMatrix h oneHotCounterexampleX oneHotCounterexampleY).HasEquitableColBicoloringOn J :=
  baseQMatrix_not_isTotallyUnimodular_of_cyclic hh
    ⟨id, fun c ↦ (c, true), fun _ _ ↦ by simp [oneHotCounterexampleX]⟩

/-- Literal universally quantified refutation of Section 5's claim (`main.tex:635, 676-729`):
one-hot feature encoding (`IsOneHotEncoded`) does not make the `BASE+q` matrix totally
unimodular, even for nonempty finite types `I, F, H`, nontrivial class labels `[Nontrivial K]`,
and `h ≥ 1`. -/
theorem baseQ_tu_literal_disproof :
    ¬ ∀ (I F K H : Type) [Fintype I] [Fintype F] [Fintype K] [Fintype H]
        [DecidableEq I] [DecidableEq F] [DecidableEq K] [DecidableEq H]
        [Nonempty I] [Nonempty F] [Nontrivial K] [Nonempty H]
        (h : ℕ), 1 ≤ h → ∀ (Ω : F → H) (x : I → F → Bool) (y : I → K),
        IsOneHotEncoded Ω x → (baseQMatrix h x y).IsTotallyUnimodular := fun hAll ↦
  (oneHotCounterexample_not_tu (h := 1) le_rfl).1
    (hAll (Fin 3) (Fin 3 × Bool) (Fin 2) (Fin 3) 1 le_rfl Prod.fst
      oneHotCounterexampleX oneHotCounterexampleY oneHotCounterexample_isOneHotEncoded)

/-- Non-vacuity witness for the one-hot counterexample at `h = 1`: all standing hypotheses hold
jointly with a nontrivial branching binary tree in `baseQPolytope 1` (branching at root `1` on
feature `(2, true)`, classifying `i = 0` at leaf `2` with class `0` and `i = 1, 2` at leaf `3`
with class `1`), while `baseQMatrix 1` is non-TU. -/
theorem oneHotCounterexample_standingHypotheses_nonempty :
    ∃ (h : ℕ) (_ : 1 ≤ h) (pt : CutPoint (Fin 3) (Fin 3 × Bool) (Fin 2)),
      IsOneHotEncoded Prod.fst oneHotCounterexampleX ∧ IsCutBinary h pt ∧
      pt ∈ baseQPolytope h oneHotCounterexampleX oneHotCounterexampleY ∧
      (∃ v ∈ branchSet h, ∃ f, pt.b v f = 1) ∧
      (∀ i, ∃ v ∈ leafSet h, pt.s i v = 1) ∧
      Function.Surjective oneHotCounterexampleY ∧
      ¬ (baseQMatrix h oneHotCounterexampleX oneHotCounterexampleY).IsTotallyUnimodular := by
  let pt : CutPoint (Fin 3) (Fin 3 × Bool) (Fin 2) :=
    { b := fun v fb ↦ if v = 1 ∧ fb = (2, true) then 1 else 0
      w := fun v k ↦ if (v = 2 ∧ k = 0) ∨ (v = 3 ∧ k = 1) then 1 else 0
      p := fun v ↦ if v = 2 ∨ v = 3 then 1 else 0
      s := fun i v ↦ if (i.1 = 0 ∧ v = 2) ∨ (i.1 ≠ 0 ∧ v = 3) then 1 else 0
      q := fun i v ↦ if v = 1 ∨ (i.1 = 0 ∧ v = 2) ∨ (i.1 ≠ 0 ∧ v = 3) then 1 else 0 }
  have hv1 : vertexSet 1 = {1, 2, 3} := by
    ext v; rw [mem_vertexSet]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hl1 : leafSet 1 = {2, 3} := by
    ext v; rw [mem_leafSet]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hnv : ∀ {v : ℕ}, v ∉ vertexSet 1 → v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 := by
    rw [hv1]; intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact ⟨hv.1, hv.2.1, hv.2.2⟩
  refine ⟨1, le_rfl, pt, oneHotCounterexample_isOneHotEncoded, ?_, ?_,
    ⟨1, one_mem_branchSet le_rfl, (2, true), by simp [pt]⟩,
    fun i ↦ by fin_cases i <;> [exact ⟨2, hl1 ▸ by simp, by simp [pt]⟩;
      exact ⟨3, hl1 ▸ by simp, by simp [pt]⟩; exact ⟨3, hl1 ▸ by simp, by simp [pt]⟩],
    oneHotCounterexampleY_surjective, (oneHotCounterexample_not_tu le_rfl).1⟩
  · rw [isCutBinary_def, isBaseBinary_def]
    exact ⟨⟨fun v _ fb ↦ Optimization.isBinary_ite _, fun v _ k ↦ Optimization.isBinary_ite _,
      fun i v _ ↦ Optimization.isBinary_ite _⟩, fun i v _ ↦ Optimization.isBinary_ite _⟩
  · rw [mem_baseQPolytope, isBaseQ_def, isBasePoint_def, isValidQ_def, satisfiesQBranching_def]
    refine ⟨⟨fun v hv fb ↦ by simp [pt, (hnv hv).1],
        fun v hv k ↦ by have h := hnv hv; simp [pt, h.2.1, h.2.2],
        fun v hv ↦ by have h := hnv hv; simp [pt, h.2.1, h.2.2],
        fun i v hv ↦ by have h := hnv hv; simp [pt, h.2.1, h.2.2],
        fun v _ fb ↦ by simp [pt]; split_ifs <;> norm_num,
        fun v _ k ↦ by simp [pt]; split_ifs <;> norm_num,
        fun v _ ↦ by simp [pt]; split_ifs <;> norm_num,
        fun i v _ ↦ by simp [pt]; split_ifs <;> norm_num,
        fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv fb ↦ ?_, fun i v hv ↦ ?_⟩,
      ⟨fun i v hv ↦ by have h := hnv hv; simp [pt, h.1, h.2.1, h.2.2],
        fun i v _ ↦ by simp [pt]; split_ifs <;> norm_num⟩,
      fun i v hv ↦ ?_⟩
    · rw [hv1] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [pt]
    · rw [hv1] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · simp [pt, pathToRoot_one]
      · have hp2 : pathToRoot 2 = {2, 1} := by
          rw [pathToRoot_of_one_lt (by omega), show (2 / 2 : ℕ) = 1 by rfl, pathToRoot_one]
        rw [hp2, Finset.sum_pair (by decide)]; simp [pt]
      · have hp3 : pathToRoot 3 = {3, 1} := by
          rw [pathToRoot_of_one_lt (by omega), show (3 / 2 : ℕ) = 1 by rfl, pathToRoot_one]
        rw [hp3, Finset.sum_pair (by decide)]; simp [pt]
    · rw [hl1] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [pt]
    · rw [hv1] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      fin_cases i <;> rcases hv with rfl | rfl | rfl <;> simp [pt]
    · rw [mem_branchSet] at hv; have : v = 1 := by omega
      subst this; rw [leftChild_apply, rightChild_apply]
      have hsub : ∀ {P : Fin 3 × Bool → Prop} [DecidablePred P], P (2, true) →
          (1 : ℝ) ≤ ∑ fb with P fb, pt.b 1 fb := fun {P} _ hP ↦ by
        have hle := Finset.single_le_sum (s := Finset.univ.filter P)
          (f := fun fb ↦ pt.b 1 fb) (fun fb _ ↦ by simp [pt]; split_ifs <;> norm_num)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
        simpa [pt] using hle
      fin_cases i
      · refine ⟨hsub ?_, Finset.sum_nonneg fun _ _ ↦ by simp [pt]; split_ifs <;> norm_num⟩
        simp [oneHotCounterexampleX]
      · refine ⟨Finset.sum_nonneg fun _ _ ↦ by simp [pt]; split_ifs <;> norm_num, hsub ?_⟩
        simp [oneHotCounterexampleX]
      · refine ⟨Finset.sum_nonneg fun _ _ ↦ by simp [pt]; split_ifs <;> norm_num, hsub ?_⟩
        simp [oneHotCounterexampleX]

end BaseQRefutation

section BaseTUAndIntegrality

private lemma mem_pathToRoot_iff_le_of_mem {v u w : ℕ} (hu : u ∈ pathToRoot v) :
    w ∈ pathToRoot u ↔ w ∈ pathToRoot v ∧ w ≤ u := by
  refine ⟨fun hwu ↦ ⟨pathToRoot_trans hwu hu, (mem_pathToRoot_le hwu).2⟩, fun h ↦ ?_⟩
  induction v using Nat.strong_induction_on with | _ v ih =>
    rcases le_or_gt v 1 with hv | hv
    · rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · simp at hu
      · simp only [pathToRoot_one, Finset.mem_singleton] at hu h; rw [h.1, hu]; simp
    · rw [pathToRoot_of_one_lt hv, Finset.mem_insert] at hu
      have hwv := h.1; rw [pathToRoot_of_one_lt hv, Finset.mem_insert] at hwv
      rcases hu with rfl | hu'
      · rcases hwv with rfl | hw' <;> [exact self_mem_pathToRoot (by omega);
          (rw [pathToRoot_of_one_lt hv, Finset.mem_insert]; exact Or.inr hw')]
      · have := (mem_pathToRoot_le hu').2
        rcases hwv with rfl | hw' <;> [exact absurd h.2 (by omega);
          exact ih (v / 2) (by omega) hu' ⟨hw', h.2⟩]

private lemma sum_neg_one_pow_card_filter_le (T : Finset ℕ) :
    ∑ u ∈ T, (-1 : ℤ) ^ (T.filter fun w ↦ w ≤ u).card = if T.card % 2 = 0 then 0 else -1 := by
  induction hcard : T.card generalizing T with
  | zero => rw [Finset.card_eq_zero.mp hcard]; simp
  | succ n ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m := T.max' hne; let T' := T.erase m; have hm_mem : m ∈ T := Finset.max'_mem T hne
    have hT'_card : T'.card = n := by rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    have hfm : (T.filter fun w ↦ w ≤ m) = T := by
      ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact Finset.le_max' T w
    have hfeq : ∀ u ∈ T', (T.filter fun w ↦ w ≤ u) = T'.filter fun w ↦ w ≤ u := fun u hu ↦ by
      have hum : u < m := lt_of_le_of_ne (Finset.le_max' T u (Finset.mem_of_mem_erase hu))
        (Finset.ne_of_mem_erase hu)
      ext w; simp only [Finset.mem_filter, Finset.mem_erase, T']
      exact ⟨fun ⟨hwT, hwu⟩ ↦ ⟨⟨by omega, hwT⟩, hwu⟩, fun ⟨⟨_, hwT⟩, hwu⟩ ↦ ⟨hwT, hwu⟩⟩
    rw [← Finset.add_sum_erase T _ hm_mem, hfm, Finset.sum_congr rfl fun u hu ↦ by rw [hfeq u hu],
      ih T' hT'_card, hcard]
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
    · have hpow : (-1 : ℤ) ^ (n + 1) = -1 := by
        rw [← Nat.div_add_mod n 2, hn0, add_zero, pow_add, pow_mul]; norm_num
      rw [hpow, ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
    · have hpow : (-1 : ℤ) ^ (n + 1) = 1 := by
        rw [show n + 1 = 2 * (n / 2 + 1) by omega, pow_mul]; norm_num
      rw [hpow, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; ring

/-- `pathMatrix h` admits an equitable column bicoloring on every column subset
(`main.tex:679, 1891`). -/
theorem pathMatrix_hasEquitableColBicoloringOn (h : ℕ) (S : Finset (Vtx h)) :
    (pathMatrix h).HasEquitableColBicoloringOn S := by
  rw [Matrix.hasEquitableColBicoloringOn_iff]
  refine ⟨fun u ↦ if u ∈ S then (-1 : ℤ) ^ (S.filter fun w ↦ w.1 ∈ pathToRoot u.1).card else 0,
    fun u hu ↦ by simp [hu, neg_one_pow_eq_or], fun u hu ↦ by simp [hu], fun v ↦ ?_⟩
  let T : Finset (Vtx h) := S.filter fun u ↦ u.1 ∈ pathToRoot v.1
  have hsum1 : ∑ u ∈ S, pathMatrix h v u *
      (if u ∈ S then (-1 : ℤ) ^ (S.filter fun w ↦ w.1 ∈ pathToRoot u.1).card else 0) =
      ∑ u ∈ T, (-1 : ℤ) ^ (S.filter fun w ↦ w.1 ∈ pathToRoot u.1).card := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun u hu ↦ by
      simp only [hu, ↓reduceIte, pathMatrix_apply]; split_ifs <;> simp
  have hsum2 : ∑ u ∈ T, (-1 : ℤ) ^ (S.filter fun w ↦ w.1 ∈ pathToRoot u.1).card =
      ∑ u ∈ T, (-1 : ℤ) ^ (T.filter fun w ↦ w.1 ≤ u.1).card :=
    Finset.sum_congr rfl fun u hu ↦ by
      have hu_path := (Finset.mem_filter.mp hu).2
      congr 2; ext w; simp only [Finset.mem_filter, T]
      exact ⟨fun ⟨hwS, hwu⟩ ↦ let hw := (mem_pathToRoot_iff_le_of_mem hu_path).mp hwu;
          ⟨⟨hwS, hw.1⟩, hw.2⟩,
        fun ⟨⟨hwS, hwv⟩, hwu⟩ ↦ ⟨hwS, (mem_pathToRoot_iff_le_of_mem hu_path).mpr ⟨hwv, hwu⟩⟩⟩
  have hsum3 : ∑ u ∈ T, (-1 : ℤ) ^ (T.filter fun w ↦ w.1 ≤ u.1).card =
      ∑ u ∈ T.image Subtype.val, (-1 : ℤ) ^ ((T.image Subtype.val).filter fun w ↦ w ≤ u).card := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [Finset.filter_image, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [hsum1, hsum2, hsum3, sum_neg_one_pow_card_filter_le]; split_ifs <;> decide

/-- The path incidence matrix `pathMatrix h` is totally unimodular for every tree height `h`. -/
theorem pathMatrix_isTotallyUnimodular (h : ℕ) : (pathMatrix h).IsTotallyUnimodular :=
  Matrix.isTotallyUnimodular_of_forall_hasEquitableColBicoloringOn
    (pathMatrix_hasEquitableColBicoloringOn h)

private lemma fromCols_unitlike {m n n' : Type*} [DecidableEq m]
    {A : Matrix m n ℤ} {B : Matrix m n' ℤ} (hA : A.IsTotallyUnimodular)
    (hB : Nonempty m → ∀ j : n', ∃ i : m, ∃ s : SignType, (fun r ↦ B r j) = Pi.single i s.cast) :
    (Matrix.fromCols A B).IsTotallyUnimodular := by
  rw [← Matrix.transpose_isTotallyUnimodular_iff, Matrix.transpose_fromCols]
  exact hA.transpose.fromRows_unitlike fun hm j ↦ hB hm j

/-- The `BASE` constraint matrix `baseMatrix h y` is totally unimodular for every `h`, `I`, `F`,
`K`, and `y : I → K`. -/
theorem baseMatrix_isTotallyUnimodular (h : ℕ) {I F K : Type*}
    [DecidableEq F] [DecidableEq K] [DecidableEq I] (y : I → K) :
    (baseMatrix (F := F) h y).IsTotallyUnimodular := by
  classical
  let M₁ : Matrix (Vtx h ⊕ Vtx h) (Vtx h) ℤ :=
    Matrix.fromRows (1 : Matrix (Vtx h) (Vtx h) ℤ) (pathMatrix h)
  have hM₁ : M₁.IsTotallyUnimodular :=
    (Matrix.one_fromRows_isTotallyUnimodular_iff (pathMatrix h)).mpr
      (pathMatrix_isTotallyUnimodular h)
  let Wcol : Matrix (Vtx h ⊕ Vtx h) (Vtx h × K) ℤ :=
    Matrix.of fun r p ↦ if r = Sum.inl p.1 then -1 else 0
  let M₂ := Matrix.fromCols M₁ Wcol
  have hM₂ : M₂.IsTotallyUnimodular := fromCols_unitlike hM₁ fun _ ⟨v, _⟩ ↦
    ⟨Sum.inl v, -1, funext fun r ↦ by by_cases hr : r = Sum.inl v <;> simp [Wcol, hr]⟩
  let R₄ : Matrix (Vtx h × I) (Vtx h ⊕ (Vtx h × K)) ℤ := Matrix.of fun vi c ↦ match c with
    | Sum.inl _ => 0 | Sum.inr uk => if uk.1 = vi.1 ∧ uk.2 = y vi.2 then -1 else 0
  let M₃ := Matrix.fromRows M₂ R₄
  have hM₃ : M₃.IsTotallyUnimodular := hM₂.fromRows_unitlike fun _ ⟨v, i⟩ ↦
    ⟨Sum.inr (v, y i), -1, funext fun c ↦ by
      rcases c with u | ⟨u, k⟩ <;> [simp [R₄];
        (simp only [R₄, Matrix.of_apply, Pi.single_apply, Sum.inr.injEq, Prod.ext_iff];
          split_ifs <;> rfl)]⟩
  let Scol : Matrix ((Vtx h ⊕ Vtx h) ⊕ (Vtx h × I)) (Vtx h × I) ℤ :=
    Matrix.of fun r vi ↦ match r with
    | Sum.inl _ => 0 | Sum.inr ui => if ui.1 = vi.1 ∧ ui.2 = vi.2 then 1 else 0
  let M₄ := Matrix.fromCols M₃ Scol
  have hM₄ : M₄.IsTotallyUnimodular := fromCols_unitlike hM₃ fun _ ⟨v, i⟩ ↦
    ⟨Sum.inr (v, i), 1, funext fun r ↦ by
      rcases r with r₀ | ⟨u, i'⟩ <;> [simp [Scol];
        (simp only [Scol, Matrix.of_apply, Pi.single_apply, Sum.inr.injEq, Prod.ext_iff];
          split_ifs <;> rfl)]⟩
  let Bcol : Matrix ((Vtx h ⊕ Vtx h) ⊕ (Vtx h × I)) (Vtx h × F) ℤ := Matrix.of fun r vf ↦
    match r with | Sum.inl (Sum.inr u) => if u = vf.1 then 1 else 0 | _ => 0
  let M₅ := Matrix.fromCols M₄ Bcol
  have hM₅ : M₅.IsTotallyUnimodular := fromCols_unitlike hM₄ fun _ ⟨v, _⟩ ↦
    ⟨Sum.inl (Sum.inr v), 1, funext fun r ↦ by
      rcases r with (u | u) | ⟨u, i⟩ <;>
        [simp [Bcol]; (by_cases hu : u = v <;> simp [Bcol, hu]); simp [Bcol]]⟩
  let R₃ : Matrix (Lf h × F) (((Vtx h ⊕ (Vtx h × K)) ⊕ (Vtx h × I)) ⊕ (Vtx h × F)) ℤ :=
    Matrix.of fun vf c ↦ match c with
      | Sum.inr uf => if uf.1.1 = vf.1.1 ∧ uf.2 = vf.2 then 1 else 0 | _ => 0
  let M₆ := Matrix.fromRows M₅ R₃
  have hM₆ : M₆.IsTotallyUnimodular := hM₅.fromRows_unitlike fun _ ⟨v, f⟩ ↦
    ⟨Sum.inr (⟨v.1, leafSet_subset_vertexSet h v.2⟩, f), 1, funext fun c ↦ by
      rcases c with ((u | ⟨u, k⟩) | ⟨u, i⟩) | ⟨u, f'⟩ <;> [simp [R₃]; simp [R₃]; simp [R₃];
        (simp only [R₃, Matrix.of_apply, Pi.single_apply, Sum.inr.injEq, Prod.ext_iff,
          Subtype.ext_iff]; split_ifs <;> rfl)]⟩
  let rowMap : BaseRow h I F → ((Vtx h ⊕ Vtx h) ⊕ (Vtx h × I)) ⊕ (Lf h × F) := fun
    | .inl v => .inl (.inl (.inl v)) | .inr (.inl v) => .inl (.inl (.inr v))
    | .inr (.inr (.inl vf)) => .inr vf | .inr (.inr (.inr vi)) => .inl (.inr vi)
  let colMap : BaseCol h I F K → ((Vtx h ⊕ (Vtx h × K)) ⊕ (Vtx h × I)) ⊕ (Vtx h × F) := fun
    | .inl v => .inl (.inl (.inl v)) | .inr (.inl vk) => .inl (.inl (.inr vk))
    | .inr (.inr (.inl vf)) => .inr vf | .inr (.inr (.inr vi)) => .inl (.inr vi)
  have heq : baseMatrix (F := F) h y = M₆.submatrix rowMap colMap := by
    ext r c
    rcases r with v | v | ⟨v, f⟩ | ⟨v, i⟩ <;> rcases c with u | ⟨u, k⟩ | ⟨u, f'⟩ | ⟨u, i'⟩
    all_goals simp only [baseMatrix_def, Matrix.submatrix_apply, Matrix.of_apply, rowMap, colMap,
      M₆, M₅, M₄, M₃, M₂, M₁, Wcol, R₄, Scol, Bcol, R₃, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.one_apply, Sum.inl.injEq]
    all_goals first | rfl | (split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1 |
        exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2 | exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1)
  exact heq ▸ hM₆.submatrix rowMap colMap

/-- Every column subset of the `BASE` constraint matrix `baseMatrix h y` admits an equitable
column bicoloring (`main.tex:676-729`). -/
theorem baseMatrix_hasEquitableColBicoloringOn (h : ℕ) {I F K : Type*}
    [DecidableEq F] [DecidableEq K] [DecidableEq I] (y : I → K)
    (J : Finset (BaseCol h I F K)) :
    (baseMatrix (F := F) h y).HasEquitableColBicoloringOn J :=
  (baseMatrix_isTotallyUnimodular h y).hasEquitableColBicoloringOn J

private noncomputable def nonBinaryCount {α : Type*} [Fintype α] (v : α → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun j ↦ ¬ Optimization.IsBinary (v j)).card

private def HasBinarySplit {α : Type*} (S : Set (α → ℝ)) (v : α → ℝ) : Prop :=
  ∃ v₁ ∈ S, ∃ v₂ ∈ S, ∃ t ∈ Set.Ioo (0 : ℝ) 1, v = t • v₁ + (1 - t) • v₂ ∧
    ∃ j₀, ¬ Optimization.IsBinary (v j₀) ∧
      Optimization.IsBinary (v₁ j₀) ∧ Optimization.IsBinary (v₂ j₀)

private lemma Ioo_of_mem_Icc_not_isBinary {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hnb : ¬ Optimization.IsBinary t) : t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne ht.1 (fun h ↦ hnb (Or.inl h.symm)), lt_of_le_of_ne ht.2 (fun h ↦ hnb (Or.inr h))⟩

private lemma split_unchanged_bounds {x t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (ht1 : t ≤ 1) :
    0 ≤ x - t * x ∧ x - t * x ≤ 1 - t :=
  ⟨by nlinarith [hx.1, ht1], by nlinarith [hx.2, ht1]⟩

private lemma split_zero_bounds {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ 1 - t) :
    0 ≤ x - t * 0 ∧ x - t * 0 ≤ 1 - t := by simpa using ⟨hx, hxt⟩

private lemma split_div_bounds {x t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≤ 1) :
    0 ≤ x - t * (x / t) ∧ x - t * (x / t) ≤ 1 - t := by
  rw [mul_div_cancel₀ _ ht0, sub_self]; exact ⟨le_rfl, sub_nonneg.mpr ht1⟩

private lemma binary_preserved_of_convex_comb {α : Type*} {v v₁ v₂ : α → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hbox₁ : ∀ j, v₁ j ∈ Set.Icc (0 : ℝ) 1) (hbox₂ : ∀ j, v₂ j ∈ Set.Icc (0 : ℝ) 1)
    (hcomb : v = t • v₁ + (1 - t) • v₂) (j : α) (hj : Optimization.IsBinary (v j)) :
    Optimization.IsBinary (v₁ j) ∧ Optimization.IsBinary (v₂ j) := by
  have hc : v j = t * v₁ j + (1 - t) * v₂ j := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb j
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hmul0 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → t * a + (1 - t) * b = 0 → a = 0 ∧ b = 0 := by
    intro a b ha hb _; have := mul_nonneg ht0.le ha; have := mul_nonneg h1t.le hb
    exact ⟨(mul_eq_zero.mp (by linarith)).resolve_left ht0.ne',
      (mul_eq_zero.mp (by linarith)).resolve_left h1t.ne'⟩
  rcases hj with h0 | h1
  · obtain ⟨ha, hb⟩ := hmul0 (hbox₁ j).1 (hbox₂ j).1 (by linarith); exact ⟨Or.inl ha, Or.inl hb⟩
  · obtain ⟨ha, hb⟩ := hmul0 (sub_nonneg.mpr (hbox₁ j).2) (sub_nonneg.mpr (hbox₂ j).2) (by linarith)
    exact ⟨Or.inr (sub_eq_zero.mp ha).symm, Or.inr (sub_eq_zero.mp hb).symm⟩

private lemma extremePoints_isBinary_of_split {α : Type*} {S : Set (α → ℝ)}
    (hsplit : ∀ v ∈ S, (¬ ∀ j, Optimization.IsBinary (v j)) → HasBinarySplit S v)
    {v : α → ℝ} (hv : v ∈ Set.extremePoints ℝ S) (j : α) : Optimization.IsBinary (v j) := by
  by_contra hnb
  obtain ⟨u₁, hu₁, u₂, hu₂, t, ht, hcomb, j₀, hj₀_nb, hj₀_1, _⟩ :=
    hsplit v (extremePoints_subset hv) fun hAll ↦ hnb (hAll j)
  obtain ⟨rfl, _⟩ := (mem_extremePoints.mp hv).2 u₁ hu₁ u₂ hu₂
    ⟨t, 1 - t, ht.1, sub_pos.mpr ht.2, add_sub_cancel t 1, hcomb.symm⟩
  exact hj₀_nb hj₀_1

private lemma convexHull_binary_eq_of_split {α : Type*} [Finite α] {S : Set (α → ℝ)}
    (hconv : Convex ℝ S) (hbox : ∀ v ∈ S, ∀ j, v j ∈ Set.Icc (0 : ℝ) 1)
    (hsplit : ∀ v ∈ S, (¬ ∀ j, Optimization.IsBinary (v j)) → HasBinarySplit S v) :
    convexHull ℝ {v ∈ S | ∀ j, Optimization.IsBinary (v j)} = S := by
  classical
  let _ := Fintype.ofFinite α; let B := {v ∈ S | ∀ j, Optimization.IsBinary (v j)}
  refine Set.Subset.antisymm (convexHull_min (fun _ hx ↦ hx.1) hconv) ?_
  have hlt : ∀ {v₁ v : α → ℝ}, (∀ j, Optimization.IsBinary (v j) → Optimization.IsBinary (v₁ j)) →
      ∀ j₀, ¬ Optimization.IsBinary (v j₀) → Optimization.IsBinary (v₁ j₀) →
      nonBinaryCount v₁ < nonBinaryCount v := fun hpres j₀ hj₀_nb hj₀_b ↦
    Finset.card_lt_card ⟨fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hb ↦ (Finset.mem_filter.mp hj).2 (hpres j hb)⟩,
      fun hsub ↦ (Finset.mem_filter.mp
        (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_nb⟩))).2 hj₀_b⟩
  have hstrong : ∀ n : ℕ, ∀ v ∈ S, nonBinaryCount v = n → v ∈ convexHull ℝ B := fun n ↦ by
    induction n using Nat.strong_induction_on with | _ n ih =>
      intro v hv hn; by_cases hbin : ∀ j, Optimization.IsBinary (v j)
      · exact subset_convexHull ℝ B ⟨hv, hbin⟩
      · obtain ⟨u₁, hu₁, u₂, hu₂, t, ht, hcomb, j₀, hj₀_nb, hj₀_1, hj₀_2⟩ := hsplit v hv hbin
        have hp := binary_preserved_of_convex_comb ht.1 ht.2 (hbox u₁ hu₁) (hbox u₂ hu₂) hcomb
        rw [hcomb]; exact (convex_convexHull ℝ B)
          (ih _ (hn ▸ hlt (fun j hj ↦ (hp j hj).1) j₀ hj₀_nb hj₀_1) u₁ hu₁ rfl)
          (ih _ (hn ▸ hlt (fun j hj ↦ (hp j hj).2) j₀ hj₀_nb hj₀_2) u₂ hu₂ rfl)
          ht.1.le (sub_pos.mpr ht.2).le (add_sub_cancel t 1)
  exact fun v hv ↦ hstrong (nonBinaryCount v) v hv rfl

private lemma integerHull_eq_of_convexHull_binary {α : Type*} {S : Set (α → ℝ)}
    (hbox : ∀ v ∈ S, ∀ j, v j ∈ Set.Icc (0 : ℝ) 1)
    (hbin : convexHull ℝ {v ∈ S | ∀ j, Optimization.IsBinary (v j)} = S) :
    integerHull S = S := by
  rw [integerHull_def]
  have heq : S ∩ intPoints α = {v ∈ S | ∀ j, Optimization.IsBinary (v j)} := by
    ext v; rw [Set.mem_inter_iff, mem_intPoints_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hv, hz⟩ ↦ ⟨hv, fun j ↦ ?_⟩, fun ⟨hv, hb⟩ ↦ ⟨hv, fun j ↦ ?_⟩⟩
    · obtain ⟨z, hzj⟩ := hz j; have hb := hbox v hv j; rw [← hzj] at hb
      have h0 : (0 : ℤ) ≤ z := by exact_mod_cast hb.1
      have h1 : z ≤ (1 : ℤ) := by exact_mod_cast hb.2
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
        [exact Or.inl (by simpa using hzj.symm); exact Or.inr (by simpa using hzj.symm)]
    · rcases hb j with h0 | h1 <;> [exact ⟨0, by simp [h0]⟩; exact ⟨1, by simp [h1]⟩]
  rw [heq, hbin]

private lemma exists_split_fiber {α β : Type*}
    {S : Set (α → ℝ)} {T : Set ((α ⊕ β) → ℝ)} {cap : (α → ℝ) → β → ℝ}
    (hT_iff : ∀ w : (α ⊕ β) → ℝ, w ∈ T ↔ (w ∘ Sum.inl) ∈ S ∧
      ∀ c, w (Sum.inr c) ∈ Set.Icc (0 : ℝ) 1 ∧ w (Sum.inr c) ≤ cap (w ∘ Sum.inl) c)
    (hS_split : ∀ u ∈ S, (¬ ∀ j, Optimization.IsBinary (u j)) → HasBinarySplit S u)
    (hcap_lin : ∀ u u₁ u₂ : α → ℝ, ∀ t : ℝ, u = t • u₁ + (1 - t) • u₂ →
      ∀ c, cap u c = t * cap u₁ c + (1 - t) * cap u₂ c)
    (hcap_bdd : ∀ u ∈ S, ∀ c, 0 ≤ cap u c ∧ cap u c ≤ 1)
    (hcap_bin : ∀ u ∈ S, (∀ j, Optimization.IsBinary (u j)) → ∀ c, Optimization.IsBinary (cap u c))
    {w : (α ⊕ β) → ℝ} (hw : w ∈ T) (hnb : ¬ ∀ j, Optimization.IsBinary (w j)) :
    HasBinarySplit T w := by
  classical
  obtain ⟨hw_base, hw_q⟩ := (hT_iff w).mp hw
  by_cases hbin_inl : ∀ j₀, Optimization.IsBinary (w (Sum.inl j₀))
  · push Not at hnb; rcases hnb with ⟨j₀ | c₀, hj⟩
    · exact False.elim (hj (hbin_inl j₀))
    · obtain ⟨ht0, ht1⟩ := Ioo_of_mem_Icc_not_isBinary (hw_q c₀).1 hj
      have hB1 : cap (w ∘ Sum.inl) c₀ = 1 :=
        (hcap_bin _ hw_base hbin_inl c₀).elim (fun _ ↦ False.elim (by linarith [(hw_q c₀).2])) id
      have hupd : ∀ val ∈ Set.Icc (0 : ℝ) 1, Function.update w (Sum.inr c₀) val ∈ T :=
        fun val hval ↦ (hT_iff _).mpr ⟨by simpa using hw_base, fun c' ↦ by
          rw [show Function.update w (Sum.inr c₀) val ∘ Sum.inl = w ∘ Sum.inl by ext j; simp]
          by_cases h : c' = c₀ <;> [simp [h, hB1, hval.1, hval.2]; simpa [h] using hw_q c']⟩
      let w₁ := Function.update w (Sum.inr c₀) 1; let w₂ := Function.update w (Sum.inr c₀) 0
      refine ⟨w₁, hupd 1 ⟨zero_le_one, le_rfl⟩, w₂, hupd 0 ⟨le_rfl, zero_le_one⟩,
        w (Sum.inr c₀), ⟨ht0, ht1⟩, ?_, Sum.inr c₀, hj, by simp [w₁], by simp [w₂]⟩
      ext j'; by_cases hjj : j' = Sum.inr c₀ <;> simp [w₁, w₂, hjj]; ring
  · obtain ⟨u₁, hu₁, u₂, hu₂, t, ht, hcomb_u, j₀, hj₀_nb, hj₀_1, hj₀_2⟩ :=
      hS_split _ hw_base hbin_inl
    let lift (u : α → ℝ) : (α ⊕ β) → ℝ := Sum.elim u fun c ↦
      if cap (w ∘ Sum.inl) c = 0 then 0 else (w (Sum.inr c) / cap (w ∘ Sum.inl) c) * cap u c
    have hmem : ∀ {u}, u ∈ S → lift u ∈ T := fun {u} hu ↦ (hT_iff _).mpr ⟨hu, fun c ↦ by
      obtain ⟨hBu0, hBu1⟩ := hcap_bdd u hu c; dsimp only [lift, Sum.elim_inr]; split_ifs with hB0
      · exact ⟨⟨le_rfl, zero_le_one⟩, hBu0⟩
      · have hBp : 0 < cap (w ∘ Sum.inl) c := lt_of_le_of_ne (hcap_bdd _ hw_base c).1 (Ne.symm hB0)
        have hmul : (w (Sum.inr c) / cap (w ∘ Sum.inl) c) * cap u c ≤ cap u c := by
          simpa using mul_le_mul_of_nonneg_right ((div_le_one hBp).mpr (hw_q c).2) hBu0
        exact ⟨⟨mul_nonneg (div_nonneg (hw_q c).1.1 hBp.le) hBu0, hmul.trans hBu1⟩, hmul⟩⟩
    refine ⟨lift u₁, hmem hu₁, lift u₂, hmem hu₂, t, ht, ?_, Sum.inl j₀, hj₀_nb, hj₀_1, hj₀_2⟩
    ext (j | c)
    · exact congrFun hcomb_u j
    · have hB_eq := hcap_lin (w ∘ Sum.inl) u₁ u₂ t hcomb_u c
      simp only [lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr]
      split_ifs with hB0 <;> [linarith [(hw_q c).1.1,
        (hw_q c).2]; (rw [hB_eq] at hB0 ⊢; field_simp [hB0])]

private abbrev CoreCol (h : ℕ) (F K : Type*) : Type _ := Vtx h ⊕ (Vtx h × K) ⊕ (Vtx h × F)

private def corePolytopeVec (h : ℕ) {F K : Type*} [Fintype F] [Fintype K] :
    Set (CoreCol h F K → ℝ) :=
  {u | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧
       (∀ v : Vtx h, u (Sum.inl v) = ∑ k : K, u (Sum.inr (Sum.inl (v, k)))) ∧
       (∀ v : Vtx h, (∑ a ∈ (Finset.univ : Finset (Vtx h)).filter (fun a ↦ a.1 ∈ pathToRoot v.1),
         u (Sum.inl a)) + ∑ f : F, u (Sum.inr (Sum.inr (v, f))) = 1) ∧
       (∀ vf : Lf h × F,
         u (Sum.inr (Sum.inr (⟨vf.1.1, leafSet_subset_vertexSet h vf.1.2⟩, vf.2))) = 0)}

private lemma mk_core_split {h : ℕ} {F K : Type*} [Fintype F] [Fintype K]
    {u u₁ : CoreCol h F K → ℝ} (hu : u ∈ corePolytopeVec h) (hu₁ : u₁ ∈ corePolytopeVec h)
    {j₀ : CoreCol h F K} (hj₀_nb : ¬ Optimization.IsBinary (u j₀)) (hj₀_1 : u₁ j₀ = 1)
    (hbox₂ : ∀ j, 0 ≤ u j - u j₀ * u₁ j ∧ u j - u j₀ * u₁ j ≤ 1 - u j₀) :
    HasBinarySplit (corePolytopeVec h) u := by
  classical
  let t : ℝ := u j₀; obtain ⟨ht0, ht1⟩ := Ioo_of_mem_Icc_not_isBinary (hu.1 j₀) hj₀_nb
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let u₂ : CoreCol h F K → ℝ := fun j ↦ (u j - t * u₁ j) / (1 - t)
  have hcomb : u = t • u₁ + (1 - t) • u₂ := by
    ext j; simp only [u₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [h1t.ne']; ring
  refine ⟨u₁, hu₁, u₂, ⟨fun j ↦ ⟨div_nonneg (hbox₂ j).1 h1t.le, (div_le_one h1t).mpr (hbox₂ j).2⟩,
    fun v ↦ by simp only [u₂, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← hu.2.1 v, ← hu₁.2.1 v],
    fun v ↦ by
      have hS : (∑ a ∈ (Finset.univ : Finset (Vtx h)).filter (fun a ↦ a.1 ∈ pathToRoot v.1),
          (u (Sum.inl a) - t * u₁ (Sum.inl a))) + ∑ f : F,
          (u (Sum.inr (Sum.inr (v, f))) - t * u₁ (Sum.inr (Sum.inr (v, f)))) = 1 - t := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; nlinarith [hu.2.2.1 v, hu₁.2.2.1 v]
      simp only [u₂, div_eq_mul_inv, ← Finset.sum_mul, ← add_mul, hS, mul_inv_cancel₀ h1t.ne'],
    fun vf ↦ by simp only [u₂, hu.2.2.2 vf, hu₁.2.2.2 vf, mul_zero, sub_self, zero_div]⟩,
    t, ⟨ht0, ht1⟩, hcomb, j₀, hj₀_nb, hj₀_1 ▸ Optimization.isBinary_one, by simp [u₂, t, hj₀_1]⟩

private lemma le_one_sub_of_sum_eq_one {α : Type*} [Fintype α] {g : α → ℝ}
    (hg0 : ∀ a, 0 ≤ g a) (hsum : ∑ a, g a = 1) {a₀ a : α} (hne : a ≠ a₀) :
    g a ≤ 1 - g a₀ := by
  classical
  have := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a₀)
  have := Finset.single_le_sum (s := Finset.univ.erase a₀) (fun x _ ↦ hg0 x)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩); linarith

private lemma split_core_p {h : ℕ} {F K : Type*} [Fintype F] [Fintype K]
    {u : CoreCol h F K → ℝ} (hu : u ∈ corePolytopeVec h)
    {u₀ : Vtx h} (hu₀_frac : ¬ Optimization.IsBinary (u (Sum.inl u₀)))
    (hu₀_min : ∀ a : Vtx h, a.1 < u₀.1 → Optimization.IsBinary (u (Sum.inl a))) :
    HasBinarySplit (corePolytopeVec h) u := by
  classical
  have ⟨hbox, h1, h2, h3⟩ := hu; let t : ℝ := u (Sum.inl u₀)
  obtain ⟨ht0, ht1⟩ := Ioo_of_mem_Icc_not_isBinary (hbox (Sum.inl u₀)) hu₀_frac
  have hu₀_path : u₀.1 ∈ pathToRoot u₀.1 := self_mem_pathToRoot (mem_vertexSet.mp u₀.2).1
  have hu₀_anc : ∀ a : Vtx h, a.1 ∈ pathToRoot u₀.1 → a ≠ u₀ → u (Sum.inl a) = 0 := fun a ha hne ↦
    (hu₀_min a (lt_of_le_of_ne (mem_pathToRoot_le ha).2 (fun he ↦ hne (Subtype.ext he)))).elim id
      fun _ ↦ False.elim (by
        let Au : Finset (Vtx h) := Finset.univ.filter fun c ↦ c.1 ∈ pathToRoot u₀.1
        have := Finset.add_sum_erase Au (fun c ↦ u (Sum.inl c))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
        have := Finset.single_le_sum (s := Au.erase a) (fun c _ ↦ (hbox (Sum.inl c)).1)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀_path⟩⟩)
        have : 0 ≤ ∑ f : F, u (Sum.inr (Sum.inr (u₀, f))) := Finset.sum_nonneg fun f _ ↦ (hbox _).1
        linarith [h2 u₀])
  have hrem_le : ∀ v : Vtx h, u₀.1 ∈ pathToRoot v.1 →
      (if v = u₀ then 0 else u (Sum.inl v)) + ∑ f : F, u (Sum.inr (Sum.inr (v, f))) ≤ 1 - t := by
    intro v hv; let Av : Finset (Vtx h) := Finset.univ.filter fun c ↦ c.1 ∈ pathToRoot v.1
    have hu₀_Av : u₀ ∈ Av := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hv⟩
    have hle : t + (if v = u₀ then 0 else u (Sum.inl v)) ≤ ∑ c ∈ Av, u (Sum.inl c) := by
      by_cases hne : v = u₀
      · simpa [hne] using Finset.single_le_sum (fun c _ ↦ (hbox _).1) hu₀_Av
      · simp only [hne, ↓reduceIte]; rw [← Finset.add_sum_erase Av _ hu₀_Av]
        exact add_le_add le_rfl (Finset.single_le_sum (fun c _ ↦ (hbox _).1) (Finset.mem_erase.mpr
          ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            self_mem_pathToRoot (mem_vertexSet.mp v.2).1⟩⟩))
    have h2v := h2 v; change (∑ c ∈ Av, u (Sum.inl c)) + _ = 1 at h2v; linarith
  have hp_le : ∀ v : Vtx h, u₀.1 ∈ pathToRoot v.1 → v ≠ u₀ → u (Sum.inl v) ≤ 1 - t := fun v hv hn ↦
    by have : 0 ≤ ∑ f : F, u (Sum.inr (Sum.inr (v, f))) := Finset.sum_nonneg fun f _ ↦ (hbox _).1
       have hr := hrem_le v hv; simp only [hn, ↓reduceIte] at hr; linarith
  have hb_le : ∀ v : Vtx h, u₀.1 ∈ pathToRoot v.1 → ∀ f : F, u (Sum.inr (Sum.inr (v, f))) ≤ 1 - t :=
    fun v hv f ↦ (Finset.single_le_sum (s := Finset.univ)
      (fun f' _ ↦ (hbox (Sum.inr (Sum.inr (v, f')))).1) (Finset.mem_univ f)).trans (by
      have : 0 ≤ if v = u₀ then 0 else u (Sum.inl v) := by split_ifs <;> [rfl; exact (hbox _).1]
      linarith [hrem_le v hv])
  have hw_le_t : ∀ k : K, u (Sum.inr (Sum.inl (u₀, k))) ≤ t := fun k ↦ by
    have := Finset.single_le_sum (s := Finset.univ)
      (fun k' _ ↦ (hbox (Sum.inr (Sum.inl (u₀, k')))).1) (Finset.mem_univ k); linarith [h1 u₀]
  have hw_le_1t : ∀ v : Vtx h, u₀.1 ∈ pathToRoot v.1 → v ≠ u₀ → ∀ k : K,
      u (Sum.inr (Sum.inl (v, k))) ≤ 1 - t := fun v hv hne k ↦
    (Finset.single_le_sum (s := Finset.univ) (fun k' _ ↦ (hbox (Sum.inr (Sum.inl (v, k')))).1)
      (Finset.mem_univ k)).trans (by linarith [h1 v, hp_le v hv hne])
  let u₁ : CoreCol h F K → ℝ := fun
    | Sum.inl v => if v = u₀ then 1 else if u₀.1 ∈ pathToRoot v.1 then 0 else u (Sum.inl v)
    | Sum.inr (Sum.inl (v, k)) => if v = u₀ then u (Sum.inr (Sum.inl (v, k))) / t
        else if u₀.1 ∈ pathToRoot v.1 then 0 else u (Sum.inr (Sum.inl (v, k)))
    | Sum.inr (Sum.inr (v, f)) => if u₀.1 ∈ pathToRoot v.1 then 0 else u (Sum.inr (Sum.inr (v, f)))
  have hu₁_mem : u₁ ∈ corePolytopeVec h := by
    refine ⟨?_, ?_, ?_, fun ⟨lf, f⟩ ↦ by dsimp only [u₁]; split_ifs <;> [rfl; exact h3 (lf, f)]⟩
    · rintro (v | ⟨v, k⟩ | ⟨v, f⟩) <;> dsimp only [u₁]
      · split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩; exact hbox _]
      · by_cases hv : v = u₀
        · simp only [hv, ↓reduceIte]
          exact ⟨div_nonneg (hbox _).1 ht0.le, (div_le_one ht0).mpr (hw_le_t k)⟩
        · simp only [hv, ↓reduceIte]; split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact hbox _]
      · split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact hbox _]
    · intro v; by_cases hv : v = u₀
      · simp only [u₁, hv, ↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul, ← h1 u₀]
        exact (mul_inv_cancel₀ ht0.ne').symm
      · by_cases hsub : u₀.1 ∈ pathToRoot v.1 <;> simp [u₁, hv, hsub, h1 v]
    · intro v; let P : Finset (Vtx h) := Finset.univ.filter fun a ↦ a.1 ∈ pathToRoot v.1
      change (∑ a ∈ P, u₁ (Sum.inl a)) + ∑ f : F, u₁ (Sum.inr (Sum.inr (v, f))) = 1
      by_cases hsub : u₀.1 ∈ pathToRoot v.1
      · have hb0 : ∑ f : F, u₁ (Sum.inr (Sum.inr (v, f))) = 0 :=
          Finset.sum_eq_zero fun f _ ↦ by simp only [u₁, hsub, ↓reduceIte]
        have hrest : ∑ a ∈ P.erase u₀, u₁ (Sum.inl a) = 0 := Finset.sum_eq_zero fun a ha ↦ by
          have hne := Finset.ne_of_mem_erase ha
          have hm := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
          simp only [u₁, hne, ↓reduceIte]; split_ifs with ha_sub
          · rfl
          · exact hu₀_anc a ((mem_pathToRoot_iff_le_of_mem hsub).mpr ⟨hm, not_lt.mp fun hlt ↦
              ha_sub ((mem_pathToRoot_iff_le_of_mem hm).mpr ⟨hsub, hlt.le⟩)⟩) hne
        rw [← Finset.add_sum_erase P _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hsub⟩),
          hb0, hrest, add_zero, add_zero]; simp only [u₁, ↓reduceIte]
      · have hp_eq : ∑ a ∈ P, u₁ (Sum.inl a) = ∑ a ∈ P, u (Sum.inl a) :=
          Finset.sum_congr rfl fun a ha ↦ by
            have hn : u₀.1 ∉ pathToRoot a.1 :=
              fun hm ↦ hsub (pathToRoot_trans hm (Finset.mem_filter.mp ha).2)
            simp only [u₁, show a ≠ u₀ from fun he ↦ hn (he ▸ hu₀_path), hn, ↓reduceIte]
        have hb_eq : ∑ f : F, u₁ (Sum.inr (Sum.inr (v, f))) =
            ∑ f : F, u (Sum.inr (Sum.inr (v, f))) :=
          Finset.sum_congr rfl fun f _ ↦ by simp only [u₁, hsub, ↓reduceIte]
        rw [hp_eq, hb_eq]; exact h2 v
  refine mk_core_split hu hu₁_mem hu₀_frac (by simp [u₁]) fun j ↦ ?_
  rcases j with v | ⟨v, k⟩ | ⟨v, f⟩ <;> dsimp only [u₁]
  · by_cases hv : v = u₀ <;> simp only [hv, ↓reduceIte]
    · simp only [mul_one, sub_self]; exact ⟨le_rfl, sub_nonneg.mpr ht1.le⟩
    · by_cases hs : u₀.1 ∈ pathToRoot v.1 <;> simp only [hs, ↓reduceIte] <;>
        [exact split_zero_bounds (hbox _).1 (hp_le v hs hv);
          exact split_unchanged_bounds (hbox _) ht1.le]
  · by_cases hv : v = u₀ <;> simp only [hv, ↓reduceIte]
    · exact split_div_bounds ht0.ne' ht1.le
    · by_cases hs : u₀.1 ∈ pathToRoot v.1 <;> simp only [hs, ↓reduceIte] <;>
        [exact split_zero_bounds (hbox _).1 (hw_le_1t v hs hv k);
          exact split_unchanged_bounds (hbox _) ht1.le]
  · by_cases hs : u₀.1 ∈ pathToRoot v.1 <;> simp only [hs, ↓reduceIte] <;>
      [exact split_zero_bounds (hbox _).1 (hb_le v hs f);
        exact split_unchanged_bounds (hbox _) ht1.le]

private lemma split_core_simplex {h : ℕ} {F K α : Type*} [Fintype F] [Fintype K] [Fintype α]
    {u u₁ : CoreCol h F K → ℝ} (hu : u ∈ corePolytopeVec h) (hu₁ : u₁ ∈ corePolytopeVec h)
    {emb : α → CoreCol h F K} (hsum : ∑ a, u (emb a) = 1) (a₀ : α)
    (ha₀ : ¬ Optimization.IsBinary (u (emb a₀))) (h₁ : u₁ (emb a₀) = 1)
    (h₀ : ∀ a ≠ a₀, u₁ (emb a) = 0) (hrest : ∀ j, (∀ a, j ≠ emb a) → u₁ j = u j) :
    HasBinarySplit (corePolytopeVec h) u := by
  classical
  obtain ⟨_, ht1⟩ := Ioo_of_mem_Icc_not_isBinary (hu.1 (emb a₀)) ha₀
  refine mk_core_split hu hu₁ ha₀ h₁ fun j ↦ ?_
  by_cases hj : ∃ a, j = emb a
  · obtain ⟨a, rfl⟩ := hj; by_cases ha : a = a₀
    · subst ha; simp [h₁, sub_nonneg.mpr ht1.le]
    · rw [h₀ a ha, mul_zero, sub_zero]
      exact ⟨(hu.1 _).1, le_one_sub_of_sum_eq_one (fun a' ↦ (hu.1 (emb a')).1) hsum ha⟩
  · push Not at hj; rw [hrest j hj]; exact split_unchanged_bounds (hu.1 j) ht1.le

private lemma exists_split_core {h : ℕ} {F K : Type*} [Fintype F] [Fintype K]
    {u : CoreCol h F K → ℝ} (hu : u ∈ corePolytopeVec h)
    (hnb : ¬ ∀ j, Optimization.IsBinary (u j)) : HasBinarySplit (corePolytopeVec h) u := by
  classical
  have ⟨hbox, h1, h2, h3⟩ := hu
  by_cases hp : ∀ v : Vtx h, Optimization.IsBinary (u (Sum.inl v))
  · by_cases hw : ∀ v : Vtx h, ∀ k : K, Optimization.IsBinary (u (Sum.inr (Sum.inl (v, k))))
    · push Not at hnb; rcases hnb with ⟨v | ⟨v, k⟩ | ⟨u₀, f₀⟩, hj⟩
      · exact False.elim (hj (hp v))
      · exact False.elim (hj (hw v k))
      · have ht0 := (Ioo_of_mem_Icc_not_isBinary (hbox _) hj).1
        have hp0 : ∀ a ∈ (Finset.univ : Finset (Vtx h)).filter (fun a ↦ a.1 ∈ pathToRoot u₀.1),
            u (Sum.inl a) = 0 := fun a ha ↦ (hp a).elim id fun _ ↦ False.elim (by
          have := Finset.single_le_sum (fun c _ ↦ (hbox (Sum.inl c)).1) ha
          have := Finset.single_le_sum (s := Finset.univ)
            (fun f _ ↦ (hbox (Sum.inr (Sum.inr (u₀, f)))).1) (Finset.mem_univ f₀)
          linarith [h2 u₀, ht0])
        have hb1 : ∑ f : F, u (Sum.inr (Sum.inr (u₀, f))) = 1 := by
          have h2u := h2 u₀; rw [Finset.sum_eq_zero hp0, zero_add] at h2u; exact h2u
        let emb : F → CoreCol h F K := fun f ↦ Sum.inr (Sum.inr (u₀, f))
        let u₁ : CoreCol h F K → ℝ := fun
          | Sum.inr (Sum.inr (v, f)) =>
              if v = u₀ then if f = f₀ then 1 else 0 else u (Sum.inr (Sum.inr (v, f)))
          | x => u x
        refine split_core_simplex hu (u₁ := u₁) (emb := emb) ?_ hb1 f₀ hj (by simp [emb, u₁])
          (fun f hf ↦ by simp [emb, u₁, hf]) ?_
        · refine ⟨?_, h1, fun v ↦ ?_, fun ⟨lf, f⟩ ↦ ?_⟩
          · rintro (v | ⟨v, k⟩ | ⟨v, f⟩) <;> dsimp only [u₁] <;> [exact hbox _; exact hbox _;
              (split_ifs <;>
                [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩; exact hbox _])]
          · by_cases hv : v = u₀
            · subst hv; rw [Finset.sum_eq_zero (fun a ha ↦ hp0 a ha), zero_add]; simp [u₁]
            · have hbe : ∑ f : F, u₁ (Sum.inr (Sum.inr (v, f))) = ∑ f : F,
                  u (Sum.inr (Sum.inr (v, f))) := Finset.sum_congr rfl fun _ _ ↦ by
                simp only [u₁, hv, ↓reduceIte]
              simpa [u₁, hbe] using h2 v
          · dsimp only [u₁]; by_cases hv : (⟨lf.1, leafSet_subset_vertexSet h lf.2⟩ : Vtx h) = u₀
            · exfalso; have hfb := h3 (lf, f₀); simp only [hv] at hfb; linarith [ht0]
            · simp only [hv, ↓reduceIte]; exact h3 (lf, f)
        · rintro (v | ⟨v, k⟩ | ⟨v, f⟩) hne <;> [rfl; rfl;
            (have hv : v ≠ u₀ := fun h ↦ hne f (by simp [emb, h]); simp [u₁, hv])]
    · push Not at hw; rcases hw with ⟨u₀, k₀, hk₀⟩
      have ht0 := (Ioo_of_mem_Icc_not_isBinary (hbox _) hk₀).1
      have hp1 : u (Sum.inl u₀) = 1 := (hp u₀).elim (fun _ ↦ False.elim (by
        have := Finset.single_le_sum (s := Finset.univ)
          (fun k' _ ↦ (hbox (Sum.inr (Sum.inl (u₀, k')))).1) (Finset.mem_univ k₀)
        linarith [h1 u₀, ht0])) id
      let emb : K → CoreCol h F K := fun k ↦ Sum.inr (Sum.inl (u₀, k))
      let u₁ : CoreCol h F K → ℝ := fun
        | Sum.inr (Sum.inl (v, k)) =>
            if v = u₀ then if k = k₀ then 1 else 0 else u (Sum.inr (Sum.inl (v, k)))
        | x => u x
      refine split_core_simplex hu (u₁ := u₁) (emb := emb) ?_ (by rw [← h1 u₀, hp1]) k₀ hk₀
        (by simp [emb, u₁]) (fun k hk ↦ by simp [emb, u₁, hk]) ?_
      · refine ⟨?_, fun v ↦ by by_cases hv : v = u₀ <;>
            [simp [u₁, hv, hp1]; simpa [u₁, hv] using h1 v], h2, h3⟩
        rintro (v | ⟨v, k⟩ | ⟨v, f⟩) <;> dsimp only [u₁] <;> [exact hbox _;
          (split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩; exact hbox _]);
          exact hbox _]
      · rintro (v | ⟨v, k⟩ | ⟨v, f⟩) hne <;> [rfl;
          (have hv : v ≠ u₀ := fun h ↦ hne k (by simp [emb, h]); simp [u₁, hv]); rfl]
  · push Not at hp
    let S : Finset (Vtx h) := Finset.univ.filter fun v ↦ ¬ Optimization.IsBinary (u (Sum.inl v))
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := S.exists_min_image (fun v ↦ v.1)
      (let ⟨v, hv⟩ := hp; ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩)
    exact split_core_p hu (Finset.mem_filter.mp hu₀S).2 fun a ha ↦ by
      by_contra hna
      exact absurd (hu₀_min a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hna⟩)) (by omega)

private def baseToCoreFiber (h : ℕ) (I F K : Type*) :
    BaseCol h I F K ≃ CoreCol h F K ⊕ (Vtx h × I) where
  toFun | Sum.inl v => Sum.inl (Sum.inl v) | Sum.inr (Sum.inl vk) => Sum.inl (Sum.inr (Sum.inl vk))
        | Sum.inr (Sum.inr (Sum.inl vf)) => Sum.inl (Sum.inr (Sum.inr vf))
        | Sum.inr (Sum.inr (Sum.inr vi)) => Sum.inr vi
  invFun | Sum.inl (Sum.inl v) => Sum.inl v | Sum.inl (Sum.inr (Sum.inl vk)) => Sum.inr (Sum.inl vk)
         | Sum.inl (Sum.inr (Sum.inr vf)) => Sum.inr (Sum.inr (Sum.inl vf))
         | Sum.inr vi => Sum.inr (Sum.inr (Sum.inr vi))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _ | _) | _) <;> rfl

private lemma mem_basePolytopeVec_iff_core_fiber {h : ℕ} {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K] [DecidableEq I]
    {y : I → K} (w : (CoreCol h F K ⊕ (Vtx h × I)) → ℝ) :
    (w ∘ baseToCoreFiber h I F K) ∈ basePolytopeVec h y ↔ (w ∘ Sum.inl) ∈ corePolytopeVec h ∧
      ∀ vi : Vtx h × I, w (Sum.inr vi) ∈ Set.Icc (0 : ℝ) 1 ∧
        w (Sum.inr vi) ≤ (w ∘ Sum.inl) (Sum.inr (Sum.inl (vi.1, y vi.2))) := by
  have hpath : ∀ v : Vtx h, ∑ u : Vtx h, ((pathMatrix h v u : ℤ) : ℝ) * w (Sum.inl (Sum.inl u)) =
      ∑ u ∈ (Finset.univ : Finset (Vtx h)).filter (fun u ↦ u.1 ∈ pathToRoot v.1),
        w (Sum.inl (Sum.inl u)) := fun v ↦ by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun u _ ↦ by simp [pathMatrix_apply]
  rw [mem_basePolytopeVec, isBasePolytopeVec_def]
  simp only [baseMatrix_mulVec_base1, baseMatrix_mulVec_base2, baseMatrix_mulVec_base3,
    baseMatrix_mulVec_base4, sub_eq_zero, sub_nonpos, Function.comp_apply, baseToCoreFiber,
    Equiv.coe_fn_mk, hpath]
  refine ⟨fun ⟨hbox, h1, h2, h3, h4⟩ ↦ ⟨⟨fun j ↦ ?_, h1, h2, h3⟩,
      fun vi ↦ ⟨hbox (Sum.inr (Sum.inr (Sum.inr vi))), h4 vi⟩⟩,
    fun ⟨⟨hbox, h1, h2, h3⟩, hs⟩ ↦ ⟨fun j ↦ ?_, h1, h2, h3, fun vi ↦ (hs vi).2⟩⟩
  · rcases j with v | ⟨v, k⟩ | ⟨v, f⟩ <;> [exact hbox (Sum.inl v);
      exact hbox (Sum.inr (Sum.inl (v, k))); exact hbox (Sum.inr (Sum.inr (Sum.inl (v, f))))]
  · rcases j with v | ⟨v, k⟩ | ⟨v, f⟩ | vi <;> [exact hbox (Sum.inl v);
      exact hbox (Sum.inr (Sum.inl (v, k))); exact hbox (Sum.inr (Sum.inr (v, f)));
      exact (hs vi).1]

private lemma exists_split_base {h : ℕ} {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq I] [DecidableEq F] [DecidableEq K]
    {y : I → K} {u : BaseCol h I F K → ℝ}
    (hu : u ∈ basePolytopeVec h y) (hnb : ¬ ∀ j, Optimization.IsBinary (u j)) :
    HasBinarySplit (basePolytopeVec h y) u := by
  let e := baseToCoreFiber h I F K; let w := u ∘ e.symm
  have hw : w ∈ {w | (w ∘ e) ∈ basePolytopeVec h y} := by
    change (u ∘ e.symm ∘ e) ∈ basePolytopeVec h y; simpa [e] using hu
  obtain ⟨w₁, hw₁, w₂, hw₂, t, ht, hcomb_w, j₀', hj₀'_nb, hj₀'_1, hj₀'_2⟩ :=
    exists_split_fiber (T := {w | (w ∘ e) ∈ basePolytopeVec h y})
      (cap := fun z (vi : Vtx h × I) ↦ z (Sum.inr (Sum.inl (vi.1, y vi.2))))
      (mem_basePolytopeVec_iff_core_fiber (y := y)) (fun _ hu' hnb' ↦ exists_split_core hu' hnb')
      (fun _ _ _ _ hcomb c ↦ by simp only [hcomb, Pi.add_apply, Pi.smul_apply, smul_eq_mul])
      (fun _ hu' c ↦ hu'.1 _) (fun _ _ hbin c ↦ hbin _) hw
      (fun hAll ↦ hnb fun j ↦ by simpa [w, e] using hAll (e j))
  exact ⟨w₁ ∘ e, hw₁, w₂ ∘ e, hw₂, t, ht, by ext j; simpa [w, e] using congrFun hcomb_w (e j),
    e.symm j₀', by simpa [w, e] using hj₀'_nb, by simpa [e] using hj₀'_1, by simpa [e] using hj₀'_2⟩

private lemma convex_basePolytopeVec (h : ℕ) {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq I] [DecidableEq F] [DecidableEq K]
    (y : I → K) : Convex ℝ (basePolytopeVec (F := F) h y) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab; rw [mem_basePolytopeVec, isBasePolytopeVec_def] at hu₁ hu₂ ⊢
  refine ⟨fun j ↦ convex_Icc (0 : ℝ) 1 (hu₁.1 j) (hu₂.1 j) ha hb hab,
    fun v ↦ by simp [Matrix.mulVec_add, Matrix.mulVec_smul, hu₁.2.1 v, hu₂.2.1 v],
    fun v ↦ by simp [Matrix.mulVec_add, Matrix.mulVec_smul, hu₁.2.2.1 v, hu₂.2.2.1 v, hab],
    fun vf ↦ by simp [Matrix.mulVec_add, Matrix.mulVec_smul, hu₁.2.2.2.1 vf, hu₂.2.2.2.1 vf],
    fun vi ↦ by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu₁.2.2.2.2 vi))
        (mul_nonpos_of_nonneg_of_nonpos hb (hu₂.2.2.2.2 vi))⟩

/-- Every extreme point of `basePolytopeVec h y` has purely binary `{0, 1}` coordinates. -/
theorem basePolytopeVec_extremePoints_isBinary (h : ℕ) {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq I] [DecidableEq F] [DecidableEq K]
    (y : I → K) {v : BaseCol h I F K → ℝ}
    (hv : v ∈ Set.extremePoints ℝ (basePolytopeVec h y)) (j : BaseCol h I F K) :
    Optimization.IsBinary (v j) :=
  extremePoints_isBinary_of_split (fun _ hu hbin ↦ exists_split_base hu hbin) hv j

/-- Convex-hull-of-binary-points exactness for `BASE`: `basePolytopeVec h y` equals the convex
hull of its binary vectors. -/
theorem basePolytopeVec_eq_convexHull_binary (h : ℕ) {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq I] [DecidableEq F] [DecidableEq K]
    (y : I → K) :
    convexHull ℝ {v ∈ basePolytopeVec (F := F) h y | ∀ j, Optimization.IsBinary (v j)} =
      basePolytopeVec (F := F) h y :=
  convexHull_binary_eq_of_split (convex_basePolytopeVec h y)
    (fun _ hu ↦ (mem_basePolytopeVec.mp hu).1) fun _ hu hbin ↦ exists_split_base hu hbin

/-- Integer-hull exactness for `BASE`: `basePolytopeVec h y` equals its `integerHull`. -/
theorem basePolytopeVec_integerHull_eq (h : ℕ) {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq I] [DecidableEq F] [DecidableEq K]
    (y : I → K) :
    integerHull (basePolytopeVec (F := F) h y) = basePolytopeVec (F := F) h y :=
  integerHull_eq_of_convexHull_binary (fun _ hu ↦ (mem_basePolytopeVec.mp hu).1)
    (basePolytopeVec_eq_convexHull_binary h y)

private def branchFeatureSum {h : ℕ} {I F K : Type*} [Fintype F]
    (x : I → F → Bool) (u : BaseCol h I F K → ℝ) (c : Br h × I × Bool) : ℝ :=
  ∑ f with x c.2.1 f = c.2.2,
    u (Sum.inr (Sum.inr (Sum.inl (⟨c.1.1, branchSet_subset_vertexSet h c.1.2⟩, f))))

private lemma branchSum_le_one {h : ℕ} {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K] [DecidableEq I]
    {y : I → K} {u : BaseCol h I F K → ℝ} (hu : u ∈ basePolytopeVec h y) (vV : Vtx h) :
    ∑ f : F, u (Sum.inr (Sum.inr (Sum.inl (vV, f)))) ≤ 1 := by
  have hu' := mem_basePolytopeVec.mp hu; have hb2 := hu'.2.2.1 vV
  rw [baseMatrix_mulVec_base2] at hb2
  have : 0 ≤ ∑ w : Vtx h, ((pathMatrix h vV w : ℤ) : ℝ) * u (Sum.inl w) := Finset.sum_nonneg
    fun w _ ↦ mul_nonneg (by simp [pathMatrix_apply]; split_ifs <;> norm_num) (hu'.1 (Sum.inl w)).1
  linarith

private lemma branchFeatureSum_isBinary {h : ℕ} {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K] [DecidableEq I]
    {x : I → F → Bool} {y : I → K} {u : BaseCol h I F K → ℝ}
    (hu : u ∈ basePolytopeVec h y) (hbin : ∀ j, Optimization.IsBinary (u j))
    (c : Br h × I × Bool) : Optimization.IsBinary (branchFeatureSum x u c) := by
  let vV : Vtx h := ⟨c.1.1, branchSet_subset_vertexSet h c.1.2⟩
  let g : F → ℝ := fun f ↦ u (Sum.inr (Sum.inr (Sum.inl (vV, f))))
  let S : Finset F := Finset.univ.filter fun f ↦ x c.2.1 f = c.2.2
  have hsum_le : ∑ f : F, g f ≤ 1 := branchSum_le_one hu vV
  change Optimization.IsBinary (∑ f ∈ S, g f)
  by_cases h1 : ∃ a ∈ S, g a = 1
  · rcases h1 with ⟨a, ha, ha1⟩; right
    have h0 : ∀ f ∈ S.erase a, g f = 0 := fun f hf ↦ by
      by_contra hf0; have hf1 := (hbin _).eq_one_of_ne_zero hf0
      have := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)
      have := Finset.single_le_sum (s := Finset.univ.erase a)
        (fun f' _ ↦ show 0 ≤ g f' from (hbin _).nonneg)
        (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hf, Finset.mem_univ f⟩); linarith
    rw [← Finset.add_sum_erase S _ ha, Finset.sum_eq_zero h0, ha1, add_zero]
  · push Not at h1
    exact Or.inl (Finset.sum_eq_zero fun f hf ↦ (hbin _).eq_zero_of_ne_one (h1 f hf))

private lemma mem_baseQPolytopeVec_iff_base_and_q {h : ℕ} {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K] [DecidableEq I]
    {x : I → F → Bool} {y : I → K} (w : BaseQCol h I F K → ℝ) :
    w ∈ baseQPolytopeVec h x y ↔ (w ∘ Sum.inl) ∈ basePolytopeVec h y ∧
      (∀ c : Br h × I × Bool, w (Sum.inr c) ∈ Set.Icc (0 : ℝ) 1 ∧
        w (Sum.inr c) ≤ branchFeatureSum x (w ∘ Sum.inl) c) := by
  rw [mem_baseQPolytopeVec, isBaseQPolytopeVec_def, mem_basePolytopeVec, isBasePolytopeVec_def]
  simp only [baseQMatrix_mulVec_inl, baseQMatrix_mulVec_inr]
  exact ⟨fun ⟨hb, h1, h2, h3, h4, hm⟩ ↦ ⟨⟨fun j ↦ hb (Sum.inl j), h1, h2, h3, h4⟩,
      fun c ↦ ⟨hb (Sum.inr c), sub_nonpos.mp (hm c)⟩⟩,
    fun ⟨⟨hb, h1, h2, h3, h4⟩, hq⟩ ↦ ⟨fun | Sum.inl j₀ => hb j₀ | Sum.inr c => (hq c).1,
      h1, h2, h3, h4, fun c ↦ sub_nonpos.mpr (hq c).2⟩⟩

private lemma convex_baseQPolytopeVec (h : ℕ) {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq I] [DecidableEq F] [DecidableEq K]
    (x : I → F → Bool) (y : I → K) : Convex ℝ (baseQPolytopeVec h x y) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab; rw [mem_baseQPolytopeVec_iff_base_and_q] at hw₁ hw₂ ⊢
  refine ⟨convex_basePolytopeVec h y hw₁.1 hw₂.1 ha hb hab, fun c ↦
    ⟨convex_Icc (0 : ℝ) 1 (hw₁.2 c).1 (hw₂.2 c).1 ha hb hab, by
      simp only [branchFeatureSum, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hw₁.2 c).2 ha)
        (mul_le_mul_of_nonneg_left (hw₂.2 c).2 hb)⟩⟩

private lemma exists_split_baseQ {h : ℕ} {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq I] [DecidableEq F] [DecidableEq K]
    {x : I → F → Bool} {y : I → K} {w : BaseQCol h I F K → ℝ}
    (hw : w ∈ baseQPolytopeVec h x y) (hnb : ¬ ∀ j, Optimization.IsBinary (w j)) :
    HasBinarySplit (baseQPolytopeVec h x y) w :=
  exists_split_fiber (mem_baseQPolytopeVec_iff_base_and_q (x := x) (y := y))
    (fun _ hu hnb' ↦ exists_split_base hu hnb')
    (fun _ _ _ _ hcomb _ ↦ by simp only [branchFeatureSum, hcomb, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum])
    (fun _ hu _ ↦ let hu1 := (mem_basePolytopeVec.mp hu).1
      ⟨Finset.sum_nonneg fun _ _ ↦ (hu1 _).1, (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ (hu1 _).1).trans (branchSum_le_one hu _)⟩)
    (fun _ hu hbin ↦ branchFeatureSum_isBinary hu hbin) hw hnb

/-- Every extreme point of `baseQPolytopeVec h x y` has purely binary `{0, 1}` coordinates, even
though `baseQMatrix h x y` is not totally unimodular in general. -/
theorem baseQPolytopeVec_extremePoints_isBinary (h : ℕ) {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq I] [DecidableEq F] [DecidableEq K]
    (x : I → F → Bool) (y : I → K) {v : BaseQCol h I F K → ℝ}
    (hv : v ∈ Set.extremePoints ℝ (baseQPolytopeVec h x y)) (j : BaseQCol h I F K) :
    Optimization.IsBinary (v j) :=
  extremePoints_isBinary_of_split (fun _ hw hbin ↦ exists_split_baseQ hw hbin) hv j

/-- Convex-hull-of-binary-points exactness for `BASE+q` (`main.tex:1045`): despite `baseQMatrix`
not being totally unimodular, `baseQPolytopeVec h x y` equals the convex hull of its binary
vectors. -/
theorem baseQPolytopeVec_eq_convexHull_binary (h : ℕ) {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq I] [DecidableEq F] [DecidableEq K]
    (x : I → F → Bool) (y : I → K) :
    convexHull ℝ {v ∈ baseQPolytopeVec h x y | ∀ j, Optimization.IsBinary (v j)} =
      baseQPolytopeVec h x y :=
  convexHull_binary_eq_of_split (convex_baseQPolytopeVec h x y)
    (fun _ hw ↦ (mem_baseQPolytopeVec.mp hw).1) fun _ hw hbin ↦ exists_split_baseQ hw hbin

/-- Integer-hull exactness for `BASE+q` (`main.tex:1045`): despite `baseQMatrix h x y` not being
totally unimodular, `baseQPolytopeVec h x y` equals its `integerHull`. -/
theorem baseQPolytopeVec_integerHull_eq (h : ℕ) {I F K : Type*}
    [Fintype I] [Fintype F] [Fintype K] [DecidableEq I] [DecidableEq F] [DecidableEq K]
    (x : I → F → Bool) (y : I → K) :
    integerHull (baseQPolytopeVec h x y) = baseQPolytopeVec h x y :=
  integerHull_eq_of_convexHull_binary (fun _ hw ↦ (mem_baseQPolytopeVec.mp hw).1)
    (baseQPolytopeVec_eq_convexHull_binary h x y)

end BaseTUAndIntegrality

end Papers.arxiv_2206_04857
