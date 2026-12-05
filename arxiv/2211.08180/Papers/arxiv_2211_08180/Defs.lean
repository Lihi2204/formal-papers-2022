module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Polverino, Paolo Santonastaso, John
   Sheekey, Ferdinando Zullo, "Divisible Linear Rank Metric Codes", arXiv:2211.08180,
   https://arxiv.org/abs/2211.08180, DOI: https://doi.org/10.1109/tit.2023.3241780. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Gabidulin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Divisible Linear Rank Metric Codes: Matrix Codes, Field-Extension Embedding, and Repetition Codes

This module formalizes Section 1 (Introduction) and Subsection 3.1 (Matrix codes) of Olga
Polverino, Paolo Santonastaso, John Sheekey, and Ferdinando Zullo, *"Divisible Linear Rank Metric
Codes"*, `arXiv:2211.08180` (IEEE Transactions on Information Theory, 2023):

1. **Matrix rank metric, equivalence, `e`-divisibility, left idealizer, and `𝔽_{q^m}`-linearity**:
   - Reuses `RankMetric.rankDist` and `RankMetric.minRankDist` from
     `PaperLib.InformationTheory.Coding.Gabidulin`.
   - `AreEquivMatrixCodes`, `IsDivisibleMatrixCode`, `leftIdealizer`, `IsFqMLinearMatrixCode`.
   - Field-extension matrix embedding `embedMatrix` (`Em` via `F`-bases of `K^n` and `K^m`),
     proving `rank_embedMatrix_eq_mul` (`rk_F(Em(A)) = [K : F] * rk_K(A)`),
     `isDivisibleMatrixCode_embedMatrixCode`, `ArisesFromExtensionMatrixCode`, and the formal
     statement `QuestionOneOne`.
   - Alternating-matrix counterexample without `𝔽_{q^m}`-linearity (`main.tex:166`):
     `alternatingMatrixCode` is `2`-divisible (`isDivisibleMatrixCode_two_alternatingMatrixCode`),
     and for odd `m` its dimensions preclude arising from `𝔽_{q^2}^{(m/2) × (m/2)}`
     (`not_arisesFromExtension_alternating_odd`).
2. **Subsection 3.1 — Block-diagonal repetition codes**:
   - `blockDiagRepeat`, `blockDiagRepeatCode`, `isDivisibleMatrixCode_blockDiagRepeatCode`,
     `leftIdealizer_blockDiagRepeatCode` (exact characterization
     `L(𝒞) = {diag(A, …, A) | A ∈ L(𝒞')}` when `𝒞'` contains an invertible matrix),
     `leftIdealizer_blockDiagRepeatCode_ringEquiv`, and
     `not_isFqMLinearMatrixCode_blockDiagRepeatCode` (for `1 < e` and `1 ≤ m`).

## Main declarations

* `Papers.arxiv_2211_08180.AreEquivMatrixCodes`,
  `Papers.arxiv_2211_08180.IsDivisibleMatrixCode`
* `Papers.arxiv_2211_08180.embedMatrix`, `Papers.arxiv_2211_08180.embedMatrixCode`,
  `Papers.arxiv_2211_08180.rank_embedMatrix_eq_mul`,
  `Papers.arxiv_2211_08180.ArisesFromExtensionMatrixCode`,
  `Papers.arxiv_2211_08180.alternatingMatrixCode`,
  `Papers.arxiv_2211_08180.isDivisibleMatrixCode_two_alternatingMatrixCode`,
  `Papers.arxiv_2211_08180.leftIdealizer`, `Papers.arxiv_2211_08180.IsFqMLinearMatrixCode`,
  `Papers.arxiv_2211_08180.QuestionOneOne`
* `Papers.arxiv_2211_08180.blockDiagRepeat`, `Papers.arxiv_2211_08180.blockDiagRepeatCode`,
  `Papers.arxiv_2211_08180.leftIdealizer_blockDiagRepeatCode`,
  `Papers.arxiv_2211_08180.not_isFqMLinearMatrixCode_blockDiagRepeatCode`

## Source correspondence

* `main.tex` (`arXiv:2211.08180`):
  * Section 1 (`main.tex:151-175`): `embedMatrix`, `embedMatrixCode`,
    `rank_embedMatrix_eq_mul`, `isDivisibleMatrixCode_embedMatrixCode`,
    `ArisesFromExtensionMatrixCode`, `alternatingMatrixCode`,
    `isDivisibleMatrixCode_two_alternatingMatrixCode`, `not_arisesFromExtension_alternating_odd`,
    `leftIdealizer`, `IsFqMLinearMatrixCode`, `QuestionOneOne`.
  * Subsection 3.1 & Remark `\label{rk:repetitionrank}`, Equation `\label{eq:leftidea}`
    (`main.tex:247-296`): `AreEquivMatrixCodes`, `IsDivisibleMatrixCode`, `blockDiagRepeat`,
    `blockDiagRepeatCode`, `isDivisibleMatrixCode_blockDiagRepeatCode`,
    `leftIdealizer_blockDiagRepeatCode`, `leftIdealizer_blockDiagRepeatCode_ringEquiv`,
    `not_isFqMLinearMatrixCode_blockDiagRepeatCode`.
-/

public section

namespace Papers.arxiv_2211_08180

open scoped Matrix

/-! ### 1. Matrix Rank Metric, Equivalence, `e`-Divisibility, and Left Idealizer -/

section MatrixCodes

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]

/-- Equivalence of linear matrix rank metric codes (`main.tex:264-267`): `C` and `C'` are
equivalent if there exist `X ∈ GL(m, F)`, `Y ∈ GL(n, F)`, and `σ : F ≃+* F` such that
`C' = {X * A.map σ * Y | A ∈ C}`. -/
def AreEquivMatrixCodes [DecidableEq m] [DecidableEq n]
    (C C' : Submodule F (Matrix m n F)) : Prop :=
  ∃ (X : Matrix.GeneralLinearGroup m F) (Y : Matrix.GeneralLinearGroup n F) (σ : F ≃+* F),
    (C' : Set (Matrix m n F)) =
      (fun A : Matrix m n F ↦ X.1 * A.map σ.toRingHom * Y.1) '' (C : Set (Matrix m n F))

theorem areEquivMatrixCodes_def [DecidableEq m] [DecidableEq n]
    (C C' : Submodule F (Matrix m n F)) :
    AreEquivMatrixCodes C C' =
      ∃ (X : Matrix.GeneralLinearGroup m F) (Y : Matrix.GeneralLinearGroup n F) (σ : F ≃+* F),
        (C' : Set (Matrix m n F)) =
          (fun A : Matrix m n F ↦ X.1 * A.map σ.toRingHom * Y.1) '' (C : Set (Matrix m n F)) := by
  rfl

@[simp, grind =]
theorem areEquivMatrixCodes_iff [DecidableEq m] [DecidableEq n]
    {C C' : Submodule F (Matrix m n F)} :
    AreEquivMatrixCodes C C' ↔
      ∃ (X : Matrix.GeneralLinearGroup m F) (Y : Matrix.GeneralLinearGroup n F) (σ : F ≃+* F),
        (C' : Set (Matrix m n F)) =
          (fun A : Matrix m n F ↦ X.1 * A.map σ.toRingHom * Y.1) '' (C : Set (Matrix m n F)) := by
  rfl

/-- Matrix rank is preserved under `A ↦ X * A.map σ * Y` for `X ∈ GL(m, F)`, `Y ∈ GL(n, F)`, and
`σ : F ≃+* F`. -/
theorem rank_mul_map_mul_eq [DecidableEq m] [DecidableEq n]
    (X : Matrix.GeneralLinearGroup m F) (Y : Matrix.GeneralLinearGroup n F) (σ : F ≃+* F)
    (A : Matrix m n F) :
    (X.1 * A.map σ.toRingHom * Y.1).rank = A.rank := by
  have hX : IsUnit X.1 := X.isUnit
  have hY : IsUnit Y.1 := Y.isUnit
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Y.1 _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hY),
    Matrix.rank_mul_eq_right_of_isUnit_det X.1 _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hX)]
  let _ : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
    ⟨RingEquiv.symm_comp σ, RingEquiv.comp_symm σ⟩
  let _ : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
    ⟨RingEquiv.comp_symm σ, RingEquiv.symm_comp σ⟩
  let φ : (m → F) ≃ₛₗ[σ.toRingHom] (m → F) :=
    { toFun := fun v i ↦ σ (v i)
      invFun := fun v i ↦ σ.symm (v i)
      left_inv := fun v ↦ funext fun i ↦ σ.symm_apply_apply (v i)
      right_inv := fun v ↦ funext fun i ↦ σ.apply_symm_apply (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add σ (u i) (v i)
      map_smul' := fun c v ↦ funext fun i ↦ map_mul σ c (v i) }
  have hmap : LinearMap.range (Matrix.mulVecLin (A.map σ.toRingHom)) =
      Submodule.map φ.toLinearMap (LinearMap.range (Matrix.mulVecLin A)) := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Matrix.mulVec A fun j ↦ σ.symm (x j), ⟨fun j ↦ σ.symm (x j), rfl⟩, ?_⟩
      ext i
      change σ ((A *ᵥ fun j ↦ σ.symm (x j)) i) = ((A.map σ.toRingHom) *ᵥ x) i
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨fun j ↦ σ (x j), ?_⟩
      ext i
      change ((A.map σ.toRingHom) *ᵥ fun j ↦ σ (x j)) i = σ ((A *ᵥ x) i)
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [Matrix.rank, Matrix.rank, hmap]
  exact (LinearEquiv.finrank_eqₛₗ (φ.submoduleMap (LinearMap.range (Matrix.mulVecLin A)))).symm

/-- Reflexivity of `AreEquivMatrixCodes`. -/
theorem areEquivMatrixCodes_refl [DecidableEq m] [DecidableEq n]
    (C : Submodule F (Matrix m n F)) : AreEquivMatrixCodes C C := by
  refine ⟨1, 1, RingEquiv.refl F, ?_⟩
  ext A
  simp

/-- Symmetry of `AreEquivMatrixCodes`. -/
theorem areEquivMatrixCodes_symm [DecidableEq m] [DecidableEq n]
    {C C' : Submodule F (Matrix m n F)} (h : AreEquivMatrixCodes C C') :
    AreEquivMatrixCodes C' C := by
  obtain ⟨X, Y, σ, hC'⟩ := h
  let X' : Matrix.GeneralLinearGroup m F :=
    Matrix.GeneralLinearGroup.map σ.symm.toRingHom X⁻¹
  let Y' : Matrix.GeneralLinearGroup n F :=
    Matrix.GeneralLinearGroup.map σ.symm.toRingHom Y⁻¹
  have hinv_left : ∀ A : Matrix m n F,
      X'.1 * (X.1 * A.map σ.toRingHom * Y.1).map σ.symm.toRingHom * Y'.1 = A := by
    intro A
    have hmap : (X.1 * A.map σ.toRingHom * Y.1).map σ.symm.toRingHom =
        X.1.map σ.symm.toRingHom * A * Y.1.map σ.symm.toRingHom := by
      rw [Matrix.map_mul, Matrix.map_mul]
      have hAmap : (A.map σ.toRingHom).map σ.symm.toRingHom = A := by
        ext i j; simp
      rw [hAmap]
    have hXinv : X'.1 * X.1.map σ.symm.toRingHom = 1 := by
      change (X⁻¹).1.map σ.symm.toRingHom * X.1.map σ.symm.toRingHom = 1
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have hYinv : Y.1.map σ.symm.toRingHom * Y'.1 = 1 := by
      change Y.1.map σ.symm.toRingHom * (Y⁻¹).1.map σ.symm.toRingHom = 1
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [hmap]
    have hassoc :
        X'.1 * (X.1.map σ.symm.toRingHom * A * Y.1.map σ.symm.toRingHom) * Y'.1 =
          (X'.1 * X.1.map σ.symm.toRingHom) * A * (Y.1.map σ.symm.toRingHom * Y'.1) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hXinv, hYinv, Matrix.one_mul, Matrix.mul_one]
  refine ⟨X', Y', σ.symm, ?_⟩
  rw [hC']
  ext A
  simp only [Set.mem_image]
  constructor
  · intro hA
    exact ⟨X.1 * A.map σ.toRingHom * Y.1, ⟨A, hA, rfl⟩, hinv_left A⟩
  · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    rwa [hinv_left B]

/-- Transitivity of `AreEquivMatrixCodes`. -/
theorem areEquivMatrixCodes_trans [DecidableEq m] [DecidableEq n]
    {C₁ C₂ C₃ : Submodule F (Matrix m n F)}
    (h₁₂ : AreEquivMatrixCodes C₁ C₂) (h₂₃ : AreEquivMatrixCodes C₂ C₃) :
    AreEquivMatrixCodes C₁ C₃ := by
  obtain ⟨X₁, Y₁, σ₁, hC₂⟩ := h₁₂
  obtain ⟨X₂, Y₂, σ₂, hC₃⟩ := h₂₃
  let X : Matrix.GeneralLinearGroup m F :=
    X₂ * Matrix.GeneralLinearGroup.map σ₂.toRingHom X₁
  let Y : Matrix.GeneralLinearGroup n F :=
    Matrix.GeneralLinearGroup.map σ₂.toRingHom Y₁ * Y₂
  refine ⟨X, Y, σ₁.trans σ₂, ?_⟩
  rw [hC₃, hC₂, Set.image_image]
  refine Set.image_congr' fun A ↦ ?_
  have hmap : (X₁.1 * A.map σ₁.toRingHom * Y₁.1).map σ₂.toRingHom =
      X₁.1.map σ₂.toRingHom * A.map (σ₁.trans σ₂).toRingHom * Y₁.1.map σ₂.toRingHom := by
    rw [Matrix.map_mul, Matrix.map_mul]
    have hA : (A.map σ₁.toRingHom).map σ₂.toRingHom = A.map (σ₁.trans σ₂).toRingHom := by
      ext i j; rfl
    rw [hA]
  change X₂.1 * (X₁.1 * A.map σ₁.toRingHom * Y₁.1).map σ₂.toRingHom * Y₂.1 =
    (X₂.1 * X₁.1.map σ₂.toRingHom) * A.map (σ₁.trans σ₂).toRingHom *
      (Y₁.1.map σ₂.toRingHom * Y₂.1)
  rw [hmap]
  simp only [Matrix.mul_assoc]

omit [Fintype m] in
/-- A linear matrix rank metric code `C ≤ Matrix m n F` is `e`-divisible (`main.tex:157`, `270`)
if every codeword `A ∈ C` has rank divisible by `e`. -/
def IsDivisibleMatrixCode (e : ℕ) (C : Submodule F (Matrix m n F)) : Prop :=
  ∀ A ∈ C, e ∣ A.rank

omit [Fintype m] in
theorem isDivisibleMatrixCode_def (e : ℕ) (C : Submodule F (Matrix m n F)) :
    IsDivisibleMatrixCode e C = ∀ A ∈ C, e ∣ A.rank := by rfl

omit [Fintype m] in
@[simp, grind =]
theorem isDivisibleMatrixCode_iff {e : ℕ} {C : Submodule F (Matrix m n F)} :
    IsDivisibleMatrixCode e C ↔ ∀ A ∈ C, e ∣ A.rank := by rfl

omit [Fintype m] in
/-- `IsDivisibleMatrixCode e` is equivalent to `e` dividing `RankMetric.rankDist A B` for all
pairs `A, B ∈ C` (`main.tex:144`, `270`). -/
theorem isDivisibleMatrixCode_iff_dist {e : ℕ} {C : Submodule F (Matrix m n F)} :
    IsDivisibleMatrixCode e C ↔ ∀ A ∈ C, ∀ B ∈ C, e ∣ RankMetric.rankDist A B := by
  refine ⟨fun h A hA B hB ↦ h (A - B) (C.sub_mem hA hB), fun h A hA ↦ ?_⟩
  have h0 := h A hA 0 C.zero_mem
  rwa [RankMetric.rankDist_zero_right] at h0

omit [Fintype m] in
/-- If `C` is `e`-divisible, then `e` divides `RankMetric.minRankDist (C : Set (Matrix m n F))`. -/
theorem dvd_minRankDist_of_isDivisibleMatrixCode {e : ℕ} {C : Submodule F (Matrix m n F)}
    (h : IsDivisibleMatrixCode e C) :
    e ∣ RankMetric.minRankDist (C : Set (Matrix m n F)) := by
  by_cases hC : C = ⊥
  · subst hC; rw [RankMetric.minRankDist_bot]; exact dvd_zero e
  · obtain ⟨X, hX, _, hmin⟩ := RankMetric.exists_mem_ne_zero_rank_eq_minRankDist hC
    rw [← hmin]
    exact h X hX

/-- Equivalent matrix codes have identical divisibility properties. -/
theorem AreEquivMatrixCodes.isDivisibleMatrixCode_iff [DecidableEq m] [DecidableEq n]
    {e : ℕ} {C C' : Submodule F (Matrix m n F)} (heq : AreEquivMatrixCodes C C') :
    IsDivisibleMatrixCode e C ↔ IsDivisibleMatrixCode e C' := by
  have hforward : ∀ {D D' : Submodule F (Matrix m n F)},
      AreEquivMatrixCodes D D' → IsDivisibleMatrixCode e D → IsDivisibleMatrixCode e D' := by
    rintro D D' ⟨X, Y, σ, hD'⟩ hdiv B hB
    have hmem : B ∈ (D' : Set (Matrix m n F)) := hB
    rw [hD'] at hmem
    obtain ⟨A, hA, rfl⟩ := hmem
    rw [rank_mul_map_mul_eq]
    exact hdiv A hA
  exact ⟨hforward heq, hforward (areEquivMatrixCodes_symm heq)⟩

end MatrixCodes

section LeftIdealizerDefs

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [DecidableEq m]

/-- The **left idealizer** `L(C) = {X ∈ Matrix m m F | ∀ A ∈ C, X * A ∈ C}` of a linear matrix
rank metric code `C ≤ Matrix m n F`, bundled as a `Subring (Matrix m m F)` (`main.tex:168-170`). -/
def leftIdealizer (C : Submodule F (Matrix m n F)) :
    Subring (Matrix m m F) where
  carrier := {X : Matrix m m F | ∀ A ∈ C, X * A ∈ C}
  mul_mem' {X₁ X₂} h₁ h₂ A hA := by rw [Matrix.mul_assoc]; exact h₁ _ (h₂ A hA)
  one_mem' A hA := by rwa [Matrix.one_mul]
  add_mem' {X₁ X₂} h₁ h₂ A hA := by rw [Matrix.add_mul]; exact C.add_mem (h₁ A hA) (h₂ A hA)
  zero_mem' A _ := by rw [Matrix.zero_mul]; exact C.zero_mem
  neg_mem' {X} h A hA := by rw [Matrix.neg_mul]; exact C.neg_mem (h A hA)

theorem leftIdealizer_def (C : Submodule F (Matrix m n F)) :
    (leftIdealizer C : Set (Matrix m m F)) = {X : Matrix m m F | ∀ A ∈ C, X * A ∈ C} := by rfl

@[simp, grind =]
theorem mem_leftIdealizer_iff {C : Submodule F (Matrix m n F)}
    {X : Matrix m m F} :
    X ∈ leftIdealizer C ↔ ∀ A ∈ C, X * A ∈ C := by rfl

/-- A linear matrix rank metric code `C ≤ Matrix m n F` is **`E`-linear** (`𝔽_{q^m}`-linear when
`E / F` has degree `|m|`, `main.tex:170`) if `leftIdealizer C` contains a subring isomorphic as a
ring to `E`. -/
def IsFqMLinearMatrixCode (E : Type*) [Field E]
    (C : Submodule F (Matrix m n F)) : Prop :=
  ∃ R : Subring (Matrix m m F), R ≤ leftIdealizer C ∧ Nonempty (R ≃+* E)

theorem isFqMLinearMatrixCode_def (E : Type*) [Field E]
    (C : Submodule F (Matrix m n F)) :
    IsFqMLinearMatrixCode E C =
      ∃ R : Subring (Matrix m m F), R ≤ leftIdealizer C ∧ Nonempty (R ≃+* E) := by rfl

@[simp, grind =]
theorem isFqMLinearMatrixCode_iff {E : Type*} [Field E]
    {C : Submodule F (Matrix m n F)} :
    IsFqMLinearMatrixCode E C ↔
      ∃ R : Subring (Matrix m m F), R ≤ leftIdealizer C ∧ Nonempty (R ≃+* E) := by rfl

/-- `IsFqMLinearMatrixCode E` is preserved under matrix code equivalence (`main.tex:264-267`). -/
theorem AreEquivMatrixCodes.isFqMLinearMatrixCode_iff [Fintype n] [DecidableEq n]
    {E : Type*} [Field E] {C C' : Submodule F (Matrix m n F)}
    (heq : AreEquivMatrixCodes C C') :
    IsFqMLinearMatrixCode E C ↔ IsFqMLinearMatrixCode E C' := by
  have hforward : ∀ {D D' : Submodule F (Matrix m n F)},
      AreEquivMatrixCodes D D' → IsFqMLinearMatrixCode E D → IsFqMLinearMatrixCode E D' := by
    rintro D D' ⟨X, Y, σ, hD'⟩ ⟨R, hR, ⟨φ⟩⟩
    let ψ : Matrix m m F ≃+* Matrix m m F :=
      { toFun := fun M ↦ X.1 * M.map σ.toRingHom * (X⁻¹).1
        invFun := fun M ↦ ((X⁻¹).1 * M * X.1).map σ.symm.toRingHom
        left_inv := fun M ↦ by
          have h1 : (X⁻¹).1 * (X.1 * M.map σ.toRingHom * (X⁻¹).1) * X.1 = M.map σ.toRingHom := by
            have hassoc : (X⁻¹).1 * (X.1 * M.map σ.toRingHom * (X⁻¹).1) * X.1 =
                ((X⁻¹).1 * X.1) * M.map σ.toRingHom * ((X⁻¹).1 * X.1) := by
              simp only [mul_assoc]
            rw [hassoc, Units.inv_mul, one_mul, mul_one]
          dsimp only
          rw [h1]
          ext i j; simp
        right_inv := fun M ↦ by
          dsimp only
          have hmap : (((X⁻¹).1 * M * X.1).map σ.symm.toRingHom).map σ.toRingHom =
              (X⁻¹).1 * M * X.1 := by
            ext i j
            exact σ.apply_symm_apply _
          rw [hmap]
          have hassoc : X.1 * ((X⁻¹).1 * M * X.1) * (X⁻¹).1 =
              (X.1 * (X⁻¹).1) * M * (X.1 * (X⁻¹).1) := by
            simp only [mul_assoc]
          rw [hassoc, Units.mul_inv, one_mul, mul_one]
        map_mul' := fun M₁ M₂ ↦ by
          rw [Matrix.map_mul]
          have hmid : (X⁻¹).1 * X.1 = 1 := Units.inv_mul X
          calc X.1 * (M₁.map σ.toRingHom * M₂.map σ.toRingHom) * (X⁻¹).1
              = X.1 * (M₁.map σ.toRingHom * (1 * M₂.map σ.toRingHom)) * (X⁻¹).1 := by rw [one_mul]
            _ = X.1 * (M₁.map σ.toRingHom * (((X⁻¹).1 * X.1) * M₂.map σ.toRingHom)) * (X⁻¹).1 := by
                rw [hmid]
            _ = (X.1 * M₁.map σ.toRingHom * (X⁻¹).1) * (X.1 * M₂.map σ.toRingHom * (X⁻¹).1) := by
                simp only [mul_assoc]
        map_add' := fun M₁ M₂ ↦ by
          have hadd : (M₁ + M₂).map σ.toRingHom = M₁.map σ.toRingHom + M₂.map σ.toRingHom := by
            ext i j; exact map_add σ _ _
          rw [hadd, mul_add, add_mul] }
    refine ⟨R.map ψ.toRingHom, ?_, ⟨(RingEquiv.subringMap ψ).symm.trans φ⟩⟩
    rintro M ⟨N, hNR, rfl⟩ B hB
    have hBmem : B ∈ (D' : Set (Matrix m n F)) := hB
    rw [hD'] at hBmem
    obtain ⟨A, hAD, rfl⟩ := hBmem
    have hNA : N * A ∈ D := hR hNR A hAD
    change ψ N * (X.1 * A.map σ.toRingHom * Y.1) ∈ D'
    have heq_mul : ψ N * (X.1 * A.map σ.toRingHom * Y.1) =
        X.1 * (N * A).map σ.toRingHom * Y.1 := by
      change (X.1 * N.map σ.toRingHom * (X⁻¹).1) * (X.1 * A.map σ.toRingHom * Y.1) = _
      rw [Matrix.map_mul]
      have hXinv : (X⁻¹).1 * X.1 = 1 := Units.inv_mul X
      have hassoc1 :
          (X.1 * N.map σ.toRingHom * (X⁻¹).1) * (X.1 * A.map σ.toRingHom * Y.1) =
            X.1 * N.map σ.toRingHom * ((X⁻¹).1 * X.1) * A.map σ.toRingHom * Y.1 := by
        simp only [Matrix.mul_assoc]
      rw [hassoc1, hXinv, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [heq_mul]
    have hmem' : X.1 * (N * A).map σ.toRingHom * Y.1 ∈ (D' : Set (Matrix m n F)) := by
      rw [hD']; exact ⟨N * A, hNA, rfl⟩
    exact hmem'
  exact ⟨hforward heq, hforward (areEquivMatrixCodes_symm heq)⟩

end LeftIdealizerDefs

/-! ### 2. Field-Extension Embedding `Em`, Alternating Matrices, and Question 1.1 -/

section FieldExtensionEmbedding

/-- Given a field extension `K / F`, `K`-bases of `K^n` and `K^m` (here standard `Pi.basisFun K _`),
and `F`-bases `bDom : Module.Basis n' F (n₀ → K)` and `bCod : Module.Basis m' F (m₀ → K)`, the
**field-extension matrix embedding** `embedMatrix bDom bCod : Matrix m₀ n₀ K →ₗ[F] Matrix m' n' F`
(`Em` in `main.tex:153-157`) sends `A ∈ Matrix m₀ n₀ K` to the matrix over `F` representing the
`F`-restriction `(Matrix.mulVecLin A).restrictScalars F` with respect to `bDom` and `bCod`. -/
noncomputable def embedMatrix {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m₀ n₀ m' n' : Type*} [Fintype n₀] [Fintype m'] [Fintype n']
    [DecidableEq n']
    (bDom : Module.Basis n' F (n₀ → K)) (bCod : Module.Basis m' F (m₀ → K)) :
    Matrix m₀ n₀ K →ₗ[F] Matrix m' n' F where
  toFun A := LinearMap.toMatrix bDom bCod ((Matrix.mulVecLin A).restrictScalars F)
  map_add' A B := by
    have h : ((Matrix.mulVecLin (A + B)).restrictScalars F) =
        (Matrix.mulVecLin A).restrictScalars F + (Matrix.mulVecLin B).restrictScalars F := by
      ext v i; simp
    rw [h, map_add]
  map_smul' c A := by
    have h : ((Matrix.mulVecLin (c • A)).restrictScalars F) =
        c • (Matrix.mulVecLin A).restrictScalars F := by
      ext v i; simp
    rw [h, map_smul, RingHom.id_apply]

theorem embedMatrix_def {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m₀ n₀ m' n' : Type*} [Fintype n₀] [Fintype m'] [Fintype n']
    [DecidableEq n']
    (bDom : Module.Basis n' F (n₀ → K)) (bCod : Module.Basis m' F (m₀ → K))
    (A : Matrix m₀ n₀ K) :
    embedMatrix bDom bCod A =
      LinearMap.toMatrix bDom bCod ((Matrix.mulVecLin A).restrictScalars F) := by rfl

/-- `embedMatrix bDom bCod` is injective for every choice of `F`-bases `bDom` and `bCod`. -/
theorem embedMatrix_injective {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m₀ n₀ m' n' : Type*} [Fintype n₀] [Fintype m'] [Fintype n']
    [DecidableEq n']
    (bDom : Module.Basis n' F (n₀ → K)) (bCod : Module.Basis m' F (m₀ → K)) :
    Function.Injective (embedMatrix bDom bCod) := by
  classical
  intro A B h
  have hlin := (LinearMap.toMatrix bDom bCod).injective h
  ext i j
  have hcol := congr_fun (DFunLike.congr_fun hlin (Pi.single j 1)) i
  simpa [Matrix.mulVec] using hcol

/-- **Rank multiplication formula for `Em`** (`main.tex:156`): for a field extension `K / F` with
`F`-bases `bDom` and `bCod`, `(embedMatrix bDom bCod A).rank = Module.finrank F K * A.rank`. -/
theorem rank_embedMatrix_eq_mul {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m₀ n₀ m' n' : Type*} [Fintype n₀] [Fintype m'] [Fintype n']
    [DecidableEq n']
    (bDom : Module.Basis n' F (n₀ → K)) (bCod : Module.Basis m' F (m₀ → K))
    (A : Matrix m₀ n₀ K) :
    (embedMatrix bDom bCod A).rank = Module.finrank F K * A.rank := by
  classical
  rw [embedMatrix_def]
  let fF : (n₀ → K) →ₗ[F] (m₀ → K) := (Matrix.mulVecLin A).restrictScalars F
  have hmulVec : Matrix.mulVecLin (LinearMap.toMatrix bDom bCod fF) =
      bCod.equivFun.toLinearMap.comp (fF.comp bDom.equivFun.symm.toLinearMap) := by
    apply LinearMap.ext
    intro v
    change LinearMap.toMatrix bDom bCod fF *ᵥ v = bCod.equivFun (fF (bDom.equivFun.symm v))
    have hv : v = ⇑(bDom.repr (bDom.equivFun.symm v)) := by
      ext j
      change v j = bDom.equivFun (bDom.equivFun.symm v) j
      rw [bDom.equivFun.apply_symm_apply]
    conv_lhs => rw [hv]
    rw [LinearMap.toMatrix_mulVec_repr bDom bCod fF]
    rfl
  have hrange : LinearMap.range (Matrix.mulVecLin (LinearMap.toMatrix bDom bCod fF)) =
      Submodule.map bCod.equivFun.toLinearMap (LinearMap.range fF) := by
    rw [hmulVec, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [Matrix.rank, hrange, LinearEquiv.finrank_map_eq]
  have hrange_eq : LinearMap.range fF =
      (LinearMap.range (Matrix.mulVecLin A)).restrictScalars F := rfl
  rw [hrange_eq]
  change Module.finrank F ↥(LinearMap.range (Matrix.mulVecLin A)) =
    Module.finrank F K * A.rank
  rw [← Module.finrank_mul_finrank F K ↥(LinearMap.range (Matrix.mulVecLin A))]
  rfl

/-- Embedded matrix code `Em(C') ≤ Matrix m' n' F` obtained from a `K`-linear code
`C' : Submodule K (Matrix m₀ n₀ K)` via `F`-bases `bDom` and `bCod` (`main.tex:154-157`). -/
noncomputable def embedMatrixCode {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m₀ n₀ m' n' : Type*} [Fintype n₀] [Fintype m'] [Fintype n']
    [DecidableEq n']
    (bDom : Module.Basis n' F (n₀ → K)) (bCod : Module.Basis m' F (m₀ → K))
    (C' : Submodule K (Matrix m₀ n₀ K)) : Submodule F (Matrix m' n' F) :=
  (C'.restrictScalars F).map (embedMatrix bDom bCod)

theorem embedMatrixCode_def {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m₀ n₀ m' n' : Type*} [Fintype n₀] [Fintype m'] [Fintype n']
    [DecidableEq n']
    (bDom : Module.Basis n' F (n₀ → K)) (bCod : Module.Basis m' F (m₀ → K))
    (C' : Submodule K (Matrix m₀ n₀ K)) :
    embedMatrixCode bDom bCod C' = (C'.restrictScalars F).map (embedMatrix bDom bCod) := by rfl

@[simp, grind =]
theorem mem_embedMatrixCode_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m₀ n₀ m' n' : Type*} [Fintype n₀] [Fintype m'] [Fintype n']
    [DecidableEq n']
    {bDom : Module.Basis n' F (n₀ → K)} {bCod : Module.Basis m' F (m₀ → K)}
    {C' : Submodule K (Matrix m₀ n₀ K)} {M : Matrix m' n' F} :
    M ∈ embedMatrixCode bDom bCod C' ↔ ∃ A ∈ C', embedMatrix bDom bCod A = M := by
  change M ∈ (C'.restrictScalars F).map (embedMatrix bDom bCod) ↔ _
  simp

/-- Every embedded code `Em(C')` over an extension `K / F` of degree `e = Module.finrank F K` is
`e`-divisible (`main.tex:157`). -/
theorem isDivisibleMatrixCode_embedMatrixCode {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m₀ n₀ m' n' : Type*} [Fintype n₀] [Fintype m'] [Fintype n']
    [DecidableEq n']
    (bDom : Module.Basis n' F (n₀ → K)) (bCod : Module.Basis m' F (m₀ → K))
    (C' : Submodule K (Matrix m₀ n₀ K)) :
    IsDivisibleMatrixCode (Module.finrank F K) (embedMatrixCode bDom bCod C') := by
  rintro _ ⟨A, _, rfl⟩
  rw [rank_embedMatrix_eq_mul]
  exact dvd_mul_right _ _

/-- A linear matrix rank metric code `C ≤ Matrix m' n' F` **arises from a rank metric code over
`K`** (`main.tex:165`) if there exist row/column index dimensions `m₀, n₀ : ℕ`, `F`-bases
`bDom : Module.Basis n' F (Fin n₀ → K)` and `bCod : Module.Basis m' F (Fin m₀ → K)`, and a
`K`-linear matrix code `C' : Submodule K (Matrix (Fin m₀) (Fin n₀) K)` such that
`C = embedMatrixCode bDom bCod C'`. -/
def ArisesFromExtensionMatrixCode {F : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq n']
    (C : Submodule F (Matrix m' n' F)) : Prop :=
  ∃ (m₀ n₀ : ℕ) (bDom : Module.Basis n' F (Fin n₀ → K))
    (bCod : Module.Basis m' F (Fin m₀ → K))
    (C' : Submodule K (Matrix (Fin m₀) (Fin n₀) K)),
    C = embedMatrixCode bDom bCod C'

theorem arisesFromExtensionMatrixCode_def {F : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq n']
    (C : Submodule F (Matrix m' n' F)) :
    ArisesFromExtensionMatrixCode K C =
      ∃ (m₀ n₀ : ℕ) (bDom : Module.Basis n' F (Fin n₀ → K))
        (bCod : Module.Basis m' F (Fin m₀ → K))
        (C' : Submodule K (Matrix (Fin m₀) (Fin n₀) K)),
        C = embedMatrixCode bDom bCod C' := by rfl

@[simp, grind =]
theorem arisesFromExtensionMatrixCode_iff {F : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq n']
    {C : Submodule F (Matrix m' n' F)} :
    ArisesFromExtensionMatrixCode K C ↔
      ∃ (m₀ n₀ : ℕ) (bDom : Module.Basis n' F (Fin n₀ → K))
        (bCod : Module.Basis m' F (Fin m₀ → K))
        (C' : Submodule K (Matrix (Fin m₀) (Fin n₀) K)),
        C = embedMatrixCode bDom bCod C' := by rfl

/-- If `C ≤ Matrix (Fin m) (Fin n) F` arises from a rank metric code over a finite-dimensional
extension `K / F` of degree `e = Module.finrank F K ≥ 1`, then `e ∣ m`, `e ∣ n`, and `C` is
`e`-divisible (`main.tex:154-166`). -/
theorem arisesFromExtensionMatrixCode_dvd_and_divisible {F K : Type*} [Field F] [Field K]
    [Algebra F K] {m n : ℕ}
    {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (h : ArisesFromExtensionMatrixCode K C) :
    Module.finrank F K ∣ m ∧ Module.finrank F K ∣ n ∧
      IsDivisibleMatrixCode (Module.finrank F K) C := by
  obtain ⟨m₀, n₀, bDom, bCod, C', rfl⟩ := h
  have hm : m = m₀ * Module.finrank F K := by
    have h1 := Module.finrank_eq_card_basis bCod
    rw [Fintype.card_fin] at h1
    have h2 : Module.finrank F (Fin m₀ → K) =
        Module.finrank F K * Module.finrank K (Fin m₀ → K) :=
      (Module.finrank_mul_finrank F K (Fin m₀ → K)).symm
    rw [Module.finrank_fin_fun, mul_comm] at h2
    exact h1.symm.trans h2
  have hn : n = n₀ * Module.finrank F K := by
    have h1 := Module.finrank_eq_card_basis bDom
    rw [Fintype.card_fin] at h1
    have h2 : Module.finrank F (Fin n₀ → K) =
        Module.finrank F K * Module.finrank K (Fin n₀ → K) :=
      (Module.finrank_mul_finrank F K (Fin n₀ → K)).symm
    rw [Module.finrank_fin_fun, mul_comm] at h2
    exact h1.symm.trans h2
  exact ⟨⟨m₀, by linarith⟩, ⟨n₀, by linarith⟩,
    isDivisibleMatrixCode_embedMatrixCode bDom bCod C'⟩

/-- Changing the `F`-bases `bDom, bCod` corresponds to multiplying on the left and right by
matrices in `GL(m', F)` and `GL(n', F)`; conversely, left- and right-multiplication by
`(X, Y) ∈ GL(m', F) × GL(n', F)` preserves `ArisesFromExtensionMatrixCode K`. -/
theorem arisesFromExtensionMatrixCode_mul_equiv {F K : Type*} [Field F] [Field K] [Algebra F K]
    {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
    (X : Matrix.GeneralLinearGroup m' F) (Y : Matrix.GeneralLinearGroup n' F)
    {C : Submodule F (Matrix m' n' F)} (hC : ArisesFromExtensionMatrixCode K C) :
    let eXY : Matrix m' n' F →ₗ[F] Matrix m' n' F :=
      { toFun := fun A ↦ X.1 * A * Y.1
        map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A ↦ by simp [Matrix.smul_mul, Matrix.mul_smul] }
    ArisesFromExtensionMatrixCode K (C.map eXY) := by
  intro eXY
  obtain ⟨m₀, n₀, bDom, bCod, C', rfl⟩ := hC
  let eY : (n' → F) ≃ₗ[F] (n' → F) :=
    { toFun := fun v ↦ Y.1 *ᵥ v
      invFun := fun v ↦ (Y⁻¹).1 *ᵥ v
      left_inv := fun v ↦ by dsimp only; rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      map_add' := fun u v ↦ Matrix.mulVec_add Y.1 u v
      map_smul' := fun c v ↦ Matrix.mulVec_smul Y.1 c v }
  let eXinv : (m' → F) ≃ₗ[F] (m' → F) :=
    { toFun := fun v ↦ (X⁻¹).1 *ᵥ v
      invFun := fun v ↦ X.1 *ᵥ v
      left_inv := fun v ↦ by dsimp only; rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      map_add' := fun u v ↦ Matrix.mulVec_add (X⁻¹).1 u v
      map_smul' := fun c v ↦ Matrix.mulVec_smul (X⁻¹).1 c v }
  let φDom : (Fin n₀ → K) ≃ₗ[F] (Fin n₀ → K) :=
    bDom.equivFun.trans (eY.trans bDom.equivFun.symm)
  let φCod : (Fin m₀ → K) ≃ₗ[F] (Fin m₀ → K) :=
    bCod.equivFun.trans (eXinv.trans bCod.equivFun.symm)
  let bDom' : Module.Basis n' F (Fin n₀ → K) := bDom.map φDom
  let bCod' : Module.Basis m' F (Fin m₀ → K) := bCod.map φCod
  have hmat_eq : ∀ A : Matrix (Fin m₀) (Fin n₀) K,
      X.1 * embedMatrix bDom bCod A * Y.1 = embedMatrix bDom' bCod' A := by
    intro A
    have hDom_repr : ∀ w : n' → F, bDom'.equivFun.symm w = bDom.equivFun.symm (Y.1 *ᵥ w) := by
      intro w
      apply bDom'.equivFun.injective
      rw [bDom'.equivFun.apply_symm_apply]
      have hmap_equiv : bDom'.equivFun = φDom.symm.trans bDom.equivFun := by
        ext u j
        rfl
      rw [hmap_equiv]
      change w = bDom.equivFun (φDom.symm (bDom.equivFun.symm (Y.1 *ᵥ w)))
      have hφsymm : φDom.symm (bDom.equivFun.symm (Y.1 *ᵥ w)) =
          bDom.equivFun.symm (eY.symm (bDom.equivFun (bDom.equivFun.symm (Y.1 *ᵥ w)))) := rfl
      rw [hφsymm, bDom.equivFun.apply_symm_apply, bDom.equivFun.apply_symm_apply]
      change w = (Y⁻¹).1 *ᵥ (Y.1 *ᵥ w)
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have hCod_repr : ∀ u : Fin m₀ → K, bCod'.equivFun u = X.1 *ᵥ bCod.equivFun u := by
      intro u
      have hmap_equiv : bCod'.equivFun u = bCod.equivFun (φCod.symm u) := rfl
      rw [hmap_equiv]
      have hφsymm : φCod.symm u = bCod.equivFun.symm (eXinv.symm (bCod.equivFun u)) := rfl
      rw [hφsymm, bCod.equivFun.apply_symm_apply]
      rfl
    let fF : (Fin n₀ → K) →ₗ[F] (Fin m₀ → K) := (Matrix.mulVecLin A).restrictScalars F
    have hmul : ∀ v : n' → F,
        (X.1 * embedMatrix bDom bCod A * Y.1) *ᵥ v = embedMatrix bDom' bCod' A *ᵥ v := by
      intro v
      have hLHS : embedMatrix bDom' bCod' A *ᵥ v =
          bCod'.equivFun (fF (bDom'.equivFun.symm v)) := by
        rw [embedMatrix_def]
        have hv : v = ⇑(bDom'.repr (bDom'.equivFun.symm v)) := by
          ext j
          change v j = bDom'.equivFun (bDom'.equivFun.symm v) j
          rw [bDom'.equivFun.apply_symm_apply]
        conv_lhs => rw [hv]
        rw [LinearMap.toMatrix_mulVec_repr bDom' bCod' fF]
        rfl
      have hRHS : (X.1 * embedMatrix bDom bCod A * Y.1) *ᵥ v =
          X.1 *ᵥ (embedMatrix bDom bCod A *ᵥ (Y.1 *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hMid : embedMatrix bDom bCod A *ᵥ (Y.1 *ᵥ v) =
          bCod.equivFun (fF (bDom.equivFun.symm (Y.1 *ᵥ v))) := by
        rw [embedMatrix_def]
        have hw : Y.1 *ᵥ v = ⇑(bDom.repr (bDom.equivFun.symm (Y.1 *ᵥ v))) := by
          ext j
          change (Y.1 *ᵥ v) j = bDom.equivFun (bDom.equivFun.symm (Y.1 *ᵥ v)) j
          rw [bDom.equivFun.apply_symm_apply]
        conv_lhs => rw [hw]
        rw [LinearMap.toMatrix_mulVec_repr bDom bCod fF]
        rfl
      rw [hRHS, hMid, hLHS, hDom_repr, hCod_repr]
    ext i j
    have hcol := congr_fun (hmul (Pi.single j 1)) i
    simpa [Matrix.mulVec] using hcol
  refine ⟨m₀, n₀, bDom', bCod', C', ?_⟩
  ext B
  simp only [Submodule.mem_map, embedMatrixCode, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, (hmat_eq A).symm⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨embedMatrix bDom bCod A, ⟨A, hA, rfl⟩, hmat_eq A⟩

/-- The `F`-subspace of **alternating matrices** in `Matrix (Fin m) (Fin m) F` (`Aᵀ = -A` and
`A i i = 0` for all `i`, `main.tex:166`). -/
def alternatingMatrixCode (F : Type*) [Field F] (m : ℕ) :
    Submodule F (Matrix (Fin m) (Fin m) F) where
  carrier := {A : Matrix (Fin m) (Fin m) F | Aᵀ = -A ∧ ∀ i : Fin m, A i i = 0}
  add_mem' {A B} hA hB :=
    ⟨by rw [Matrix.transpose_add, hA.1, hB.1, neg_add],
     fun i ↦ by simp [hA.2 i, hB.2 i]⟩
  zero_mem' := ⟨by simp, fun _ ↦ rfl⟩
  smul_mem' c {A} hA :=
    ⟨by rw [Matrix.transpose_smul, hA.1, smul_neg],
     fun i ↦ by simp [hA.2 i]⟩

theorem alternatingMatrixCode_def (F : Type*) [Field F] (m : ℕ) :
    (alternatingMatrixCode F m : Set (Matrix (Fin m) (Fin m) F)) =
      {A : Matrix (Fin m) (Fin m) F | Aᵀ = -A ∧ ∀ i : Fin m, A i i = 0} := by rfl

@[simp, grind =]
theorem mem_alternatingMatrixCode_iff {F : Type*} [Field F] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} :
    A ∈ alternatingMatrixCode F m ↔ Aᵀ = -A ∧ ∀ i : Fin m, A i i = 0 := by rfl

/-- Every finite-dimensional vector space over any field `F` equipped with a left-separating
alternating bilinear form `B` has even `F`-dimension. -/
private lemma even_finrank_of_isAlt_separatingLeft {F : Type*} [Field F] :
    ∀ n : ℕ, ∀ (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n →
      ∀ B : LinearMap.BilinForm F V, B.IsAlt → B.SeparatingLeft → Even n
  | 0, _, _, _, _, _, _, _, _ => Even.zero
  | n + 1, V, _, _, _, hdim, B, halt, hsep => by
      have hpos : 0 < Module.finrank F V := by omega
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨u, hu⟩ := exists_ne (0 : V)
      have hBu_ne : ∃ w : V, B u w ≠ 0 := by
        by_contra! hall
        exact hu (hsep u hall)
      obtain ⟨w₀, hw₀⟩ := hBu_ne
      let w : V := (B u w₀)⁻¹ • w₀
      have hBuw : B u w = 1 := by
        simp [w, map_smul, inv_mul_cancel₀ hw₀]
      have hBwu : B w u = -1 := by
        have h := LinearMap.IsAlt.neg halt u w
        rw [hBuw] at h
        exact h.symm
      let P : Submodule F V := Submodule.span F ({u, w} : Set V)
      let Pperp : Submodule F V :=
        { carrier := {x : V | B u x = 0 ∧ B w x = 0}
          add_mem' := fun {x y} hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
          zero_mem' := ⟨by simp, by simp⟩
          smul_mem' := fun c {x} hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
      have hdisj : Disjoint P Pperp := by
        rw [Submodule.disjoint_def]
        intro x hxP ⟨hux, hwx⟩
        rw [Submodule.mem_span_pair] at hxP
        obtain ⟨a, b, rfl⟩ := hxP
        have h1 : b = 0 := by
          have hcalc : B u (a • u + b • w) = b := by simp [halt u, hBuw]
          rw [hcalc] at hux
          exact hux
        have h2 : a = 0 := by
          have hcalc : B w (a • u + b • w) = -a := by simp [hBwu, h1]
          rw [hcalc, neg_eq_zero] at hwx
          exact hwx
        simp [h1, h2]
      have hsup : P ⊔ Pperp = ⊤ := by
        rw [eq_top_iff]
        intro x _
        let p : V := B u x • w - B w x • u
        have hpP : p ∈ P := by
          refine P.sub_mem (P.smul_mem _ (Submodule.subset_span (by simp)))
            (P.smul_mem _ (Submodule.subset_span (by simp)))
        have hqPperp : x - p ∈ Pperp := by
          refine ⟨?_, ?_⟩
          · simp [p, halt u, hBuw]
          · simp [p, halt w, hBwu]
        have hx_eq : p + (x - p) = x := add_sub_cancel p x
        exact hx_eq ▸ Submodule.add_mem_sup hpP hqPperp
      have hdimP : Module.finrank F P = 2 := by
        have hli : LinearIndependent F ![u, w] := by
          rw [LinearIndependent.pair_iff]
          intro a b hab
          have h1 : b = 0 := by
            have h0 := congr_arg (fun z ↦ B u z) hab
            have hcalc : B u (a • u + b • w) = b := by simp [halt u, hBuw]
            simpa [hcalc] using h0
          have h2 : a = 0 := by
            have h0 := congr_arg (fun z ↦ B w z) hab
            have hcalc : B w (a • u + b • w) = -a := by simp [hBwu, h1]
            simpa [hcalc] using h0
          exact ⟨h2, h1⟩
        have hspan : Submodule.span F (Set.range ![u, w]) = P := by
          congr 1; ext z; simp [or_comm]
        rw [← hspan, finrank_span_eq_card hli]
        simp
      have hsum : Module.finrank F P + Module.finrank F Pperp = Module.finrank F V := by
        have := Submodule.finrank_sup_add_finrank_inf_eq P Pperp
        rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero] at this
        exact this.symm
      have hn1 : 1 ≤ n := by omega
      let BP : LinearMap.BilinForm F Pperp := B.restrict Pperp
      have hBP_alt : BP.IsAlt := fun x ↦ halt x.1
      have hBP_sep : BP.SeparatingLeft := by
        intro x hx
        ext
        refine hsep x.1 fun y ↦ ?_
        let p : V := B u y • w - B w y • u
        have hq : y - p ∈ Pperp := ⟨by simp [p, halt u, hBuw], by simp [p, halt w, hBwu]⟩
        have hxp : B x.1 p = 0 := by
          have hxu : B x.1 u = 0 := by
            have := LinearMap.IsAlt.neg halt u x.1
            rw [x.2.1, neg_zero] at this
            exact this.symm
          have hxw : B x.1 w = 0 := by
            have := LinearMap.IsAlt.neg halt w x.1
            rw [x.2.2, neg_zero] at this
            exact this.symm
          simp [p, LinearMap.map_sub, hxu, hxw]
        have hx_qp : B x.1 (y - p) = 0 := hx ⟨y - p, hq⟩
        calc B x.1 y = B x.1 p + B x.1 (y - p) := by rw [← map_add, add_sub_cancel]
          _ = 0 := by rw [hxp, hx_qp, add_zero]
      have heven_perp : Even (n - 1) :=
        even_finrank_of_isAlt_separatingLeft (n - 1) Pperp (by omega) BP hBP_alt hBP_sep
      obtain ⟨k, hk⟩ := heven_perp
      exact ⟨k + 1, by omega⟩

/-- Every alternating matrix over a field `F` has **even rank** (`2 ∣ A.rank`), so
`alternatingMatrixCode F m` is `2`-divisible (`main.tex:166`). -/
theorem isDivisibleMatrixCode_two_alternatingMatrixCode (F : Type*) [Field F] (m : ℕ) :
    IsDivisibleMatrixCode 2 (alternatingMatrixCode F m) := by
  intro A ⟨hskew, hdiag⟩
  have hskew_ij : ∀ i j : Fin m, A j i = -A i j := fun i j ↦ by
    have := congr_fun (congr_fun hskew i) j
    simpa using this
  have hquad : ∀ v : Fin m → F, dotProduct v (A *ᵥ v) = 0 := by
    intro v
    have hexpand : dotProduct v (A *ᵥ v) =
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)), v p.1 * A p.1 p.2 * v p.2 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hexpand]
    let Slt := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2
    let Seq := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 = p.2
    let Sgt := (Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.2 < p.1
    have hpart : (Finset.univ : Finset (Fin m × Fin m)) = Slt ∪ (Seq ∪ Sgt) := by
      ext ⟨i, j⟩
      simp only [Slt, Seq, Sgt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hdisj1 : Disjoint Slt (Seq ∪ Sgt) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with h2 | h2 <;> omega
    have hdisj2 : Disjoint Seq Sgt := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Seq, Sgt, Finset.mem_filter] at h1 h2
      omega
    rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hSeq0 : ∑ p ∈ Seq, v p.1 * A p.1 p.2 * v p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      rw [heq, hdiag p.2, mul_zero, zero_mul]
    have hbij : ∑ p ∈ Sgt, v p.1 * A p.1 p.2 * v p.2 =
        ∑ p ∈ Slt, v p.2 * A p.2 p.1 * v p.1 := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        cases h; rfl
      · rintro ⟨i, j⟩ hp
        refine ⟨(j, i), ?_, rfl⟩
        simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro _ _; rfl
    rw [hSeq0, zero_add, hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [hskew_ij p.1 p.2]
    ring
  -- Descend `(x, y) ↦ x ⬝ᵥ (A *ᵥ y)` to the quotient `(Fin m → F) ⧸ ker(mulVecLin A)`
  let K : Submodule F (Fin m → F) := LinearMap.ker (Matrix.mulVecLin A)
  have hleft_ker : ∀ u ∈ K, ∀ v : Fin m → F, dotProduct u (A *ᵥ v) = 0 := by
    intro u hu v
    have hAu : A *ᵥ u = 0 := hu
    have hAT : Aᵀ *ᵥ u = 0 := by rw [hskew, Matrix.neg_mulVec, hAu, neg_zero]
    have hvec : Matrix.vecMul u A = Aᵀ *ᵥ u := by
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.dotProduct_mulVec, hvec, hAT, zero_dotProduct]
  have hright_ker : ∀ u : Fin m → F, ∀ v ∈ K, dotProduct u (A *ᵥ v) = 0 := by
    intro u v hv
    have hAv : A *ᵥ v = 0 := hv
    rw [hAv, dotProduct_zero]
  let B₀ : LinearMap.BilinForm F (Fin m → F) :=
    LinearMap.mk₂ F (fun x y ↦ dotProduct x (A *ᵥ y))
      (fun x₁ x₂ y ↦ add_dotProduct x₁ x₂ (A *ᵥ y))
      (fun c x y ↦ smul_dotProduct c x (A *ᵥ y))
      (fun x y₁ y₂ ↦ by rw [Matrix.mulVec_add, dotProduct_add])
      (fun c x y ↦ by rw [Matrix.mulVec_smul, dotProduct_smul])
  let f₁ : (Fin m → F) →ₗ[F] ((Fin m → F) ⧸ K →ₗ[F] F) :=
    { toFun := fun x ↦ K.liftQ (B₀ x) fun v hv ↦ hright_ker x v hv
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        induction y using Submodule.Quotient.induction_on with | _ v =>
        exact add_dotProduct x₁ x₂ (A *ᵥ v)
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        induction y using Submodule.Quotient.induction_on with | _ v =>
        exact smul_dotProduct c x (A *ᵥ v) }
  let Bq : LinearMap.BilinForm F ((Fin m → F) ⧸ K) :=
    K.liftQ f₁ fun u hu ↦ LinearMap.ext fun y ↦ by
      induction y using Submodule.Quotient.induction_on with | _ v =>
      exact hleft_ker u hu v
  have hBq_mk : ∀ u v : Fin m → F,
      Bq (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = dotProduct u (A *ᵥ v) :=
    fun _ _ ↦ rfl
  have hBq_alt : Bq.IsAlt := by
    intro x
    induction x using Submodule.Quotient.induction_on with | _ v =>
    rw [hBq_mk]
    exact hquad v
  have hBq_sep : Bq.SeparatingLeft := by
    intro x hx
    induction x using Submodule.Quotient.induction_on with | _ u =>
    rw [Submodule.Quotient.mk_eq_zero]
    change A *ᵥ u = 0
    have hATu : Aᵀ *ᵥ u = 0 := by
      ext j
      have h0 : Bq (Submodule.Quotient.mk u) (Submodule.Quotient.mk (Pi.single j 1)) = 0 := hx _
      rw [hBq_mk] at h0
      have hcol : A *ᵥ Pi.single j 1 = fun i ↦ A i j := by
        ext i; simp [Matrix.mulVec]
      rw [hcol] at h0
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
    rw [hskew, Matrix.neg_mulVec, neg_eq_zero] at hATu
    exact hATu
  have heven := even_finrank_of_isAlt_separatingLeft
    (Module.finrank F ((Fin m → F) ⧸ K)) ((Fin m → F) ⧸ K) rfl Bq hBq_alt hBq_sep
  have hquot : Module.finrank F ((Fin m → F) ⧸ K) = A.rank := by
    have h1 := Submodule.finrank_quotient_add_finrank K
    have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
    change Module.finrank F ((Fin m → F) ⧸ K) + Module.finrank F K = _ at h1
    change A.rank + Module.finrank F K = _ at h2
    omega
  rw [hquot] at heven
  exact even_iff_two_dvd.mp heven

/-- When `m` is odd (`Odd m`), no linear matrix rank metric code in `Matrix (Fin m) (Fin m) F`
(in particular, `alternatingMatrixCode F m`) can arise from a rank metric code over a quadratic
extension `K / F` (`Module.finrank F K = 2`, `main.tex:166`). -/
theorem not_arisesFromExtension_alternating_odd {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hdeg : Module.finrank F K = 2) {m : ℕ} (hm : Odd m) :
    ¬ ArisesFromExtensionMatrixCode K (alternatingMatrixCode F m) := by
  intro har
  have hdvd := (arisesFromExtensionMatrixCode_dvd_and_divisible har).1
  rw [hdeg] at hdvd
  obtain ⟨k, rfl⟩ := hm
  omega

/-- **Question 1.1** (`\label{question}`, `main.tex:151, 173-175`): for finite field `F` and finite
extensions `E / F` of degree `m = [E : F] ≥ 1` and `K / F` of degree `e = [K : F] ≥ 1` and
`n ≥ 1`, asks whether every `E`-linear `e`-divisible matrix rank metric code
`C ≤ Matrix (Fin m) (Fin n) F` is equivalent to one arising from a rank metric code over `K`
(`Matrix (Fin (m / e)) (Fin (n / e)) K`). Section 4 proves this holds (up to code equivalence) when
`m ∣ n` and `⋂_{A ∈ C} ker(A) = {0}`, while Section 5 constructs counterexamples when `e ∤ m`. -/
def QuestionOneOne (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra F K] (m n e : ℕ) : Prop :=
  Finite F → 1 ≤ m → 1 ≤ n → 1 ≤ e → Module.finrank F E = m → Module.finrank F K = e →
    ∀ C : Submodule F (Matrix (Fin m) (Fin n) F),
      IsFqMLinearMatrixCode E C →
      IsDivisibleMatrixCode e C →
      ∃ C' : Submodule F (Matrix (Fin m) (Fin n) F),
        AreEquivMatrixCodes C C' ∧ ArisesFromExtensionMatrixCode K C'

theorem questionOneOne_def (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra F K] (m n e : ℕ) :
    QuestionOneOne F E K m n e =
      (Finite F → 1 ≤ m → 1 ≤ n → 1 ≤ e → Module.finrank F E = m → Module.finrank F K = e →
        ∀ C : Submodule F (Matrix (Fin m) (Fin n) F),
          IsFqMLinearMatrixCode E C →
          IsDivisibleMatrixCode e C →
          ∃ C' : Submodule F (Matrix (Fin m) (Fin n) F),
            AreEquivMatrixCodes C C' ∧ ArisesFromExtensionMatrixCode K C') := by rfl

theorem questionOneOne_iff {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra F K] {m n e : ℕ} :
    QuestionOneOne F E K m n e ↔
      (Finite F → 1 ≤ m → 1 ≤ n → 1 ≤ e → Module.finrank F E = m → Module.finrank F K = e →
        ∀ C : Submodule F (Matrix (Fin m) (Fin n) F),
          IsFqMLinearMatrixCode E C →
          IsDivisibleMatrixCode e C →
          ∃ C' : Submodule F (Matrix (Fin m) (Fin n) F),
            AreEquivMatrixCodes C C' ∧ ArisesFromExtensionMatrixCode K C') := by rfl

end FieldExtensionEmbedding

/-! ### 3. Section 3.1 — Block-Diagonal Repetition Codes -/

section BlockDiagRepetition

/-- The `e`-fold block-diagonal repetition linear map `C ↦ diag(C, …, C)` from `Matrix m m F` into
`Matrix (Fin e × m) (Fin e × m) F` (`\label{rk:repetitionrank}`, `main.tex:274-275`). -/
def blockDiagRepeat {F : Type*} [Field F] (e : ℕ) {m : Type*} :
    Matrix m m F →ₗ[F] Matrix (Fin e × m) (Fin e × m) F where
  toFun C := Matrix.of fun p q ↦ if p.1 = q.1 then C p.2 q.2 else 0
  map_add' A B := by
    ext ⟨i, r⟩ ⟨j, s⟩
    by_cases hij : i = j <;> simp [hij]
  map_smul' c A := by
    ext ⟨i, r⟩ ⟨j, s⟩
    by_cases hij : i = j <;> simp [hij]

theorem blockDiagRepeat_def {F : Type*} [Field F] (e : ℕ) {m : Type*}
    (C : Matrix m m F) :
    blockDiagRepeat e C = Matrix.of fun p q ↦ if p.1 = q.1 then C p.2 q.2 else 0 := by rfl

@[simp, grind =]
theorem blockDiagRepeat_apply {F : Type*} [Field F] (e : ℕ) {m : Type*}
    (C : Matrix m m F) (p q : Fin e × m) :
    blockDiagRepeat e C p q = if p.1 = q.1 then C p.2 q.2 else 0 := by rfl

theorem blockDiagRepeat_mul {F : Type*} [Field F] (e : ℕ) {m : Type*} [Fintype m]
    (A B : Matrix m m F) :
    blockDiagRepeat e (A * B) = blockDiagRepeat e A * blockDiagRepeat e B := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [blockDiagRepeat_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    have hsum : (∑ k : Fin e, ∑ t : m,
        (if i = k then A r t else 0) * (if k = i then B t s else 0)) =
        ∑ t : m, A r t * B t s := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hik : i ≠ k := hki.symm
        simp [hik]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [↓reduceIte]
    exact hsum.symm
  · simp only [hij, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hij]
    · simp [hik]

/-- The `e`-fold block-diagonal repetition code `C = {diag(A, …, A) | A ∈ C'}` associated with
`C' : Submodule F (Matrix m m F)` (`main.tex:275`). -/
def blockDiagRepeatCode {F : Type*} [Field F] (e : ℕ) {m : Type*}
    (C' : Submodule F (Matrix m m F)) :
    Submodule F (Matrix (Fin e × m) (Fin e × m) F) :=
  C'.map (blockDiagRepeat e)

theorem blockDiagRepeatCode_def {F : Type*} [Field F] (e : ℕ) {m : Type*}
    (C' : Submodule F (Matrix m m F)) :
    blockDiagRepeatCode e C' = C'.map (blockDiagRepeat e) := by rfl

@[simp, grind =]
theorem mem_blockDiagRepeatCode_iff {F : Type*} [Field F] {e : ℕ} {m : Type*}
    {C' : Submodule F (Matrix m m F)} {B : Matrix (Fin e × m) (Fin e × m) F} :
    B ∈ blockDiagRepeatCode e C' ↔ ∃ A ∈ C', blockDiagRepeat e A = B := by
  change B ∈ C'.map (blockDiagRepeat e) ↔ _
  simp

/-- Rank of `blockDiagRepeat e A` equals `e * A.rank`. -/
theorem rank_blockDiagRepeat {F : Type*} [Field F] (e : ℕ) {m : Type*} [Fintype m]
    (A : Matrix m m F) :
    (blockDiagRepeat e A).rank = e * A.rank := by
  let ψ : ((Fin e × m) → F) ≃ₗ[F] (Fin e → (m → F)) :=
    { toFun := fun v i r ↦ v (i, r)
      invFun := fun f p ↦ f p.1 p.2
      left_inv := fun v ↦ funext fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun _ ↦ funext fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmul : ∀ v : (Fin e × m) → F,
      ψ (blockDiagRepeat e A *ᵥ v) = fun i ↦ A *ᵥ (ψ v i) := by
    intro v
    ext i r
    change ∑ q : Fin e × m, blockDiagRepeat e A (i, r) q * v q =
      ∑ s : m, A r s * v (i, s)
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hik : i ≠ k := hki.symm
      simp [hik]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hrange :
      Submodule.map ψ.toLinearMap (LinearMap.range (Matrix.mulVecLin (blockDiagRepeat e A))) =
      Submodule.pi Set.univ (fun _ : Fin e ↦ LinearMap.range (Matrix.mulVecLin A)) := by
    ext f
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · rintro ⟨v, ⟨x, rfl⟩, rfl⟩ i
      exact ⟨ψ x i, (congr_fun (hmul x) i).symm⟩
    · intro hf
      choose g hg using hf
      refine ⟨ψ.symm f, ⟨ψ.symm g, ?_⟩, ψ.apply_symm_apply f⟩
      apply ψ.injective
      change ψ (blockDiagRepeat e A *ᵥ ψ.symm g) = ψ (ψ.symm f)
      rw [hmul, ψ.apply_symm_apply, ψ.apply_symm_apply]
      ext i r
      exact congr_fun (hg i) r
  rw [Matrix.rank, ← LinearEquiv.finrank_map_eq ψ, hrange]
  have hpi :
      Module.finrank F
        ↥(Submodule.pi Set.univ fun _ : Fin e ↦ LinearMap.range (Matrix.mulVecLin A)) =
      Module.finrank F (Fin e → ↥(LinearMap.range (Matrix.mulVecLin A))) := by
    let epi :
        ↥(Submodule.pi Set.univ fun _ : Fin e ↦ LinearMap.range (Matrix.mulVecLin A)) ≃ₗ[F]
        (Fin e → ↥(LinearMap.range (Matrix.mulVecLin A))) :=
      { toFun := fun x i ↦ ⟨x.1 i, x.2 i trivial⟩
        invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact LinearEquiv.finrank_eq epi
  rw [hpi, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rfl

/-- Every block-diagonal repetition code `blockDiagRepeatCode e C'` is `e`-divisible
(`main.tex:276`). -/
theorem isDivisibleMatrixCode_blockDiagRepeatCode {F : Type*} [Field F] (e : ℕ)
    {m : Type*} [Fintype m] (C' : Submodule F (Matrix m m F)) :
    IsDivisibleMatrixCode e (blockDiagRepeatCode e C') := by
  rintro _ ⟨A, _, rfl⟩
  rw [rank_blockDiagRepeat]
  exact dvd_mul_right _ _

/-- **Equation (1), Remark 3.1** (`\label{eq:leftidea}`, `main.tex:278-293`): if `C'` contains an
invertible matrix `C₀` (`IsUnit C₀`), then for `1 ≤ e`, the left idealizer of
`blockDiagRepeatCode e C'` consists precisely of `{diag(A, …, A) | A ∈ leftIdealizer C'}`. -/
theorem leftIdealizer_blockDiagRepeatCode {F : Type*} [Field F] {e : ℕ} (he : 1 ≤ e)
    {m : Type*} [Fintype m] [DecidableEq m] {C' : Submodule F (Matrix m m F)}
    (hunit : ∃ C₀ ∈ C', IsUnit C₀) :
    (leftIdealizer (blockDiagRepeatCode e C') : Set (Matrix (Fin e × m) (Fin e × m) F)) =
      blockDiagRepeat e '' (leftIdealizer C' : Set (Matrix m m F)) := by
  obtain ⟨C₀, hC₀, hC₀_unit⟩ := hunit
  obtain ⟨uC₀, huC₀⟩ := hC₀_unit
  let i₀ : Fin e := ⟨0, he⟩
  ext B
  simp only [SetLike.mem_coe, mem_leftIdealizer_iff, Set.mem_image]
  constructor
  · intro hB
    let blk : Fin e → Fin e → Matrix m m F := fun i j ↦ Matrix.of fun r s ↦ B (i, r) (j, s)
    have hmul_blk : ∀ (C : Matrix m m F) (i j : Fin e),
        Matrix.of (fun r s ↦ (B * blockDiagRepeat e C) (i, r) (j, s)) = blk i j * C := by
      intro C i j
      ext r s
      simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagRepeat_apply]
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, blk,
        Matrix.of_apply]
    obtain ⟨D₀, _, hBD₀⟩ := hB (blockDiagRepeat e C₀) ⟨C₀, hC₀, rfl⟩
    have hoff : ∀ i j : Fin e, i ≠ j → blk i j = 0 := by
      intro i j hij
      have h1 : blk i j * C₀ = 0 := by
        rw [← hmul_blk C₀ i j, ← hBD₀]
        ext r s
        simp [hij]
      calc blk i j = blk i j * (uC₀.1 * (uC₀⁻¹).1) := by rw [Units.mul_inv, mul_one]
        _ = (blk i j * C₀) * (uC₀⁻¹).1 := by rw [huC₀, mul_assoc]
        _ = 0 := by rw [h1, zero_mul]
    have hdiag_eq : ∀ i : Fin e, blk i i = blk i₀ i₀ := by
      intro i
      have hi : blk i i * C₀ = D₀ := by
        rw [← hmul_blk C₀ i i, ← hBD₀]
        ext r s; simp
      have h0 : blk i₀ i₀ * C₀ = D₀ := by
        rw [← hmul_blk C₀ i₀ i₀, ← hBD₀]
        ext r s; simp
      calc blk i i = (blk i i * C₀) * (uC₀⁻¹).1 := by
              rw [← huC₀, mul_assoc, Units.mul_inv, mul_one]
        _ = (blk i₀ i₀ * C₀) * (uC₀⁻¹).1 := by rw [hi, h0]
        _ = blk i₀ i₀ := by rw [← huC₀, mul_assoc, Units.mul_inv, mul_one]
    have hBeq : blockDiagRepeat e (blk i₀ i₀) = B := by
      ext ⟨i, r⟩ ⟨j, s⟩
      by_cases hij : i = j
      · subst hij
        have := congr_fun (congr_fun (hdiag_eq i) r) s
        simpa [blk] using this.symm
      · have := congr_fun (congr_fun (hoff i j hij) r) s
        simpa [hij, blk] using this.symm
    refine ⟨blk i₀ i₀, fun C hC ↦ ?_, hBeq⟩
    obtain ⟨D, hDC', hBD⟩ := hB (blockDiagRepeat e C) ⟨C, hC, rfl⟩
    have hD_eq : blk i₀ i₀ * C = D := by
      rw [← hmul_blk C i₀ i₀, ← hBD]
      ext r s; simp
    rwa [hD_eq]
  · rintro ⟨A, hA, rfl⟩ _ ⟨C, hC, rfl⟩
    rw [← blockDiagRepeat_mul]
    exact ⟨A * C, hA C hC, rfl⟩

/-- Ring isomorphism `leftIdealizer C' ≃+* leftIdealizer (blockDiagRepeatCode e C')` when `1 ≤ e`
and `C'` contains an invertible matrix (`main.tex:294`). -/
noncomputable def leftIdealizer_blockDiagRepeatCode_ringEquiv {F : Type*} [Field F] {e : ℕ}
    (he : 1 ≤ e) {m : Type*} [Fintype m] [DecidableEq m] {C' : Submodule F (Matrix m m F)}
    (hunit : ∃ C₀ ∈ C', IsUnit C₀) :
    leftIdealizer C' ≃+* leftIdealizer (blockDiagRepeatCode e C') := by
  let f : leftIdealizer C' →+* leftIdealizer (blockDiagRepeatCode e C') :=
    { toFun := fun A ↦ ⟨blockDiagRepeat e A.1, by
        rintro _ ⟨C, hC, rfl⟩
        rw [← blockDiagRepeat_mul]
        exact ⟨A.1 * C, A.2 C hC, rfl⟩⟩
      map_one' := Subtype.ext (by
        ext ⟨i, r⟩ ⟨j, s⟩
        by_cases hij : i = j <;> simp [Matrix.one_apply, Prod.ext_iff, hij])
      map_mul' := fun A B ↦ Subtype.ext (blockDiagRepeat_mul e A.1 B.1)
      map_zero' := Subtype.ext (map_zero (blockDiagRepeat e))
      map_add' := fun A B ↦ Subtype.ext (map_add (blockDiagRepeat e) A.1 B.1) }
  refine RingEquiv.ofBijective f ⟨fun A B h ↦ ?_, fun B ↦ ?_⟩
  · ext r s
    have hval := congr_fun (congr_fun (congr_arg Subtype.val h) (⟨0, he⟩, r)) (⟨0, he⟩, s)
    simpa [f] using hval
  · have hmem : B.1 ∈ (leftIdealizer (blockDiagRepeatCode e C') : Set _) := B.2
    rw [leftIdealizer_blockDiagRepeatCode he hunit] at hmem
    obtain ⟨A, hA, hAB⟩ := hmem
    exact ⟨⟨A, hA⟩, Subtype.ext hAB⟩

/-- **Remark 3.1 Non-Linearity Conclusion** (`\label{rk:repetitionrank}`, `main.tex:294-295`): for
a finite field `F`, `1 < e`, `1 ≤ m`, and any field `K` of cardinality `Nat.card F ^ (e * m)`
(`𝔽_{q^{em}}`), if `C' ≤ Matrix (Fin m) (Fin m) F` contains an invertible matrix, then the `e`-fold
block-diagonal repetition code `blockDiagRepeatCode e C'` is **not** `K`-linear
(`¬ IsFqMLinearMatrixCode K (blockDiagRepeatCode e C')`). -/
theorem not_isFqMLinearMatrixCode_blockDiagRepeatCode {F K : Type*} [Field F] [Finite F]
    [Field K] {e m : ℕ} (he : 1 < e) (hm : 1 ≤ m)
    (hcardK : Nat.card K = Nat.card F ^ (e * m))
    {C' : Submodule F (Matrix (Fin m) (Fin m) F)} (hunit : ∃ C₀ ∈ C', IsUnit C₀) :
    ¬ IsFqMLinearMatrixCode K (blockDiagRepeatCode e C') := by
  rintro ⟨R, hR, ⟨φ⟩⟩
  let eL := leftIdealizer_blockDiagRepeatCode_ringEquiv (by omega : 1 ≤ e) hunit
  let inc : R →+* leftIdealizer (blockDiagRepeatCode e C') := Subring.inclusion hR
  let ψ : K →+* Matrix (Fin m) (Fin m) F :=
    (leftIdealizer C').subtype.comp (eL.symm.toRingHom.comp (inc.comp φ.symm.toRingHom))
  have hne : (0 : Fin m → F) ≠ Pi.single ⟨0, hm⟩ 1 := by
    intro h
    have := congr_fun h ⟨0, hm⟩
    simp at this
  let v₀ : Fin m → F := Pi.single ⟨0, hm⟩ 1
  have hinj : Function.Injective (fun c : K ↦ (ψ c) *ᵥ v₀) := by
    intro c₁ c₂ h
    change ψ c₁ *ᵥ v₀ = ψ c₂ *ᵥ v₀ at h
    by_contra hne_c
    have hsub : ψ (c₁ - c₂) *ᵥ v₀ = 0 := by
      rw [map_sub, Matrix.sub_mulVec, h, sub_self]
    have hinv : ψ (c₁ - c₂)⁻¹ * ψ (c₁ - c₂) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_c), map_one]
    have hv₀ : v₀ = 0 := by
      calc v₀ = 1 *ᵥ v₀ := (Matrix.one_mulVec v₀).symm
        _ = (ψ (c₁ - c₂)⁻¹ * ψ (c₁ - c₂)) *ᵥ v₀ := by rw [hinv]
        _ = ψ (c₁ - c₂)⁻¹ *ᵥ (ψ (c₁ - c₂) *ᵥ v₀) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hsub, Matrix.mulVec_zero]
    exact hne hv₀.symm
  have _ : Finite (Fin m → F) := Pi.finite
  have hle : Nat.card K ≤ Nat.card (Fin m → F) := Nat.card_le_card_of_injective _ hinj
  let _ : Fintype F := Fintype.ofFinite F
  have hcard_vec : Nat.card (Fin m → F) = Nat.card F ^ m := by
    simp [Nat.card_eq_fintype_card]
  have hF2 : 1 < Nat.card F := by
    simpa [Nat.card_eq_fintype_card] using (Fintype.one_lt_card : 1 < Fintype.card F)
  have hlt : Nat.card F ^ m < Nat.card F ^ (e * m) := by
    refine Nat.pow_lt_pow_right hF2 ?_
    calc m = 1 * m := (one_mul m).symm
      _ < e * m := Nat.mul_lt_mul_of_pos_right he hm
  omega

end BlockDiagRepetition

end Papers.arxiv_2211_08180
