module

/- Source paper attribution (adapted work):
   Adapted from: Vladimir Zolotov, "Scalar product and distance in barycentric
   coordinates", arXiv:2212.11712, https://arxiv.org/abs/2212.11712.
   Copyright (c) 2022 Vladimir Zolotov. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_11712.Defs
public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Negative-Type Inequalities, Euclidean Realization, and Sturm Nonnegative Curvature

This module develops the metric-space, Gram/bilinear-form realization, and Sturm-curvature
machinery underlying Sections 6.3 and 6.4 of Vladimir Zolotov, *"Scalar product and distance in
barycentric coordinates"* (`arXiv:2212.11712`):

1. **Four-point star tree $K_{1,3}$ (`Papers.arxiv_2212_11712.FourPointStar`) and negative-type
   inequalities**: proves that the unsquared distance kernel `(x, y) ↦ dist x y` on
   `Papers.arxiv_2212_11712.FourPointStar` is conditionally negative definite while
   `Papers.arxiv_2212_11712.FourPointStar` admits no isometric embedding into any real
   inner-product space, and shows that isometric embeddability into a real inner-product space
   implies conditional negative definiteness of both `dist ^ 2` and `dist`.
2. **Euclidean realization of positive-semidefinite forms and matrices**: characterizes positive
   semidefiniteness of `LinearMap.BilinForm.toMatrix (Pi.basisFun ℝ (Fin k)) B` for symmetric
   bilinear forms `B` on `Fin k → ℝ`, realizes any positive-semidefinite bilinear form on
   `Fin k → ℝ` via a linear map into `EuclideanSpace ℝ (Fin k)`, and realizes any real
   positive-semidefinite `k × k` matrix as a Gram matrix in `EuclideanSpace ℝ (Fin k)`.
3. **Sturm nonnegative curvature (`Papers.arxiv_2212_11712.IsSturmNonnegCurv`)**: proves
   `List.TFAE` equivalences between K.-T. Sturm's barycentric variance inequality and
   single-negative-weight zero-sum quadratic-form inequalities (both over `Fin n` on general
   pseudo-metric spaces and intrinsically on finite `[Fintype Y]` spaces), establishes Sturm
   nonnegative curvature when `dist ^ 2` is conditionally negative definite (hence on every real
   inner-product space), proves the universal three-point Sturm inequality on every pseudo-metric
   space, and refutes `Papers.arxiv_2212_11712.IsSturmNonnegCurv` on
   `Papers.arxiv_2212_11712.FourPointStar`.

## Main declarations

* `Papers.arxiv_2212_11712.isConditionallyNegDef_dist_fourPointStar`,
  `Papers.arxiv_2212_11712.sum_mul_dist_fourPointStar_nonpos`,
  `Papers.arxiv_2212_11712.fin_sum_mul_dist_fourPointStar_nonpos`,
  `Papers.arxiv_2212_11712.not_exists_isometry_fourPointStar`,
  `Papers.arxiv_2212_11712.not_exists_isometry_euclideanSpace_fourPointStar`,
  `Papers.arxiv_2212_11712.isConditionallyNegDef_dist_sq_of_isometry_innerProduct`,
  `Papers.arxiv_2212_11712.isConditionallyNegDef_dist_of_isometry_innerProduct`.
* `Papers.arxiv_2212_11712.posSemidef_toMatrix_iff`,
  `Papers.arxiv_2212_11712.exists_linearMap_euclideanSpace_eq_of_isPosSemidef`,
  `Papers.arxiv_2212_11712.exists_gram_eq_of_posSemidef`.
* `Papers.arxiv_2212_11712.IsSturmNonnegCurv.comp_isometry`,
  `Papers.arxiv_2212_11712.isSturmNonnegCurv_iff_of_isometryEquiv`,
  `Papers.arxiv_2212_11712.isSturmNonnegCurv_tfae`,
  `Papers.arxiv_2212_11712.isSturmNonnegCurv_iff_single_neg_weight`,
  `Papers.arxiv_2212_11712.isSturmNonnegCurv_iff_at_most_one_neg_weight`,
  `Papers.arxiv_2212_11712.isSturmNonnegCurv_fintype_tfae`,
  `Papers.arxiv_2212_11712.isSturmNonnegCurv_fintype_iff`.
* `Papers.arxiv_2212_11712.isSturmNonnegCurv_of_isConditionallyNegDef_dist_sq`,
  `Papers.arxiv_2212_11712.isSturmNonnegCurv_of_innerProductSpace`,
  `Papers.arxiv_2212_11712.isSturmNonnegCurv_of_isometry_innerProduct`,
  `Papers.arxiv_2212_11712.isSturmNonnegCurv_euclideanSpace`,
  `Papers.arxiv_2212_11712.isSturmNonnegCurv_euclideanSpace_fin_two`,
  `Papers.arxiv_2212_11712.three_point_sturm_of_pseudoMetric`,
  `Papers.arxiv_2212_11712.not_isSturmNonnegCurv_fourPointStar`,
  `Papers.arxiv_2212_11712.not_isConditionallyNegDef_dist_sq_fourPointStar`.

## Source correspondence

* Section 6.3 (`\label{NEG}`, lines 407–425 of `BaryProduct.tex`):
  `isConditionallyNegDef_dist_fourPointStar`, `fin_sum_mul_dist_fourPointStar_nonpos`,
  `not_exists_isometry_fourPointStar`, `not_exists_isometry_euclideanSpace_fourPointStar`,
  `isConditionallyNegDef_dist_of_isometry_innerProduct`, `posSemidef_toMatrix_iff`,
  `exists_linearMap_euclideanSpace_eq_of_isPosSemidef`, `exists_gram_eq_of_posSemidef`.
* Section 6.4 (`\label{ST}`, lines 426–451 of `BaryProduct.tex`): `isSturmNonnegCurv_tfae`,
  `isSturmNonnegCurv_fintype_tfae`, `isSturmNonnegCurv_fintype_iff`,
  `isSturmNonnegCurv_of_isConditionallyNegDef_dist_sq`,
  `isSturmNonnegCurv_of_innerProductSpace`, `three_point_sturm_of_pseudoMetric`,
  `not_isSturmNonnegCurv_fourPointStar`.

## Formalization Notes

* Section 6.3 (lines 409–414, equation `(NEG)`): `BaryProduct.tex` writes $D^Y_{i,j} = d(y_i, y_j)$
  (unsquared distance) rather than the squared distance $D^Y_{i,j} = d^2(y_i, y_j)$ used in
  Sections 2, 5, and 6.4. While isometric embeddability into a Euclidean space implies conditional
  negative definiteness for both $d^2$ and $d$
  (`Papers.arxiv_2212_11712.isConditionallyNegDef_dist_of_isometry_innerProduct`), the converse
  fails for unsquared distances: `Papers.arxiv_2212_11712.FourPointStar` ($K_{1,3}$) satisfies
  $\lambda^T D^Y \lambda \le 0$ for all zero-sum $\lambda \in \mathbb{R}^4$ with
  $D^Y_{i,j} = d(y_i, y_j)$ (`Papers.arxiv_2212_11712.isConditionallyNegDef_dist_fourPointStar`),
  yet admits no isometric embedding into any real inner-product space
  (`Papers.arxiv_2212_11712.not_exists_isometry_fourPointStar`). Replacing $d$ by $d^2$ restores
  Schoenberg's characterization via Euclidean realization of positive-semidefinite forms
  (`Papers.arxiv_2212_11712.exists_linearMap_euclideanSpace_eq_of_isPosSemidef`).
-/

public section

namespace Papers.arxiv_2212_11712

open Matrix
open scoped InnerProductSpace

/-! ### 1. The Four-Point Star Tree $K_{1,3}$ and Negative-Type Inequalities -/

private noncomputable def fourPointStarSqrtMap (x : FourPointStar) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 <|
    match x.val with
    | ⟨0, _⟩ => 0
    | ⟨k + 1, hk⟩ => Pi.single ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (1 : ℝ)

private lemma fourPointStar_dist_eq_norm_sub_sq (x y : FourPointStar) :
    dist x y = ‖fourPointStarSqrtMap x - fourPointStarSqrtMap y‖ ^ 2 := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  rw [← real_inner_self_eq_norm_sq]
  fin_cases x <;> fin_cases y <;>
    simp only [fourPointStarSqrtMap, fourPointStar_dist_def, FourPointStar.ext_iff,
      ← WithLp.toLp_sub, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct,
      Fin.sum_univ_three, Pi.sub_apply, Pi.zero_apply, Pi.single_apply] <;>
    norm_num

/-- The unsquared distance kernel `(x, y) ↦ dist x y` on `FourPointStar` is conditionally negative
definite (`TauCeti.IsConditionallyNegDef`). -/
theorem isConditionallyNegDef_dist_fourPointStar :
    TauCeti.IsConditionallyNegDef (fun x y : FourPointStar ↦ dist x y) :=
  (TauCeti.isConditionallyNegDef_norm_sub_sq.comp fourPointStarSqrtMap).congr fun x y ↦
    (fourPointStar_dist_eq_norm_sub_sq x y).symm

/-- Every zero-sum weight vector on `FourPointStar` has nonpositive quadratic form against the
unsquared distance matrix. -/
theorem sum_mul_dist_fourPointStar_nonpos {c : FourPointStar → ℝ} (hc : ∑ x, c x = 0) :
    ∑ x, ∑ y, c x * c y * dist x y ≤ 0 :=
  isConditionallyNegDef_dist_fourPointStar.sum_nonpos id hc

/-- Explicit `Fin 4` negative-type inequality for the unsquared distance matrix of
`FourPointStar`: for any `c : Fin 4 → ℝ` with `∑ i, c i = 0`,
`∑ i, ∑ j, c i * c j * dist (⟨i⟩ : FourPointStar) ⟨j⟩ ≤ 0`. -/
theorem fin_sum_mul_dist_fourPointStar_nonpos {c : Fin 4 → ℝ} (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j * dist (⟨i⟩ : FourPointStar) ⟨j⟩ ≤ 0 :=
  isConditionallyNegDef_dist_fourPointStar.fin_sum_nonpos FourPointStar.mk hc

/-- `FourPointStar` ($K_{1,3}$) admits no isometric embedding into any real inner-product space. -/
theorem not_exists_isometry_fourPointStar (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ¬ ∃ f : FourPointStar → E, Isometry f := by
  rintro ⟨f, hf⟩
  let u : Fin 3 → E := fun k ↦ f ⟨k.succ⟩ - f ⟨0⟩
  have hu_norm (k : Fin 3) : ‖u k‖ = 1 := by
    rw [← dist_eq_norm, hf.dist_eq, fourPointStar_dist_succ_zero]
  have hu_diff {k l : Fin 3} (hkl : k ≠ l) : ‖u k - u l‖ = 2 := by
    have hsub : u k - u l = f ⟨k.succ⟩ - f ⟨l.succ⟩ := sub_sub_sub_cancel_right _ _ _
    rw [hsub, ← dist_eq_norm, hf.dist_eq, fourPointStar_dist_succ_succ_of_ne hkl]
  have hu_add {k l : Fin 3} (hkl : k ≠ l) : u k + u l = 0 := by
    have hpar := parallelogram_law_with_norm ℝ (u k) (u l)
    rw [hu_norm k, hu_norm l, hu_diff hkl] at hpar
    have hsq : ‖u k + u l‖ * ‖u k + u l‖ = 0 := by linarith
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
  have h02 : u 0 + u 2 = 0 := hu_add (by decide)
  have h12 : u 1 + u 2 = 0 := hu_add (by decide)
  have heq : u 0 = u 1 := add_right_cancel (h02.trans h12.symm)
  have hdist01 : ‖u 0 - u 1‖ = 2 := hu_diff (by decide)
  rw [heq, sub_self, norm_zero] at hdist01
  norm_num at hdist01

/-- `FourPointStar` ($K_{1,3}$) admits no isometric embedding into `EuclideanSpace ℝ (Fin d)` for
any dimension `d : ℕ`. -/
theorem not_exists_isometry_euclideanSpace_fourPointStar :
    ¬ ∃ (d : ℕ) (f : FourPointStar → EuclideanSpace ℝ (Fin d)), Isometry f := by
  rintro ⟨d, f, hf⟩
  exact not_exists_isometry_fourPointStar (EuclideanSpace ℝ (Fin d)) ⟨f, hf⟩

/-- If a pseudo-metric space `Y` admits an isometric map into a real inner-product space `E`, then
the squared distance kernel `(y₁, y₂) ↦ dist y₁ y₂ ^ 2` is conditionally negative definite. -/
theorem isConditionallyNegDef_dist_sq_of_isometry_innerProduct {Y E : Type*} [PseudoMetricSpace Y]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Y → E} (hf : Isometry f) :
    TauCeti.IsConditionallyNegDef (fun y₁ y₂ : Y ↦ dist y₁ y₂ ^ 2) :=
  (TauCeti.isConditionallyNegDef_norm_sub_sq.comp f).congr fun y₁ y₂ ↦ by
    rw [← dist_eq_norm, hf.dist_eq]

/-- If a pseudo-metric space `Y` admits an isometric map into a real inner-product space `E`, then
both the squared distance kernel `(y₁, y₂) ↦ dist y₁ y₂ ^ 2` and the unsquared distance kernel
`(y₁, y₂) ↦ dist y₁ y₂` are conditionally negative definite. -/
theorem isConditionallyNegDef_dist_of_isometry_innerProduct {Y E : Type*} [PseudoMetricSpace Y]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Y → E} (hf : Isometry f) :
    TauCeti.IsConditionallyNegDef (fun y₁ y₂ : Y ↦ dist y₁ y₂ ^ 2) ∧
      TauCeti.IsConditionallyNegDef (fun y₁ y₂ : Y ↦ dist y₁ y₂) := by
  refine ⟨isConditionallyNegDef_dist_sq_of_isometry_innerProduct hf, ?_⟩
  refine ((TauCeti.isConditionallyNegDef_norm_sub_rpow zero_lt_one one_le_two).comp f).congr
    fun y₁ y₂ ↦ ?_
  rw [Real.rpow_one, ← dist_eq_norm, hf.dist_eq]

/-! ### 2. Euclidean Realization of Positive-Semidefinite Forms and Matrices -/

private noncomputable def mulVecEuclideanLin {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) :
    (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun u := WithLp.toLp 2 (C *ᵥ u)
  map_add' u v := by rw [mulVec_add, WithLp.toLp_add]
  map_smul' r u := by rw [mulVec_smul, WithLp.toLp_smul, RingHom.id_apply]

private lemma exists_euclideanMap_of_posSemidef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) :
    ∃ L : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ u v : Fin k → ℝ, ⟪L u, L v⟫_ℝ = u ⬝ᵥ (A *ᵥ v) := by
  obtain ⟨C, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  refine ⟨mulVecEuclideanLin C, fun u v ↦ ?_⟩
  change ⟪WithLp.toLp 2 (C *ᵥ u), WithLp.toLp 2 (C *ᵥ v)⟫_ℝ = u ⬝ᵥ ((Cᴴ * C) *ᵥ v)
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, ← vecMul_transpose,
    ← dotProduct_mulVec, ← mulVec_mulVec, conjTranspose_eq_transpose_of_trivial]

/-- For a symmetric real bilinear form `B` on `Fin k → ℝ`, the matrix of `B` in the standard basis
`Pi.basisFun ℝ (Fin k)` is positive semidefinite if and only if `0 ≤ B v v` for all
`v : Fin k → ℝ`. -/
theorem posSemidef_toMatrix_iff {k : ℕ} {B : LinearMap.BilinForm ℝ (Fin k → ℝ)}
    (hB : B.IsSymm) :
    (LinearMap.BilinForm.toMatrix (Pi.basisFun ℝ (Fin k)) B).PosSemidef ↔
      ∀ v : Fin k → ℝ, 0 ≤ B v v := by
  let b := Pi.basisFun ℝ (Fin k)
  have hHerm : (LinearMap.BilinForm.toMatrix b B).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, LinearMap.BilinForm.toMatrix_apply]
    exact hB.eq (b j) (b i)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm]
  refine forall_congr' fun v ↦ ?_
  have hb : b.repr v = v := rfl
  rw [star_trivial, LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b B v v, hb]

/-- Every positive-semidefinite real bilinear form `B` on `Fin k → ℝ` is the pullback of the
Euclidean inner product along a linear map `L : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)`. -/
theorem exists_linearMap_euclideanSpace_eq_of_isPosSemidef {k : ℕ}
    {B : LinearMap.BilinForm ℝ (Fin k → ℝ)} (hB : B.IsPosSemidef) :
    ∃ L : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ u v : Fin k → ℝ, ⟪L u, L v⟫_ℝ = B u v := by
  let b := Pi.basisFun ℝ (Fin k)
  have hA : (LinearMap.BilinForm.toMatrix b B).PosSemidef :=
    (posSemidef_toMatrix_iff hB.isSymm).mpr hB.isNonneg.nonneg
  obtain ⟨L, hL⟩ := exists_euclideanMap_of_posSemidef hA
  refine ⟨L, fun u v ↦ ?_⟩
  rw [hL u v, LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b B u v]
  rfl

/-- Every real positive-semidefinite `k × k` matrix is the Gram matrix of a `k`-tuple of vectors
in `EuclideanSpace ℝ (Fin k)`. -/
theorem exists_gram_eq_of_posSemidef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) :
    ∃ v : Fin k → EuclideanSpace ℝ (Fin k), Matrix.gram ℝ v = A := by
  obtain ⟨L, hL⟩ := exists_euclideanMap_of_posSemidef hA
  refine ⟨fun i ↦ L (Pi.single i 1), ?_⟩
  ext i j
  rw [Matrix.gram_apply, hL, mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]

/-! ### 3. Sturm Nonnegative Curvature -/

/-- Pullback of `IsSturmNonnegCurv` along an isometric map `f : Y → Z`. -/
theorem IsSturmNonnegCurv.comp_isometry {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (hZ : IsSturmNonnegCurv Z) {f : Y → Z} (hf : Isometry f) :
    IsSturmNonnegCurv Y := by
  rw [isSturmNonnegCurv_iff] at hZ ⊢
  intro n y t ht₀ ht₁ z
  simpa only [Function.comp_apply, hf.dist_eq] using hZ n (f ∘ y) t ht₀ ht₁ (f z)

/-- Invariance of `IsSturmNonnegCurv` under isometric equivalence. -/
theorem isSturmNonnegCurv_iff_of_isometryEquiv {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (e : Y ≃ᵢ Z) :
    IsSturmNonnegCurv Y ↔ IsSturmNonnegCurv Z :=
  ⟨fun hY ↦ hY.comp_isometry e.symm.isometry, fun hZ ↦ hZ.comp_isometry e.isometry⟩

section SturmEquivalences

private lemma sturm_quadForm_shift_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : Type*} [PseudoMetricSpace Y] (y : ι → Y) (t : ι → ℝ) (i₀ : ι) :
    (∑ i, ∑ j, (t i - if i = i₀ then 1 else 0) * (t j - if j = i₀ then 1 else 0) *
        dist (y i) (y j) ^ 2) =
      (∑ i, ∑ j, t i * t j * dist (y i) (y j) ^ 2) -
        2 * ∑ i, t i * dist (y i₀) (y i) ^ 2 := by
  have hterm (i j : ι) :
      (t i - if i = i₀ then (1 : ℝ) else 0) * (t j - if j = i₀ then 1 else 0) *
          dist (y i) (y j) ^ 2 =
        t i * t j * dist (y i) (y j) ^ 2 -
          (if i = i₀ then t j * dist (y i) (y j) ^ 2 else 0) -
          (if j = i₀ then t i * dist (y i) (y j) ^ 2 else 0) +
          (if i = i₀ ∧ j = i₀ then dist (y i) (y j) ^ 2 else 0) := by
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [hi, hj] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h₁ : (∑ i, ∑ j, if i = i₀ then t j * dist (y i) (y j) ^ 2 else 0) =
      ∑ j, t j * dist (y i₀) (y j) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have h₂ : (∑ i, ∑ j, if j = i₀ then t i * dist (y i) (y j) ^ 2 else 0) =
      ∑ i, t i * dist (y i₀) (y i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [dist_comm (y i) (y i₀)]
  have h₃ : (∑ i, ∑ j, if i = i₀ ∧ j = i₀ then dist (y i) (y j) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with h
      · rw [h.1, h.2, dist_self, sq, mul_zero]
      · rfl
  linarith

private lemma eq_zero_or_neg_of_sum_eq_zero {ι : Type*} [Fintype ι]
    {c : ι → ℝ} (hc_sum : ∑ i, c i = 0) {i₀ : ι} (hi₀ : ∀ i ≠ i₀, 0 ≤ c i) :
    (∀ i, c i = 0) ∨ c i₀ < 0 := by
  classical
  have hrest_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, c i :=
    Finset.sum_nonneg fun i hi ↦ hi₀ i (Finset.ne_of_mem_erase hi)
  have hsplit : c i₀ + ∑ i ∈ Finset.univ.erase i₀, c i = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hc_sum]
  have hc₀_nonpos : c i₀ ≤ 0 := by linarith
  rcases eq_or_lt_of_le hc₀_nonpos with hc₀ | hc₀
  · left
    have hrest_zero : ∑ i ∈ Finset.univ.erase i₀, c i = 0 := by linarith
    have hmem_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
      hi₀ i (Finset.ne_of_mem_erase hi)).mp hrest_zero
    intro i
    by_cases hi : i = i₀
    · exact hi ▸ hc₀
    · exact hmem_zero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  · exact Or.inr hc₀

/-- **Equivalence of Sturm's barycentric variance inequality and single-negative-weight quadratic
form inequalities on any pseudo-metric space.** -/
theorem isSturmNonnegCurv_tfae (Y : Type*) [PseudoMetricSpace Y] :
    [IsSturmNonnegCurv Y,
     ∀ (n : ℕ) (y : Fin n → Y) (c : Fin n → ℝ), ∑ i, c i = 0 → (∃! i₀, c i₀ < 0) →
       ∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ 2 ≤ 0,
     ∀ (n : ℕ) (y : Fin n → Y) (c : Fin n → ℝ), ∑ i, c i = 0 →
       (∃ i₀, ∀ i ≠ i₀, 0 ≤ c i) →
       ∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ 2 ≤ 0].TFAE := by
  tfae_have 1 → 3 := by
    intro hSturm n y c hc_sum ⟨i₀, hi₀⟩
    rw [isSturmNonnegCurv_iff] at hSturm
    rcases eq_zero_or_neg_of_sum_eq_zero hc_sum hi₀ with hc_zero | hc₀
    · simp [hc_zero]
    · let s : ℝ := -c i₀
      have hs : 0 < s := neg_pos.mpr hc₀
      have hs_ne : s ≠ 0 := hs.ne'
      let t : Fin n → ℝ := fun i ↦ if i = i₀ then 0 else c i / s
      have ht₀ (i : Fin n) : 0 ≤ t i := by
        dsimp only [t]
        split_ifs with h
        · exact le_rfl
        · exact div_nonneg (hi₀ i h) hs.le
      have hc_eq (i : Fin n) : c i = s * (t i - if i = i₀ then 1 else 0) := by
        dsimp only [t]
        split_ifs with h
        · subst h; simp [s]
        · rw [sub_zero, mul_div_cancel₀ _ hs_ne]
      have ht_sum : ∑ i, t i = 1 := by
        have hsum_eq : (∑ i, c i) = s * ((∑ i, t i) - 1) := by
          simp only [hc_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        rw [hc_sum] at hsum_eq
        rcases mul_eq_zero.mp hsum_eq.symm with h | h
        · exact absurd h hs_ne
        · linarith
      have hquad : (∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ 2) =
          s ^ 2 * ((∑ i, ∑ j, t i * t j * dist (y i) (y j) ^ 2) -
            2 * ∑ i, t i * dist (y i₀) (y i) ^ 2) := by
        rw [← sturm_quadForm_shift_eq y t i₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hc_eq i, hc_eq j]; ring
      have hvar := hSturm n y t ht₀ ht_sum (y i₀)
      rw [hquad]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (by linarith)
  tfae_have 3 → 2 := by
    intro h3 n y c hc_sum ⟨i₀, _, huniq⟩
    exact h3 n y c hc_sum ⟨i₀, fun i hi ↦ not_lt.mp fun hlt ↦ hi (huniq i hlt)⟩
  tfae_have 2 → 1 := by
    rw [isSturmNonnegCurv_iff]
    intro h2 n y t ht₀ ht₁ z
    let y' : Fin (n + 1) → Y := Fin.cons z y
    let t' : Fin (n + 1) → ℝ := Fin.cons 0 t
    let c : Fin (n + 1) → ℝ := fun k ↦ t' k - if k = 0 then 1 else 0
    have hc_sum : ∑ k, c k = 0 := by
      simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Fin.sum_univ_succ, t', Fin.cons_zero, Fin.cons_succ, zero_add, ht₁, sub_self]
    have huniq : ∃! k₀, c k₀ < 0 := by
      refine ⟨0, by simp [c, t'], fun k hk ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · rfl
      · exfalso
        simp only [c, t', Fin.succ_ne_zero, ↓reduceIte, sub_zero, Fin.cons_succ] at hk
        exact not_le.mpr hk (ht₀ i)
    have hquad := h2 (n + 1) y' c hc_sum huniq
    dsimp only [c] at hquad
    rw [sturm_quadForm_shift_eq y' t' 0] at hquad
    have hsum₁ : (∑ k, t' k * dist (y' 0) (y' k) ^ 2) = ∑ i, t i * dist z (y i) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp [y', t']
    have hsum₂ : (∑ k, ∑ l, t' k * t' l * dist (y' k) (y' l) ^ 2) =
        ∑ i, ∑ j, t i * t j * dist (y i) (y j) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [t', Fin.cons_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.cons_succ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ]
      simp [y']
    linarith
  tfae_finish

/-- Characterization of `IsSturmNonnegCurv` by zero-sum weight vectors with a unique negative
coordinate. -/
theorem isSturmNonnegCurv_iff_single_neg_weight {Y : Type*} [PseudoMetricSpace Y] :
    IsSturmNonnegCurv Y ↔
      ∀ (n : ℕ) (y : Fin n → Y) (c : Fin n → ℝ), ∑ i, c i = 0 → (∃! i₀, c i₀ < 0) →
        ∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ 2 ≤ 0 :=
  (isSturmNonnegCurv_tfae Y).out 1 2

/-- Characterization of `IsSturmNonnegCurv` by zero-sum weight vectors with at most one negative
coordinate. -/
theorem isSturmNonnegCurv_iff_at_most_one_neg_weight {Y : Type*} [PseudoMetricSpace Y] :
    IsSturmNonnegCurv Y ↔
      ∀ (n : ℕ) (y : Fin n → Y) (c : Fin n → ℝ), ∑ i, c i = 0 →
        (∃ i₀, ∀ i ≠ i₀, 0 ≤ c i) →
        ∑ i, ∑ j, c i * c j * dist (y i) (y j) ^ 2 ≤ 0 :=
  (isSturmNonnegCurv_tfae Y).out 1 3

/-- **Intrinsic characterizations of Sturm nonnegative curvature on finite pseudo-metric spaces.**
On any `[Fintype Y]`, `IsSturmNonnegCurv Y` is equivalent to nonpositivity of `cᵀ D^Y c`
(`D^Y_{y₁, y₂} = dist y₁ y₂ ^ 2`) for zero-sum `c : Y → ℝ` with a unique negative entry, with at
most one negative entry, and to the intrinsic barycentric variance inequality indexed directly by
`Y`. -/
theorem isSturmNonnegCurv_fintype_tfae (Y : Type*) [PseudoMetricSpace Y] [Fintype Y] :
    [IsSturmNonnegCurv Y,
     ∀ c : Y → ℝ, ∑ y, c y = 0 → (∃! y₀, c y₀ < 0) →
       ∑ y₁, ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ^ 2 ≤ 0,
     ∀ c : Y → ℝ, ∑ y, c y = 0 → (∃ y₀, ∀ y ≠ y₀, 0 ≤ c y) →
       ∑ y₁, ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ^ 2 ≤ 0,
     ∀ t : Y → ℝ, (∀ y, 0 ≤ t y) → ∑ y, t y = 1 → ∀ z : Y,
       (1 / 2 : ℝ) * ∑ y₁, ∑ y₂, t y₁ * t y₂ * dist y₁ y₂ ^ 2 ≤
         ∑ y, t y * dist z y ^ 2].TFAE := by
  tfae_have 1 → 2 := by
    intro hSturm c hc_sum ⟨y₀, hy₀, huniq⟩
    classical
    let e : Fin (Fintype.card Y) ≃ Y := (Fintype.equivFin Y).symm
    have hc' : ∑ i, c (e i) = 0 := by
      rw [Fintype.sum_equiv e (fun i ↦ c (e i)) c fun _ ↦ rfl, hc_sum]
    have huniq' : ∃! i₀, c (e i₀) < 0 := by
      refine ⟨e.symm y₀, by simpa using hy₀, fun i hi ↦ ?_⟩
      apply e.injective
      simpa using huniq (e i) hi
    have hfin := isSturmNonnegCurv_iff_single_neg_weight.mp hSturm (Fintype.card Y) e (c ∘ e) hc'
      huniq'
    have heq : (∑ i, ∑ j, c (e i) * c (e j) * dist (e i) (e j) ^ 2) =
        ∑ y₁, ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ^ 2 :=
      Fintype.sum_equiv e _ (fun y₁ ↦ ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ^ 2) fun i ↦
        Fintype.sum_equiv e _ (fun y₂ ↦ c (e i) * c y₂ * dist (e i) y₂ ^ 2) fun _ ↦ rfl
    exact heq ▸ hfin
  tfae_have 2 → 3 := by
    intro h2 c hc_sum ⟨y₀, hy₀⟩
    rcases eq_zero_or_neg_of_sum_eq_zero hc_sum hy₀ with hc_zero | hy₀_neg
    · simp [hc_zero]
    · exact h2 c hc_sum ⟨y₀, hy₀_neg, fun y hy ↦ by_contra fun hne ↦ not_le.mpr hy (hy₀ y hne)⟩
  tfae_have 3 → 4 := by
    intro h3 t ht₀ ht₁ z
    classical
    let c : Y → ℝ := fun y ↦ t y - if y = z then 1 else 0
    have hc_sum : ∑ y, c y = 0 := by
      simp [c, Finset.sum_sub_distrib, ht₁]
    have hc_nonneg : ∀ y ≠ z, 0 ≤ c y := fun y hy ↦ by
      simp [c, hy, ht₀ y]
    have hquad := h3 c hc_sum ⟨z, hc_nonneg⟩
    have hshift := sturm_quadForm_shift_eq (fun y : Y ↦ y) t z
    dsimp only [c] at hquad
    rw [hshift] at hquad
    linarith
  tfae_have 4 → 1 := by
    rw [isSturmNonnegCurv_iff]
    intro h4 n y t ht₀ ht₁ z
    classical
    let w : Y → ℝ := fun q ↦ ∑ i : Fin n, if y i = q then t i else 0
    have hw_push (g : Y → ℝ) : (∑ q : Y, w q * g q) = ∑ i : Fin n, t i * g (y i) := by
      simp_rw [w, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hw₀ (q : Y) : 0 ≤ w q :=
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact ht₀ i; exact le_rfl]
    have hw₁ : ∑ q, w q = 1 := by
      have h1 := hw_push (fun _ ↦ 1)
      simp only [mul_one] at h1
      exact h1.trans ht₁
    have hRHS : (∑ q, w q * dist z q ^ 2) = ∑ i, t i * dist z (y i) ^ 2 :=
      hw_push (fun q ↦ dist z q ^ 2)
    have hLHS : (∑ q₁, ∑ q₂, w q₁ * w q₂ * dist q₁ q₂ ^ 2) =
        ∑ i, ∑ j, t i * t j * dist (y i) (y j) ^ 2 := by
      calc
        (∑ q₁, ∑ q₂, w q₁ * w q₂ * dist q₁ q₂ ^ 2)
            = ∑ q₁, w q₁ * ∑ q₂, w q₂ * dist q₁ q₂ ^ 2 :=
              Finset.sum_congr rfl fun q₁ _ ↦ by simp_rw [Finset.mul_sum, mul_assoc]
        _ = ∑ i, t i * ∑ q₂, w q₂ * dist (y i) q₂ ^ 2 :=
              hw_push (fun q₁ ↦ ∑ q₂, w q₂ * dist q₁ q₂ ^ 2)
        _ = ∑ i, t i * ∑ j, t j * dist (y i) (y j) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hw_push (fun q₂ ↦ dist (y i) q₂ ^ 2)]
        _ = ∑ i, ∑ j, t i * t j * dist (y i) (y j) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by simp_rw [Finset.mul_sum, mul_assoc]
    have hvar := h4 w hw₀ hw₁ z
    rwa [hLHS, hRHS] at hvar
  tfae_finish

/-- On a finite pseudo-metric space `Y`, `IsSturmNonnegCurv Y` holds if and only if every zero-sum
weight `c : Y → ℝ` with a unique negative entry satisfies
`∑ y₁, ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ^ 2 ≤ 0`. -/
theorem isSturmNonnegCurv_fintype_iff {Y : Type*} [PseudoMetricSpace Y] [Fintype Y] :
    IsSturmNonnegCurv Y ↔
      ∀ c : Y → ℝ, ∑ y, c y = 0 → (∃! y₀, c y₀ < 0) →
        ∑ y₁, ∑ y₂, c y₁ * c y₂ * dist y₁ y₂ ^ 2 ≤ 0 :=
  (isSturmNonnegCurv_fintype_tfae Y).out 1 2

end SturmEquivalences

/-- Every pseudo-metric space whose squared distance kernel `(y₁, y₂) ↦ dist y₁ y₂ ^ 2` is
conditionally negative definite satisfies `IsSturmNonnegCurv`. -/
theorem isSturmNonnegCurv_of_isConditionallyNegDef_dist_sq {Y : Type*} [PseudoMetricSpace Y]
    (h : TauCeti.IsConditionallyNegDef (fun y₁ y₂ : Y ↦ dist y₁ y₂ ^ 2)) :
    IsSturmNonnegCurv Y :=
  isSturmNonnegCurv_iff_single_neg_weight.mpr fun _ y _ hc _ ↦ h.fin_sum_nonpos y hc

/-- Every real inner-product space has nonnegative curvature in the sense of Sturm. -/
theorem isSturmNonnegCurv_of_innerProductSpace (E : Type*) [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsSturmNonnegCurv E :=
  isSturmNonnegCurv_of_isConditionallyNegDef_dist_sq <|
    TauCeti.isConditionallyNegDef_norm_sub_sq.congr fun x y ↦ by rw [dist_eq_norm]

/-- Every pseudo-metric space admitting an isometric map into a real inner-product space has
nonnegative curvature in the sense of Sturm. -/
theorem isSturmNonnegCurv_of_isometry_innerProduct {Y E : Type*} [PseudoMetricSpace Y]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {f : Y → E} (hf : Isometry f) :
    IsSturmNonnegCurv Y :=
  (isSturmNonnegCurv_of_innerProductSpace E).comp_isometry hf

/-- Every finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)` satisfies
`IsSturmNonnegCurv`. -/
theorem isSturmNonnegCurv_euclideanSpace (d : ℕ) :
    IsSturmNonnegCurv (EuclideanSpace ℝ (Fin d)) :=
  isSturmNonnegCurv_of_innerProductSpace (EuclideanSpace ℝ (Fin d))

/-- Concrete positive witness: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` satisfies
`IsSturmNonnegCurv`. -/
theorem isSturmNonnegCurv_euclideanSpace_fin_two :
    IsSturmNonnegCurv (EuclideanSpace ℝ (Fin 2)) :=
  isSturmNonnegCurv_euclideanSpace 2

/-- **Universal three-point Sturm inequality**: on every pseudo-metric space `Y`, any pair of
points `y₀, y₁ : Y`, basepoint `z : Y`, and weight `t : ℝ` satisfy
`(1 / 2) * (2 * t * (1 - t) * dist y₀ y₁ ^ 2) ≤ t * dist z y₀ ^ 2 + (1 - t) * dist z y₁ ^ 2`. -/
theorem three_point_sturm_of_pseudoMetric {Y : Type*} [PseudoMetricSpace Y]
    (y₀ y₁ z : Y) (t : ℝ) :
    (1 / 2 : ℝ) * (2 * t * (1 - t) * dist y₀ y₁ ^ 2) ≤
      t * dist z y₀ ^ 2 + (1 - t) * dist z y₁ ^ 2 := by
  rcases le_or_gt 0 (t * (1 - t)) with ht | ht
  · have htri : dist y₀ y₁ ≤ dist z y₀ + dist z y₁ := dist_triangle_left y₀ y₁ z
    have hsq : dist y₀ y₁ ^ 2 ≤ (dist z y₀ + dist z y₁) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hmul : t * (1 - t) * dist y₀ y₁ ^ 2 ≤ t * (1 - t) * (dist z y₀ + dist z y₁) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq ht
    have hid : t * dist z y₀ ^ 2 + (1 - t) * dist z y₁ ^ 2 -
        t * (1 - t) * (dist z y₀ + dist z y₁) ^ 2 =
        (t * dist z y₀ - (1 - t) * dist z y₁) ^ 2 := by ring
    linarith [sq_nonneg (t * dist z y₀ - (1 - t) * dist z y₁)]
  · have hrev : |dist z y₀ - dist z y₁| ≤ dist y₀ y₁ := by
      rw [dist_comm z y₀, dist_comm z y₁]
      exact abs_dist_sub_le y₀ y₁ z
    have hsq : (dist z y₀ - dist z y₁) ^ 2 ≤ dist y₀ y₁ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hrev 2
    have hmul : t * (1 - t) * dist y₀ y₁ ^ 2 ≤ t * (1 - t) * (dist z y₀ - dist z y₁) ^ 2 :=
      mul_le_mul_of_nonpos_left hsq ht.le
    have hid : t * dist z y₀ ^ 2 + (1 - t) * dist z y₁ ^ 2 -
        t * (1 - t) * (dist z y₀ - dist z y₁) ^ 2 =
        (t * dist z y₀ + (1 - t) * dist z y₁) ^ 2 := by ring
    linarith [sq_nonneg (t * dist z y₀ + (1 - t) * dist z y₁)]

/-- The four-point star tree `FourPointStar` ($K_{1,3}$) fails Sturm's nonnegative curvature
inequality, witnessed by the uniform probability distribution `![1 / 3, 1 / 3, 1 / 3]` on the
three leaves `⟨1⟩, ⟨2⟩, ⟨3⟩` and basepoint at the hub `⟨0⟩` ($4 / 3 > 1$). -/
theorem not_isSturmNonnegCurv_fourPointStar : ¬ IsSturmNonnegCurv FourPointStar := by
  rw [isSturmNonnegCurv_iff]
  intro hSturm
  let y : Fin 3 → FourPointStar := fun k ↦ ⟨k.succ⟩
  let t : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  have ht₀ (i : Fin 3) : 0 ≤ t i := by fin_cases i <;> norm_num [t]
  have ht₁ : ∑ i, t i = 1 := by norm_num [Fin.sum_univ_three, t]
  have hineq := hSturm 3 y t ht₀ ht₁ ⟨0⟩
  simp only [Fin.sum_univ_three, y, t, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, fourPointStar_dist_zero_succ, fourPointStar_dist_succ_succ] at hineq
  norm_num at hineq

/-- The squared distance kernel `(x, y) ↦ dist x y ^ 2` on `FourPointStar` is **not**
conditionally negative definite, contrasting with `isConditionallyNegDef_dist_fourPointStar` for
the unsquared distance kernel. -/
theorem not_isConditionallyNegDef_dist_sq_fourPointStar :
    ¬ TauCeti.IsConditionallyNegDef (fun x y : FourPointStar ↦ dist x y ^ 2) :=
  fun h ↦ not_isSturmNonnegCurv_fourPointStar (isSturmNonnegCurv_of_isConditionallyNegDef_dist_sq h)

end Papers.arxiv_2212_11712

end
