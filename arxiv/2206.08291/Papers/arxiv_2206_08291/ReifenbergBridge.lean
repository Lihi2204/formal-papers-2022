module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youchan Kim, Pilsoo Shin, "A geometric
   result for composite materials with $C^{1,\gamma}$-boundaries", arXiv:2206.08291 (v1),
   https://arxiv.org/abs/2206.08291. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08291.FrameGraphTransition
public import Papers.arxiv_2206_08291.CompositeDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 3 Reifenberg Flatness and Disjoint $C^{1,\gamma}$ Subgraph Bridges

This module formalizes Section 3 of Kim and Shin (`arXiv:2206.08291v1`) under standard Lean
axioms, bridging $(C^{1,\gamma}, R, \theta)$-domains and composite $(C^{1,\gamma}, 80R, \theta)$
domains to Reifenberg flat geometry and mutual $C^{1,\gamma}$ graph representations:

1. **Reifenberg normal opposition and three-domain ball exclusion**: paper-level exports
   `reifenberg_disjoint_normals_almost_opposite` and `three_disjoint_reifenberg_ball_empty`.
2. **Orientation-flip involution API**: `flipFrameMat` and `flipGraphFn` exchanging
   `frameGraphUpper` and `frameGraphLower` while preserving $C^{1,\gamma}$ norms and origin
   tangency.
3. **Tangent-frame $C^{1,\gamma}$ epigraph flattening**: `exists_tangentFrame_c1Gamma_graph` at
   scales `R ∈ (0, radiusR1 n γ θ τ]`.
4. **$C^{1,\gamma}$ to Reifenberg flatness**: `IsC1GammaDomain.exists_tangent_reifenbergFlatFrame`
   and `IsC1GammaDomain.isReifenbergFlatDomain` at scales `R ∈ (0, radiusR2 n γ θ δ]`.
5. **Disjoint $C^{1,\gamma}$ subgraph alignment**: `exists_disjoint_c1Gamma_subgraph` and its
   arbitrary-frame counterpart `exists_disjoint_c1Gamma_subgraph_in_frame` at scales
   `R ∈ (0, radiusR4 n γ θ τ]`.
6. **Composite $C^{1,\gamma}$ domain upgrades**: `IsCompositeC1GammaDomain` versions of the
   three-subdomain overlap, single-step proper decomposition, minimal ball-cover decomposition,
   two-sided chain decomposition (with branch-reversal symmetry `CompositeChainDecomp.symm`), and
   piecewise-coefficient expansion.

## Main declarations

* `Papers.arxiv_2206_08291.reifenberg_disjoint_normals_almost_opposite`,
  `Papers.arxiv_2206_08291.three_disjoint_reifenberg_ball_empty`
* `Papers.arxiv_2206_08291.flipFrameMat`, `Papers.arxiv_2206_08291.flipGraphFn`,
  `Papers.arxiv_2206_08291.frameGraphUpper_flipFrameMat`,
  `Papers.arxiv_2206_08291.frameGraphLower_flipFrameMat`
* `Papers.arxiv_2206_08291.exists_tangentFrame_c1Gamma_graph`
* `Papers.arxiv_2206_08291.IsC1GammaDomain.exists_tangent_reifenbergFlatFrame`,
  `Papers.arxiv_2206_08291.IsC1GammaDomain.isReifenbergFlatDomain`
* `Papers.arxiv_2206_08291.exists_disjoint_c1Gamma_subgraph`,
  `Papers.arxiv_2206_08291.exists_disjoint_c1Gamma_subgraph_in_frame`
* `Papers.arxiv_2206_08291.IsCompositeC1GammaDomain.isCompositeReifenbergFamily`,
  `Papers.arxiv_2206_08291.composite_three_intersect_ball_imp_inter_nonempty`,
  `Papers.arxiv_2206_08291.composite_proper_subset_decomp`,
  `Papers.arxiv_2206_08291.composite_minimal_cover_decomp`,
  `Papers.arxiv_2206_08291.composite_chain_decomp`,
  `Papers.arxiv_2206_08291.CompositeChainDecomp.symm`,
  `Papers.arxiv_2206_08291.composite_piecewise_coeff_eq`

## Source correspondence

* `arXiv:2206.08291v1` (Section 3):
  * Definition 3.1: `EuclideanGeometry.IsReifenbergFlatDomain`.
  * Lemma 3.2: `reifenberg_disjoint_normals_almost_opposite`.
  * Lemma 3.3: `three_disjoint_reifenberg_ball_empty`.
  * Lemma 3.5: `exists_tangentFrame_c1Gamma_graph`.
  * Lemma 3.6: `IsC1GammaDomain.isReifenbergFlatDomain`.
  * Lemma 3.7: `exists_disjoint_c1Gamma_subgraph`,
    `exists_disjoint_c1Gamma_subgraph_in_frame`.
  * Lemma 3.8: `composite_three_intersect_ball_imp_inter_nonempty`.
  * Lemma 3.10: `composite_proper_subset_decomp`.
  * Lemma 3.11: `composite_minimal_cover_decomp`.
  * Lemma 3.12: `composite_chain_decomp`, `CompositeChainDecomp.symm`.
  * Remark 3.13: `composite_piecewise_coeff_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08291

open Metric Set Matrix Filter EuclideanGeometry
open scoped InnerProductSpace BigOperators Topology

/-! ### 1. Disjoint Reifenberg Normal Opposition and Three-Domain Exclusion -/

section ReifenbergExports

variable {n : ℕ}

/-- For the universal threshold `reifDeltaOne n ∈ (0, 1 / 16)`, any two disjoint
`(δ, 5 * R)`-Reifenberg flat domains `U₁, U₂ ⊆ ℝⁿ` with `δ ∈ (0, reifDeltaOne n]` have almost
opposite outward frame normals `‖n_{P, 5r} + n_{Q, 5r}‖ ≤ δ ^ (1 / 4) / 2` at nearby frontier
points `P ∈ frontier U₁`, `Q ∈ frontier U₂` satisfying `dist P Q < r` for `r ∈ (0, R]`. -/
theorem reifenberg_disjoint_normals_almost_opposite
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} {δ R r : ℝ}
    (hδ : δ ∈ Ioc 0 (reifDeltaOne n)) (hdisj : Disjoint U₁ U₂)
    (hU₁ : IsReifenbergFlatDomain U₁ δ (5 * R))
    (hU₂ : IsReifenbergFlatDomain U₂ δ (5 * R))
    (hr : r ∈ Ioc 0 R)
    {P Q : EuclideanSpace ℝ (Fin n)} (hP : P ∈ frontier U₁) (hQ : Q ∈ frontier U₂)
    (hPQ : dist P Q < r)
    {V₁ V₂ : Matrix (Fin n) (Fin n) ℝ}
    (hV₁ : IsReifenbergFlatFrame U₁ δ (5 * r) P V₁)
    (hV₂ : IsReifenbergFlatFrame U₂ δ (5 * r) Q V₂) :
    reifDeltaOne n ∈ Ioo 0 (1 / 16) ∧
      ‖outwardNormalOfFrame V₁ + outwardNormalOfFrame V₂‖ ≤ δ ^ ((1 : ℝ) / 4) / 2 :=
  ⟨reifDeltaOne_mem_Ioo n,
    disjoint_reifenberg_normals_almost_opposite hδ.2 hdisj hU₁ hU₂ hr hP hQ hPQ hV₁ hV₂⟩

/-- Among any three pairwise disjoint `(δ, 10 * R)`-Reifenberg flat domains `U₁, U₂, U₃ ⊆ ℝⁿ`
with `δ ∈ (0, reifDeltaOne n]`, at least one has empty intersection with `ball 0 R`. -/
theorem three_disjoint_reifenberg_ball_empty
    {U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin n))} {δ R : ℝ}
    (hδ : δ ∈ Ioc 0 (reifDeltaOne n))
    (hU₁ : IsReifenbergFlatDomain U₁ δ (10 * R))
    (hU₂ : IsReifenbergFlatDomain U₂ δ (10 * R))
    (hU₃ : IsReifenbergFlatDomain U₃ δ (10 * R))
    (h12 : Disjoint U₁ U₂) (h23 : Disjoint U₂ U₃) (h31 : Disjoint U₃ U₁) :
    U₁ ∩ ball 0 R = ∅ ∨ U₂ ∩ ball 0 R = ∅ ∨ U₃ ∩ ball 0 R = ∅ :=
  exists_disjoint_ball_of_three_reifenberg 0 hδ.2 hU₁ hU₂ hU₃ h12 h23 h31

end ReifenbergExports

/-! ### 2. Orientation-Flip Involution for `frameGraphUpper` and `frameGraphLower` -/

section OrientationFlip

/-- Orientation-preserving diagonal involution `diag(-1, -1, 1, ..., 1)` negating the first two
frame axes (`flipFrameMat n ∈ SO(n)` when `2 ≤ n`). -/
def flipFrameMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 ∨ i.1 = 1 then -1 else 1

theorem flipFrameMat_def (n : ℕ) :
    flipFrameMat n = Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 ∨ i.1 = 1 then -1 else 1 := by rfl

theorem flipFrameMat_eq_flipFirstTwoMatrix (n : ℕ) : flipFrameMat n = flipFirstTwoMatrix n := by
  rw [flipFrameMat_def, flipFirstTwoMatrix_def]

/-- Tangential graph-function involution `x' ↦ -φ(-x'₀, x'₁, ..., x'_{m-1})` paired with
`flipFrameMat`. -/
def flipGraphFn {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  fun x' ↦ -φ (WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then -x' i else x' i)

theorem flipGraphFn_def {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    flipGraphFn φ =
      fun x' ↦ -φ (WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then -x' i else x' i) := by rfl

@[grind =]
theorem flipGraphFn_apply {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (x' : EuclideanSpace ℝ (Fin m)) :
    flipGraphFn φ x' =
      -φ (WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then -x' i else x' i) := by rfl

private def reflectTailIso {m : ℕ} :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  { toLinearMap :=
      { toFun := fun x' ↦ WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then -x' i else x' i
        map_add' := fun x y ↦ by ext i; simp; split_ifs <;> ring
        map_smul' := fun c x ↦ by ext i; simp }
    invFun := fun x' ↦ WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then -x' i else x' i
    left_inv := fun x' ↦ by ext i; simp; split_ifs <;> ring
    right_inv := fun x' ↦ by ext i; simp; split_ifs <;> ring
    norm_map' := fun x' ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if i.1 = 0 then -x' i else x' i) ^ 2 = (x' i) ^ 2
      split_ifs <;> ring }

private lemma reflectTailIso_invol {m : ℕ} (x' : EuclideanSpace ℝ (Fin m)) :
    reflectTailIso (reflectTailIso x') = x' := reflectTailIso.left_inv x'

private lemma flipGraphFn_eq_comp {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    flipGraphFn φ = (-φ) ∘ reflectTailIso.toContinuousLinearEquiv := rfl

/-- For `2 ≤ n`, `flipFrameMat n` belongs to `SO(n)`. -/
theorem flipFrameMat_mem_specialOrthogonalGroup {n : ℕ} (hn : 2 ≤ n) :
    flipFrameMat n ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [flipFrameMat_eq_flipFirstTwoMatrix]; exact flipFirstTwoMatrix_mem_specialOrthogonalGroup hn

@[simp]
theorem flipFrameMat_transpose (n : ℕ) : (flipFrameMat n)ᵀ = flipFrameMat n := by
  rw [flipFrameMat_def, Matrix.diagonal_transpose]

/-- `flipFrameMat n` is an involution in `Matrix (Fin n) (Fin n) ℝ`. -/
@[simp]
theorem flipFrameMat_mul_self (n : ℕ) : flipFrameMat n * flipFrameMat n = 1 := by
  rw [flipFrameMat_def, Matrix.diagonal_mul_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> norm_num
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

@[simp]
theorem flipFrameMat_mul_cancel_left {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    flipFrameMat n * (flipFrameMat n * V) = V := by
  rw [← Matrix.mul_assoc, flipFrameMat_mul_self, Matrix.one_mul]

/-- `flipGraphFn` is an involution on `EuclideanSpace ℝ (Fin m) → ℝ`. -/
@[simp]
theorem flipGraphFn_flipGraphFn {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    flipGraphFn (flipGraphFn φ) = φ := by
  ext x'; change - -(φ (reflectTailIso (reflectTailIso x'))) = φ x'
  rw [neg_neg, reflectTailIso_invol]

@[simp]
theorem flipGraphFn_zero_apply {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    flipGraphFn φ 0 = -φ 0 := by
  change -φ (reflectTailIso 0) = -φ 0; rw [map_zero]

/-- `flipGraphFn` preserves `|φ 0|`. -/
theorem abs_flipGraphFn_zero {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    |flipGraphFn φ 0| = |φ 0| := by rw [flipGraphFn_zero_apply, abs_neg]

private lemma toFrameCoords_flipFrameMat_mul {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (y₀ z : EuclideanSpace ℝ (Fin n)) :
    headCoord (toFrameCoords (flipFrameMat n * V) y₀ z) =
      -headCoord (toFrameCoords V y₀ z) ∧
    reflectTailIso (tailCoords (toFrameCoords (flipFrameMat n * V) y₀ z)) =
      tailCoords (toFrameCoords V y₀ z) := by
  have happly : ∀ k : Fin n,
      toFrameCoords (flipFrameMat n * V) y₀ z k =
        (if k.1 = 0 ∨ k.1 = 1 then -1 else 1) * toFrameCoords V y₀ z k := fun k ↦ by
    rw [toFrameCoords_def, toFrameCoords_def, flipFrameMat_def]
    change ((Matrix.diagonal (fun i : Fin n ↦ if i.1 = 0 ∨ i.1 = 1 then (-1 : ℝ) else 1) * V) *ᵥ
      (z - y₀).ofLp) k = (if k.1 = 0 ∨ k.1 = 1 then -1 else 1) * (V *ᵥ (z - y₀).ofLp) k
    rw [← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec_diagonal]
  refine ⟨?_, ?_⟩
  · by_cases hn : 0 < n
    · rw [headCoord_apply_of_pos hn, headCoord_apply_of_pos hn, happly]; simp
    · simp [headCoord_def, hn]
  · ext i
    change (if i.1 = 0 then -tailCoords (toFrameCoords (flipFrameMat n * V) y₀ z) i
      else tailCoords (toFrameCoords (flipFrameMat n * V) y₀ z) i) =
      tailCoords (toFrameCoords V y₀ z) i
    rw [tailCoords_apply, tailCoords_apply, happly]
    by_cases hi0 : i.1 = 0 <;> simp [hi0]

/-- Flipping `(V, φ)` via `(flipFrameMat n * V, flipGraphFn φ)` converts `frameGraphUpper` into
`frameGraphLower`. -/
@[simp]
theorem frameGraphUpper_flipFrameMat {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R : ℝ) :
    frameGraphUpper (flipFrameMat n * V) y₀ (flipGraphFn φ) R = frameGraphLower V y₀ φ R := by
  ext z
  rw [frameGraphUpper_def, frameGraphLower_def]
  simp only [mem_sep_iff]
  obtain ⟨hhead, htail⟩ := toFrameCoords_flipFrameMat_mul V y₀ z
  change (z ∈ ball y₀ R ∧
      -φ (reflectTailIso (tailCoords (toFrameCoords (flipFrameMat n * V) y₀ z))) <
        headCoord (toFrameCoords (flipFrameMat n * V) y₀ z)) ↔ _
  rw [hhead, htail, neg_lt_neg_iff]

/-- Flipping `(V, φ)` via `(flipFrameMat n * V, flipGraphFn φ)` converts `frameGraphLower` into
`frameGraphUpper`. -/
@[simp]
theorem frameGraphLower_flipFrameMat {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (R : ℝ) :
    frameGraphLower (flipFrameMat n * V) y₀ (flipGraphFn φ) R = frameGraphUpper V y₀ φ R := by
  conv_rhs => rw [← flipFrameMat_mul_cancel_left V, ← flipGraphFn_flipGraphFn φ]
  rw [frameGraphUpper_flipFrameMat]

private lemma opNorm_comp_reflectTailIso {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ‖L.comp reflectTailIso.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖L‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v ↦ by
      simpa [reflectTailIso.norm_map] using L.le_opNorm (reflectTailIso v))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      simpa [reflectTailIso.symm.norm_map] using
        (L.comp reflectTailIso.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm
          (reflectTailIso.symm v))

private lemma norm_tangentialGrad_flipGraphFn {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (w' : EuclideanSpace ℝ (Fin m)) :
    ‖tangentialGrad (flipGraphFn φ) w'‖ = ‖tangentialGrad φ (reflectTailIso w')‖ := by
  rw [norm_tangentialGrad, norm_tangentialGrad, flipGraphFn_eq_comp,
    reflectTailIso.toContinuousLinearEquiv.comp_right_fderiv, fderiv_neg,
    ContinuousLinearMap.neg_comp, norm_neg]
  exact opNorm_comp_reflectTailIso _

private lemma norm_tangentialGrad_sub_flipGraphFn {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (w' z' : EuclideanSpace ℝ (Fin m)) :
    ‖tangentialGrad (flipGraphFn φ) w' - tangentialGrad (flipGraphFn φ) z'‖ =
      ‖tangentialGrad φ (reflectTailIso w') - tangentialGrad φ (reflectTailIso z')‖ := by
  rw [norm_tangentialGrad_sub, norm_tangentialGrad_sub, flipGraphFn_eq_comp,
    reflectTailIso.toContinuousLinearEquiv.comp_right_fderiv,
    reflectTailIso.toContinuousLinearEquiv.comp_right_fderiv, fderiv_neg, fderiv_neg]
  have heq :
      (-fderiv ℝ φ (reflectTailIso.toContinuousLinearEquiv w')).comp
          reflectTailIso.toContinuousLinearEquiv.toContinuousLinearMap -
        (-fderiv ℝ φ (reflectTailIso.toContinuousLinearEquiv z')).comp
          reflectTailIso.toContinuousLinearEquiv.toContinuousLinearMap =
      -(fderiv ℝ φ (reflectTailIso w') - fderiv ℝ φ (reflectTailIso z')).comp
          reflectTailIso.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext v; simp [sub_eq_add_neg, add_comm]
  rw [heq, norm_neg]
  exact opNorm_comp_reflectTailIso _

/-- `flipGraphFn` preserves vanishing tangential gradient at the origin. -/
theorem tangentialGrad_flipGraphFn_zero_eq_zero {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (h : tangentialGrad φ 0 = 0) :
    tangentialGrad (flipGraphFn φ) 0 = 0 := by
  rw [← norm_eq_zero, norm_tangentialGrad_flipGraphFn, map_zero, h, norm_zero]

/-- `flipGraphFn` preserves `gradSupNormOn` on `ball 0 R`. -/
@[simp]
theorem gradSupNormOn_flipGraphFn {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (R : ℝ) :
    gradSupNormOn (flipGraphFn φ) (ball 0 R) = gradSupNormOn φ (ball 0 R) := by
  rw [gradSupNormOn_def, gradSupNormOn_def, supNormOn_def, supNormOn_def]
  congr 1; ext q; constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨reflectTailIso x', by simpa [reflectTailIso.norm_map] using hx',
      (norm_tangentialGrad_flipGraphFn φ x').symm⟩
  · rintro ⟨x', hx', rfl⟩
    refine ⟨reflectTailIso x', by simpa [reflectTailIso.norm_map] using hx', ?_⟩
    dsimp only
    rw [norm_tangentialGrad_flipGraphFn, reflectTailIso_invol]

/-- `flipGraphFn` preserves `gradHolderSeminormOn` on `ball 0 R`. -/
@[simp]
theorem gradHolderSeminormOn_flipGraphFn {m : ℕ} (γ : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (R : ℝ) :
    gradHolderSeminormOn γ (flipGraphFn φ) (ball 0 R) = gradHolderSeminormOn γ φ (ball 0 R) := by
  rw [gradHolderSeminormOn_def, gradHolderSeminormOn_def]
  congr 1; ext q; constructor
  · rintro ⟨x', hx', y', hy', hxy, rfl⟩
    refine ⟨reflectTailIso x', by simpa [reflectTailIso.norm_map] using hx',
      reflectTailIso y', by simpa [reflectTailIso.norm_map] using hy',
      fun h ↦ hxy (reflectTailIso.injective h), ?_⟩
    rw [norm_tangentialGrad_sub_flipGraphFn, reflectTailIso.isometry.dist_eq]
  · rintro ⟨x', hx', y', hy', hxy, rfl⟩
    refine ⟨reflectTailIso x', by simpa [reflectTailIso.norm_map] using hx',
      reflectTailIso y', by simpa [reflectTailIso.norm_map] using hy',
      fun h ↦ hxy (reflectTailIso.injective h), ?_⟩
    rw [norm_tangentialGrad_sub_flipGraphFn, reflectTailIso.isometry.dist_eq,
      reflectTailIso_invol, reflectTailIso_invol]

/-- `flipGraphFn` preserves guarded $C^{1,\gamma}$ regularity on `ball 0 R`. -/
theorem IsC1GammaOn.flipGraphFn {m : ℕ} {γ R : ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsC1GammaOn γ φ (ball 0 R)) :
    IsC1GammaOn γ (Papers.arxiv_2206_08291.flipGraphFn φ) (ball 0 R) := by
  rcases (isC1GammaOn_def γ φ (ball 0 R)).mp hφ with
    ⟨hc, ⟨M₀, hM₀, b0⟩, ⟨M₁, hM₁, b1⟩, ⟨H, hH, bh⟩⟩
  have hball : ∀ x' : EuclideanSpace ℝ (Fin m), reflectTailIso x' ∈ ball 0 R ↔ x' ∈ ball 0 R :=
    fun x' ↦ by simp [reflectTailIso.norm_map]
  have hcd : ContDiffOn ℝ 1 (Papers.arxiv_2206_08291.flipGraphFn φ) (ball 0 R) := by
    rw [flipGraphFn_eq_comp]
    exact (hc.comp (reflectTailIso.contDiff (n := 1)).contDiffOn fun x hx ↦ (hball x).mpr hx).neg
  refine (isC1GammaOn_def _ _ _).mpr ⟨hcd,
    ⟨M₀, hM₀, fun x hx ↦ by
      change |-φ (reflectTailIso x)| ≤ M₀
      rw [abs_neg]; exact b0 _ ((hball x).mpr hx)⟩,
    ⟨M₁, hM₁, fun x hx ↦ by
      rw [norm_tangentialGrad_flipGraphFn]; exact b1 _ ((hball x).mpr hx)⟩,
    ⟨H, hH, fun x hx y hy ↦ by
      rw [norm_tangentialGrad_sub_flipGraphFn]
      simpa [reflectTailIso.isometry.dist_eq] using
        bh _ ((hball x).mpr hx) _ ((hball y).mpr hy)⟩⟩

private lemma isOpen_frameGraphLower' {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ} (hψ : ContinuousOn ψ (ball 0 R)) :
    IsOpen (frameGraphLower V y₀ ψ R) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  rw [frameGraphLower_def, mem_sep_iff] at hw
  have htail : tailCoords (toFrameCoords V y₀ w) ∈
      ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R :=
    mem_ball_zero_iff.mpr ((norm_tailCoords_le _).trans_lt
      ((norm_toFrameCoords_of_mem_orthogonalGroup hV y₀ w).trans_lt
        (by simpa [mem_ball, dist_eq_norm] using hw.1)))
  have hdiff_at : ContinuousAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ψ (tailCoords (toFrameCoords V y₀ x)) - headCoord (toFrameCoords V y₀ x)) w :=
    (ContinuousAt.comp (g := ψ) (f := fun x ↦ tailCoords (toFrameCoords V y₀ x))
      (hψ.continuousAt (isOpen_ball.mem_nhds htail))
      ((continuous_tailCoords n).comp (continuous_toFrameCoords V y₀)).continuousAt).sub
      ((continuous_headCoord n).comp (continuous_toFrameCoords V y₀)).continuousAt
  filter_upwards [isOpen_ball.mem_nhds hw.1,
    hdiff_at.eventually (lt_mem_nhds (sub_pos.mpr hw.2))] with x hxB hxp
  rw [frameGraphLower_def, mem_sep_iff]
  exact ⟨hxB, sub_pos.mp hxp⟩

private lemma inter_ball_eq_frameGraphUpper_of_le {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : Matrix (Fin n) (Fin n) ℝ} {y₀ : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {r R : ℝ} (hrR : r ≤ R)
    (hU : U ∩ ball y₀ R = frameGraphUpper V y₀ ψ R) :
    U ∩ ball y₀ r = frameGraphUpper V y₀ ψ r := by
  ext z; rw [mem_inter_iff, frameGraphUpper_def, mem_sep_iff]
  have hz := Set.ext_iff.mp hU z
  rw [mem_inter_iff, frameGraphUpper_def, mem_sep_iff] at hz
  exact ⟨fun ⟨hzU, hzr⟩ ↦ ⟨hzr, (hz.mp ⟨hzU, ball_subset_ball hrR hzr⟩).2⟩,
    fun ⟨hzr, hgt⟩ ↦ ⟨(hz.mpr ⟨ball_subset_ball hrR hzr, hgt⟩).1, hzr⟩⟩

/-- For an open domain `U ⊆ ℝⁿ` (`0 < n`) represented on `ball y₀ R` as `frameGraphUpper V y₀ φ R`
(`V ∈ O(n)`), the exterior `(closure U)ᶜ ∩ ball y₀ R` equals `frameGraphLower V y₀ φ R`. -/
theorem compl_closure_inter_ball_eq_frameGraphLower {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {y₀ : EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    (hφ : ContinuousOn φ (ball 0 R))
    (hU : U ∩ ball y₀ R = frameGraphUpper V y₀ φ R) :
    (closure U)ᶜ ∩ ball y₀ R = frameGraphLower V y₀ φ R := by
  have hdisj : Disjoint (frameGraphLower V y₀ φ R) U := by
    rw [Set.disjoint_left]
    intro w hwL hwU
    rw [frameGraphLower_def, mem_sep_iff] at hwL
    have hwG : w ∈ frameGraphUpper V y₀ φ R := by rw [← hU]; exact ⟨hwU, hwL.1⟩
    rw [frameGraphUpper_def, mem_sep_iff] at hwG
    exact lt_asymm hwL.2 hwG.2
  ext z
  rw [mem_inter_iff, mem_compl_iff, frameGraphLower_def, mem_sep_iff]
  constructor
  · rintro ⟨hz_ncl, hzB⟩
    refine ⟨hzB, ?_⟩
    by_contra! hle
    rcases lt_or_eq_of_le hle with hgt | heq_c
    · have hzU : z ∈ U ∩ ball y₀ R := by
        rw [hU, frameGraphUpper_def, mem_sep_iff]; exact ⟨hzB, hgt⟩
      exact hz_ncl (subset_closure hzU.1)
    · refine hz_ncl (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
      have hd_lt : ‖z - y₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hzB
      let η : ℝ := min (ε / 2) ((R - ‖z - y₀‖) / 2)
      have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos (sub_pos.mpr hd_lt))
      let v₁ := frameFirstVec V
      have hv₁_norm : ‖v₁‖ = 1 := norm_frameFirstVec_of_mem_orthogonalGroup hV hn
      let z' := z + η • v₁
      have hsub : z' - y₀ = (z - y₀) + η • v₁ := by dsimp [z']; abel
      have hz'_B : z' ∈ ball y₀ R := by
        rw [mem_ball, dist_eq_norm, hsub]
        calc
          ‖(z - y₀) + η • v₁‖ ≤ ‖z - y₀‖ + ‖η • v₁‖ := norm_add_le _ _
          _ = ‖z - y₀‖ + η := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, hv₁_norm, mul_one]
          _ ≤ ‖z - y₀‖ + (R - ‖z - y₀‖) / 2 := add_le_add_right (min_le_right _ _) _
          _ < R := by linarith
      have hz'_head : headCoord (toFrameCoords V y₀ z') =
          headCoord (toFrameCoords V y₀ z) + η := by
        rw [headCoord_toFrameCoords, headCoord_toFrameCoords, hsub, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hv₁_norm]; ring
      have hz'_tail : tailCoords (toFrameCoords V y₀ z') =
          tailCoords (toFrameCoords V y₀ z) := by
        ext i
        rw [tailCoords_toFrameCoords_apply, tailCoords_toFrameCoords_apply, hsub, inner_add_left,
          real_inner_smul_left, show v₁ = frameVec V ⟨0, hn⟩ from frameFirstVec_of_pos hn V,
          inner_frameVec_eq_zero_of_ne hV (by intro h; injection h; omega), mul_zero, add_zero]
      have hz'_U : z' ∈ U ∩ ball y₀ R := by
        rw [hU, frameGraphUpper_def, mem_sep_iff]
        refine ⟨hz'_B, ?_⟩; rw [hz'_tail, hz'_head, ← heq_c]; linarith
      refine ⟨z', hz'_U.1, ?_⟩
      rw [dist_eq_norm, show z - z' = -(η • v₁) by simp [z'], norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hη_pos, hv₁_norm, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · rintro ⟨hzB, hlt⟩
    refine ⟨fun hz_cl ↦ ?_, hzB⟩
    have hzL : z ∈ frameGraphLower V y₀ φ R := by
      rw [frameGraphLower_def, mem_sep_iff]; exact ⟨hzB, hlt⟩
    exact (hdisj.closure_right (isOpen_frameGraphLower' hV y₀ hφ)).le_bot ⟨hzL, hz_cl⟩

end OrientationFlip

/-! ### 3. Tangent-Frame $C^{1,\gamma}$ Epigraph Flattening (`\label{CTS8000}`) -/

section TangentFrameGraph

/-- Every frontier point `p ∈ frontier U ∩ ball y₀ ρ` of a local epigraph
`U ∩ ball y₀ ρ = frameGraphUpper W y₀ ψ ρ` lies on the graph surface `headCoord = ψ (tailCoords)`
in `W`-coordinates. -/
private lemma headCoord_toFrameCoords_eq_of_mem_frontier {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) {y₀ : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ : ℝ}
    (hψ : ContinuousOn ψ (ball 0 ρ))
    (hU : U ∩ ball y₀ ρ = frameGraphUpper W y₀ ψ ρ)
    {p : EuclideanSpace ℝ (Fin n)} (hp_fr : p ∈ frontier U) (hp_B : p ∈ ball y₀ ρ) :
    headCoord (toFrameCoords W y₀ p) = ψ (tailCoords (toFrameCoords W y₀ p)) := by
  rcases lt_trichotomy (headCoord (toFrameCoords W y₀ p))
    (ψ (tailCoords (toFrameCoords W y₀ p))) with hlt | heq | hgt
  · have hdisj : Disjoint (frameGraphLower W y₀ ψ ρ) U := by
      rw [Set.disjoint_left]; intro w hwL hwU
      rw [frameGraphLower_def, mem_sep_iff] at hwL
      have hwG : w ∈ frameGraphUpper W y₀ ψ ρ := by rw [← hU]; exact ⟨hwU, hwL.1⟩
      rw [frameGraphUpper_def, mem_sep_iff] at hwG
      exact lt_asymm hwL.2 hwG.2
    have hpL : p ∈ frameGraphLower W y₀ ψ ρ := by
      rw [frameGraphLower_def, mem_sep_iff]; exact ⟨hp_B, hlt⟩
    exact False.elim ((hdisj.closure_right (isOpen_frameGraphLower' hW y₀ hψ)).le_bot
      ⟨hpL, hp_fr.1⟩)
  · exact heq
  · have hup_open : IsOpen (U ∩ ball y₀ ρ) := by rw [hU]; exact isOpen_frameGraphUpper hW y₀ hψ
    have hpU : p ∈ U ∩ ball y₀ ρ := by rw [hU, frameGraphUpper_def, mem_sep_iff]; exact ⟨hp_B, hgt⟩
    exact False.elim (hp_fr.2 (interior_maximal inter_subset_left hup_open hpU))

private lemma etaR1_upper_bounds (n : ℕ) {θ τ : ℝ} (hθ : 0 ≤ θ) (hτ : τ ∈ Ioc 0 1) :
    (n : ℝ) * θ * etaR1 n θ τ ≤ 1 / 4 ∧ 18 * (n : ℝ) * θ * etaR1 n θ τ ≤ τ := by
  let D : ℝ := ((n : ℝ) + 1) * (θ + 1)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hnθ : (n : ℝ) * θ ≤ D := by dsimp [D]; nlinarith [Nat.cast_nonneg (α := ℝ) n, hθ]
  have hτ0 : 0 < τ := hτ.1
  have heta1 : etaR1 n θ τ ≤ 1 / (4 * D) := by
    rw [etaR1_def, max_eq_left hθ]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (by dsimp [D]; ring)
  have heta2 : etaR1 n θ τ ≤ τ / (36 * D) := by
    rw [etaR1_def, max_eq_left hθ, max_eq_left hτ0.le, min_eq_left hτ.2]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by dsimp [D]; ring)
  refine ⟨?_, ?_⟩
  · calc
      (n : ℝ) * θ * etaR1 n θ τ ≤ (n : ℝ) * θ * (1 / (4 * D)) :=
          mul_le_mul_of_nonneg_left heta1 (by positivity)
      _ ≤ D * (1 / (4 * D)) := mul_le_mul_of_nonneg_right hnθ (by positivity)
      _ = 1 / 4 := by field_simp [hD_ne]
  · calc
      18 * (n : ℝ) * θ * etaR1 n θ τ ≤ 18 * (n : ℝ) * θ * (τ / (36 * D)) :=
          mul_le_mul_of_nonneg_left heta2 (by positivity)
      _ ≤ 18 * D * (τ / (36 * D)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = τ / 2 := by field_simp [hD_ne]; ring
      _ ≤ τ := by linarith

/-- For `τ ∈ (0, 1]` and `R ∈ (0, radiusR1 n γ θ τ]`, if `U` is a `(C^{1,γ}, 8 * R, θ)`-domain
whose frontier intersects `ball 0 R`, then there exist `V ∈ SO(n)` and `φ : ℝⁿ⁻¹ → ℝ` representing
`U ∩ ball 0 R = frameGraphUpper V 0 φ R` with `|φ 0| < R`, `tangentialGrad φ 0 = 0`,
`gradSupNormOn φ (ball 0 R) ≤ τ`, `gradHolderSeminormOn γ φ (ball 0 R) ≤ 18 * n * θ`, `φ 0 = 0`
whenever `0 ∈ frontier U`, and `|φ 0| ≤ ‖p‖` for every `p ∈ frontier U ∩ ball 0 R`. -/
theorem exists_tangentFrame_c1Gamma_graph {n : ℕ} {γ θ τ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hτ : τ ∈ Ioc 0 1)
    (hR : R ∈ Ioc 0 (radiusR1 n γ θ τ)) (hU : IsC1GammaDomain n γ (8 * R) θ U)
    (hfr : (frontier U ∩ ball 0 R).Nonempty) :
    ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        IsC1GammaOn γ φ (ball 0 R) ∧ U ∩ ball 0 R = frameGraphUpper V 0 φ R ∧
        |φ 0| < R ∧ tangentialGrad φ 0 = 0 ∧ gradSupNormOn φ (ball 0 R) ≤ τ ∧
        gradHolderSeminormOn γ φ (ball 0 R) ≤ 18 * (n : ℝ) * θ ∧
        ((0 : EuclideanSpace ℝ (Fin n)) ∈ frontier U → φ 0 = 0) ∧
        (∀ p ∈ frontier U ∩ ball 0 R, |φ 0| ≤ ‖p‖) := by
  rcases (isC1GammaDomain_def n γ (8 * R) θ U).mp hU with ⟨hn, hγ, h8R_pos, hθ0, hchart⟩
  have hR0 : 0 < R := hR.1
  have hne_8R : (ball 0 (8 * R) ∩ frontier U).Nonempty := by
    rcases hfr with ⟨p₀, hp₀_fr, hp₀_B⟩
    exact ⟨p₀, ball_subset_ball (by linarith) hp₀_B, hp₀_fr⟩
  obtain ⟨W₀, hW₀, ψ, hψ, hψ_norm, hU_8R⟩ := hchart 0 hne_8R
  have hW₀O : W₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := hW₀.1
  rcases (isC1GammaOn_def γ ψ (ball 0 (8 * R))).mp hψ with ⟨hψ_cd, _, hψ_b1, _⟩
  have hmap_S : ∀ p ∈ frontier U ∩ ball 0 R,
      toFrameCoords W₀ 0 p ∈ graphSurfaceInBall ψ (8 * R) ∩ ball 0 R ∧
        ‖toFrameCoords W₀ 0 p‖ = ‖p‖ := by
    rintro p ⟨hp_fr, hp_B⟩
    have hhead := headCoord_toFrameCoords_eq_of_mem_frontier hW₀O hψ_cd.continuousOn hU_8R
      hp_fr (ball_subset_ball (by linarith) hp_B)
    have hnorm : ‖toFrameCoords W₀ 0 p‖ = ‖p‖ := by
      simpa [sub_zero] using norm_toFrameCoords_of_mem_orthogonalGroup hW₀O 0 p
    have hlt_R : ‖toFrameCoords W₀ 0 p‖ < R := hnorm.trans_lt (mem_ball_zero_iff.mp hp_B)
    refine ⟨⟨?_, mem_ball_zero_iff.mpr hlt_R⟩, hnorm⟩
    rw [graphSurfaceInBall_def, graphSurface_def]
    exact ⟨⟨mem_ball_zero_iff.mpr ((norm_tailCoords_le _).trans_lt (hlt_R.trans (by linarith))),
      hhead⟩, mem_ball_zero_iff.mpr (hlt_R.trans (by linarith))⟩
  have hS_ne : (graphSurfaceInBall ψ (8 * R) ∩ ball 0 R).Nonempty := by
    rcases hfr with ⟨p₀, hp₀⟩; exact ⟨toFrameCoords W₀ 0 p₀, (hmap_S p₀ hp₀).1⟩
  have hU_R : U ∩ ball 0 R = frameGraphUpper W₀ 0 ψ R :=
    inter_ball_eq_frameGraphUpper_of_le (by linarith) hU_8R
  have h16_eta := sixteen_mul_rpow_le_etaR1 hγ.1 hτ.1 hR0 hR.2
  obtain ⟨heta_14, heta_τ⟩ := etaR1_upper_bounds n hθ0 hτ
  have hψ_hld_θ : gradHolderSeminormOn γ ψ (ball 0 (8 * R)) ≤ θ :=
    IsC1GammaOn.gradHolderSeminormOn_le_c1GammaNormOn.trans hψ_norm
  have hsmall : (n : ℝ) * gradHolderSeminormOn γ ψ (ball 0 (8 * R)) * (16 * R) ^ γ ≤ 1 / 4 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hψ_hld_θ (Nat.cast_nonneg n)) h16_eta
      (Real.rpow_nonneg (by positivity) _) (by positivity)).trans heta_14
  obtain ⟨V, hV, φ, hφ, hU_V, hφ0_lt, hφ0_grad, _, hφ_hld_div, hφ0_zero, hφ0_le⟩ :=
    exists_tangentFrame_epigraph_of_small_holder_in_frame hn hγ hW₀ hψ hS_ne hsmall hU_R
  have hM_ge1 : 1 ≤ normalGraphFactorNormOn ψ (ball 0 (8 * R)) :=
    one_le_normalGraphFactorNormOn ⟨0, mem_ball_self h8R_pos⟩ hψ_b1
  have hφ_hld : gradHolderSeminormOn γ φ (ball 0 R) ≤ 18 * (n : ℝ) * θ :=
    (hφ_hld_div.trans (div_le_self
      (mul_nonneg (by positivity) (gradHolderSeminormOn_nonneg _ _ _)) hM_ge1)).trans
      (mul_le_mul_of_nonneg_left hψ_hld_θ (by positivity))
  have hφ_sup : gradSupNormOn φ (ball 0 R) ≤ τ := by
    rcases (isC1GammaOn_def γ φ (ball 0 R)).mp hφ with ⟨_, _, _, hφ_bh⟩
    refine gradSupNormOn_le_of_forall hτ.1.le fun y' hy' ↦ ?_
    have hsub := norm_tangentialGrad_sub_le_gradHolderSeminormOn hφ_bh hy' (mem_ball_self hR0)
    rw [hφ0_grad, sub_zero] at hsub
    have hrpow : dist y' 0 ^ γ ≤ etaR1 n θ τ :=
      (Real.rpow_le_rpow dist_nonneg ((mem_ball.mp hy').le.trans (by linarith)) hγ.1.le).trans
        h16_eta
    exact hsub.trans ((mul_le_mul hφ_hld hrpow (Real.rpow_nonneg dist_nonneg _)
      (by positivity)).trans heta_τ)
  refine ⟨V, hV, φ, hφ, hU_V, hφ0_lt, hφ0_grad, hφ_sup, hφ_hld, fun h0_fr ↦ ?_,
    fun p hp ↦ ?_⟩
  · refine hφ0_zero ?_
    have hhead := headCoord_toFrameCoords_eq_of_mem_frontier hW₀O hψ_cd.continuousOn hU_8R
      h0_fr (mem_ball_self h8R_pos)
    simpa using hhead.symm
  · obtain ⟨hpS, hp_norm⟩ := hmap_S p hp
    exact (hφ0_le _ hpS).trans_eq hp_norm

end TangentFrameGraph

/-! ### 4. $C^{1,\gamma}$-Domains Are Reifenberg Flat (`\label{GGG1000}`) -/

section C1GammaToReifenberg

private lemma etaR2_upper_bound (n : ℕ) {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 < δ) :
    2 * θ * etaR2 n θ δ < δ := by
  let D : ℝ := ((n : ℝ) + 1) * (θ + 1)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hθ_le : θ ≤ D := by dsimp [D]; nlinarith [Nat.cast_nonneg (α := ℝ) n, hθ]
  have heta : etaR2 n θ δ ≤ δ / (72 * D) := by
    rw [etaR2_def, max_eq_left hθ, max_eq_left hδ.le]
    exact (min_le_right _ _).trans_eq (by dsimp [D]; ring)
  calc
    2 * θ * etaR2 n θ δ ≤ 2 * θ * (δ / (72 * D)) := mul_le_mul_of_nonneg_left heta (by positivity)
    _ ≤ 2 * D * (δ / (72 * D)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = δ / 36 := by have hne : D ≠ 0 := hD_pos.ne'; field_simp [hne]; ring
    _ < δ := by linarith

private lemma inner_consCoords_one_neg {n : ℕ} (hn0 : 0 < n) (w : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin (n - 1))) :
    ⟪w, consCoords 1 (-g)⟫_ℝ = headCoord w - ⟪g, tailCoords w⟫_ℝ := by
  rcases Nat.exists_eq_succ_of_ne_zero hn0.ne' with ⟨m, rfl⟩
  rw [PiLp.inner_apply, Fin.sum_univ_succ, headCoord_apply_of_pos (Nat.succ_pos m),
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [show consCoords (1 : ℝ) (-g) 0 = 1 by simp, one_mul]
  have hsum : (∑ i : Fin m, consCoords (1 : ℝ) (-g) i.succ * w i.succ) =
      -(∑ i : Fin m, tailCoords w i * g i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tailCoords_apply]
    have hc : consCoords (1 : ℝ) (-g) i.succ = -g i := by simp [consCoords_apply]
    have hw : w ⟨i.1 + 1, by omega⟩ = w i.succ := rfl
    rw [hc, hw]; ring
  rw [hsum, sub_eq_add_neg]; rfl

private lemma taylor_firstOrder_bound_on_ball {m : ℕ} {γ ρ θ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hθ0 : 0 ≤ θ)
    (hψ : IsC1GammaOn γ ψ (ball 0 ρ)) (hψ_hld : gradHolderSeminormOn γ ψ (ball 0 ρ) ≤ θ)
    (hψ0 : ψ 0 = 0) {w' : EuclideanSpace ℝ (Fin m)} (hw' : w' ∈ ball 0 ρ) :
    |ψ w' - ⟪tangentialGrad ψ 0, w'⟫_ℝ| ≤ θ * ‖w'‖ ^ γ * ‖w'‖ := by
  rcases (isC1GammaOn_def γ ψ (ball 0 ρ)).mp hψ with ⟨hψ_cd, _, _, hψ_bh⟩
  let g₀ := tangentialGrad ψ 0
  let L₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) g₀
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun u' ↦ ψ u' - L₀ u'
  have hf_eq : ∀ u', f u' = ψ u' - ⟪g₀, u'⟫_ℝ := fun _ ↦ rfl
  have hf0 : f 0 = 0 := by rw [hf_eq, hψ0, inner_zero_right, sub_zero]
  have hseg_sub : segment ℝ (0 : EuclideanSpace ℝ (Fin m)) w' ⊆ ball 0 ρ :=
    (convex_ball 0 ρ).segment_subset (mem_ball_self hρ) hw'
  have hseg_norm : ∀ u' ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin m)) w', ‖u'‖ ≤ ‖w'‖ := by
    rintro u' ⟨a, b, ha, hb, hab, rfl⟩
    rw [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg w') (by linarith)
  have hf_diff : ∀ u' ∈ segment ℝ 0 w', DifferentiableAt ℝ f u' := fun u' hu' ↦
    ((hψ_cd.contDiffAt (isOpen_ball.mem_nhds (hseg_sub hu'))).differentiableAt one_ne_zero).sub
      L₀.differentiableAt
  have hf_fderiv : ∀ u' ∈ segment ℝ 0 w', ‖fderiv ℝ f u'‖ ≤ θ * ‖w'‖ ^ γ := by
    intro u' hu'
    have hu'_B : u' ∈ ball 0 ρ := hseg_sub hu'
    have hψ_d : DifferentiableAt ℝ ψ u' :=
      (hψ_cd.contDiffAt (isOpen_ball.mem_nhds hu'_B)).differentiableAt one_ne_zero
    have hfd : fderiv ℝ f u' = fderiv ℝ ψ u' - L₀ :=
      (hψ_d.hasFDerivAt.sub L₀.hasFDerivAt).fderiv
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (fderiv ℝ ψ u' - L₀) = tangentialGrad ψ u' - g₀ := by
      rw [map_sub]; dsimp [L₀, g₀]
      rw [LinearIsometryEquiv.symm_apply_apply, ← tangentialGrad_def]
    have hnorm_eq : ‖fderiv ℝ f u'‖ = ‖tangentialGrad ψ u' - tangentialGrad ψ 0‖ := by
      rw [hfd, ← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.norm_map, hdual]
    rw [hnorm_eq]
    have hsub := norm_tangentialGrad_sub_le_gradHolderSeminormOn hψ_bh hu'_B (mem_ball_self hρ)
    have hrpow : dist u' 0 ^ γ ≤ ‖w'‖ ^ γ := by
      rw [dist_zero_right]; exact Real.rpow_le_rpow (norm_nonneg u') (hseg_norm u' hu') hγ.le
    exact hsub.trans (mul_le_mul hψ_hld hrpow (Real.rpow_nonneg dist_nonneg _) hθ0)
  have hmvt :=
    (convex_segment (0 : EuclideanSpace ℝ (Fin m)) w').norm_image_sub_le_of_norm_fderiv_le
      hf_diff hf_fderiv (left_mem_segment ℝ 0 w') (right_mem_segment ℝ 0 w')
  rw [hf0, sub_zero, sub_zero, hf_eq, Real.norm_eq_abs] at hmvt
  exact hmvt

/-- At every frontier point `y ∈ frontier U` of a `(C^{1,γ}, 8 * R, θ)`-domain `U` with
`δ ∈ (0, 1 / 8]` and `R ∈ (0, radiusR2 n γ θ δ]`, there exists a single tangent frame `V_y ∈ SO(n)`
that is simultaneously a `(δ, r)`-Reifenberg flat frame for all `r ∈ (0, R]` and sends every
ray `y + η • u` with `0 < ⟪u, frameFirstVec V_y⟫_ℝ` inside `U` for small `η > 0`. -/
theorem IsC1GammaDomain.exists_tangent_reifenbergFlatFrame {n : ℕ} {γ R θ δ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsC1GammaDomain n γ (8 * R) θ U)
    (hδ : δ ∈ Ioc 0 (1 / 8)) (hR : R ∈ Ioc 0 (radiusR2 n γ θ δ))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ frontier U) :
    ∃ V_y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∀ r ∈ Ioc 0 R, IsReifenbergFlatFrame U δ r y V_y) ∧
      (∀ u : EuclideanSpace ℝ (Fin n),
        0 < ⟪u, frameFirstVec V_y⟫_ℝ → ∀ᶠ η in 𝓝[>] (0 : ℝ), y + η • u ∈ U) := by
  rcases (isC1GammaDomain_def n γ (8 * R) θ U).mp hU with ⟨hn, hγ, h8R_pos, hθ0, hchart⟩
  have hn0 : 0 < n := by omega
  obtain ⟨W₀, hW₀, ψ, hψ, hψ_norm, hU_y⟩ := hchart y ⟨y, mem_ball_self h8R_pos, hy⟩
  have hW₀O : W₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := hW₀.1
  rcases (isC1GammaOn_def γ ψ (ball 0 (8 * R))).mp hψ with ⟨hψ_cd, _, _, _⟩
  have hψ0 : ψ 0 = 0 := by
    have hhead := headCoord_toFrameCoords_eq_of_mem_frontier hW₀O hψ_cd.continuousOn hU_y
      hy (mem_ball_self h8R_pos)
    simpa using hhead.symm
  have hψ_hld : gradHolderSeminormOn γ ψ (ball 0 (8 * R)) ≤ θ :=
    IsC1GammaOn.gradHolderSeminormOn_le_c1GammaNormOn.trans hψ_norm
  let g₀ := tangentialGrad ψ 0
  let nu : EuclideanSpace ℝ (Fin n) := consCoords 1 (-g₀)
  let N : ℝ := ‖nu‖
  have hN_ge1 : 1 ≤ N := by
    rw [← sq_le_sq₀ zero_le_one (norm_nonneg nu)]; dsimp [N, nu]
    rw [norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords hn0,
      tailCoords_consCoords]
    linarith [sq_nonneg ‖-g₀‖]
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge1
  have hv₀_norm : ‖N⁻¹ • nu‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos), inv_mul_cancel₀ hN_pos.ne']
  obtain ⟨V₀, hV₀, hV₀_first⟩ := exists_specialOrthogonal_frameFirstVec_eq hn hv₀_norm
  let V_y : Matrix (Fin n) (Fin n) ℝ := V₀ * W₀
  have hVy_SO : V_y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := Submonoid.mul_mem _ hV₀ hW₀
  have hinner_Vy : ∀ z : EuclideanSpace ℝ (Fin n),
      N * ⟪z - y, frameFirstVec V_y⟫_ℝ =
        headCoord (toFrameCoords W₀ y z) - ⟪g₀, tailCoords (toFrameCoords W₀ y z)⟫_ℝ := by
    intro z
    have hcoord : toFrameCoords V_y y z = toFrameCoords V₀ 0 (toFrameCoords W₀ y z) := by
      rw [toFrameCoords_def, toFrameCoords_def, sub_zero, toFrameCoords_def]
      congr 1; exact (Matrix.mulVec_mulVec _ _ _).symm
    have hh := headCoord_toFrameCoords V_y y z
    rw [hcoord, headCoord_toFrameCoords, sub_zero, hV₀_first, real_inner_smul_right,
      inner_consCoords_one_neg hn0] at hh
    rw [← hh, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have h16_eta2 := sixteen_mul_rpow_le_etaR2 hγ.1 hδ.1 hR.1 hR.2
  have heta2_lt : 2 * θ * etaR2 n θ δ < δ := etaR2_upper_bound n hθ0 hδ.1
  refine ⟨V_y, hVy_SO, fun r hr ↦ ?_, fun u hu_pos ↦ ?_⟩
  · have hcyl_slab : ∀ x ∈ reifenbergCylinder V_y y r,
        x ∈ ball y (8 * R) ∧
          |ψ (tailCoords (toFrameCoords W₀ y x)) -
            ⟪g₀, tailCoords (toFrameCoords W₀ y x)⟫_ℝ| < δ * r := by
      intro x hxQ
      have hx_s2 : x ∈ ball y (Real.sqrt 2 * r) :=
        reifenbergCylinder_subset_ball_sqrt_two hVy_SO.1 y hr.1 hxQ
      have hdist_2r : ‖x - y‖ < 2 * r := by
        have h1 : ‖x - y‖ < Real.sqrt 2 * r := by simpa [mem_ball, dist_eq_norm] using hx_s2
        nlinarith [hr.1, hsqrt2_lt2]
      have hx_8R : x ∈ ball y (8 * R) := by rw [mem_ball, dist_eq_norm]; linarith [hr.2]
      let w' := tailCoords (toFrameCoords W₀ y x)
      have hw'_lt : ‖w'‖ < 2 * r :=
        (norm_tailCoords_le _).trans_lt
          ((norm_toFrameCoords_of_mem_orthogonalGroup hW₀O y x).trans_lt hdist_2r)
      have hw'_8R : w' ∈ ball 0 (8 * R) := by rw [mem_ball_zero_iff]; linarith [hr.2]
      have htaylor := taylor_firstOrder_bound_on_ball hγ.1 h8R_pos hθ0 hψ hψ_hld hψ0 hw'_8R
      have hw'_16R : ‖w'‖ ≤ 16 * R := hw'_lt.le.trans (by linarith [hr.2])
      have hrpow : ‖w'‖ ^ γ ≤ etaR2 n θ δ :=
        (Real.rpow_le_rpow (norm_nonneg w') hw'_16R hγ.1.le).trans h16_eta2
      refine ⟨hx_8R, ?_⟩
      calc
        |ψ w' - ⟪g₀, w'⟫_ℝ| ≤ θ * ‖w'‖ ^ γ * ‖w'‖ := htaylor
        _ ≤ θ * etaR2 n θ δ * (2 * r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow hθ0) hw'_lt.le (norm_nonneg w')
              (mul_nonneg hθ0 ((Real.rpow_nonneg (by linarith [hR.1]) _).trans h16_eta2))
        _ = (2 * θ * etaR2 n θ δ) * r := by ring
        _ < δ * r := mul_lt_mul_of_pos_right heta2_lt hr.1
    refine isReifenbergFlatFrame_iff.mpr
      ⟨hVy_SO, fun x ⟨hxQ, hgt⟩ ↦ ⟨hxQ, ?_⟩, fun x ⟨hxQ, hxU⟩ ↦ ⟨hxQ, ?_⟩⟩
    · obtain ⟨hx_8R, hslab⟩ := hcyl_slab x hxQ
      have hN_gt : δ * r < N * ⟪x - y, frameFirstVec V_y⟫_ℝ := by
        nlinarith [hN_ge1, hgt, mul_pos hδ.1 hr.1]
      rw [hinner_Vy] at hN_gt
      have hψ_lt : ψ (tailCoords (toFrameCoords W₀ y x)) < headCoord (toFrameCoords W₀ y x) := by
        linarith [(abs_lt.mp hslab).2, hN_gt]
      have hx_in : x ∈ U ∩ ball y (8 * R) := by
        rw [hU_y, frameGraphUpper_def, mem_sep_iff]; exact ⟨hx_8R, hψ_lt⟩
      exact hx_in.1
    · obtain ⟨hx_8R, hslab⟩ := hcyl_slab x hxQ
      have hx_up : x ∈ frameGraphUpper W₀ y ψ (8 * R) := by rw [← hU_y]; exact ⟨hxU, hx_8R⟩
      rw [frameGraphUpper_def, mem_sep_iff] at hx_up
      have hN_gt : -(δ * r) < N * ⟪x - y, frameFirstVec V_y⟫_ℝ := by
        rw [hinner_Vy]; linarith [hx_up.2, (abs_lt.mp hslab).1]
      by_cases hnn : 0 ≤ ⟪x - y, frameFirstVec V_y⟫_ℝ
      · linarith [mul_pos hδ.1 hr.1]
      · push Not at hnn; nlinarith [hN_ge1, hN_gt, hnn]
  · have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_pos
    have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let C : ℝ := (θ + 1) * ‖u‖ ^ γ * ‖u‖
    have hC_pos : 0 < C := by dsimp [C]; positivity
    let η₀ : ℝ := min ((8 * R) / ‖u‖) (((N * ⟪u, frameFirstVec V_y⟫_ℝ) / C) ^ (1 / γ))
    have hη₀_pos : 0 < η₀ :=
      lt_min (div_pos h8R_pos hu_norm)
        (Real.rpow_pos_of_pos (div_pos (mul_pos hN_pos hu_pos) hC_pos) _)
    filter_upwards [Ioo_mem_nhdsGT hη₀_pos] with η ⟨hη0, hη_lt⟩
    have hη_8R : η * ‖u‖ < 8 * R := (lt_div_iff₀ hu_norm).mp (hη_lt.trans_le (min_le_left _ _))
    have hη_ball : y + η • u ∈ ball y (8 * R) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
      exact hη_8R
    let w' := tailCoords (toFrameCoords W₀ y (y + η • u))
    have hw'_norm : ‖w'‖ ≤ η * ‖u‖ := by
      refine (norm_tailCoords_le _).trans ?_
      rw [norm_toFrameCoords_of_mem_orthogonalGroup hW₀O, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hη0]
    have hw'_8R : w' ∈ ball 0 (8 * R) := mem_ball_zero_iff.mpr (hw'_norm.trans_lt hη_8R)
    have htaylor := taylor_firstOrder_bound_on_ball hγ.1 h8R_pos hθ0 hψ hψ_hld hψ0 hw'_8R
    have hη_rpow : η ^ γ < (N * ⟪u, frameFirstVec V_y⟫_ℝ) / C := by
      calc
        η ^ γ < (((N * ⟪u, frameFirstVec V_y⟫_ℝ) / C) ^ (1 / γ)) ^ γ :=
            Real.rpow_lt_rpow hη0.le (hη_lt.trans_le (min_le_right _ _)) hγ.1
        _ = (N * ⟪u, frameFirstVec V_y⟫_ℝ) / C := by
            rw [← Real.rpow_mul (div_pos (mul_pos hN_pos hu_pos) hC_pos).le,
              one_div_mul_cancel hγ.1.ne', Real.rpow_one]
    have hC_lt : C * η ^ γ < N * ⟪u, frameFirstVec V_y⟫_ℝ := by
      have h1 := mul_lt_mul_of_pos_left hη_rpow hC_pos
      rwa [mul_div_cancel₀ _ hC_pos.ne'] at h1
    have herr_lt : |ψ w' - ⟪g₀, w'⟫_ℝ| < η * (N * ⟪u, frameFirstVec V_y⟫_ℝ) := by
      have hrp : ‖w'‖ ^ γ ≤ η ^ γ * ‖u‖ ^ γ := by
        rw [← Real.mul_rpow hη0.le hu_norm.le]
        exact Real.rpow_le_rpow (norm_nonneg w') hw'_norm hγ.1.le
      have h1 : θ * ‖w'‖ ^ γ * ‖w'‖ ≤ θ * (η ^ γ * ‖u‖ ^ γ) * (η * ‖u‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrp hθ0) hw'_norm (norm_nonneg w') (by positivity)
      have h2 : θ * (η ^ γ * ‖u‖ ^ γ) * (η * ‖u‖) ≤ η * (C * η ^ γ) := by
        dsimp [C]; have hnn : 0 ≤ η * η ^ γ * (‖u‖ ^ γ * ‖u‖) := by positivity
        nlinarith [hnn]
      exact (htaylor.trans (h1.trans h2)).trans_lt (mul_lt_mul_of_pos_left hC_lt hη0)
    have hhead_diff : headCoord (toFrameCoords W₀ y (y + η • u)) - ⟪g₀, w'⟫_ℝ =
        η * (N * ⟪u, frameFirstVec V_y⟫_ℝ) := by
      rw [← hinner_Vy (y + η • u), add_sub_cancel_left, real_inner_smul_left]; ring
    have hψ_lt : ψ w' < headCoord (toFrameCoords W₀ y (y + η • u)) := by
      linarith [(abs_lt.mp herr_lt).2, hhead_diff]
    have hy_in : y + η • u ∈ U ∩ ball y (8 * R) := by
      rw [hU_y, frameGraphUpper_def, mem_sep_iff]; exact ⟨hη_ball, hψ_lt⟩
    exact hy_in.1

/-- For any `δ ∈ (0, 1 / 8]` and `R ∈ (0, radiusR2 n γ θ δ]`, every `(C^{1,γ}, 8 * R, θ)`-domain
`U ⊆ ℝⁿ` is a `(δ, R)`-Reifenberg flat domain. -/
theorem IsC1GammaDomain.isReifenbergFlatDomain {n : ℕ} {γ R θ δ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hδ : δ ∈ Ioc 0 (1 / 8)) (hR : R ∈ Ioc 0 (radiusR2 n γ θ δ))
    (hU : IsC1GammaDomain n γ (8 * R) θ U) :
    IsReifenbergFlatDomain U δ R :=
  isReifenbergFlatDomain_iff.mpr ⟨hδ.1, hδ.2.trans_lt (by norm_num), hR.1, fun y hy r hr ↦ by
    obtain ⟨V_y, _, hVy, _⟩ := hU.exists_tangent_reifenbergFlatFrame hδ hR hy
    exact ⟨V_y, hVy r hr⟩⟩

end C1GammaToReifenberg

/-! ### 5. Disjoint $C^{1,\gamma}$-Subgraph Alignment (`\label{HHH1000}`) -/

section DisjointSubgraph

/-- Normal-uniqueness at the origin-above-`0'` boundary point of a flattened epigraph: if
`U ∩ ball 0 ρ = frameGraphUpper V 0 φ ρ` (`0 < n`, `0 < ρ`, `V ∈ SO(n)`, `φ ∈ C¹(B'_ρ)`,
`|φ 0| < ρ`, `tangentialGrad φ 0 = 0`), then `P := rowMulMat (consCoords (φ 0) 0) V` lies in
`frontier U ∩ ball 0 ρ` (`‖P‖ = |φ 0|`), rays with `⟪u, frameFirstVec V⟫_ℝ < 0` eventually exit
`U`, and any unit vector `v'` whose positive half-space rays eventually enter `U` equals
`frameFirstVec V`. -/
private lemma epigraph_origin_frontier_and_normal_unique {n : ℕ} (hn0 : 0 < n) {ρ : ℝ}
    (hρ : 0 < ρ) {U : Set (EuclideanSpace ℝ (Fin n))} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hφ : ContDiffOn ℝ 1 φ (ball 0 ρ))
    (hU : U ∩ ball 0 ρ = frameGraphUpper V 0 φ ρ)
    (hφ0 : |φ 0| < ρ) (hgrad0 : tangentialGrad φ 0 = 0) :
    let P := rowMulMat (consCoords (φ 0) 0) V
    P ∈ frontier U ∩ ball 0 ρ ∧ ‖P‖ = |φ 0| ∧
      (∀ v' : EuclideanSpace ℝ (Fin n), ‖v'‖ = 1 →
        (∀ u : EuclideanSpace ℝ (Fin n),
          0 < ⟪u, v'⟫_ℝ → ∀ᶠ η in 𝓝[>] (0 : ℝ), P + η • u ∈ U) →
        v' = frameFirstVec V) := by
  intro P
  have hVO : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hV.1
  have hP_norm : ‖P‖ = |φ 0| := by
    dsimp [P]
    rw [norm_rowMulMat_of_mem_orthogonalGroup hVO, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
      norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords hn0,
      tailCoords_consCoords, norm_zero, zero_pow two_ne_zero, add_zero, sq_abs]
  have hP_B : P ∈ ball 0 ρ := mem_ball_zero_iff.mpr (hP_norm.trans_lt hφ0)
  have hP_coord : toFrameCoords V 0 P = consCoords (φ 0) 0 := by
    dsimp [P]
    rw [← rowMulMat_transpose_eq_toFrameCoords,
      rowMulMat_transpose_cancel_of_mem_orthogonalGroup hVO]
  have hv_norm : ‖frameFirstVec V‖ = 1 := norm_frameFirstVec_of_mem_orthogonalGroup hVO hn0
  have hP_fr : P ∈ frontier U := by
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hP_int ↦ ?_⟩
    · let η : ℝ := min (ε / 2) ((ρ - ‖P‖) / 2)
      have hη_pos : 0 < η :=
        lt_min (half_pos hε) (half_pos (sub_pos.mpr (hP_norm.trans_lt hφ0)))
      let z := P + η • frameFirstVec V
      have hz_B : z ∈ ball 0 ρ := by
        rw [mem_ball_zero_iff]
        calc
          ‖P + η • frameFirstVec V‖ ≤ ‖P‖ + ‖η • frameFirstVec V‖ := norm_add_le _ _
          _ = ‖P‖ + η := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, hv_norm, mul_one]
          _ ≤ ‖P‖ + (ρ - ‖P‖) / 2 := add_le_add_right (min_le_right _ _) _
          _ < ρ := by linarith [hP_norm.trans_lt hφ0]
      have hz_head : headCoord (toFrameCoords V 0 z) = φ 0 + η := by
        rw [headCoord_toFrameCoords, sub_zero, show z = P + η • frameFirstVec V from rfl,
          inner_add_left, ← sub_zero P, ← headCoord_toFrameCoords, hP_coord,
          headCoord_consCoords hn0, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm]
        ring
      have hz_tail : tailCoords (toFrameCoords V 0 z) = 0 := by
        ext i
        rw [tailCoords_toFrameCoords_apply, sub_zero, show z = P + η • frameFirstVec V from rfl,
          inner_add_left, ← sub_zero P, ← tailCoords_toFrameCoords_apply, hP_coord,
          tailCoords_consCoords, PiLp.zero_apply, real_inner_smul_left,
          frameFirstVec_of_pos hn0, inner_frameVec_eq_zero_of_ne hVO
            (by intro h; injection h; omega), mul_zero, add_zero]
      have hz_U : z ∈ U ∩ ball 0 ρ := by
        rw [hU, frameGraphUpper_def, mem_sep_iff]
        refine ⟨hz_B, ?_⟩; rw [hz_tail, hz_head]; linarith
      refine ⟨z, hz_U.1, ?_⟩
      rw [dist_eq_norm, show P - z = -(η • frameFirstVec V) by simp [z], norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hη_pos, hv_norm, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · have hP_up : P ∈ frameGraphUpper V 0 φ ρ := by
        rw [← hU]; exact ⟨interior_subset hP_int, hP_B⟩
      rw [frameGraphUpper_def, mem_sep_iff] at hP_up
      have hgt := hP_up.2
      rw [hP_coord, headCoord_consCoords hn0, tailCoords_consCoords] at hgt
      exact lt_irrefl _ hgt
  have hexit : ∀ u : EuclideanSpace ℝ (Fin n),
      ⟪u, frameFirstVec V⟫_ℝ < 0 → ∀ᶠ η in 𝓝[>] (0 : ℝ), P + η • u ∉ U := by
    intro u hu_neg
    let w_u := toFrameCoords V 0 u
    have hφ_d0 : DifferentiableAt ℝ φ 0 :=
      (hφ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).differentiableAt one_ne_zero
    have hline_hd : HasDerivAt (fun η : ℝ ↦ η • tailCoords w_u) (tailCoords w_u) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (tailCoords w_u)
    have hcomp_hd : HasDerivAt (fun η : ℝ ↦ φ (η • tailCoords w_u)) 0 0 := by
      refine ((by simpa using hφ_d0.hasFDerivAt :
        HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • tailCoords w_u)).comp_hasDerivAt 0 hline_hd)
        |>.congr_deriv ?_
      rw [← inner_tangentialGrad, hgrad0, inner_zero_left]
    have hev_gt : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ⟪u, frameFirstVec V⟫_ℝ < η⁻¹ * (φ (η • tailCoords w_u) - φ 0) := by
      simpa [smul_eq_mul, zero_add] using
        hcomp_hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hu_neg)
    have hcont_ray : ContinuousAt (fun η : ℝ ↦ P + η • u) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hev_ball : ∀ᶠ η in 𝓝[>] (0 : ℝ), P + η • u ∈ ball 0 ρ :=
      nhdsWithin_le_nhds (hcont_ray.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hP_B))
    filter_upwards [self_mem_nhdsWithin, hev_ball, hev_gt] with η hη_pos hη_B hη_slope hη_U
    have hη_up : P + η • u ∈ frameGraphUpper V 0 φ ρ := by rw [← hU]; exact ⟨hη_U, hη_B⟩
    rw [frameGraphUpper_def, mem_sep_iff] at hη_up
    have hcoord : toFrameCoords V 0 (P + η • u) = consCoords (φ 0) 0 + η • w_u := by
      rw [← rowMulMat_transpose_eq_toFrameCoords, rowMulMat_add, rowMulMat_smul,
        rowMulMat_transpose_eq_toFrameCoords, hP_coord, rowMulMat_transpose_eq_toFrameCoords]
    have hlt_φ := hη_up.2
    rw [hcoord, headCoord_add, headCoord_smul, headCoord_consCoords hn0,
      tailCoords_add, tailCoords_smul, tailCoords_consCoords, zero_add,
      show headCoord w_u = ⟪u, frameFirstVec V⟫_ℝ by
        dsimp [w_u]; rw [headCoord_toFrameCoords, sub_zero]] at hlt_φ
    have hmul := mul_lt_mul_of_pos_left hη_slope hη_pos
    rw [← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul] at hmul; linarith
  refine ⟨⟨hP_fr, hP_B⟩, hP_norm, fun v' hv' hray ↦ ?_⟩
  by_contra hne
  let u := v' - frameFirstVec V
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hsq : ‖u‖ ^ 2 = 2 - 2 * ⟪v', frameFirstVec V⟫_ℝ := by
    dsimp [u]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm v' (frameFirstVec V), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hv', hv_norm]; ring
  have hinner_lt1 : ⟪v', frameFirstVec V⟫_ℝ < 1 := by linarith
  have huv' : 0 < ⟪u, v'⟫_ℝ := by
    dsimp [u]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hv', real_inner_comm v' (frameFirstVec V)]
    linarith
  have huv : ⟪u, frameFirstVec V⟫_ℝ < 0 := by
    dsimp [u]; rw [inner_sub_left, real_inner_self_eq_norm_sq, hv_norm]; linarith
  obtain ⟨η, h_in, h_out⟩ := ((hray u huv').and (hexit u huv)).exists
  exact h_out h_in

/-- For `τ ∈ (0, 1]` and `R ∈ (0, radiusR4 n γ θ τ]`, if `U₁, U₂ ⊆ ℝⁿ` are disjoint
`(C^{1,γ}, 80 * R, θ)`-domains whose frontiers both intersect `ball 0 R` and `U₁` is represented
on `ball 0 R` as `frameGraphUpper 1 0 φ₁ R` with `φ₁ ∈ C^{1,γ}(B'_R)`, `|φ₁ 0| < R`,
`tangentialGrad φ₁ 0 = 0`, `gradSupNormOn φ₁ (ball 0 R) ≤ 2 * √n`, and
`gradHolderSeminormOn γ φ₁ (ball 0 R) ≤ 18 * n * θ`, then there exists `φ₂ ∈ C^{1,γ}(B'_R)`
representing `U₂ ∩ ball 0 R = frameGraphLower 1 0 φ₂ R` such that both `φ₁` and `φ₂` have gradient
supremum norm at most `τ` and gradient Hölder seminorm at most `288 * n * θ` on `ball 0 R`. -/
theorem exists_disjoint_c1Gamma_subgraph {n : ℕ} {γ θ τ R : ℝ}
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} {φ₁ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hτ : τ ∈ Ioc 0 1) (hR : R ∈ Ioc 0 (radiusR4 n γ θ τ))
    (hU₁ : IsC1GammaDomain n γ (80 * R) θ U₁) (hU₂ : IsC1GammaDomain n γ (80 * R) θ U₂)
    (hdisj : Disjoint U₁ U₂) (hfr₁ : (frontier U₁ ∩ ball 0 R).Nonempty)
    (hfr₂ : (frontier U₂ ∩ ball 0 R).Nonempty) (hφ₁ : IsC1GammaOn γ φ₁ (ball 0 R))
    (hU₁_eq : U₁ ∩ ball 0 R = frameGraphUpper 1 0 φ₁ R) (hφ₁_0 : |φ₁ 0| < R)
    (hφ₁_grad0 : tangentialGrad φ₁ 0 = 0)
    (hφ₁_sup : gradSupNormOn φ₁ (ball 0 R) ≤ 2 * Real.sqrt n)
    (hφ₁_hld : gradHolderSeminormOn γ φ₁ (ball 0 R) ≤ 18 * (n : ℝ) * θ) :
    ∃ φ₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      IsC1GammaOn γ φ₂ (ball 0 R) ∧ U₂ ∩ ball 0 R = frameGraphLower 1 0 φ₂ R ∧
      gradSupNormOn φ₁ (ball 0 R) ≤ τ ∧ gradSupNormOn φ₂ (ball 0 R) ≤ τ ∧
      gradHolderSeminormOn γ φ₁ (ball 0 R) ≤ 288 * (n : ℝ) * θ ∧
      gradHolderSeminormOn γ φ₂ (ball 0 R) ≤ 288 * (n : ℝ) * θ := by
  rcases (isC1GammaDomain_def n γ (80 * R) θ U₁).mp hU₁ with ⟨hn, hγ, _, hθ0, _⟩
  have hn0 : 0 < n := by omega
  rcases hfr₁ with ⟨p₁_wit, _, hp₁_wit_B⟩
  have hR0 : 0 < R := (norm_nonneg p₁_wit).trans_lt (mem_ball_zero_iff.mp hp₁_wit_B)
  have hsqrtn_nn : 0 ≤ 2 * Real.sqrt n := (gradSupNormOn_nonneg φ₁ (ball 0 R)).trans hφ₁_sup
  have hR4_eq := hR.2; rw [radiusR4_def] at hR4_eq
  have hR_le_R1 : R ≤ radiusR1 n γ θ τ :=
    hR4_eq.trans ((min_le_left _ _).trans (min_le_left _ _))
  let δ_star : ℝ := min (reifDeltaOne n) ((max τ 0 / (16 * ((n : ℝ) + 1))) ^ 4)
  have hR_le_R2 : 10 * R ≤ radiusR2 n γ θ δ_star := by
    linarith [hR4_eq.trans ((min_le_right _ _).trans (min_le_left _ _))]
  let τ' : ℝ := τ / (8 * ((n : ℝ) + 1))
  have hR_le_R1' : 8 * R ≤ radiusR1 n γ θ τ' := by
    linarith [hR4_eq.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hφ₁_sup_τ : gradSupNormOn φ₁ (ball 0 R) ≤ τ := by
    rcases (isC1GammaOn_def γ φ₁ (ball 0 R)).mp hφ₁ with ⟨_, _, _, hφ₁_bh⟩
    have h16_eta := sixteen_mul_rpow_le_etaR1 hγ.1 hτ.1 hR0 hR_le_R1
    obtain ⟨_, heta_τ⟩ := etaR1_upper_bounds n hθ0 hτ
    refine gradSupNormOn_le_of_forall hτ.1.le fun x' hx' ↦ ?_
    have hsub := norm_tangentialGrad_sub_le_gradHolderSeminormOn hφ₁_bh hx' (mem_ball_self hR0)
    rw [hφ₁_grad0, sub_zero] at hsub
    have hrpow : dist x' 0 ^ γ ≤ etaR1 n θ τ :=
      (Real.rpow_le_rpow dist_nonneg ((mem_ball.mp hx').le.trans (by linarith)) hγ.1.le).trans
        h16_eta
    exact hsub.trans ((mul_le_mul hφ₁_hld hrpow (Real.rpow_nonneg dist_nonneg _)
      (by positivity)).trans heta_τ)
  have hφ₁_hld_288 : gradHolderSeminormOn γ φ₁ (ball 0 R) ≤ 288 * (n : ℝ) * θ :=
    hφ₁_hld.trans (by nlinarith [hθ0, Nat.cast_nonneg (α := ℝ) n])
  have hτ'_pos : 0 < τ' := by dsimp [τ']; have := hτ.1; positivity
  have hτ'_le_8n : τ' ≤ 1 / (8 * (n : ℝ)) := by
    dsimp [τ']; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    nlinarith [hτ.2, hn_pos]
  have hτ'_Ioc1 : τ' ∈ Ioc 0 1 :=
    ⟨hτ'_pos, hτ'_le_8n.trans (by
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_one (by positivity)]; linarith)⟩
  have hU₂_64R : IsC1GammaDomain n γ (8 * (8 * R)) θ U₂ :=
    hU₂.mono_radius (by positivity) (by linarith)
  have hfr₂_8R : (frontier U₂ ∩ ball 0 (8 * R)).Nonempty := by
    rcases hfr₂ with ⟨q₀, hq₀_fr, hq₀_B⟩
    exact ⟨q₀, hq₀_fr, ball_subset_ball (by linarith) hq₀_B⟩
  obtain ⟨V, hV, ψ, hψ, hU₂_8R, _, hψ_grad0, hψ_sup, hψ_hld, _, hψ0_le⟩ :=
    exists_tangentFrame_c1Gamma_graph hτ'_Ioc1 ⟨by positivity, hR_le_R1'⟩ hU₂_64R hfr₂_8R
  have hψ0_lt_R : |ψ 0| < R := by
    rcases hfr₂ with ⟨q₀, hq₀_fr, hq₀_B⟩
    exact (hψ0_le q₀ ⟨hq₀_fr, ball_subset_ball (by linarith) hq₀_B⟩).trans_lt
      (mem_ball_zero_iff.mp hq₀_B)
  have hδ_pos : 0 < δ_star := by
    refine lt_min (reifDeltaOne_pos n) ?_
    have hmax : 0 < max τ 0 := lt_max_of_lt_left hτ.1
    positivity
  have hδ_Ioc : δ_star ∈ Ioc 0 (1 / 8) :=
    ⟨hδ_pos, (min_le_left _ _).trans ((reifDeltaOne_lt_one_div_sixteen n).le.trans (by norm_num))⟩
  have h10R_Ioc : 10 * R ∈ Ioc 0 (radiusR2 n γ θ δ_star) := ⟨by positivity, hR_le_R2⟩
  have h5_10 : 5 * (2 * R) = 10 * R := by ring
  have hU₁_8_10 : IsC1GammaDomain n γ (8 * (10 * R)) θ U₁ := by
    simpa [show 8 * (10 * R) = 80 * R by ring] using hU₁
  have hU₂_8_10 : IsC1GammaDomain n γ (8 * (10 * R)) θ U₂ := by
    simpa [show 8 * (10 * R) = 80 * R by ring] using hU₂
  have hU₁_reif : IsReifenbergFlatDomain U₁ δ_star (5 * (2 * R)) := by
    rw [h5_10]; exact hU₁_8_10.isReifenbergFlatDomain hδ_Ioc h10R_Ioc
  have hU₂_reif : IsReifenbergFlatDomain U₂ δ_star (5 * (2 * R)) := by
    rw [h5_10]; exact hU₂_8_10.isReifenbergFlatDomain hδ_Ioc h10R_Ioc
  obtain ⟨⟨hP_fr, _⟩, hP_norm, hP_uniq⟩ :=
    epigraph_origin_frontier_and_normal_unique hn0 hR0 (one_mem _)
      ((isC1GammaOn_def _ _ _).mp hφ₁).1 hU₁_eq hφ₁_0 hφ₁_grad0
  let P : EuclideanSpace ℝ (Fin n) := rowMulMat (consCoords (n := n) (φ₁ 0) 0) 1
  obtain ⟨V_P, hVP_SO, hVP_rf, hVP_ray⟩ :=
    hU₁_8_10.exists_tangent_reifenbergFlatFrame hδ_Ioc h10R_Ioc hP_fr
  have hVP_vec : frameFirstVec V_P = firstBasisVec n := by
    rw [hP_uniq (frameFirstVec V_P)
      (norm_frameFirstVec_of_mem_orthogonalGroup hVP_SO.1 hn0) hVP_ray,
      frameFirstVec_one hn0, firstBasisVec_of_pos hn0]
  obtain ⟨⟨hQ_fr, _⟩, hQ_norm, hQ_uniq⟩ :=
    epigraph_origin_frontier_and_normal_unique hn0 (by positivity : 0 < 8 * R) hV
      ((isC1GammaOn_def _ _ _).mp hψ).1 hU₂_8R (hψ0_lt_R.trans (by linarith)) hψ_grad0
  let Q : EuclideanSpace ℝ (Fin n) := rowMulMat (consCoords (n := n) (ψ 0) 0) V
  obtain ⟨V_Q, hVQ_SO, hVQ_rf, hVQ_ray⟩ :=
    hU₂_8_10.exists_tangent_reifenbergFlatFrame hδ_Ioc h10R_Ioc hQ_fr
  have hVQ_vec : frameFirstVec V_Q = frameFirstVec V :=
    hQ_uniq (frameFirstVec V_Q)
      (norm_frameFirstVec_of_mem_orthogonalGroup hVQ_SO.1 hn0) hVQ_ray
  have hPQ_dist : dist P Q < 2 * R := by
    rw [dist_eq_norm]
    calc
      ‖P - Q‖ ≤ ‖P‖ + ‖Q‖ := norm_sub_le P Q
      _ < R + R := add_lt_add (hP_norm.trans_lt hφ₁_0) (hQ_norm.trans_lt hψ0_lt_R)
      _ = 2 * R := by ring
  have h10R_mem : 10 * R ∈ Ioc 0 (10 * R) := ⟨by positivity, le_rfl⟩
  have hVP_5 : IsReifenbergFlatFrame U₁ δ_star (5 * (2 * R)) P V_P := by
    rw [h5_10]; exact hVP_rf (10 * R) h10R_mem
  have hVQ_5 : IsReifenbergFlatFrame U₂ δ_star (5 * (2 * R)) Q V_Q := by
    rw [h5_10]; exact hVQ_rf (10 * R) h10R_mem
  have hopp := disjoint_reifenberg_normals_almost_opposite (min_le_left _ _) hdisj
    hU₁_reif hU₂_reif ⟨by positivity, le_rfl⟩ hP_fr hQ_fr hPQ_dist hVP_5 hVQ_5
  have hV_close : ‖frameFirstVec V + firstBasisVec n‖ ≤ τ' := by
    have heq_n : outwardNormalOfFrame V_P + outwardNormalOfFrame V_Q =
        -(frameFirstVec V + firstBasisVec n) := by
      rw [outwardNormalOfFrame_def, outwardNormalOfFrame_def, hVP_vec, hVQ_vec]; abel
    rw [heq_n, norm_neg] at hopp
    have hq_nn : 0 ≤ τ / (16 * ((n : ℝ) + 1)) := by have := hτ.1; positivity
    have hδ_le_pow : δ_star ≤ (τ / (16 * ((n : ℝ) + 1))) ^ 4 :=
      (min_le_right _ _).trans_eq (by rw [max_eq_left hτ.1.le])
    have hrpow : δ_star ^ ((1 : ℝ) / 4) ≤ τ / (16 * ((n : ℝ) + 1)) := by
      calc
        δ_star ^ ((1 : ℝ) / 4) ≤ ((τ / (16 * ((n : ℝ) + 1))) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hδ_pos.le hδ_le_pow (by norm_num)
        _ = τ / (16 * ((n : ℝ) + 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn]; norm_num
    dsimp [τ']
    have h1 : τ / (16 * ((n : ℝ) + 1)) / 2 ≤ τ / (8 * ((n : ℝ) + 1)) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      nlinarith [hτ.1, hden_pos]
    exact hopp.trans ((div_le_div_of_nonneg_right hrpow (by norm_num)).trans h1)
  have hψ_b : IsC1BoundedOn ψ (ball 0 (8 * R)) := by
    rcases (isC1GammaOn_def γ ψ (ball 0 (8 * R))).mp hψ with ⟨hc, _, hb1, _⟩
    exact (isC1BoundedOn_def _ _).mpr ⟨hc, hb1⟩
  have hU₂_R : U₂ ∩ ball 0 R = frameGraphUpper V 0 ψ R :=
    inter_ball_eq_frameGraphUpper_of_le (by linarith) hU₂_8R
  obtain ⟨φ₂, _, hU₂_low, hφ₂_sup_raw, hφ₂_c1g_fn⟩ :=
    exists_subgraph_in_standardFrame_of_opposite_normal hn ⟨hτ'_pos, hτ'_le_8n⟩ hR0 hV hψ_b
      hV_close hU₂_R hψ0_lt_R hψ_grad0 hψ_sup
  obtain ⟨hφ₂_c1g, hφ₂_hld_raw⟩ := hφ₂_c1g_fn γ hγ hψ
  have hφ₂_sup : gradSupNormOn φ₂ (ball 0 R) ≤ τ := by
    have hsq_le : Real.sqrt n ≤ (n : ℝ) + 1 := by
      rw [← sq_le_sq₀ (by linarith [hsqrtn_nn]) (by positivity), Real.sq_sqrt (Nat.cast_nonneg n)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 8 * τ' * Real.sqrt n ≤ τ := by
      dsimp [τ']
      have hden : (8 : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : 8 * (τ / (8 * ((n : ℝ) + 1))) * ((n : ℝ) + 1) = τ := by field_simp [hden]
      nlinarith [hsq_le, hτ.1, h2]
    exact hφ₂_sup_raw.trans h1
  have hφ₂_hld : gradHolderSeminormOn γ φ₂ (ball 0 R) ≤ 288 * (n : ℝ) * θ :=
    hφ₂_hld_raw.trans (by linarith [hψ_hld])
  exact ⟨φ₂, hφ₂_c1g, hU₂_low, hφ₁_sup_τ, hφ₂_sup, hφ₁_hld_288, hφ₂_hld⟩

/-- Arbitrary-frame `V ∈ SO(n)` version of `exists_disjoint_c1Gamma_subgraph`: if `U₁, U₂ ⊆ ℝⁿ`
are disjoint `(C^{1,γ}, 80 * R, θ)`-domains with `(frontier U₂ ∩ ball 0 R).Nonempty` and
`U₁ ∩ ball 0 R = frameGraphUpper V 0 φ₁ R` (`|φ₁ 0| < R`, `tangentialGrad φ₁ 0 = 0`,
`gradHolderSeminormOn γ φ₁ (ball 0 R) ≤ 18 * n * θ`), then there exists `φ₂ ∈ C^{1,γ}(B'_R)`
representing `U₂ ∩ ball 0 R = frameGraphLower V 0 φ₂ R` with gradient supremum norms `≤ τ` and
gradient Hölder seminorms `≤ 288 * n * θ` for both `φ₁` and `φ₂`. -/
theorem exists_disjoint_c1Gamma_subgraph_in_frame {n : ℕ} {γ θ τ R : ℝ}
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} {V : Matrix (Fin n) (Fin n) ℝ}
    {φ₁ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hτ : τ ∈ Ioc 0 1) (hR : R ∈ Ioc 0 (radiusR4 n γ θ τ))
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hU₁ : IsC1GammaDomain n γ (80 * R) θ U₁)
    (hU₂ : IsC1GammaDomain n γ (80 * R) θ U₂)
    (hdisj : Disjoint U₁ U₂)
    (hfr₂ : (frontier U₂ ∩ ball 0 R).Nonempty)
    (hφ₁ : IsC1GammaOn γ φ₁ (ball 0 R))
    (hU₁_eq : U₁ ∩ ball 0 R = frameGraphUpper V 0 φ₁ R)
    (hφ₁_0 : |φ₁ 0| < R)
    (hφ₁_grad0 : tangentialGrad φ₁ 0 = 0)
    (hφ₁_hld : gradHolderSeminormOn γ φ₁ (ball 0 R) ≤ 18 * (n : ℝ) * θ) :
    ∃ φ₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      IsC1GammaOn γ φ₂ (ball 0 R) ∧
      U₂ ∩ ball 0 R = frameGraphLower V 0 φ₂ R ∧
      gradSupNormOn φ₁ (ball 0 R) ≤ τ ∧
      gradSupNormOn φ₂ (ball 0 R) ≤ τ ∧
      gradHolderSeminormOn γ φ₁ (ball 0 R) ≤ 288 * (n : ℝ) * θ ∧
      gradHolderSeminormOn γ φ₂ (ball 0 R) ≤ 288 * (n : ℝ) * θ := by
  rcases (isC1GammaDomain_def n γ (80 * R) θ U₁).mp hU₁ with ⟨hn, hγ, _, hθ0, _⟩
  have hn0 : 0 < n := by omega
  have hVO : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hV.1
  have hVtO : Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := Matrix.transpose_mem_unitaryGroup_iff.mpr hVO
  have hVt_SO : Vᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨hVtO, by rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp hV).2]⟩
  let eIso : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun z ↦ rowMulMat z Vᵀ
      invFun := fun y ↦ rowMulMat y V
      left_inv := rowMulMat_cancel_transpose_of_mem_orthogonalGroup hVO
      right_inv := rowMulMat_transpose_cancel_of_mem_orthogonalGroup hVO
      isometry_toFun := fun x₁ x₂ ↦ by
        simp only [edist_dist, dist_eq_norm, ← rowMulMat_sub,
          norm_rowMulMat_of_mem_orthogonalGroup hVtO] }
  let U₁' := ⇑eIso '' U₁
  let U₂' := ⇑eIso '' U₂
  have hU₁' : IsC1GammaDomain n γ (80 * R) θ U₁' := hU₁.image_rowMulMat hVt_SO
  have hU₂' : IsC1GammaDomain n γ (80 * R) θ U₂' := hU₂.image_rowMulMat hVt_SO
  have hdisj' : Disjoint U₁' U₂' := by
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    exact hdisj.le_bot ⟨hx₁, (eIso.injective heq.symm) ▸ hx₂⟩
  have hU₁'_eq : U₁' ∩ ball 0 R = frameGraphUpper 1 0 φ₁ R := by
    ext y
    rw [mem_inter_iff, frameGraphUpper_def, mem_sep_iff]
    constructor
    · rintro ⟨⟨z, hzU, rfl⟩, hyB⟩
      have hzB : z ∈ ball 0 R := by
        rw [mem_ball_zero_iff] at hyB ⊢
        rwa [show ‖eIso z‖ = ‖rowMulMat z Vᵀ‖ from rfl,
          norm_rowMulMat_of_mem_orthogonalGroup hVtO] at hyB
      have hzG : z ∈ frameGraphUpper V 0 φ₁ R := by rw [← hU₁_eq]; exact ⟨hzU, hzB⟩
      rw [frameGraphUpper_def, mem_sep_iff] at hzG
      refine ⟨hyB, ?_⟩
      change φ₁ (tailCoords (toFrameCoords 1 0 (rowMulMat z Vᵀ))) <
        headCoord (toFrameCoords 1 0 (rowMulMat z Vᵀ))
      rw [← rowMulMat_transpose_eq_toFrameCoords, Matrix.transpose_one, rowMulMat_one,
        rowMulMat_transpose_eq_toFrameCoords]
      exact hzG.2
    · rintro ⟨hyB, hgt⟩
      have hzB : rowMulMat y V ∈ ball 0 R := by
        rw [mem_ball_zero_iff] at hyB ⊢
        rwa [norm_rowMulMat_of_mem_orthogonalGroup hVO]
      have hzG : rowMulMat y V ∈ frameGraphUpper V 0 φ₁ R := by
        rw [frameGraphUpper_def, mem_sep_iff]
        refine ⟨hzB, ?_⟩
        rw [← rowMulMat_transpose_eq_toFrameCoords,
          rowMulMat_transpose_cancel_of_mem_orthogonalGroup hVO]
        simpa [← rowMulMat_transpose_eq_toFrameCoords] using hgt
      rw [← hU₁_eq] at hzG
      exact ⟨⟨rowMulMat y V, hzG.1, rowMulMat_transpose_cancel_of_mem_orthogonalGroup hVO y⟩, hyB⟩
  obtain ⟨hP'_frB, _, _⟩ :=
    epigraph_origin_frontier_and_normal_unique hn0 hR.1 (one_mem _)
      ((isC1GammaOn_def _ _ _).mp hφ₁).1 hU₁'_eq hφ₁_0 hφ₁_grad0
  have hfr₁' : (frontier U₁' ∩ ball 0 R).Nonempty := ⟨_, hP'_frB⟩
  have hfr₂' : (frontier U₂' ∩ ball 0 R).Nonempty := by
    rcases hfr₂ with ⟨q, hq_fr, hq_B⟩
    refine ⟨eIso q, ?_, ?_⟩
    · change eIso.toHomeomorph q ∈ frontier (⇑eIso.toHomeomorph '' U₂)
      rw [← eIso.toHomeomorph.image_frontier U₂]
      exact ⟨q, hq_fr, rfl⟩
    · rw [mem_ball_zero_iff] at hq_B ⊢
      change ‖rowMulMat q Vᵀ‖ < R
      rwa [norm_rowMulMat_of_mem_orthogonalGroup hVtO]
  have hφ₁_sup_2 : gradSupNormOn φ₁ (ball 0 R) ≤ 2 * Real.sqrt n := by
    rcases (isC1GammaOn_def γ φ₁ (ball 0 R)).mp hφ₁ with ⟨_, _, _, hφ₁_bh⟩
    have hR_le_R1 : R ≤ radiusR1 n γ θ τ :=
      hR.2.trans ((radiusR4_le_min n γ θ τ).trans (min_le_left _ _))
    have h16_eta := sixteen_mul_rpow_le_etaR1 hγ.1 hτ.1 hR.1 hR_le_R1
    obtain ⟨_, heta_τ⟩ := etaR1_upper_bounds n hθ0 hτ
    have hτ_le : τ ≤ 2 * Real.sqrt n := by
      have h1 : (1 : ℝ) ≤ Real.sqrt n :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hn0))
      linarith [hτ.2, h1]
    refine (gradSupNormOn_le_of_forall hτ.1.le fun x' hx' ↦ ?_).trans hτ_le
    have hsub := norm_tangentialGrad_sub_le_gradHolderSeminormOn hφ₁_bh hx' (mem_ball_self hR.1)
    rw [hφ₁_grad0, sub_zero] at hsub
    have hrpow : dist x' 0 ^ γ ≤ etaR1 n θ τ :=
      (Real.rpow_le_rpow dist_nonneg ((mem_ball.mp hx').le.trans (by linarith [hR.1]))
        hγ.1.le).trans h16_eta
    exact hsub.trans ((mul_le_mul hφ₁_hld hrpow (Real.rpow_nonneg dist_nonneg _)
      (by positivity)).trans heta_τ)
  obtain ⟨φ₂, hφ₂_c1g, hU₂'_low, hφ₁_s, hφ₂_s, hφ₁_h, hφ₂_h⟩ :=
    exists_disjoint_c1Gamma_subgraph hτ hR hU₁' hU₂' hdisj' hfr₁' hfr₂' hφ₁ hU₁'_eq hφ₁_0
      hφ₁_grad0 hφ₁_sup_2 hφ₁_hld
  refine ⟨φ₂, hφ₂_c1g, ?_, hφ₁_s, hφ₂_s, hφ₁_h, hφ₂_h⟩
  ext z
  have hz := Set.ext_iff.mp hU₂'_low (eIso z)
  have hmemU₂' : eIso z ∈ U₂' ↔ z ∈ U₂ :=
    ⟨fun ⟨w, hw, heq⟩ ↦ (eIso.injective heq) ▸ hw, fun hzU ↦ ⟨z, hzU, rfl⟩⟩
  have hball' : eIso z ∈ ball 0 R ↔ z ∈ ball 0 R := by
    change rowMulMat z Vᵀ ∈ ball 0 R ↔ z ∈ ball 0 R
    simp only [mem_ball_zero_iff, norm_rowMulMat_of_mem_orthogonalGroup hVtO]
  rw [mem_inter_iff, frameGraphLower_def, mem_sep_iff]
  rw [mem_inter_iff, hmemU₂', frameGraphLower_def, mem_sep_iff, hball'] at hz
  change z ∈ U₂ ∧ z ∈ ball 0 R ↔ z ∈ ball 0 R ∧
    headCoord (toFrameCoords 1 0 (rowMulMat z Vᵀ)) <
      φ₂ (tailCoords (toFrameCoords 1 0 (rowMulMat z Vᵀ))) at hz
  rwa [← rowMulMat_transpose_eq_toFrameCoords, Matrix.transpose_one, rowMulMat_one,
    rowMulMat_transpose_eq_toFrameCoords] at hz

end DisjointSubgraph

/-! ### 6. Composite $C^{1,\gamma}$-Domain Decomposition Upgrades -/

section CompositeUpgrades

/-- Every composite `(C^{1,γ}, 80 * R, θ)`-domain `U` with subdomains `U_sub` at scale
`R ∈ (0, radiusR3 n γ θ]` forms a composite `(reifDeltaOne n, 10 * R)`-Reifenberg flat family. -/
theorem IsCompositeC1GammaDomain.isCompositeReifenbergFamily {n K : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hR : R ∈ Ioc 0 (radiusR3 n γ θ))
    (hcomp : IsCompositeC1GammaDomain n γ (80 * R) θ U U_sub) :
    IsCompositeReifenbergFamily n K (reifDeltaOne n) R U U_sub := by
  rcases (isCompositeC1GammaDomain_def n γ (80 * R) θ U U_sub).mp hcomp with ⟨hfam, hsub, htri⟩
  have hδ_Ioc : reifDeltaOne n ∈ Ioc 0 (1 / 8) :=
    ⟨reifDeltaOne_pos n, (reifDeltaOne_lt_one_div_sixteen n).le.trans (by norm_num)⟩
  have h10R_Ioc : 10 * R ∈ Ioc 0 (radiusR2 n γ θ (reifDeltaOne n)) := by
    have h1 := hR.2; rw [radiusR3_def] at h1
    exact ⟨by linarith [hR.1], by linarith⟩
  refine (isCompositeReifenbergFamily_def n K (reifDeltaOne n) R U U_sub).mpr
    ⟨fun i ↦ ⟨(hfam i).isOpen, ?_⟩, hsub, htri⟩
  have h8_10 : IsC1GammaDomain n γ (8 * (10 * R)) θ (compositeFamily U U_sub i) := by
    simpa [show 8 * (10 * R) = 80 * R by ring] using hfam i
  exact h8_10.isReifenbergFlatDomain hδ_Ioc h10R_Ioc

/-- For `R ∈ (0, radiusR3 n γ θ]` and any composite `(C^{1,γ}, 80 * R, θ)`-domain `(U, U_sub)`,
if `U_k`, `U_l`, `U_m` (`k, l, m : Fin (K + 1)`) all intersect `ball 0 R` and `U_k` is disjoint
from both `U_l` and `U_m`, then `U_l ∩ U_m` is nonempty. -/
theorem composite_three_intersect_ball_imp_inter_nonempty {n K : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hR : R ∈ Ioc 0 (radiusR3 n γ θ))
    (hcomp : IsCompositeC1GammaDomain n γ (80 * R) θ U U_sub)
    {k l m : Fin (K + 1)}
    (hkB : (compositeFamily U U_sub k ∩ ball 0 R).Nonempty)
    (hlB : (compositeFamily U U_sub l ∩ ball 0 R).Nonempty)
    (hmB : (compositeFamily U U_sub m ∩ ball 0 R).Nonempty)
    (hkl : Disjoint (compositeFamily U U_sub k) (compositeFamily U U_sub l))
    (hkm : Disjoint (compositeFamily U U_sub k) (compositeFamily U U_sub m)) :
    (compositeFamily U U_sub l ∩ compositeFamily U U_sub m).Nonempty :=
  (hcomp.isCompositeReifenbergFamily hR).inter_nonempty_of_disjoint le_rfl hkB hlB hmB hkl hkm

/-- For `R ∈ (0, radiusR3 n γ θ]` and any composite `(C^{1,γ}, 80 * R, θ)`-domain `(U, U_sub)`,
if `U_j` (`0 ≤ j ≤ K`) intersects `ball 0 R` without containing `U ∩ ball 0 R`, then the union of
all strict subdomains `U_i ⊂ U_j` intersecting `ball 0 R` equals `compositeExtendedFamily U U_sub k`
for some `k : Fin (K + 2)` with `U_k ⊂ U_j`, `Disjoint W_j U_k`, and
`U_j ∩ ball 0 R = (W_j ∪ U_k) ∩ ball 0 R`. -/
private lemma composite_two_le_dim {n K : ℕ} {γ R₀ θ : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R₀ θ U U_sub) : 2 ≤ n :=
  ((isC1GammaDomain_def _ _ _ _ _).mp
    (((isCompositeC1GammaDomain_def _ _ _ _ _ _).mp hcomp).1 0)).1

theorem composite_proper_subset_decomp {n K : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hR : R ∈ Ioc 0 (radiusR3 n γ θ)) (hcomp : IsCompositeC1GammaDomain n γ (80 * R) θ U U_sub)
    (j : Fin (K + 1)) (hj_ne : (compositeFamily U U_sub j ∩ ball 0 R).Nonempty)
    (hj_not_sup : ¬ (U ∩ ball 0 R ⊆ compositeFamily U U_sub j)) :
    ∃ k : Fin (K + 2),
      compositeExtendedFamily U U_sub k =
        (⋃ (i : Fin (K + 1))
          (_ : compositeFamily U U_sub i ⊂ compositeFamily U U_sub j ∧
            (compositeFamily U U_sub i ∩ ball 0 R).Nonempty),
          compositeFamily U U_sub i) ∧
      compositeExtendedFamily U U_sub k ⊂ compositeFamily U U_sub j ∧
      Disjoint (compositeComponent U U_sub j) (compositeExtendedFamily U U_sub k) ∧
      compositeFamily U U_sub j ∩ ball 0 R =
        (compositeComponent U U_sub j ∪ compositeExtendedFamily U U_sub k) ∩ ball 0 R :=
  composite_proper_subset_decomp_reif (composite_two_le_dim hcomp) le_rfl
    (hcomp.isCompositeReifenbergFamily hR) j hj_ne hj_not_sup

/-- For `R ∈ (0, radiusR3 n γ θ]` and any composite `(C^{1,γ}, 80 * R, θ)`-domain `(U, U_sub)`
satisfying `(U ∩ ball 0 R).Nonempty`, the intersection of all `U_i` containing `U ∩ ball 0 R`
equals `U_j` for some `j : Fin (K + 1)` with `U_j ∩ ball 0 R = U ∩ ball 0 R`, and there exist
pairwise disjoint `W_j`, `U_k`, `U_l` (`k, l : Fin (K + 2)`) strictly contained in `U_j` globally
and on `ball 0 R` such that `U_j ∩ ball 0 R = (W_j ∪ U_k ∪ U_l) ∩ ball 0 R`. -/
theorem composite_minimal_cover_decomp {n K : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hR : R ∈ Ioc 0 (radiusR3 n γ θ)) (hcomp : IsCompositeC1GammaDomain n γ (80 * R) θ U U_sub)
    (hU_ne : (U ∩ ball 0 R).Nonempty) :
    ∃ j : Fin (K + 1),
      compositeFamily U U_sub j =
        (⋂ (i : Fin (K + 1)) (_ : U ∩ ball 0 R ⊆ compositeFamily U U_sub i ∩ ball 0 R),
          compositeFamily U U_sub i) ∧
      compositeFamily U U_sub j ∩ ball 0 R = U ∩ ball 0 R ∧
      ∃ k l : Fin (K + 2),
        compositeExtendedFamily U U_sub k ⊂ compositeFamily U U_sub j ∧
        compositeExtendedFamily U U_sub l ⊂ compositeFamily U U_sub j ∧
        compositeExtendedFamily U U_sub k ∩ ball 0 R ⊂ compositeFamily U U_sub j ∩ ball 0 R ∧
        compositeExtendedFamily U U_sub l ∩ ball 0 R ⊂ compositeFamily U U_sub j ∩ ball 0 R ∧
        Disjoint (compositeComponent U U_sub j) (compositeExtendedFamily U U_sub k) ∧
        Disjoint (compositeComponent U U_sub j) (compositeExtendedFamily U U_sub l) ∧
        Disjoint (compositeExtendedFamily U U_sub k) (compositeExtendedFamily U U_sub l) ∧
        compositeFamily U U_sub j ∩ ball 0 R =
          (compositeComponent U U_sub j ∪ compositeExtendedFamily U U_sub k ∪
            compositeExtendedFamily U U_sub l) ∩ ball 0 R :=
  composite_minimal_cover_decomp_reif (composite_two_le_dim hcomp) le_rfl
    (hcomp.isCompositeReifenbergFamily hR) hU_ne

/-- For `R ∈ (0, radiusR4 n γ θ τ]` and any composite `(C^{1,γ}, 80 * R, θ)`-domain `(U, U_sub)`
meeting `ball 0 R`, there exists a two-sided strictly descending chain decomposition
`CompositeChainDecomp R U U_sub` with `m = 0` whenever `(frontier U ∩ ball 0 R).Nonempty`. -/
theorem composite_chain_decomp {n K : ℕ} {γ θ τ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hR : R ∈ Ioc 0 (radiusR4 n γ θ τ)) (hcomp : IsCompositeC1GammaDomain n γ (80 * R) θ U U_sub)
    (hU_ne : (U ∩ ball 0 R).Nonempty) :
    Nonempty (CompositeChainDecomp R U U_sub) :=
  have hR3 : R ∈ Ioc 0 (radiusR3 n γ θ) :=
    ⟨hR.1, hR.2.trans ((radiusR4_le_min n γ θ τ).trans (min_le_right _ _))⟩
  composite_chain_decomp_reif (composite_two_le_dim hcomp) le_rfl
    (hcomp.isCompositeReifenbergFamily hR3) hU_ne

namespace CompositeChainDecomp

variable {n K : ℕ} {R : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}

/-- Branch-reversal symmetry of `CompositeChainDecomp` when `frontier U ∩ ball 0 R = ∅`: swaps
`m` and `l` and reflects chain indices `d ↦ -d`. -/
def symm (D : CompositeChainDecomp R U U_sub)
    (hfr_empty : frontier U ∩ ball 0 R = ∅) :
    CompositeChainDecomp R U U_sub where
  m := D.l
  l := D.m
  idx := fun d ↦ D.idx (-d)
  compIdx := fun d ↦ D.compIdx (-d)
  idx_eq_castSucc := fun d hdl hdm ↦ D.idx_eq_castSucc (-d) (by omega) (by omega)
  idx_neg_end := by simpa [show -(-(D.l : ℤ) - 1) = (D.l : ℤ) + 1 by ring] using D.idx_pos_end
  idx_pos_end := by simpa [show -((D.m : ℤ) + 1) = -(D.m : ℤ) - 1 by ring] using D.idx_neg_end
  ssubset_pos := fun k hk0 hkm ↦ by
    simpa [show -(k + 1) = -k - 1 by ring] using D.ssubset_neg (-k) (by omega) (by omega)
  ssubset_neg := fun k hkl hk0 ↦ by
    simpa [show -(k - 1) = -k + 1 by ring] using D.ssubset_pos (-k) (by omega) (by omega)
  top_inter_ball_eq := by simpa using D.top_inter_ball_eq
  center_inter_ball_eq := by
    simpa [union_assoc, union_comm (compositeExtendedFamily U U_sub (D.idx (-1)))] using
      D.center_inter_ball_eq
  disjoint_center_pos := by simpa using D.disjoint_center_neg
  disjoint_center_neg := by simpa using D.disjoint_center_pos
  disjoint_pos_neg := by simpa using D.disjoint_pos_neg.symm
  ssubset_ball_pos := by simpa using D.ssubset_ball_neg
  ssubset_ball_neg := by simpa using D.ssubset_ball_pos
  pos_step := fun k hk1 hkm ↦ by
    simpa [show -(k + 1) = -k - 1 by ring] using D.neg_step (-k) (by omega) (by omega)
  neg_step := fun k hkl hk1 ↦ by
    simpa [show -(k - 1) = -k + 1 by ring] using D.pos_step (-k) (by omega) (by omega)
  pos_active := fun k hk1 hkm ↦ D.neg_active (-k) (by omega) (by omega)
  neg_active := fun k hkl hk1 ↦ D.pos_active (-k) (by omega) (by omega)
  cover_ball_eq := by
    rw [D.cover_ball_eq]; congr 1; ext x; constructor
    · rintro ⟨_, ⟨d, rfl⟩, _, ⟨⟨hdm, hdl⟩, rfl⟩, hx⟩
      exact mem_iUnion₂.mpr ⟨-d, ⟨by omega, by omega⟩, by simpa using hx⟩
    · rintro ⟨_, ⟨d, rfl⟩, _, ⟨⟨hdl, hdm⟩, rfl⟩, hx⟩
      exact mem_iUnion₂.mpr ⟨-d, ⟨by omega, by omega⟩, hx⟩
  injOn_compIdx := fun a ha b hb heq ↦ by
    have hneg : -a = -b := D.injOn_compIdx
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩ heq
    omega
  m_eq_zero_of_frontier := fun hne ↦ False.elim (hne.ne_empty hfr_empty)

@[simp]
theorem symm_m (D : CompositeChainDecomp R U U_sub) (h : frontier U ∩ ball 0 R = ∅) :
    (D.symm h).m = D.l := by rfl

@[simp]
theorem symm_l (D : CompositeChainDecomp R U U_sub) (h : frontier U ∩ ball 0 R = ∅) :
    (D.symm h).l = D.m := by rfl

@[simp]
theorem symm_idx (D : CompositeChainDecomp R U U_sub) (h : frontier U ∩ ball 0 R = ∅) (d : ℤ) :
    (D.symm h).idx d = D.idx (-d) := by rfl

@[simp]
theorem symm_compIdx (D : CompositeChainDecomp R U U_sub) (h : frontier U ∩ ball 0 R = ∅)
    (d : ℤ) :
    (D.symm h).compIdx d = D.compIdx (-d) := by rfl

end CompositeChainDecomp

/-- Pointwise piecewise-coefficient expansion on `U ∩ ball 0 R` for any composite
`(C^{1,γ}, R₀, θ)`-domain `(U, U_sub)` and chain decomposition `D : CompositeChainDecomp R U U_sub`:
rewrites `∑ j, χ_{W_j}(x) a_j(x)` into annular indicator differences along `D`. -/
theorem composite_piecewise_coeff_eq {n K : ℕ} {γ R₀ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R₀ θ U U_sub)
    (D : CompositeChainDecomp R U U_sub)
    {E : Type*} [AddCommMonoid E]
    (a : Fin (K + 1) → EuclideanSpace ℝ (Fin n) → E)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U ∩ ball 0 R) :
    (∑ j : Fin (K + 1), (compositeComponent U U_sub j).indicator (a j) x) =
      (compositeExtendedFamily U U_sub (D.idx 0) \
        (compositeExtendedFamily U U_sub (D.idx 1) ∪
          compositeExtendedFamily U U_sub (D.idx (-1)))).indicator (a (D.compIdx 0)) x +
      (∑ k ∈ Finset.Icc 1 (D.l : ℤ),
        (compositeExtendedFamily U U_sub (D.idx k) \
          compositeExtendedFamily U U_sub (D.idx (k + 1))).indicator (a (D.compIdx k)) x) +
      (∑ k ∈ Finset.Icc (-(D.m : ℤ)) (-1),
        (compositeExtendedFamily U U_sub (D.idx k) \
          compositeExtendedFamily U U_sub (D.idx (k - 1))).indicator (a (D.compIdx k)) x) :=
  D.piecewise_coeff_eq (pairwise_disjoint_compositeComponent hcomp) a hx

end CompositeUpgrades

end Papers.arxiv_2206_08291
