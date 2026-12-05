module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Hamid Reza Moradi, "New
   Orders Among Hilbert Space Operators", arXiv:2212.06382 (v2),
   https://arxiv.org/abs/2212.06382. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2212_06382.Defs
public import TauCeti.Analysis.Normed.Lp.ProdLp

import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockFormula
import PaperLib.Analysis.InnerProductSpace.OperatorMean.VigierParallelSum
import TauCeti.Analysis.InnerProductSpace.BlockSum
import TauCeti.Analysis.InnerProductSpace.SingularValues.Planar
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Introductory Counterexamples and Proof-Step Notes for arXiv:2212.06382v2

This module formalizes the introductory counterexamples, Section 2.1 general singular-value
counterexample, and Section 3 proof-step counterexamples for Mohammad Sababheh and Hamid Reza
Moradi, *"New orders among Hilbert space operators"*, `arXiv:2212.06382v2`
(`main.tex`). The Section 2.2 complex-sum singular-value
counterexamples live in `Papers/arxiv_2212_06382/ErrataComplexSum.lean`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard Lean axioms.

## Source correspondence

* Introductory Loewner AM–GM failure (`\eqref{eq_amgm_order_wrong}`, `main.tex:64-67`):
  `not_amgm_loewner_order_wrong` (both non-self-adjoint and self-adjoint counterexamples).
* Introductory `2 |\mathcal{R}T| \le |T| + |T^*|` failure (`\eqref{eq_R_question}`,
  `main.tex:76-82`): `not_two_mul_abs_opRealPart_le_modulus_add`.
* Introductory `\mathcal{R}T \le |T|` failure (`main.tex:83-87`): `not_opRealPart_le_modulus`.
* Section 1 Lemma `\label{4}` strict-positivity failure (`main.tex:118-126`):
  `not_lemma4_invertible_of_blockOp_nonneg` (`P = diag(1, 0)` gives `0 ≤ blockOp P P P P` with
  `P ≠ 0`, `IsSelfAdjoint P`, and `¬ IsUnit P`, refuting the literal `A, B > O` conclusion).
* Section 2.1 general singular-value failure (`main.tex:288-290`):
  `not_general_singularValues_opRealPart_le_half_directSum`.
* Section 2.2 singular-value complex-sum remark (`main.tex:688-691`): moved to
  `Papers/arxiv_2212_06382/ErrataComplexSum.lean`
  (`not_forall_posSemidef_complexSum_singularValues_le`,
  `exists_posDef_complexSum_singularValues_one_lt`).
* Section 3 numerical-radius proof-step failure (`main.tex:773-774`):
  `not_termwise_norm_add_pos_le`, `not_sum_norm_add_sub_le_of_pos_le`,
  `not_step_line774_norm_sum_le`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open scoped ComplexConjugate ComplexOrder ComplexStarModule InnerProduct InnerProductSpace Matrix

namespace Papers.arxiv_2212_06382

/-! ### Part A: Matrix and Operator Helpers -/

section Helpers

private lemma toEuclideanCLM_eq_toContinuousLinearMap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) M = M.toEuclideanLin.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun x ↦ Matrix.toEuclideanCLM_apply M x

private lemma toEuclideanCLM_comp {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    A.toEuclideanLin.toContinuousLinearMap ∘L B.toEuclideanLin.toContinuousLinearMap =
      (A * B).toEuclideanLin.toContinuousLinearMap := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap, ← toEuclideanCLM_eq_toContinuousLinearMap,
    ← toEuclideanCLM_eq_toContinuousLinearMap, ← ContinuousLinearMap.mul_def]
  exact (_root_.map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B).symm

private lemma toEuclideanCLM_adjoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.toEuclideanLin.toContinuousLinearMap)† = Aᴴ.toEuclideanLin.toContinuousLinearMap := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap, Matrix.adjoint_toEuclideanCLM,
    toEuclideanCLM_eq_toContinuousLinearMap]

private lemma toEuclideanCLM_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    c • A.toEuclideanLin.toContinuousLinearMap = (c • A).toEuclideanLin.toContinuousLinearMap := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap, ← toEuclideanCLM_eq_toContinuousLinearMap]
  exact (_root_.map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) c A).symm

private lemma toEuclideanCLM_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    A.toEuclideanLin.toContinuousLinearMap + B.toEuclideanLin.toContinuousLinearMap =
      (A + B).toEuclideanLin.toContinuousLinearMap := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap, ← toEuclideanCLM_eq_toContinuousLinearMap,
    ← toEuclideanCLM_eq_toContinuousLinearMap]
  exact (_root_.map_add (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B).symm

private lemma toEuclideanCLM_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    A.toEuclideanLin.toContinuousLinearMap - B.toEuclideanLin.toContinuousLinearMap =
      (A - B).toEuclideanLin.toContinuousLinearMap := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap, ← toEuclideanCLM_eq_toContinuousLinearMap,
    ← toEuclideanCLM_eq_toContinuousLinearMap]
  exact (_root_.map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B).symm

private lemma toEuclideanCLM_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin.toContinuousLinearMap = 1 := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap]
  exact _root_.map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))

private lemma toEuclideanCLM_nonneg_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) : (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] _) ≤
      M.toEuclideanLin.toContinuousLinearMap := by
  rw [nonneg_iff_isPositive, ← isPositive_toLinearMap_iff, LinearMap.coe_toContinuousLinearMap,
    Matrix.isPositive_toEuclideanLin_iff]
  exact hM

private lemma ofReal_smul_nonneg_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {c : ℝ} (hc : 0 ≤ c) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ (c : ℂ) • A :=
  nonneg_iff_isPositive.mpr
    ((nonneg_iff_isPositive.mp hA).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc))

private lemma diag_fin_two_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
      (Matrix.of ![![(a : ℂ), 0], ![0, (b : ℂ)]]).toEuclideanLin.toContinuousLinearMap := by
  let D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((Real.sqrt a : ℝ) : ℂ), 0], ![0, ((Real.sqrt b : ℝ) : ℂ)]]
  have ha_sq : ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt a : ℝ) : ℂ) = (a : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  have hb_sq : ((Real.sqrt b : ℝ) : ℂ) * ((Real.sqrt b : ℝ) : ℂ) = (b : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb]
  have hfac : Matrix.of ![![(a : ℂ), 0], ![0, (b : ℂ)]] = Dᴴ * D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two, ha_sq, hb_sq]
  rw [hfac]
  exact toEuclideanCLM_nonneg_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self D)

private lemma sq_singularValues_fin_two_of_trace_det (A : Matrix (Fin 2) (Fin 2) ℂ) {t δ : ℝ}
    (ht : (Aᴴ * A).trace = (t : ℂ)) (hd : (Aᴴ * A).det = (δ : ℂ)) :
    A.toEuclideanLin.singularValues 0 ^ 2 = (t + Real.sqrt (t ^ 2 - 4 * δ)) / 2 ∧
      A.toEuclideanLin.singularValues 1 ^ 2 = (t - Real.sqrt (t ^ 2 - 4 * δ)) / 2 := by
  have hgram : LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin =
      (Aᴴ * A).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same]
  have htr : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) = (t : ℂ) := by
    rw [hgram, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq, ht]
  have hdet : (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin).det = (δ : ℂ) := by
    rw [hgram, LinearMap.det_toLpLin, hd]
  have h0 := A.toEuclideanLin.sq_singularValues_zero_of_finrank_eq_two finrank_euclideanSpace_fin
  have h1 := A.toEuclideanLin.sq_singularValues_one_of_finrank_eq_two finrank_euclideanSpace_fin
  simp only [htr, hdet, RCLike.re_to_complex, Complex.ofReal_re] at h0 h1
  exact ⟨h0, h1⟩

private lemma opNorm_diag_fin_two (a b : ℝ) :
    ‖(Matrix.of ![![(a : ℂ), 0], ![0, (b : ℂ)]]).toEuclideanLin.toContinuousLinearMap‖ =
      max |a| |b| := by
  let D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (Matrix.of ![![(a : ℂ), 0], ![0, (b : ℂ)]]).toEuclideanLin.toContinuousLinearMap
  change ‖D‖ = max |a| |b|
  have hm_nn : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound D hm_nn fun x ↦ ?_) ?_
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm_nn (norm_nonneg _)), mul_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hD0 : (D x).ofLp 0 = (a : ℂ) * x.ofLp 0 := by
      simp [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    have hD1 : (D x).ofLp 1 = (b : ℂ) * x.ofLp 1 := by
      simp [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    rw [hD0, hD1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow]
    have ha_le : |a| ^ 2 ≤ (max |a| |b|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have hb_le : |b| ^ 2 ≤ (max |a| |b|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
  · have hstep (i : Fin 2) (c : ℝ)
        (hDe : D (EuclideanSpace.single i 1) = (c : ℂ) • EuclideanSpace.single i 1) :
        |c| ≤ ‖D‖ := by
      have hle := D.le_opNorm (EuclideanSpace.single i (1 : ℂ))
      have he : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by simp
      rwa [hDe, norm_smul, Complex.norm_real, Real.norm_eq_abs, he, mul_one, mul_one] at hle
    refine max_le (hstep 0 a ?_) (hstep 1 b ?_) <;>
      · ext j; fin_cases j <;>
          simp [D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

private lemma not_le_of_re_inner_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →L[ℂ] H} (x : H)
    (hgt : (⟪x, B x⟫_ℂ).re < (⟪x, A x⟫_ℂ).re) : ¬ (A ≤ B) := fun hle ↦ by
  have hpos := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right x
  simp only [sub_apply, inner_sub_right, RCLike.re_to_complex, Complex.sub_re, sub_nonneg] at hpos
  linarith

end Helpers

/-! ### Part B: Introductory Loewner Counterexamples (Section 1) -/

section IntroductoryCounterexamples

/-- Counterexample to `\eqref{eq_amgm_order_wrong}` (`main.tex:64-67`):
(a) `S = [[0, 1], [0, 0]]` and `T = 1` fail `S T^* ≤ (|S|^2 + |T|^2) / 2` because `S T^*` is not
self-adjoint;
(b) `S = T = [[1, 1], [0, 0]]` gives a self-adjoint `S T^* = [[2, 0], [0, 0]]`, yet
`S T^* ≤ (|S|^2 + |T|^2) / 2 = [[1, 1], [1, 1]]` still fails. -/
theorem not_amgm_loewner_order_wrong :
    let S₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.of ![![(0 : ℂ), 1], ![0, 0]]).toEuclideanLin.toContinuousLinearMap
    let T₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    let S₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.of ![![(1 : ℂ), 1], ![0, 0]]).toEuclideanLin.toContinuousLinearMap
    let T₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := S₁
    (¬ IsSelfAdjoint (S₀ ∘L T₀†) ∧
      ¬ (S₀ ∘L T₀† ≤ ((2⁻¹ : ℝ) : ℂ) • (S₀.modulus ^ 2 + T₀.modulus ^ 2))) ∧
    (IsSelfAdjoint (S₁ ∘L T₁†) ∧
      ¬ (S₁ ∘L T₁† ≤ ((2⁻¹ : ℝ) : ℂ) • (S₁.modulus ^ 2 + T₁.modulus ^ 2))) ∧
    (¬ ∀ S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint (S ∘L T†) → S ∘L T† ≤ ((2⁻¹ : ℝ) : ℂ) • (S.modulus ^ 2 + T.modulus ^ 2)) := by
  intro S₀ T₀ S₁ T₁
  have hS₀_not_sa : ¬ IsSelfAdjoint (S₀ ∘L T₀†) := by
    intro hsa
    have heq : S₀ = S₀† := by
      have hT₀ : T₀† = 1 := (isPositive_one (𝕜 := ℂ)).isSelfAdjoint.adjoint_eq
      change (S₀ ∘L T₀†)† = S₀ ∘L T₀† at hsa
      rw [hT₀, one_def, comp_id] at hsa
      exact hsa.symm
    have h0 : (S₀ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).ofLp 1 =
        ((S₀†) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).ofLp 1 := by rw [← heq]
    have hL : (S₀ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).ofLp 1 = 0 := by
      simp [S₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
    have hR : ((S₀†) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).ofLp 1 = 1 := by
      rw [show S₀† = (Matrix.of ![![(0 : ℂ), 0], ![1, 0]]).toEuclideanLin.toContinuousLinearMap by
        rw [show S₀ = _ from rfl, toEuclideanCLM_adjoint]
        congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
    rw [hL, hR] at h0
    exact zero_ne_one h0
  have hS₀_not_le : ¬ (S₀ ∘L T₀† ≤ ((2⁻¹ : ℝ) : ℂ) • (S₀.modulus ^ 2 + T₀.modulus ^ 2)) := by
    intro hle
    have hdiff_sa : IsSelfAdjoint
        (((2⁻¹ : ℝ) : ℂ) • (S₀.modulus ^ 2 + T₀.modulus ^ 2) - S₀ ∘L T₀†) :=
      (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)).isSelfAdjoint
    have hrhs_sa : IsSelfAdjoint (((2⁻¹ : ℝ) : ℂ) • (S₀.modulus ^ 2 + T₀.modulus ^ 2)) := by
      have h1 : IsSelfAdjoint (S₀.modulus ^ 2) := by
        change (S₀.modulus ∘L S₀.modulus)† = S₀.modulus ∘L S₀.modulus
        rw [adjoint_comp, S₀.adjoint_modulus]
      have h2 : IsSelfAdjoint (T₀.modulus ^ 2) := by
        change (T₀.modulus ∘L T₀.modulus)† = T₀.modulus ∘L T₀.modulus
        rw [adjoint_comp, T₀.adjoint_modulus]
      change (((2⁻¹ : ℝ) : ℂ) • (S₀.modulus ^ 2 + T₀.modulus ^ 2))† = _
      rw [← star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_eq_adjoint,
        map_add, h1.adjoint_eq, h2.adjoint_eq]
    have hsub := hrhs_sa.sub hdiff_sa
    rw [sub_sub_cancel] at hsub
    exact hS₀_not_sa hsub
  have hS₁_sa : IsSelfAdjoint (S₁ ∘L T₁†) := by
    change (S₁ ∘L S₁†)† = S₁ ∘L S₁†; rw [adjoint_comp, adjoint_adjoint]
  have hS₁_not_le : ¬ (S₁ ∘L T₁† ≤ ((2⁻¹ : ℝ) : ℂ) • (S₁.modulus ^ 2 + T₁.modulus ^ 2)) := by
    let M₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1], ![0, 0]]
    have hLHS : S₁ ∘L T₁† =
        (Matrix.of ![![(2 : ℂ), 0], ![0, 0]]).toEuclideanLin.toContinuousLinearMap := by
      change M₁.toEuclideanLin.toContinuousLinearMap ∘L
          (M₁.toEuclideanLin.toContinuousLinearMap)† = _
      rw [toEuclideanCLM_adjoint, toEuclideanCLM_comp]
      congr 2; ext i j; fin_cases i <;> fin_cases j <;>
        simp [M₁, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hmod : S₁.modulus ^ 2 =
        (Matrix.of ![![(1 : ℂ), 1], ![1, 1]]).toEuclideanLin.toContinuousLinearMap := by
      rw [pow_two, ContinuousLinearMap.mul_def, S₁.modulus_comp_modulus]
      change (M₁.toEuclideanLin.toContinuousLinearMap)† ∘L
          M₁.toEuclideanLin.toContinuousLinearMap = _
      rw [toEuclideanCLM_adjoint, toEuclideanCLM_comp]
      congr 2; ext i j; fin_cases i <;> fin_cases j <;>
        simp [M₁, Matrix.mul_apply, Fin.sum_univ_two]
    have hRHS : ((2⁻¹ : ℝ) : ℂ) • (S₁.modulus ^ 2 + T₁.modulus ^ 2) =
        (Matrix.of ![![(1 : ℂ), 1], ![1, 1]]).toEuclideanLin.toContinuousLinearMap := by
      change ((2⁻¹ : ℝ) : ℂ) • (S₁.modulus ^ 2 + S₁.modulus ^ 2) = _
      rw [hmod, toEuclideanCLM_add, toEuclideanCLM_smul]
      congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hLHS, hRHS]
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    refine not_le_of_re_inner_gt e₀ ?_
    have hL : (⟪e₀, (Matrix.of ![![(2 : ℂ), 0], ![0, 0]]).toEuclideanLin.toContinuousLinearMap
        e₀⟫_ℂ).re = 2 := by
      simp [e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_single_left]
    have hR : (⟪e₀, (Matrix.of ![![(1 : ℂ), 1], ![1, 1]]).toEuclideanLin.toContinuousLinearMap
        e₀⟫_ℂ).re = 1 := by
      simp [e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_single_left]
    rw [hL, hR]; norm_num
  exact ⟨⟨hS₀_not_sa, hS₀_not_le⟩, ⟨hS₁_sa, hS₁_not_le⟩,
    fun h ↦ hS₁_not_le (h S₁ T₁ hS₁_sa)⟩

/-- Counterexample to `\eqref{eq_R_question}` (`main.tex:76-82`): the `3 × 3` Jordan shift
`T = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]` satisfies
`2 |\mathcal{R}T| = (√2)⁻¹ [[1, 0, 1], [0, 2, 0], [1, 0, 1]]`, while
`|T| + |T^*| = diag(1, 2, 1)`; testing at `v = (1, 0, 1)` gives `2√2 > 2`. -/
theorem not_two_mul_abs_opRealPart_le_modulus_add :
    let T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      (Matrix.of ![![(0 : ℂ), 1, 0], ![0, 0, 1], ![0, 0, 0]]).toEuclideanLin.toContinuousLinearMap
    ¬ ((2 : ℂ) • (ℜ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).modulus ≤
        T.modulus + (T†).modulus) ∧
      ¬ (2 * (ℜ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).modulus ≤
        T.modulus + (T†).modulus) ∧
      ¬ ∀ S : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
        (2 : ℂ) • (ℜ S : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).modulus ≤
          S.modulus + (S†).modulus := by
  intro T
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(0 : ℂ), 1, 0], ![0, 0, 1], ![0, 0, 0]]
  let D₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(0 : ℂ), 0, 0], ![0, 1, 0], ![0, 0, 1]]
  let D₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(1 : ℂ), 0, 0], ![0, 1, 0], ![0, 0, 0]]
  have hT_mod : T.modulus = D₁.toEuclideanLin.toContinuousLinearMap := by
    rw [eq_comm, ContinuousLinearMap.eq_modulus_iff]
    refine ⟨?_, ?_⟩
    · rw [← nonneg_iff_isPositive]
      have hfac : D₁ = D₁ᴴ * D₁ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hfac]
      exact toEuclideanCLM_nonneg_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self D₁)
    · change D₁.toEuclideanLin.toContinuousLinearMap ∘L D₁.toEuclideanLin.toContinuousLinearMap =
          (M.toEuclideanLin.toContinuousLinearMap)† ∘L M.toEuclideanLin.toContinuousLinearMap
      rw [toEuclideanCLM_adjoint, toEuclideanCLM_comp, toEuclideanCLM_comp]
      congr 2; ext i j
      fin_cases i <;> fin_cases j <;> simp [D₁, M, Matrix.mul_apply, Fin.sum_univ_three]
  have hTs_mod : (T†).modulus = D₂.toEuclideanLin.toContinuousLinearMap := by
    rw [eq_comm, ContinuousLinearMap.eq_modulus_iff]
    refine ⟨?_, ?_⟩
    · rw [← nonneg_iff_isPositive]
      have hfac : D₂ = D₂ᴴ * D₂ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D₂, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hfac]
      exact toEuclideanCLM_nonneg_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self D₂)
    · rw [adjoint_adjoint]
      change D₂.toEuclideanLin.toContinuousLinearMap ∘L D₂.toEuclideanLin.toContinuousLinearMap =
          M.toEuclideanLin.toContinuousLinearMap ∘L (M.toEuclideanLin.toContinuousLinearMap)†
      rw [toEuclideanCLM_adjoint, toEuclideanCLM_comp, toEuclideanCLM_comp]
      congr 2; ext i j
      fin_cases i <;> fin_cases j <;> simp [D₂, M, Matrix.mul_apply, Fin.sum_univ_three]
  let Q₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(1 : ℂ), 0, 1], ![0, 2, 0], ![1, 0, 1]]
  let Q : Matrix (Fin 3) (Fin 3) ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Q₀
  have hQ_nonneg : (0 : EuclideanSpace ℂ (Fin 3) →L[ℂ] _) ≤
      Q.toEuclideanLin.toContinuousLinearMap := by
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![(1 : ℂ), 0, 1], ![0, ((Real.sqrt 2 : ℝ) : ℂ), 0], ![0, 0, 0]]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hQ₀_fac : Q₀ = Bᴴ * B := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q₀, B, Matrix.mul_apply, Fin.sum_univ_three, Complex.conj_ofReal, hsq2]
    rw [show Q = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Q₀ from rfl, ← toEuclideanCLM_smul]
    refine ofReal_smul_nonneg_clm (by positivity) ?_
    rw [hQ₀_fac]
    exact toEuclideanCLM_nonneg_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self B)
  have h2R_mod : (2 : ℂ) •
      (ℜ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).modulus =
      Q.toEuclideanLin.toContinuousLinearMap := by
    have hR_mod : (ℜ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).modulus =
        (((2⁻¹ : ℝ) : ℂ) • Q).toEuclideanLin.toContinuousLinearMap := by
      rw [eq_comm, ContinuousLinearMap.eq_modulus_iff]
      refine ⟨?_, ?_⟩
      · rw [← nonneg_iff_isPositive, ← toEuclideanCLM_smul]
        exact ofReal_smul_nonneg_clm (by norm_num) hQ_nonneg
      · rw [(ℜ T).2.adjoint_eq]
        have hR_eq : (ℜ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) =
            (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)).toEuclideanLin.toContinuousLinearMap := by
          rw [PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint]
          change (1 / 2 : ℂ) • (M.toEuclideanLin.toContinuousLinearMap +
              (M.toEuclideanLin.toContinuousLinearMap)†) = _
          rw [toEuclideanCLM_adjoint, toEuclideanCLM_add, toEuclideanCLM_smul,
            show (1 / 2 : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
        rw [hR_eq, toEuclideanCLM_comp, toEuclideanCLM_comp]
        congr 2
        have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
        have hQ₀sq : Q₀ * Q₀ = (2 : ℂ) • Q₀ := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Q₀, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
        have hQsq : Q * Q = Q₀ := by
          change ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Q₀) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Q₀) = Q₀
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv2, hQ₀sq, smul_smul]; norm_num
        have hMM : (M + Mᴴ) * (M + Mᴴ) = Q₀ := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Q₀, M, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
        rw [Matrix.smul_mul, Matrix.mul_smul, hQsq, ← hMM, ← Matrix.mul_smul,
          ← Matrix.smul_mul]
    rw [hR_mod, toEuclideanCLM_smul, smul_smul]; norm_num
  have hsum : T.modulus + (T†).modulus = (Matrix.of
      ![![(1 : ℂ), 0, 0], ![0, 2, 0], ![0, 0, 1]]).toEuclideanLin.toContinuousLinearMap := by
    rw [hT_mod, hTs_mod, toEuclideanCLM_add]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, D₂]; norm_num
  have hnot : ¬ ((2 : ℂ) •
      (ℜ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).modulus ≤
      T.modulus + (T†).modulus) := by
    rw [h2R_mod, hsum]
    let v : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    refine not_le_of_re_inner_gt v ?_
    have hL : (⟪v, Q.toEuclideanLin.toContinuousLinearMap v⟫_ℂ).re = 4 * (Real.sqrt 2)⁻¹ := by
      have hQ0 : ⟪v, Q₀.toEuclideanLin.toContinuousLinearMap v⟫_ℂ = (4 : ℂ) := by
        simp [v, Q₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
          RCLike.inner_apply, Fin.sum_univ_three]; norm_num
      rw [show Q = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Q₀ from rfl, ← toEuclideanCLM_smul,
        smul_apply, inner_smul_right, hQ0, Complex.re_ofReal_mul]
      norm_num; ring
    have hR : (⟪v, (Matrix.of ![![(1 : ℂ), 0, 0], ![0, 2, 0],
        ![0, 0, 1]]).toEuclideanLin.toContinuousLinearMap v⟫_ℂ).re = 2 := by
      simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
        Fin.sum_univ_three]; norm_num
    rw [hL, hR]
    have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [show (4 : ℝ) * (Real.sqrt 2)⁻¹ = 4 / Real.sqrt 2 by ring, lt_div_iff₀ hpos]
    linarith
  have hnot_mul : ¬ (2 *
      (ℜ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).modulus ≤
      T.modulus + (T†).modulus) := by
    rwa [show (2 : EuclideanSpace ℂ (Fin 3) →L[ℂ] _) *
        (ℜ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).modulus =
      (2 : ℂ) • (ℜ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)).modulus by
        ext x; simp [two_smul]]
  exact ⟨hnot, hnot_mul, fun h ↦ hnot (h T)⟩

/-- Counterexample to `\mathcal{R}T \le |T|` (`main.tex:83-87`): for `T = [[0, 1], [0, 0]]`,
`|T| = diag(0, 1)` and `\mathcal{R}T = [[0, 1/2], [1/2, 0]]`; testing at `v = (2, 1)` falsifies
`\mathcal{R}T \le |T|`, and testing at `v = (-2, 1)` falsifies `-|T| \le \mathcal{R}T`. -/
theorem not_opRealPart_le_modulus :
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.of ![![(0 : ℂ), 1], ![0, 0]]).toEuclideanLin.toContinuousLinearMap
    ¬ ((ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ T.modulus) ∧
      ¬ (-T.modulus ≤ (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      ¬ ∀ S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        (ℜ S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ S.modulus := by
  intro T
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![0, 0]]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 0], ![0, 1]]
  have hT_mod : T.modulus = D.toEuclideanLin.toContinuousLinearMap := by
    rw [eq_comm, ContinuousLinearMap.eq_modulus_iff]
    refine ⟨nonneg_iff_isPositive.mp (diag_fin_two_nonneg le_rfl zero_le_one), ?_⟩
    change D.toEuclideanLin.toContinuousLinearMap ∘L D.toEuclideanLin.toContinuousLinearMap =
        (M.toEuclideanLin.toContinuousLinearMap)† ∘L M.toEuclideanLin.toContinuousLinearMap
    rw [toEuclideanCLM_adjoint, toEuclideanCLM_comp, toEuclideanCLM_comp]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, M, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_eq : (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (Matrix.of ![![(0 : ℂ), 2⁻¹], ![2⁻¹, 0]]).toEuclideanLin.toContinuousLinearMap := by
    rw [PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint]
    change (1 / 2 : ℂ) • (M.toEuclideanLin.toContinuousLinearMap +
        (M.toEuclideanLin.toContinuousLinearMap)†) = _
    rw [toEuclideanCLM_adjoint, toEuclideanCLM_add, toEuclideanCLM_smul]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hnot_le :
      ¬ ((ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ T.modulus) := by
    rw [hR_eq, hT_mod]
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, 1]
    refine not_le_of_re_inner_gt v ?_
    have hL : (⟪v, (Matrix.of ![![(0 : ℂ), 2⁻¹], ![2⁻¹, 0]]).toEuclideanLin.toContinuousLinearMap
        v⟫_ℂ).re = 2 := by
      simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
        Fin.sum_univ_two]; norm_num
    have hR : (⟪v, D.toEuclideanLin.toContinuousLinearMap v⟫_ℂ).re = 1 := by
      simp [v, D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
        Fin.sum_univ_two]
    rw [hL, hR]; norm_num
  have hnot_ge :
      ¬ (-T.modulus ≤ (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
    rw [hR_eq, hT_mod]
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![-2, 1]
    refine not_le_of_re_inner_gt v ?_
    have hL : (⟪v, (-D.toEuclideanLin.toContinuousLinearMap) v⟫_ℂ).re = -1 := by
      simp [v, D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
        Fin.sum_univ_two]
    have hR : (⟪v, (Matrix.of ![![(0 : ℂ), 2⁻¹], ![2⁻¹, 0]]).toEuclideanLin.toContinuousLinearMap
        v⟫_ℂ).re = -2 := by
      simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
        Fin.sum_univ_two]; norm_num
    rw [hL, hR]; norm_num
  exact ⟨hnot_le, hnot_ge, fun h ↦ hnot_le (h T)⟩

/-- Counterexample to the strict-positivity conclusion `A, B > O` (`IsUnit A ∧ IsUnit B`,
`main.tex:57`) of Section 1 Lemma `\label{4}` (`main.tex:118-126`): the nonzero rank-1 orthogonal
projection `P = diag(1, 0)` on `ℂ^2` is self-adjoint and satisfies `0 ≤ blockOp P P P P`, yet
`¬ IsUnit P`. -/
theorem not_lemma4_invertible_of_blockOp_nonneg :
    let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.of ![![(1 : ℂ), 0], ![0, 0]]).toEuclideanLin.toContinuousLinearMap
    P ≠ 0 ∧ IsSelfAdjoint P ∧ 0 ≤ blockOp P P P P ∧ ¬ IsUnit P ∧
      ¬ ∀ (A B C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        IsSelfAdjoint C → 0 ≤ blockOp A C C B → IsUnit A ∧ IsUnit B := by
  intro P
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have hPe0 : (P e₀).ofLp 0 = 1 := by
    simp [P, e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hzero : (P e₀).ofLp 0 = 0 := by rw [h0]; rfl
    rw [hPe0] at hzero
    exact one_ne_zero hzero
  have hP_sa : IsSelfAdjoint P := by
    change P† = P
    rw [show P = _ from rfl, toEuclideanCLM_adjoint]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP_nn : 0 ≤ P := by
    have hmat : P = (Matrix.of ![![((1 : ℝ) : ℂ), 0],
        ![0, ((0 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap := by
      simp [P]
    rw [hmat]
    exact diag_fin_two_nonneg zero_le_one le_rfl
  have hblk : 0 ≤ blockOp P P P P :=
    (ContinuousLinearMap.neg_le_and_le_iff_blockOp_nonneg hP_sa hP_sa).mp
      ⟨(neg_nonpos.mpr hP_nn).trans hP_nn, le_rfl⟩
  have hPe1 : P e₁ = 0 := by
    ext j; fin_cases j <;>
      simp [P, e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hP_not_unit : ¬ IsUnit P := by
    rintro ⟨u, hu⟩
    have he1_ne : e₁ ≠ 0 := by
      intro h0
      have : e₁.ofLp 1 = 0 := by rw [h0]; rfl
      simp [e₁, EuclideanSpace.single] at this
    have h1 : e₁ = 0 := calc
      e₁ = ((↑(u⁻¹ * u) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₁) := by
        simp
      _ = (↑u⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (P e₁) := by
        rw [Units.val_mul, hu, ContinuousLinearMap.mul_def, comp_apply]
      _ = 0 := by rw [hPe1, map_zero]
    exact he1_ne h1
  exact ⟨hP_ne, hP_sa, hblk, hP_not_unit, fun h ↦ hP_not_unit (h P P P hP_sa hblk).1⟩

end IntroductoryCounterexamples

/-! ### Part C: Section 2.1 Singular-Value Counterexample -/

section SectionTwoOneCounterexamples

/-- Failure of `s_j(\mathcal{R}T) ≤ (1/2) s_j(|T| ⊕ |T^*|)` for general operators
(`main.tex:288-290`): at `T = 1` on `ℂ^2` and `j = 0`,
`s₀(\mathcal{R}1) = 1 > 1/2 = (1/2) s₀(1 ⊕ 1)`. -/
theorem not_general_singularValues_opRealPart_le_half_directSum :
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    (2⁻¹ : ℝ) * (((T.modulus.withLpProdMap 2 (T†).modulus :
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
          WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
          WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))).singularValues 0) <
      ((ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).singularValues 0 ∧
    ¬ ∀ (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (j : ℕ),
      ((ℜ S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).singularValues j ≤
        (2⁻¹ : ℝ) * (((S.modulus.withLpProdMap 2 (S†).modulus :
          WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
            WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
          WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
            WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))).singularValues j) := by
  intro T
  have hadj1 : (T†) = 1 :=
    (ContinuousLinearMap.isPositive_one
      (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2))).isSelfAdjoint.adjoint_eq
  have hmod1 : T.modulus = 1 :=
    (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2))).modulus_eq
  have hs1 :
      (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).singularValues 0 = 1 := by
    have htr : ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1).trace = ((2 : ℝ) : ℂ) := by simp
    have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1).det = ((1 : ℝ) : ℂ) := by simp
    have h0 := (sq_singularValues_fin_two_of_trace_det (1 : Matrix (Fin 2) (Fin 2) ℂ) htr hdet).1
    have hs_eq : ((1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin).singularValues 0 ^ 2 = 1 ^ 2 := by
      rw [h0]; norm_num
    have hs_val : ((1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin).singularValues 0 = 1 :=
      (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) zero_le_one).mp hs_eq
    have h1eq : (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin := by
      rw [← LinearMap.coe_toContinuousLinearMap (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin,
        toEuclideanCLM_one]
      rfl
    rwa [← h1eq] at hs_val
  have hL :
      ((ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).singularValues 0 = 1 := by
    rw [show T = 1 from rfl,
      show (ℜ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 from
        congrArg Subtype.val realPart_one]
    exact hs1
  have hR : (((T.modulus.withLpProdMap 2 (T†).modulus :
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
          WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
          WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))).singularValues 0) =
        1 := by
    rw [hadj1, hmod1, ContinuousLinearMap.coe_withLpProdMap, ContinuousLinearMap.toLinearMap_one,
      LinearMap.singularValues_prodMap_withLpMap_self, Nat.zero_div]
    exact hs1
  have hlt : (2⁻¹ : ℝ) * (((T.modulus.withLpProdMap 2 (T†).modulus :
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
          WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
          WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))).singularValues 0) <
      ((ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).singularValues 0 := by
    rw [hL, hR]; norm_num
  exact ⟨hlt, fun h ↦ hlt.not_ge (h T 0)⟩

end SectionTwoOneCounterexamples

/-! ### Part D: Section 3 Line 773–774 Proof-Step Counterexamples -/

section NumericalRadiusStepCounterexamples

/-- Failure of termwise operator-norm monotonicity when adding a non-positive self-adjoint term
`T^2 + (T^*)^2` (`main.tex:773-774`): for `T = i • 1` on `ℂ` and `α = 1/2`,
`((1 + α^2) • |T|^2) ≤ |T|^2 + |T^*|^2` holds, yet
`‖|T|^2 + |T^*|^2 + T^2 + (T^*)^2‖ = 0 < 3/4 = ‖(1 + α^2)|T|^2 + T^2 + (T^*)^2‖`. -/
theorem not_termwise_norm_add_pos_le :
    let T : ℂ →L[ℂ] ℂ := Complex.I • 1
    let α : ℝ := 2⁻¹
    let β : ℝ := 1
    AlphaBetaNormal α β T ∧
      ((1 + α ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 ≤ T.modulus ^ 2 + (T†).modulus ^ 2 ∧
      ‖T.modulus ^ 2 + (T†).modulus ^ 2 + T ^ 2 + (T†) ^ 2‖ <
        ‖((1 + α ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 + T ^ 2 + (T†) ^ 2‖ := by
  intro T α β
  have hT_adj : T† = -Complex.I • 1 := by
    change (Complex.I • (1 : ℂ →L[ℂ] ℂ))† = _
    rw [← star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_I, star_one, neg_smul]
  have hT_mod2 : T.modulus ^ 2 = (1 : ℂ →L[ℂ] ℂ) := by
    rw [pow_two, ContinuousLinearMap.mul_def, T.modulus_comp_modulus, hT_adj]
    ext; simp [T]
  have hTs_mod2 : (T†).modulus ^ 2 = (1 : ℂ →L[ℂ] ℂ) := by
    rw [pow_two, ContinuousLinearMap.mul_def, (T†).modulus_comp_modulus, adjoint_adjoint, hT_adj]
    ext; simp [T]
  have hAB : AlphaBetaNormal α β T := by
    rw [alphaBetaNormal_iff]
    refine ⟨by dsimp [α]; norm_num, by dsimp [α]; norm_num, by dsimp [β]; norm_num, ?_, ?_⟩
    · rw [hT_mod2, hTs_mod2, ContinuousLinearMap.le_def]
      have hsub : (1 : ℂ →L[ℂ] ℂ) - ((α ^ 2 : ℝ) : ℂ) • 1 = ((1 - α ^ 2 : ℝ) : ℂ) • 1 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [hsub, ← nonneg_iff_isPositive]
      exact ofReal_smul_nonneg_clm (by dsimp [α]; norm_num)
        (nonneg_iff_isPositive.mpr (isPositive_one (𝕜 := ℂ) (E := ℂ)))
    · rw [hT_mod2, hTs_mod2]; dsimp [β]; simp
  have hloew : ((1 + α ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 ≤ T.modulus ^ 2 + (T†).modulus ^ 2 := by
    rw [hT_mod2, hTs_mod2, ContinuousLinearMap.le_def]
    have hdiff : (1 : ℂ →L[ℂ] ℂ) + 1 - ((1 + α ^ 2 : ℝ) : ℂ) • 1 =
        ((1 - α ^ 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
      ext; simp
    rw [hdiff, ← nonneg_iff_isPositive]
    exact ofReal_smul_nonneg_clm (by norm_num [α])
      (nonneg_iff_isPositive.mpr (isPositive_one (𝕜 := ℂ) (E := ℂ)))
  have hT2 : T ^ 2 = -(1 : ℂ →L[ℂ] ℂ) := by ext; simp [pow_two, T]
  have hTs2 : (T†) ^ 2 = -(1 : ℂ →L[ℂ] ℂ) := by ext; simp [pow_two, hT_adj]
  have hR_eq : T.modulus ^ 2 + (T†).modulus ^ 2 + T ^ 2 + (T†) ^ 2 = 0 := by
    rw [hT_mod2, hTs_mod2, hT2, hTs2]; abel
  have hL_eq : ((1 + α ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 + T ^ 2 + (T†) ^ 2 =
      (-(3 / 4 : ℂ)) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [hT_mod2, hT2, hTs2]; ext; simp [α]; norm_num
  have hnorm_L : ‖(-(3 / 4 : ℂ)) • (1 : ℂ →L[ℂ] ℂ)‖ = (3 / 4 : ℝ) := by
    rw [norm_smul, norm_one, mul_one]; norm_num
  rw [hR_eq, hL_eq, norm_zero, hnorm_L]
  exact ⟨hAB, hloew, by norm_num⟩

/-- General failure of `‖B + C‖ + ‖B - C‖ ≤ ‖A + C‖ + ‖A - C‖` (`main.tex:773-774`) for
`0 ≤ B ≤ A` and self-adjoint `C`: `B = diag(5, 5/4)`, `A = diag(5, 5)`, `C = diag(4, 4)`
satisfy `0 ≤ B ≤ A` and `IsSelfAdjoint C`, yet
`‖A + C‖ + ‖A - C‖ = 10 < 47/4 = ‖B + C‖ + ‖B - C‖`. -/
theorem not_sum_norm_add_sub_le_of_pos_le :
    let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.of
        ![![((5 : ℝ) : ℂ), 0], ![0, ((5 / 4 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap
    let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.of ![![((5 : ℝ) : ℂ), 0], ![0, ((5 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap
    let C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.of ![![((4 : ℝ) : ℂ), 0], ![0, ((4 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap
    0 ≤ B ∧ B ≤ A ∧ IsSelfAdjoint C ∧ ‖A + C‖ + ‖A - C‖ < ‖B + C‖ + ‖B - C‖ ∧
      ¬ ∀ (B' A' C' : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        0 ≤ B' → B' ≤ A' → IsSelfAdjoint C' →
          ‖B' + C'‖ + ‖B' - C'‖ ≤ ‖A' + C'‖ + ‖A' - C'‖ := by
  intro B A C
  have hB : 0 ≤ B := diag_fin_two_nonneg (by norm_num) (by norm_num)
  have hBA : B ≤ A := by
    rw [ContinuousLinearMap.le_def, toEuclideanCLM_sub]
    have hdiff : Matrix.of ![![((5 : ℝ) : ℂ), 0], ![0, ((5 : ℝ) : ℂ)]] -
        Matrix.of ![![((5 : ℝ) : ℂ), 0], ![0, ((5 / 4 : ℝ) : ℂ)]] =
        Matrix.of ![![((0 : ℝ) : ℂ), 0], ![0, ((15 / 4 : ℝ) : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    rw [hdiff, ← nonneg_iff_isPositive]
    exact diag_fin_two_nonneg le_rfl (by norm_num)
  have hC : IsSelfAdjoint C := by
    change C† = C
    rw [show C = _ from rfl, toEuclideanCLM_adjoint]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hACp : A + C = (Matrix.of
      ![![((9 : ℝ) : ℂ), 0], ![0, ((9 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap := by
    rw [toEuclideanCLM_add]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hACm : A - C = (Matrix.of
      ![![((1 : ℝ) : ℂ), 0], ![0, ((1 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap := by
    rw [toEuclideanCLM_sub]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hBCp : B + C = (Matrix.of ![![((9 : ℝ) : ℂ), 0],
      ![0, ((21 / 4 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap := by
    rw [toEuclideanCLM_add]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hBCm : B - C = (Matrix.of ![![((1 : ℝ) : ℂ), 0],
      ![0, ((-11 / 4 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap := by
    rw [toEuclideanCLM_sub]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hlt : ‖A + C‖ + ‖A - C‖ < ‖B + C‖ + ‖B - C‖ := by
    rw [hACp, hACm, hBCp, hBCm, opNorm_diag_fin_two, opNorm_diag_fin_two,
      opNorm_diag_fin_two, opNorm_diag_fin_two]
    norm_num
  exact ⟨hB, hBA, hC, hlt, fun h ↦ hlt.not_ge (h B A C hB hBA hC)⟩

/-- Failure of the full sum inequality at `main.tex:773-774` for a genuine `(α, β)`-normal
operator: for `T = [[0, 1], [2, 0]]`, `α = 1/2`, `β = 2`, `|T|^2 = diag(4, 1)`,
`|T^*|^2 = diag(1, 4)`, and `T^2 + (T^*)^2 = diag(4, 4)`, so
`‖(1 + α^2)|T|^2 + T^2 + (T^*)^2‖ + ‖(1 + α^2)|T|^2 - (T^2 + (T^*)^2)‖ = 47/4 > 10 =`
`‖|T|^2 + |T^*|^2 + T^2 + (T^*)^2‖ + ‖|T|^2 + |T^*|^2 - (T^2 + (T^*)^2)‖`. -/
theorem not_step_line774_norm_sum_le :
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.of ![![(0 : ℂ), 1], ![2, 0]]).toEuclideanLin.toContinuousLinearMap
    let α : ℝ := 2⁻¹
    let β : ℝ := 2
    AlphaBetaNormal α β T ∧
      ‖T.modulus ^ 2 + (T†).modulus ^ 2 + (T ^ 2 + (T†) ^ 2)‖ +
          ‖T.modulus ^ 2 + (T†).modulus ^ 2 - (T ^ 2 + (T†) ^ 2)‖ <
        ‖((1 + α ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 + (T ^ 2 + (T†) ^ 2)‖ +
          ‖((1 + α ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 - (T ^ 2 + (T†) ^ 2)‖ ∧
      ¬ ∀ (α' β' : ℝ) (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        AlphaBetaNormal α' β' S →
          ‖((1 + α' ^ 2 : ℝ) : ℂ) • S.modulus ^ 2 + (S ^ 2 + (S†) ^ 2)‖ +
            ‖((1 + α' ^ 2 : ℝ) : ℂ) • S.modulus ^ 2 - (S ^ 2 + (S†) ^ 2)‖ ≤
          ‖S.modulus ^ 2 + (S†).modulus ^ 2 + (S ^ 2 + (S†) ^ 2)‖ +
            ‖S.modulus ^ 2 + (S†).modulus ^ 2 - (S ^ 2 + (S†) ^ 2)‖ := by
  intro T α β
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![2, 0]]
  have hT_mod2 : T.modulus ^ 2 =
      (Matrix.of ![![(4 : ℂ), 0], ![0, 1]]).toEuclideanLin.toContinuousLinearMap := by
    rw [pow_two, ContinuousLinearMap.mul_def, T.modulus_comp_modulus]
    change (M.toEuclideanLin.toContinuousLinearMap)† ∘L M.toEuclideanLin.toContinuousLinearMap = _
    rw [toEuclideanCLM_adjoint, toEuclideanCLM_comp]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
  have hTs_mod2 : (T†).modulus ^ 2 =
      (Matrix.of ![![(1 : ℂ), 0], ![0, 4]]).toEuclideanLin.toContinuousLinearMap := by
    rw [pow_two, ContinuousLinearMap.mul_def, (T†).modulus_comp_modulus, adjoint_adjoint]
    change M.toEuclideanLin.toContinuousLinearMap ∘L (M.toEuclideanLin.toContinuousLinearMap)† = _
    rw [toEuclideanCLM_adjoint, toEuclideanCLM_comp]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
  have hlow : ((α ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 ≤ (T†).modulus ^ 2 := by
    rw [hT_mod2, hTs_mod2, toEuclideanCLM_smul, ContinuousLinearMap.le_def, toEuclideanCLM_sub]
    have hdiff : Matrix.of ![![(1 : ℂ), 0], ![0, 4]] -
        ((α ^ 2 : ℝ) : ℂ) • Matrix.of ![![(4 : ℂ), 0], ![0, 1]] =
        Matrix.of ![![((0 : ℝ) : ℂ), 0], ![0, ((15 / 4 : ℝ) : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [α] <;> norm_num
    rw [hdiff, ← nonneg_iff_isPositive]
    exact diag_fin_two_nonneg le_rfl (by norm_num)
  have hupp : (T†).modulus ^ 2 ≤ ((β ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 := by
    rw [hT_mod2, hTs_mod2, toEuclideanCLM_smul, ContinuousLinearMap.le_def, toEuclideanCLM_sub]
    have hdiff : ((β ^ 2 : ℝ) : ℂ) • Matrix.of ![![(4 : ℂ), 0], ![0, 1]] -
        Matrix.of ![![(1 : ℂ), 0], ![0, 4]] =
        Matrix.of ![![((15 : ℝ) : ℂ), 0], ![0, ((0 : ℝ) : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [β] <;> norm_num
    rw [hdiff, ← nonneg_iff_isPositive]
    exact diag_fin_two_nonneg (by norm_num) le_rfl
  have hAB : AlphaBetaNormal α β T := (alphaBetaNormal_iff _ _ _).mpr
    ⟨by dsimp [α]; norm_num, by dsimp [α]; norm_num, by dsimp [β]; norm_num, hlow, hupp⟩
  have hB : ((1 + α ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 = (Matrix.of
      ![![((5 : ℝ) : ℂ), 0], ![0, ((5 / 4 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap := by
    rw [hT_mod2, toEuclideanCLM_smul]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [α] <;> norm_num
  have hA : T.modulus ^ 2 + (T†).modulus ^ 2 = (Matrix.of
      ![![((5 : ℝ) : ℂ), 0], ![0, ((5 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap := by
    rw [hT_mod2, hTs_mod2, toEuclideanCLM_add]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hC : T ^ 2 + (T†) ^ 2 = (Matrix.of
      ![![((4 : ℝ) : ℂ), 0], ![0, ((4 : ℝ) : ℂ)]]).toEuclideanLin.toContinuousLinearMap := by
    rw [pow_two, pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    change M.toEuclideanLin.toContinuousLinearMap ∘L M.toEuclideanLin.toContinuousLinearMap +
        (M.toEuclideanLin.toContinuousLinearMap)† ∘L
          (M.toEuclideanLin.toContinuousLinearMap)† = _
    rw [toEuclideanCLM_adjoint, toEuclideanCLM_comp, toEuclideanCLM_comp, toEuclideanCLM_add]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hlt := not_sum_norm_add_sub_le_of_pos_le.2.2.2.1
  rw [← hB, ← hA, ← hC] at hlt
  exact ⟨hAB, hlt, fun h ↦ hlt.not_ge (h α β T hAB)⟩

end NumericalRadiusStepCounterexamples

end Papers.arxiv_2212_06382

end
