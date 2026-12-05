module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v1), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2209_10575.KktInvertibility
public import Papers.arxiv_2209_10575.LikelihoodDerivatives
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.RelaxationExistence
public import Papers.arxiv_2209_10575.WeakConvexity

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# KKT Jacobian Regularization, Positive-μ Simplification, and Sensitivity Norm Bounds

Specialization of the primal-dual KKT Jacobian and Schur-complement inverse to the regularized LME
subproblem, positive-$\mu$ congruence simplification and Loewner sandwich
$0 \prec M \preceq H^{-1}$, repaired $\ell^2$ operator-norm bound (`\eqref{eq:grad S bound}`) with
an explicit counterexample to the unadjusted $1 + \|H_1^{-1} R\|^2$ factor, strong and unadjusted
`\eqref{eq:S lip bd 1}` bounds, and the stacked-data residual bound `\eqref{eq:S lip bd 2}`
(Aravkin, Burke, Sholokhov, and Zheng, `arXiv:2209.10575v1`, under standard Lean axioms).

## Main declarations

- **LME KKT Jacobian**: `lmeRegHessian`, `lmeRegHessian_def`, `lmeRegHessian_fromBlocks`,
  `posDef_lmeRegHessian`, `schurComplement_lmeRegHessian_posDef_and_lower_bound`,
  `fderivKktSystemMap_lme`, `contDiffAt_kktSystemMap_lme`,
  `fderivKktSystemMapLeft_lme_eq_jacobian`, `isUnit_jacobianKktSystemMap_lme_iff`,
  `inv_jacobianKktSystemMap_lme_eq`.
- **Positive-$\mu$ block simplification**: `toBlocks₁₁_kktSystemInverseMatrix_pos_eq`,
  `toBlocks₁₁_kktSystemInverseMatrix_congr_eq`, `schurBlock_pos_of_pos`,
  `toBlocks₁₁_kktSystemInverseMatrix_posDef_and_le`.
- **Operator-norm bounds and counterexample**:
  `norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_repaired`,
  `not_norm_smul_toBlocks₁₁_le_one_add_sq`,
  `norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_inv_sub`,
  `norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_lip_bd1`,
  `stackedX`, `stackedZ`, `norm_inv_H1_mul_hessGammaBeta_le`.
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped Topology ComplexOrder Matrix.Norms.L2Operator RealInnerProductSpace

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### LME Regularized Hessian and Section 5.4 KKT Jacobian -/

section LmeKktJacobian

/-- Regularized block Hessian $H(\beta, \gamma) = \nabla^2 \mathcal{L}(\beta, \gamma) + \eta I$
for the LME inner subproblem. -/
noncomputable def lmeRegHessian {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η : ℝ) (β : Euc p) (γ : Euc q) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  hessLmeDiagNegLogLik n X Z Y Λ β γ + η • 1

/-- Definitional unfolding of `lmeRegHessian`. -/
theorem lmeRegHessian_def {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η : ℝ) (β : Euc p) (γ : Euc q) :
    lmeRegHessian n X Z Y Λ η β γ = hessLmeDiagNegLogLik n X Z Y Λ β γ + η • 1 := by rfl

/-- Partitioned block form of `lmeRegHessian`. -/
theorem lmeRegHessian_fromBlocks {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η : ℝ) (β : Euc p) (γ : Euc q) :
    lmeRegHessian n X Z Y Λ η β γ =
      Matrix.fromBlocks (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)
        (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ) (hessBetaGammaLmeNegLogLik n X Z Y Λ β γ)
        (hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1) := by
  rw [lmeRegHessian_def, hessLmeDiagNegLogLik_def]
  ext (_ | i) (_ | j) <;> simp [Matrix.one_apply]

/-- Positive definiteness of `lmeRegHessian` on `nonnegCone p q` when `weakConvexityBarEta < η`. -/
theorem posDef_lmeRegHessian {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ : Euc q} (hγ : (β, γ) ∈ nonnegCone p q)
    {η : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) :
    (lmeRegHessian n X Z Y Λ η β γ).PosDef := by
  rw [lmeRegHessian_def]
  exact (posDef_hessLmeDiagNegLogLik_add_eta n X Z Y Λ hΛ hγ hη).1

/-- Schur complement $H_2 - R^T H_1^{-1} R$ of `lmeRegHessian` is positive definite and bounded
below by $(\eta - \bar\eta) I_q$ on `nonnegCone p q`, without assuming `X` has full column rank. -/
theorem schurComplement_lmeRegHessian_posDef_and_lower_bound {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ : Euc q} (hγ : (β, γ) ∈ nonnegCone p q)
    {η : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) :
    let H₁ := hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1
    let R := hessGammaBetaLmeNegLogLik n X Z Y Λ β γ
    let H₂ := hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1
    (H₂ - Rᵀ * H₁⁻¹ * R).PosDef ∧
      ((H₂ - Rᵀ * H₁⁻¹ * R) - (η - weakConvexityBarEta n Z Λ
        (fun i ↦ (hΛ i).isHermitian)) • (1 : Matrix (Fin q) (Fin q) ℝ)).PosSemidef := by
  intro H₁ R H₂
  have hH_pd : (Matrix.fromBlocks H₁ R Rᵀ H₂).PosDef := by
    have hR : Rᵀ = hessBetaGammaLmeNegLogLik n X Z Y Λ β γ :=
      transpose_hessGammaBetaLmeNegLogLik n X Z Y Λ β γ
    rw [hR, ← lmeRegHessian_fromBlocks]
    exact posDef_lmeRegHessian n X Z Y Λ hΛ hγ hη
  have hS_pd : (H₂ - Rᵀ * H₁⁻¹ * R).PosDef := posDef_schurComplement_of_posDef hH_pd
  have hH₁_pd : H₁.PosDef := hH_pd.submatrix Sum.inl_injective
  have hH₁_mul_inv : H₁ * H₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H₁ (isUnit_iff_ne_zero.mpr hH₁_pd.det_pos.ne')
  have hdiff_herm : ((H₂ - Rᵀ * H₁⁻¹ * R) - (η - weakConvexityBarEta n Z Λ
      (fun i ↦ (hΛ i).isHermitian)) • (1 : Matrix (Fin q) (Fin q) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
      hS_pd.isHermitian.isSymm.eq, Matrix.transpose_smul, Matrix.transpose_one]
  refine ⟨hS_pd, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hdiff_herm fun v ↦ ?_⟩
  let u : Fin p → ℝ := -(H₁⁻¹ *ᵥ (R *ᵥ v))
  let w : Fin p ⊕ Fin q → ℝ := Sum.elim u v
  have hlow := mul_dotProduct_le_hessLmeDiagNegLogLik_add_eta n X Z Y Λ hΛ hγ (η := η) w
  have hHw : (hessLmeDiagNegLogLik n X Z Y Λ β γ + η • 1) *ᵥ w =
      Sum.elim (0 : Fin p → ℝ) ((H₂ - Rᵀ * H₁⁻¹ * R) *ᵥ v) := by
    rw [← lmeRegHessian_def, lmeRegHessian_fromBlocks, ← transpose_hessGammaBetaLmeNegLogLik]
    change Matrix.fromBlocks H₁ R Rᵀ H₂ *ᵥ Sum.elim u v = _
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have htop : H₁ *ᵥ u + R *ᵥ v = 0 := by
      dsimp only [u]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hH₁_mul_inv, Matrix.one_mulVec]
      exact neg_add_cancel _
    have hbot : Rᵀ *ᵥ u + H₂ *ᵥ v = (H₂ - Rᵀ * H₁⁻¹ * R) *ᵥ v := by
      dsimp only [u]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      abel
    rw [htop, hbot]
  have hquad : dotProduct w ((hessLmeDiagNegLogLik n X Z Y Λ β γ + η • 1) *ᵥ w) =
      dotProduct v ((H₂ - Rᵀ * H₁⁻¹ * R) *ᵥ v) := by
    rw [hHw]; simp [w, dotProduct, Fintype.sum_sum_type]
  have hnorm_le : dotProduct v v ≤ dotProduct w w := by
    have hdot_w : dotProduct w w = dotProduct u u + dotProduct v v := by
      simp [w, dotProduct, Fintype.sum_sum_type]
    have huu : 0 ≤ dotProduct u u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith
  have hbar_le : (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) * dotProduct v v ≤
      dotProduct v ((H₂ - Rᵀ * H₁⁻¹ * R) *ᵥ v) := by
    have hη_nn : 0 ≤ η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) :=
      (sub_pos.mpr hη).le
    calc (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) * dotProduct v v
        ≤ (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) * dotProduct w w :=
          mul_le_mul_of_nonneg_left hnorm_le hη_nn
      _ ≤ dotProduct w ((hessLmeDiagNegLogLik n X Z Y Λ β γ + η • 1) *ᵥ w) := hlow
      _ = dotProduct v ((H₂ - Rᵀ * H₁⁻¹ * R) *ᵥ v) := hquad
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  exact sub_nonneg.mpr hbar_le

/-- Strict joint Fréchet differentiability of the LME KKT residual map at any point whose
primal coordinates lie in `lmePosDefDomain n Z Λ`. -/
theorem fderivKktSystemMap_lme {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η μ : ℝ) {z₀ : Euc p × Euc q × Euc q} (w₀ : Euc p × Euc q)
    (hw₀ : (z₀.1, z₀.2.1) ∈ lmePosDefDomain n Z Λ) :
    let D : (Euc p × Euc q) →L[ℝ] (Euc p × Euc q) :=
      EuclideanSpace.sumEquivProd.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (hessLmeDiagNegLogLik n X Z Y Λ z₀.1 z₀.2.1)).comp
          EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap)
    let dgBeta := (ContinuousLinearMap.fst ℝ (Euc p) (Euc q)).comp D
    let dgGamma := (ContinuousLinearMap.snd ℝ (Euc p) (Euc q)).comp D
    HasStrictFDerivAt
      (fun u : (Euc p × Euc q × Euc q) × (Euc p × Euc q) ↦
        kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
          (gradGammaLmeNegLogLik n X Z Y Λ) η μ u.1 u.2)
      (fderivKktSystemMap dgBeta dgGamma η z₀) (z₀, w₀) := by
  intro D dgBeta dgGamma
  have hc1 : ContDiffAt ℝ 1 (fun x : Euc p × Euc q ↦ gradLmeDiagNegLogLik n X Z Y Λ x.1 x.2)
      (z₀.1, z₀.2.1) :=
    (contDiffOn_gradLmeDiagNegLogLik (r := 1) n X Z Y Λ).contDiffAt
      ((isOpen_lmePosDefDomain n Z Λ).mem_nhds hw₀)
  have hf' := hasFDerivAt_gradLmeDiagNegLogLik n X Z Y Λ hw₀
  have hstrict := hc1.hasStrictFDerivAt hf' one_ne_zero
  have hfst : (fun x : Euc p × Euc q ↦ gradBetaLmeNegLogLik n X Z Y Λ x.1 x.2) =
      fun x ↦ (gradLmeDiagNegLogLik n X Z Y Λ x.1 x.2).1 :=
    funext fun x ↦ (gradLmeDiagNegLogLik_fst n X Z Y Λ x.1 x.2).symm
  have hsnd : (fun x : Euc p × Euc q ↦ gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2) =
      fun x ↦ (gradLmeDiagNegLogLik n X Z Y Λ x.1 x.2).2 :=
    funext fun x ↦ (gradLmeDiagNegLogLik_snd n X Z Y Λ x.1 x.2).symm
  exact hasStrictFDerivAt_kktSystemMap η μ w₀
    (by rw [hfst]; exact hstrict.fst) (by rw [hsnd]; exact hstrict.snd)

/-- Smoothness (`ContDiffAt ℝ r` for every `r : WithTop ℕ∞`) of the LME KKT residual map at
any point whose primal coordinates lie in `lmePosDefDomain n Z Λ`. -/
theorem contDiffAt_kktSystemMap_lme {r : WithTop ℕ∞} {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η μ : ℝ) {z₀ : Euc p × Euc q × Euc q} (w₀ : Euc p × Euc q)
    (hw₀ : (z₀.1, z₀.2.1) ∈ lmePosDefDomain n Z Λ) :
    ContDiffAt ℝ r
      (fun u : (Euc p × Euc q × Euc q) × (Euc p × Euc q) ↦
        kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
          (gradGammaLmeNegLogLik n X Z Y Λ) η μ u.1 u.2)
      (z₀, w₀) := by
  have hc : ContDiffAt ℝ r (fun x : Euc p × Euc q ↦ gradLmeDiagNegLogLik n X Z Y Λ x.1 x.2)
      (z₀.1, z₀.2.1) :=
    (contDiffOn_gradLmeDiagNegLogLik (r := r) n X Z Y Λ).contDiffAt
      ((isOpen_lmePosDefDomain n Z Λ).mem_nhds hw₀)
  have hfst : (fun x : Euc p × Euc q ↦ gradBetaLmeNegLogLik n X Z Y Λ x.1 x.2) =
      fun x ↦ (gradLmeDiagNegLogLik n X Z Y Λ x.1 x.2).1 :=
    funext fun x ↦ (gradLmeDiagNegLogLik_fst n X Z Y Λ x.1 x.2).symm
  have hsnd : (fun x : Euc p × Euc q ↦ gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2) =
      fun x ↦ (gradLmeDiagNegLogLik n X Z Y Λ x.1 x.2).2 :=
    funext fun x ↦ (gradLmeDiagNegLogLik_snd n X Z Y Λ x.1 x.2).symm
  exact contDiffAt_kktSystemMap η μ w₀ (hfst ▸ hc.fst) (hsnd ▸ hc.snd)

/-- Equivalence between the LME partial Fréchet derivative `fderivKktSystemMapLeft` and
multiplication by `jacobianKktSystemMap (lmeRegHessian ...)`. -/
theorem fderivKktSystemMapLeft_lme_eq_jacobian {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (η : ℝ) (z₀ dz : Euc p × Euc q × Euc q) :
    let D : (Euc p × Euc q) →L[ℝ] (Euc p × Euc q) :=
      EuclideanSpace.sumEquivProd.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (hessLmeDiagNegLogLik n X Z Y Λ z₀.1 z₀.2.1)).comp
          EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap)
    let dgBeta := (ContinuousLinearMap.fst ℝ (Euc p) (Euc q)).comp D
    let dgGamma := (ContinuousLinearMap.snd ℝ (Euc p) (Euc q)).comp D
    kktTripleEquiv p q (fderivKktSystemMapLeft dgBeta dgGamma η z₀ dz) =
      Matrix.toEuclideanLin
        (jacobianKktSystemMap (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1) z₀.2.1 z₀.2.2)
        (kktTripleEquiv p q dz) := by
  intro D dgBeta dgGamma
  let Hββ := hessBetaBetaLmeNegLogLik n X Z Λ z₀.2.1
  let R := hessGammaBetaLmeNegLogLik n X Z Y Λ z₀.1 z₀.2.1
  let Hγγ := hessGammaGammaLmeNegLogLik n X Z Y Λ z₀.1 z₀.2.1
  have hD : ∀ x : Euc p × Euc q, D x =
      (Matrix.toEuclideanLin Hββ x.1 + Matrix.toEuclideanLin R x.2,
       Matrix.toEuclideanLin Rᵀ x.1 + Matrix.toEuclideanLin Hγγ x.2) := fun x ↦ by
    have hmul : hessLmeDiagNegLogLik n X Z Y Λ z₀.1 z₀.2.1 *ᵥ
        (EuclideanSpace.sumEquivProd.symm x).ofLp =
        Sum.elim (Hββ *ᵥ x.1.ofLp + R *ᵥ x.2.ofLp) (Rᵀ *ᵥ x.1.ofLp + Hγγ *ᵥ x.2.ofLp) := by
      rw [hessLmeDiagNegLogLik_def, ← transpose_hessGammaBetaLmeNegLogLik]
      change Matrix.fromBlocks Hββ R Rᵀ Hγγ *ᵥ Sum.elim x.1.ofLp x.2.ofLp = _
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun j ↦ ?_)
    · change (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLmeDiagNegLogLik n X Z Y Λ z₀.1 z₀.2.1)
          (EuclideanSpace.sumEquivProd.symm x)).ofLp (Sum.inl i) = _
      rw [Matrix.ofLp_toEuclideanCLM, hmul]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    · change (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLmeDiagNegLogLik n X Z Y Λ z₀.1 z₀.2.1)
          (EuclideanSpace.sumEquivProd.symm x)).ofLp (Sum.inr j) = _
      rw [Matrix.ofLp_toEuclideanCLM, hmul]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h1 := fderivKktSystemMapLeft_eq_jacobian Hββ R Hγγ η z₀ dz (dgBeta := dgBeta)
    (dgGamma := dgGamma)
    (fun x ↦ by simpa [dgBeta] using congrArg Prod.fst (hD x))
    (fun x ↦ by simpa [dgGamma] using congrArg Prod.snd (hD x))
  have hreg : lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1 =
      Matrix.fromBlocks (Hββ + η • 1) R Rᵀ (Hγγ + η • 1) := by
    rw [lmeRegHessian_fromBlocks, transpose_hessGammaBetaLmeNegLogLik]
  rwa [hreg]

/-- Invertibility of the LME KKT Jacobian `jacobianKktSystemMap (lmeRegHessian ...)` holds if and
only if strict complementary slackness holds. -/
theorem isUnit_jacobianKktSystemMap_lme_iff {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ v : Euc q} (hγ : (β, γ) ∈ nonnegCone p q)
    (hv : ∀ i, 0 ≤ v i) {η : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) :
    IsUnit (jacobianKktSystemMap (lmeRegHessian n X Z Y Λ η β γ) γ v) ↔
      StrictComplementarySlackness γ v :=
  isUnit_jacobianKktSystemMap_iff (posDef_lmeRegHessian n X Z Y Λ hΛ hγ hη) hγ hv

/-- Explicit Schur-complement block inverse of `jacobianKktSystemMap (lmeRegHessian ...)` under
strict complementary slackness. -/
theorem inv_jacobianKktSystemMap_lme_eq {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ v : Euc q} (hγ : (β, γ) ∈ nonnegCone p q)
    (hv : ∀ i, 0 ≤ v i) {η : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hscs : StrictComplementarySlackness γ v) :
    (jacobianKktSystemMap (lmeRegHessian n X Z Y Λ η β γ) γ v)⁻¹ =
      kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η β γ) γ v :=
  inv_jacobianKktSystemMap_eq (posDef_lmeRegHessian n X Z Y Λ hΛ hγ hη) hγ hv hscs

end LmeKktJacobian

/-! ### Positive-μ Block Algebraic Simplification and Schur-Complement Positivity -/

section PositiveMuSimplification

private lemma posDef_smul_diagonal_sq {q : ℕ} {μ : ℝ} (hμ : 0 < μ) {γ : Fin q → ℝ}
    (hγ : ∀ i, 0 < γ i) : (μ⁻¹ • Matrix.diagonal γ ^ 2).PosDef := by
  have heq : μ⁻¹ • Matrix.diagonal γ ^ 2 = Matrix.diagonal fun i ↦ μ⁻¹ * (γ i) ^ 2 := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, sq]
  rw [heq]
  exact Matrix.PosDef.diagonal fun i ↦ mul_pos (inv_pos.mpr hμ) (sq_pos_of_pos (hγ i))

private lemma posDef_fromBlocks_diag {p q : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    {D : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      hA.isHermitian.isSymm.eq, hD.isHermitian.isSymm.eq]
    simp only [Matrix.transpose_zero]
  · rw [star_trivial, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    have hdot : dotProduct v (Sum.elim (A *ᵥ (v ∘ Sum.inl)) (D *ᵥ (v ∘ Sum.inr))) =
        dotProduct (v ∘ Sum.inl) (A *ᵥ (v ∘ Sum.inl)) +
          dotProduct (v ∘ Sum.inr) (D *ᵥ (v ∘ Sum.inr)) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    have h1 : 0 ≤ dotProduct (v ∘ Sum.inl) (A *ᵥ (v ∘ Sum.inl)) := by
      simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    have h2 : 0 ≤ dotProduct (v ∘ Sum.inr) (D *ᵥ (v ∘ Sum.inr)) := by
      simpa [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    rcases Function.ne_iff.mp hv with ⟨(i | j), hij⟩
    · have hl : (v ∘ Sum.inl) ≠ 0 := fun h0 ↦ hij (congrFun h0 i)
      exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hA.dotProduct_mulVec_pos hl) h2
    · have hr : (v ∘ Sum.inr) ≠ 0 := fun h0 ↦ hij (congrFun h0 j)
      exact add_pos_of_nonneg_of_pos h1 (by simpa [star_trivial] using hD.dotProduct_mulVec_pos hr)

/-- Positive definiteness of the middle Schur-complement block
$\hat H_2 - \hat H_2 (\mu^{-1} D(\gamma)^2 + \hat H_2)^{-1} \hat H_2$ and of the subtracted term
$\hat H_2 (\mu^{-1} D(\gamma)^2 + \hat H_2)^{-1} \hat H_2$ for $\mu > 0$ and $\gamma > 0$,
via the Woodbury inverse $(\hat H_2^{-1} + \mu D(\gamma)^{-2})^{-1}$. -/
theorem schurBlock_pos_of_pos {q : ℕ} {Hhat₂ : Matrix (Fin q) (Fin q) ℝ}
    (hHhat₂ : Hhat₂.PosDef) {μ : ℝ} (hμ : 0 < μ) {γ : Fin q → ℝ} (hγ : ∀ i, 0 < γ i) :
    let Dγ := Matrix.diagonal γ
    (Hhat₂ - Hhat₂ * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ * Hhat₂).PosDef ∧
      (Hhat₂ * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ * Hhat₂).PosDef := by
  intro Dγ
  set P : Matrix (Fin q) (Fin q) ℝ := μ⁻¹ • Dγ ^ 2
  have hP_pd : P.PosDef := posDef_smul_diagonal_sq hμ hγ
  have hPH_pd : (P + Hhat₂).PosDef := hP_pd.add hHhat₂
  have hH_unit : IsUnit Hhat₂ := hHhat₂.isUnit
  have hP_unit : IsUnit P := hP_pd.isUnit
  have hPH_unit : IsUnit (P + Hhat₂) := hPH_pd.isUnit
  have hH_inj : Function.Injective Hhat₂.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hH_unit
  have hK_pd : (Hhat₂ * (P + Hhat₂)⁻¹ * Hhat₂).PosDef := by
    have heq : Hhat₂ * (P + Hhat₂)⁻¹ * Hhat₂ = Hhat₂ᴴ * (P + Hhat₂)⁻¹ * Hhat₂ := by
      rw [hHhat₂.isHermitian.eq]
    rw [heq]
    exact hPH_pd.inv.conjTranspose_mul_mul_same hH_inj
  have hWoodbury : (Hhat₂⁻¹ + P⁻¹)⁻¹ = Hhat₂ - Hhat₂ * (P + Hhat₂)⁻¹ * Hhat₂ := by
    refine Matrix.inv_eq_right_inv ?_
    have hHinv : Hhat₂⁻¹ * Hhat₂ = 1 :=
      Matrix.nonsing_inv_mul Hhat₂ (Matrix.isUnit_iff_isUnit_det _ |>.mp hH_unit)
    have hPinv : P⁻¹ * P = 1 :=
      Matrix.nonsing_inv_mul P (Matrix.isUnit_iff_isUnit_det _ |>.mp hP_unit)
    have hPHinv : (P + Hhat₂) * (P + Hhat₂)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (P + Hhat₂) (Matrix.isUnit_iff_isUnit_det _ |>.mp hPH_unit)
    have hleft : (Hhat₂⁻¹ + P⁻¹) * Hhat₂ = P⁻¹ * (P + Hhat₂) := by
      rw [Matrix.add_mul, hHinv, Matrix.mul_add, hPinv]
    calc (Hhat₂⁻¹ + P⁻¹) * (Hhat₂ - Hhat₂ * (P + Hhat₂)⁻¹ * Hhat₂)
        = (Hhat₂⁻¹ + P⁻¹) * Hhat₂ -
            ((Hhat₂⁻¹ + P⁻¹) * Hhat₂) * (P + Hhat₂)⁻¹ * Hhat₂ := by
          rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (1 + P⁻¹ * Hhat₂) - (P⁻¹ * (P + Hhat₂)) * (P + Hhat₂)⁻¹ * Hhat₂ := by
          rw [hleft, Matrix.mul_add, hPinv]
      _ = (1 + P⁻¹ * Hhat₂) - P⁻¹ * ((P + Hhat₂) * (P + Hhat₂)⁻¹) * Hhat₂ := by
          simp only [Matrix.mul_assoc]
      _ = (1 + P⁻¹ * Hhat₂) - P⁻¹ * Hhat₂ := by rw [hPHinv, Matrix.mul_one]
      _ = 1 := by abel
  have hB_pd : (Hhat₂ - Hhat₂ * (P + Hhat₂)⁻¹ * Hhat₂).PosDef := by
    rw [← hWoodbury]
    exact (hHhat₂.inv.add hP_pd.inv).inv
  exact ⟨hB_pd, hK_pd⟩

/-- Positive-$\mu$ algebraic simplification of the top-left $(p+q)\times(p+q)$ block of
`kktSystemInverseMatrix`. -/
theorem toBlocks₁₁_kktSystemInverseMatrix_pos_eq {p q : ℕ}
    {H₁ : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin p) (Fin q) ℝ}
    {H₂ : Matrix (Fin q) (Fin q) ℝ} (hH : (Matrix.fromBlocks H₁ R Rᵀ H₂).PosDef)
    {μ : ℝ} (hμ : 0 < μ) {γ v : Fin q → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, v i = μ / γ i) :
    let H := Matrix.fromBlocks H₁ R Rᵀ H₂
    let Hhat₂ := (H₂ - Rᵀ * H₁⁻¹ * R)⁻¹
    let Dγ := Matrix.diagonal γ
    (kktSystemInverseMatrix H γ v).toBlocks₁₁ =
      H⁻¹ - Matrix.fromRows (-(H₁⁻¹ * R)) 1 * Hhat₂ * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ * Hhat₂ *
        Matrix.fromCols (-(Rᵀ * H₁⁻¹)) 1 := by
  intro H Hhat₂ Dγ
  set Dv := Matrix.diagonal v
  have hS_pd : (H₂ - Rᵀ * H₁⁻¹ * R).PosDef := posDef_schurComplement_of_posDef hH
  have hHhat₂_pd : Hhat₂.PosDef := hS_pd.inv
  have hH₁_pd : H₁.PosDef := hH.submatrix Sum.inl_injective
  have hH₁_symm : (H₁⁻¹)ᵀ = H₁⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hH₁_pd.isHermitian.isSymm.eq]
  have hHhat₂_symm : Hhat₂ᵀ = Hhat₂ := hHhat₂_pd.isHermitian.isSymm.eq
  have hHinv := inv_fromBlocks_posDef_eq hH
  have h12 : (H⁻¹).toBlocks₁₂ = -(H₁⁻¹ * R) * Hhat₂ := by
    rw [hHinv, Matrix.toBlocks_fromBlocks₁₂]; simp [Hhat₂, Matrix.mul_assoc]
  have h22 : (H⁻¹).toBlocks₂₂ = Hhat₂ := by
    rw [hHinv, Matrix.toBlocks_fromBlocks₂₂]
  have hcol : Matrix.fromRows (H⁻¹).toBlocks₁₂ (H⁻¹).toBlocks₂₂ =
      Matrix.fromRows (-(H₁⁻¹ * R)) 1 * Hhat₂ := by
    rw [h12, h22, Matrix.fromRows_mul, Matrix.one_mul]
  have hrow : Matrix.fromCols (H⁻¹).toBlocks₁₂ᵀ (H⁻¹).toBlocks₂₂ =
      Hhat₂ * Matrix.fromCols (-(Rᵀ * H₁⁻¹)) 1 := by
    have ht : (H⁻¹).toBlocks₁₂ᵀ = Hhat₂ * (-(Rᵀ * H₁⁻¹)) := by
      rw [h12, Matrix.transpose_mul, hHhat₂_symm, Matrix.transpose_neg, Matrix.transpose_mul,
        hH₁_symm, Matrix.mul_neg]
    rw [ht, h22, Matrix.mul_fromCols, Matrix.mul_one]
  have hDv_mul : Dv * (μ⁻¹ • Dγ ^ 2 + Hhat₂) = Dγ + Dv * Hhat₂ := by
    have hDv_γ : Dv * (μ⁻¹ • Dγ) = 1 := by
      rw [Matrix.mul_smul, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [hv i, hμ.ne', (hγ i).ne']
      · simp [hij]
    rw [Matrix.mul_add, sq, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul,
      ← Matrix.mul_smul, hDv_γ, Matrix.one_mul]
  have hPH_pd : (μ⁻¹ • Dγ ^ 2 + Hhat₂).PosDef :=
    (posDef_smul_diagonal_sq hμ hγ).add hHhat₂_pd
  have hDv_pd : Dv.PosDef := Matrix.PosDef.diagonal fun i ↦ hv i ▸ div_pos hμ (hγ i)
  have hSinv_unit : IsUnit (Dγ + Dv * Hhat₂) := by
    rw [← hDv_mul]
    exact hDv_pd.isUnit.mul hPH_pd.isUnit
  have hSinv_eq : (Dγ + Dv * Hhat₂)⁻¹ * Dv = (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ := by
    have h1 : (Dγ + Dv * Hhat₂) * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ = Dv := by
      rw [← hDv_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr hPH_pd.det_pos.ne'), Matrix.mul_one]
    calc (Dγ + Dv * Hhat₂)⁻¹ * Dv
        = (Dγ + Dv * Hhat₂)⁻¹ * ((Dγ + Dv * Hhat₂) * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹) := by rw [h1]
      _ = ((Dγ + Dv * Hhat₂)⁻¹ * (Dγ + Dv * Hhat₂)) * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ := by
          rw [Matrix.mul_assoc]
      _ = (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hSinv_unit),
            Matrix.one_mul]
  have hM_def : (kktSystemInverseMatrix H γ v).toBlocks₁₁ =
      H⁻¹ - Matrix.fromRows (H⁻¹).toBlocks₁₂ (H⁻¹).toBlocks₂₂ *
        (Matrix.diagonal γ + Matrix.diagonal v * (H⁻¹).toBlocks₂₂)⁻¹ * Matrix.diagonal v *
        Matrix.fromCols (H⁻¹).toBlocks₁₂ᵀ (H⁻¹).toBlocks₂₂ := by
    rw [kktSystemInverseMatrix_def]
    exact Matrix.toBlocks_fromBlocks₁₁ _ _ _ _
  rw [hM_def, hcol, hrow, h22]
  change H⁻¹ - (Matrix.fromRows (-(H₁⁻¹ * R)) 1 * Hhat₂) * (Dγ + Dv * Hhat₂)⁻¹ * Dv *
      (Hhat₂ * Matrix.fromCols (-(Rᵀ * H₁⁻¹)) 1) = _
  calc H⁻¹ - (Matrix.fromRows (-(H₁⁻¹ * R)) 1 * Hhat₂) * (Dγ + Dv * Hhat₂)⁻¹ * Dv *
        (Hhat₂ * Matrix.fromCols (-(Rᵀ * H₁⁻¹)) 1)
      = H⁻¹ - Matrix.fromRows (-(H₁⁻¹ * R)) 1 * Hhat₂ *
          ((Dγ + Dv * Hhat₂)⁻¹ * Dv) * Hhat₂ * Matrix.fromCols (-(Rᵀ * H₁⁻¹)) 1 := by
        simp only [Matrix.mul_assoc]
    _ = H⁻¹ - Matrix.fromRows (-(H₁⁻¹ * R)) 1 * Hhat₂ * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ *
          Hhat₂ * Matrix.fromCols (-(Rᵀ * H₁⁻¹)) 1 := by
        rw [hSinv_eq]

/-- Congruence factorization of the top-left $(p+q)\times(p+q)$ block of
`kktSystemInverseMatrix` for $\mu > 0$ and $\gamma > 0$. -/
theorem toBlocks₁₁_kktSystemInverseMatrix_congr_eq {p q : ℕ}
    {H₁ : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin p) (Fin q) ℝ}
    {H₂ : Matrix (Fin q) (Fin q) ℝ} (hH : (Matrix.fromBlocks H₁ R Rᵀ H₂).PosDef)
    {μ : ℝ} (hμ : 0 < μ) {γ v : Fin q → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, v i = μ / γ i) :
    let H := Matrix.fromBlocks H₁ R Rᵀ H₂
    let Hhat₂ := (H₂ - Rᵀ * H₁⁻¹ * R)⁻¹
    let Dγ := Matrix.diagonal γ
    (kktSystemInverseMatrix H γ v).toBlocks₁₁ =
      Matrix.fromBlocks 1 (-(H₁⁻¹ * R)) 0 1 *
        Matrix.fromBlocks H₁⁻¹ 0 0 (Hhat₂ - Hhat₂ * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ * Hhat₂) *
        Matrix.fromBlocks 1 0 (-(Rᵀ * H₁⁻¹)) 1 := by
  intro H Hhat₂ Dγ
  set A := H₁⁻¹ * R
  set K := Hhat₂ * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ * Hhat₂
  have hHinv_congr : H⁻¹ = Matrix.fromBlocks 1 (-A) 0 1 * Matrix.fromBlocks H₁⁻¹ 0 0 Hhat₂ *
      Matrix.fromBlocks 1 0 (-(Rᵀ * H₁⁻¹)) 1 := by
    rw [inv_fromBlocks_posDef_eq hH]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Hhat₂, A,
      Matrix.mul_assoc]
  have hsub_congr : Matrix.fromRows (-A) (1 : Matrix (Fin q) (Fin q) ℝ) *
      Hhat₂ * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ * Hhat₂ *
      Matrix.fromCols (-(Rᵀ * H₁⁻¹)) (1 : Matrix (Fin q) (Fin q) ℝ) =
      Matrix.fromBlocks 1 (-A) 0 1 * Matrix.fromBlocks 0 0 0 K *
        Matrix.fromBlocks 1 0 (-(Rᵀ * H₁⁻¹)) 1 := by
    have hL : Matrix.fromRows (-A) (1 : Matrix (Fin q) (Fin q) ℝ) =
        Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) (-A) 0 1 *
          Matrix.fromRows (0 : Matrix (Fin p) (Fin q) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) := by
      ext (i | j) k <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hR' : Matrix.fromCols (-(Rᵀ * H₁⁻¹)) (1 : Matrix (Fin q) (Fin q) ℝ) =
        Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) *
          Matrix.fromBlocks 1 0 (-(Rᵀ * H₁⁻¹)) (1 : Matrix (Fin q) (Fin q) ℝ) := by
      ext k (i | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hMid : Matrix.fromRows (0 : Matrix (Fin p) (Fin q) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) *
        K * Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) =
        Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0 K := by
      ext (i | j) (k | l) <;> simp [Matrix.mul_apply, Matrix.one_apply]
    calc Matrix.fromRows (-A) (1 : Matrix (Fin q) (Fin q) ℝ) * Hhat₂ *
          (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ * Hhat₂ *
          Matrix.fromCols (-(Rᵀ * H₁⁻¹)) (1 : Matrix (Fin q) (Fin q) ℝ)
        = Matrix.fromRows (-A) (1 : Matrix (Fin q) (Fin q) ℝ) * K *
            Matrix.fromCols (-(Rᵀ * H₁⁻¹)) (1 : Matrix (Fin q) (Fin q) ℝ) := by
          simp only [K, Matrix.mul_assoc]
      _ = (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) (-A) 0 1 *
            Matrix.fromRows (0 : Matrix (Fin p) (Fin q) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ)) * K *
            (Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) *
              Matrix.fromBlocks 1 0 (-(Rᵀ * H₁⁻¹)) (1 : Matrix (Fin q) (Fin q) ℝ)) := by
          rw [hL, hR']
      _ = Matrix.fromBlocks 1 (-A) 0 1 *
            (Matrix.fromRows (0 : Matrix (Fin p) (Fin q) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ) * K *
              Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (1 : Matrix (Fin q) (Fin q) ℝ)) *
            Matrix.fromBlocks 1 0 (-(Rᵀ * H₁⁻¹)) 1 := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.fromBlocks 1 (-A) 0 1 * Matrix.fromBlocks 0 0 0 K *
            Matrix.fromBlocks 1 0 (-(Rᵀ * H₁⁻¹)) 1 := by
          rw [hMid]
  rw [toBlocks₁₁_kktSystemInverseMatrix_pos_eq hH hμ hγ hv, hHinv_congr, hsub_congr]
  have hmid : Matrix.fromBlocks H₁⁻¹ 0 0 Hhat₂ - Matrix.fromBlocks 0 0 0 K =
      Matrix.fromBlocks H₁⁻¹ 0 0 (Hhat₂ - K) := by
    ext (i | j) (k | l) <;> simp
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, hmid]

/-- Positive definiteness of $M = (\nabla G_{\eta,\mu}^{-1})_{11}$ and Loewner dominance
$M \preceq H^{-1}$ for $\mu > 0$ and $\gamma > 0$. -/
theorem toBlocks₁₁_kktSystemInverseMatrix_posDef_and_le {p q : ℕ}
    {H₁ : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin p) (Fin q) ℝ}
    {H₂ : Matrix (Fin q) (Fin q) ℝ} (hH : (Matrix.fromBlocks H₁ R Rᵀ H₂).PosDef)
    {μ : ℝ} (hμ : 0 < μ) {γ v : Fin q → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, v i = μ / γ i) :
    let H := Matrix.fromBlocks H₁ R Rᵀ H₂
    let M := (kktSystemInverseMatrix H γ v).toBlocks₁₁
    M.PosDef ∧ (H⁻¹ - M).PosSemidef := by
  intro H M
  set Hhat₂ := (H₂ - Rᵀ * H₁⁻¹ * R)⁻¹
  set Dγ := Matrix.diagonal γ
  have hH₁_pd : H₁.PosDef := hH.submatrix Sum.inl_injective
  have hH₁_symm : (H₁⁻¹)ᵀ = H₁⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hH₁_pd.isHermitian.isSymm.eq]
  have hS_pd : (H₂ - Rᵀ * H₁⁻¹ * R).PosDef := posDef_schurComplement_of_posDef hH
  obtain ⟨hB_pd, hK_pd⟩ := schurBlock_pos_of_pos hS_pd.inv hμ hγ
  let L : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks 1 (-(H₁⁻¹ * R)) 0 1
  have hLt : Lᵀ = Matrix.fromBlocks 1 0 (-(Rᵀ * H₁⁻¹)) 1 := by
    simp only [L, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.transpose_mul, hH₁_symm]
  have hL_unit : IsUnit Lᵀ := by
    rw [hLt]
    exact Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  have hL_inj : Function.Injective Lᵀ.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hL_unit
  have hM_eq : M = (Lᵀ)ᴴ * Matrix.fromBlocks H₁⁻¹ 0 0 (Hhat₂ - Hhat₂ * (μ⁻¹ • Dγ ^ 2 +
      Hhat₂)⁻¹ * Hhat₂) * Lᵀ := by
    have hLtt : (Lᵀ)ᴴ = L := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [hLtt, hLt]
    exact toBlocks₁₁_kktSystemInverseMatrix_congr_eq hH hμ hγ hv
  have hM_pd : M.PosDef := by
    rw [hM_eq]
    exact (posDef_fromBlocks_diag hH₁_pd.inv hB_pd).conjTranspose_mul_mul_same hL_inj
  let C : Matrix (Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromCols (-(Rᵀ * H₁⁻¹)) 1
  have hC : Cᴴ = Matrix.fromRows (-(H₁⁻¹ * R)) (1 : Matrix (Fin q) (Fin q) ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    have ht : (-(Rᵀ * H₁⁻¹))ᵀ = -(H₁⁻¹ * R) := by
      rw [Matrix.transpose_neg, Matrix.transpose_mul, hH₁_symm, Matrix.transpose_transpose]
    ext (i | j) k
    · simpa [C] using congrFun (congrFun ht i) k
    · simp [C, Matrix.one_apply, eq_comm]
  have hdiff_eq : H⁻¹ - M = Cᴴ * (Hhat₂ * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ * Hhat₂) * C := by
    have hpos := toBlocks₁₁_kktSystemInverseMatrix_pos_eq hH hμ hγ hv
    dsimp only [M, H] at hpos ⊢
    rw [hpos, sub_sub_cancel, hC]
    simp only [Hhat₂, Dγ, C, Matrix.mul_assoc]
  have hdiff_psd : (H⁻¹ - M).PosSemidef := by
    rw [hdiff_eq]
    exact hK_pd.posSemidef.conjTranspose_mul_mul_same C
  exact ⟨hM_pd, hdiff_psd⟩

end PositiveMuSimplification

/-! ### Operator-Norm Helpers and Bounds (`\eqref{eq:grad S bound}`, `\eqref{eq:S lip bd 1}`,
`\eqref{eq:S lip bd 2}`) -/

section NormBounds

private lemma l2_opNorm_le_of_posSemidef_quad_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ y : ι → ℝ, dotProduct y (B *ᵥ y) ≤ c * dotProduct y y) : ‖B‖ ≤ c := by
  rw [hB.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Real.norm_of_nonneg (hB.eigenvalues_nonneg i)]
  let v := hB.isHermitian.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hB.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i
  have hv_dot : dotProduct v.ofLp v.ofLp = 1 := by
    have hsq : ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [← hsq, hv_norm, one_pow]
  have heig : hB.isHermitian.eigenvalues i = dotProduct v.ofLp (B *ᵥ v.ofLp) := by
    rw [hB.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  rw [heig]
  exact (hquad v.ofLp).trans_eq (by rw [hv_dot, mul_one])

private lemma l2_opNorm_le_of_posSemidef_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hM : M.PosSemidef) (hMN : (N - M).PosSemidef) : ‖M‖ ≤ ‖N‖ := by
  refine l2_opNorm_le_of_posSemidef_quad_le hM (norm_nonneg N) fun y ↦ ?_
  have h1 : 0 ≤ dotProduct y ((N - M) *ᵥ y) := by
    simpa [star_trivial] using hMN.dotProduct_mulVec_nonneg y
  rw [Matrix.sub_mulVec, dotProduct_sub] at h1
  let y_euc : EuclideanSpace ℝ ι := WithLp.toLp 2 y
  have hy_norm : ‖y_euc‖ ^ 2 = dotProduct y y := by
    rw [EuclideanSpace.norm_sq_eq]; simp [y_euc, dotProduct, sq]
  have h2 : dotProduct y (N *ᵥ y) ≤ ‖N‖ * dotProduct y y := by
    rw [show dotProduct y (N *ᵥ y) = ⟪y_euc, Matrix.toEuclideanCLM (𝕜 := ℝ) N y_euc⟫ from
      (Matrix.inner_toEuclideanCLM N y_euc y_euc).symm]
    calc ⟪y_euc, Matrix.toEuclideanCLM (𝕜 := ℝ) N y_euc⟫
        ≤ ‖y_euc‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) N y_euc‖ := real_inner_le_norm _ _
      _ ≤ ‖y_euc‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) N‖ * ‖y_euc‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖N‖ * dotProduct y y := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, ← hy_norm]; ring
  linarith

private lemma l2_opNorm_le_of_mulVec_bound {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : EuclideanSpace ℝ β,
      ‖(EuclideanSpace.equiv α ℝ).symm (A *ᵥ u.ofLp)‖ ≤ c * ‖u‖) :
    ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun u ↦ h u

private lemma l2_opNorm_fromBlocks_unit_upper_le {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) A 0 (1 : Matrix (Fin q) (Fin q) ℝ)‖ ≤
      1 + ‖A‖ := by
  have hsplit : Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) A 0
      (1 : Matrix (Fin q) (Fin q) ℝ) =
      (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) +
        Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) A 0 (0 : Matrix (Fin q) (Fin q) ℝ) := by
    ext (_ | i) (_ | j) <;> simp [Matrix.one_apply]
  have hA : ‖Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) A 0
      (0 : Matrix (Fin q) (Fin q) ℝ)‖ ≤ ‖A‖ := by
    refine l2_opNorm_le_of_mulVec_bound _ (norm_nonneg A) fun u ↦ ?_
    have hmul : Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) A 0
        (0 : Matrix (Fin q) (Fin q) ℝ) *ᵥ u.ofLp =
        Sum.elim (A *ᵥ (u.ofLp ∘ Sum.inr)) 0 := by
      rw [← Sum.elim_comp_inl_inr u.ofLp, Matrix.fromBlocks_mulVec]
      simp [Matrix.zero_mulVec]
    let u₂ : Euc q := WithLp.toLp 2 (u.ofLp ∘ Sum.inr)
    have hu₂ : ‖u₂‖ ≤ ‖u‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (le_of_eq ?_)
      simp [u₂]
    have hnorm_lhs : ‖(EuclideanSpace.equiv (Fin p ⊕ Fin q) ℝ).symm
        (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) A 0
          (0 : Matrix (Fin q) (Fin q) ℝ) *ᵥ u.ofLp)‖ =
        ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (A *ᵥ u₂.ofLp)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, hmul, Fintype.sum_sum_type]
      simp [u₂]
    rw [hnorm_lhs]
    exact (Matrix.l2_opNorm_mulVec A u₂).trans (mul_le_mul_of_nonneg_left hu₂ (norm_nonneg A))
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le hA)

private lemma l2_opNorm_fromBlocks_diag_le {p q : ℕ} (D₁ : Matrix (Fin p) (Fin p) ℝ)
    (D₂ : Matrix (Fin q) (Fin q) ℝ) :
    ‖Matrix.fromBlocks D₁ 0 0 D₂‖ ≤ max ‖D₁‖ ‖D₂‖ := by
  refine l2_opNorm_le_of_mulVec_bound _ (le_max_of_le_left (norm_nonneg D₁)) fun u ↦ ?_
  let u₁ : Euc p := WithLp.toLp 2 (u.ofLp ∘ Sum.inl)
  let u₂ : Euc q := WithLp.toLp 2 (u.ofLp ∘ Sum.inr)
  have hu_sq : ‖u‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; rfl
  have hmul_sq : ‖(EuclideanSpace.equiv (Fin p ⊕ Fin q) ℝ).symm
      (Matrix.fromBlocks D₁ 0 0 D₂ *ᵥ u.ofLp)‖ ^ 2 =
      ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (D₁ *ᵥ u₁.ofLp)‖ ^ 2 +
        ‖(EuclideanSpace.equiv (Fin q) ℝ).symm (D₂ *ᵥ u₂.ofLp)‖ ^ 2 := by
    have hmul : Matrix.fromBlocks D₁ 0 0 D₂ *ᵥ u.ofLp =
        Sum.elim (D₁ *ᵥ u₁.ofLp) (D₂ *ᵥ u₂.ofLp) := by
      rw [← Sum.elim_comp_inl_inr u.ofLp, Matrix.fromBlocks_mulVec]; simp [u₁, u₂]
    simp only [EuclideanSpace.norm_sq_eq, hmul, Fintype.sum_sum_type]; rfl
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_left (norm_nonneg D₁))
    (norm_nonneg u)), hmul_sq, mul_pow, hu_sq, mul_add]
  have h1 : ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (D₁ *ᵥ u₁.ofLp)‖ ^ 2 ≤
      max ‖D₁‖ ‖D₂‖ ^ 2 * ‖u₁‖ ^ 2 := by
    calc ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (D₁ *ᵥ u₁.ofLp)‖ ^ 2
        ≤ (‖D₁‖ * ‖u₁‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec D₁ u₁) 2
      _ = ‖D₁‖ ^ 2 * ‖u₁‖ ^ 2 := by ring
      _ ≤ max ‖D₁‖ ‖D₂‖ ^ 2 * ‖u₁‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg D₁) (le_max_left _ _) 2)
            (sq_nonneg _)
  have h2 : ‖(EuclideanSpace.equiv (Fin q) ℝ).symm (D₂ *ᵥ u₂.ofLp)‖ ^ 2 ≤
      max ‖D₁‖ ‖D₂‖ ^ 2 * ‖u₂‖ ^ 2 := by
    calc ‖(EuclideanSpace.equiv (Fin q) ℝ).symm (D₂ *ᵥ u₂.ofLp)‖ ^ 2
        ≤ (‖D₂‖ * ‖u₂‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec D₂ u₂) 2
      _ = ‖D₂‖ ^ 2 * ‖u₂‖ ^ 2 := by ring
      _ ≤ max ‖D₁‖ ‖D₂‖ ^ 2 * ‖u₂‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg D₂) (le_max_right _ _) 2)
            (sq_nonneg _)
  exact add_le_add h1 h2

/-- Repaired `\eqref{eq:grad S bound}` operator-norm estimate for the KKT solution Jacobian block
$\eta M$ with the corrected prefactor $(1 + \|H_1^{-1} R\|)^2$. -/
theorem norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_repaired {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ v : Euc q} (hγ : ∀ i, 0 < γ i)
    {η μ : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (hv : ∀ i, v i = μ / γ i) :
    let H := lmeRegHessian n X Z Y Λ η β γ
    let H₁ := hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1
    let R := hessGammaBetaLmeNegLogLik n X Z Y Λ β γ
    let H₂ := hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1
    let Hhat₂ := (H₂ - Rᵀ * H₁⁻¹ * R)⁻¹
    let M := (kktSystemInverseMatrix H γ v).toBlocks₁₁
    ‖η • M‖ ≤ η * (1 + ‖H₁⁻¹ * R‖) ^ 2 * max ‖H₁⁻¹‖ ‖Hhat₂‖ := by
  intro H H₁ R H₂ Hhat₂ M
  have hγ_nn : (β, γ) ∈ nonnegCone p q := fun i ↦ (hγ i).le
  have hH_pd : (Matrix.fromBlocks H₁ R Rᵀ H₂).PosDef := by
    rw [transpose_hessGammaBetaLmeNegLogLik, ← lmeRegHessian_fromBlocks]
    exact posDef_lmeRegHessian n X Z Y Λ hΛ hγ_nn hη
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  have hH₁_pd : H₁.PosDef := hH_pd.submatrix Sum.inl_injective
  have hH₁_symm : (H₁⁻¹)ᵀ = H₁⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hH₁_pd.isHermitian.isSymm.eq]
  have hS_pd : (H₂ - Rᵀ * H₁⁻¹ * R).PosDef := posDef_schurComplement_of_posDef hH_pd
  obtain ⟨hB_pd, _⟩ := schurBlock_pos_of_pos hS_pd.inv hμ hγ
  let Dγ := Matrix.diagonal γ.ofLp
  let B : Matrix (Fin q) (Fin q) ℝ := Hhat₂ - Hhat₂ * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ * Hhat₂
  have hHB : (Hhat₂ - B).PosSemidef := by
    have hK_eq : Hhat₂ - B = Hhat₂ * (μ⁻¹ • Dγ ^ 2 + Hhat₂)⁻¹ * Hhat₂ := by dsimp [B]; abel
    rw [hK_eq]
    exact (schurBlock_pos_of_pos hS_pd.inv hμ hγ).2.posSemidef
  have hB_norm : ‖B‖ ≤ ‖Hhat₂‖ := l2_opNorm_le_of_posSemidef_le hB_pd.posSemidef hHB
  let L : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks 1 (-(H₁⁻¹ * R)) 0 1
  have hLt : Lᵀ = Matrix.fromBlocks 1 0 (-(Rᵀ * H₁⁻¹)) 1 := by
    simp only [L, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.transpose_mul, hH₁_symm]
  have hL_norm : ‖L‖ ≤ 1 + ‖H₁⁻¹ * R‖ := by
    have hneg : ‖-(H₁⁻¹ * R)‖ = ‖H₁⁻¹ * R‖ := norm_neg _
    exact (l2_opNorm_fromBlocks_unit_upper_le (-(H₁⁻¹ * R))).trans_eq (by rw [hneg])
  have hLt_norm : ‖Lᵀ‖ ≤ 1 + ‖H₁⁻¹ * R‖ := by
    have hct : Lᵀ = Lᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial L).symm
    rwa [hct, Matrix.l2_opNorm_conjTranspose]
  have hD_norm : ‖Matrix.fromBlocks H₁⁻¹ 0 0 B‖ ≤ max ‖H₁⁻¹‖ ‖Hhat₂‖ :=
    (l2_opNorm_fromBlocks_diag_le H₁⁻¹ B).trans (max_le_max_left _ hB_norm)
  have hM_eq : M = L * Matrix.fromBlocks H₁⁻¹ 0 0 B * Lᵀ := by
    have hc := toBlocks₁₁_kktSystemInverseMatrix_congr_eq hH_pd hμ hγ hv
    dsimp only at hc
    dsimp only [M, H]
    rw [lmeRegHessian_fromBlocks, ← transpose_hessGammaBetaLmeNegLogLik, hc, ← hLt]
  have hM_norm : ‖M‖ ≤ (1 + ‖H₁⁻¹ * R‖) ^ 2 * max ‖H₁⁻¹‖ ‖Hhat₂‖ := by
    calc ‖M‖ = ‖L * Matrix.fromBlocks H₁⁻¹ 0 0 B * Lᵀ‖ := by rw [hM_eq]
      _ ≤ ‖L * Matrix.fromBlocks H₁⁻¹ 0 0 B‖ * ‖Lᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖L‖ * ‖Matrix.fromBlocks H₁⁻¹ 0 0 B‖) * ‖Lᵀ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((1 + ‖H₁⁻¹ * R‖) * max ‖H₁⁻¹‖ ‖Hhat₂‖) * (1 + ‖H₁⁻¹ * R‖) :=
          mul_le_mul (mul_le_mul hL_norm hD_norm (norm_nonneg _) (by positivity))
            hLt_norm (norm_nonneg _)
            (mul_nonneg (by positivity) (le_max_of_le_left (norm_nonneg _)))
      _ = (1 + ‖H₁⁻¹ * R‖) ^ 2 * max ‖H₁⁻¹‖ ‖Hhat₂‖ := by ring
  rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
  calc η * ‖M‖ ≤ η * ((1 + ‖H₁⁻¹ * R‖) ^ 2 * max ‖H₁⁻¹‖ ‖Hhat₂‖) :=
        mul_le_mul_of_nonneg_left hM_norm hη_pos.le
    _ = η * (1 + ‖H₁⁻¹ * R‖) ^ 2 * max ‖H₁⁻¹‖ ‖Hhat₂‖ := by ring

private lemma l2_opNorm_fin1 (A : Matrix (Fin 1) (Fin 1) ℝ) : ‖A‖ = |A 0 0| := by
  refine le_antisymm (l2_opNorm_le_of_mulVec_bound A (abs_nonneg _) fun u ↦ ?_) ?_
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [Matrix.mulVec, dotProduct, mul_pow, sq_abs]
  · simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A 0 0

/-- Counterexample showing that the unadjusted `\eqref{eq:grad S bound}` prefactor
$1 + \|H_1^{-1} R\|^2$ in `arXiv:2209.10575v1` fails for an explicit $(m,p,q,n_1) = (1,1,1,1)$
LME model satisfying all standing assumptions (`‖η • M‖ > 1 > 80/87`). -/
theorem not_norm_smul_toBlocks₁₁_le_one_add_sq :
    ¬ ∀ (m p q : ℕ) [NeZero m] [NeZero p] [NeZero q] (n : Fin m → ℕ), (∀ i, 0 < n i) →
      ∀ (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
      (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) (β : Euc p) (γ v : Euc q) (w : Euc p × Euc q),
      (∀ i, 0 < γ i) →
      ∀ (η μ : ℝ),
        weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η →
        0 < μ → (∀ i, v i = μ / γ i) →
        relaxedSolMap n X Z Y Λ η μ w = (β, γ) →
        kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
          (gradGammaLmeNegLogLik n X Z Y Λ) η μ (β, γ, v) w = 0 →
        let H := lmeRegHessian n X Z Y Λ η β γ
        let H₁ := hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1
        let R := hessGammaBetaLmeNegLogLik n X Z Y Λ β γ
        let H₂ := hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1
        let Hhat₂ := (H₂ - Rᵀ * H₁⁻¹ * R)⁻¹
        let M := (kktSystemInverseMatrix H γ v).toBlocks₁₁
        ‖η • M‖ ≤ η * (1 + ‖H₁⁻¹ * R‖ ^ 2) * max ‖H₁⁻¹‖ ‖Hhat₂‖ := by
  intro hall
  let n : Fin 1 → ℕ := fun _ ↦ 1
  let X : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ := fun _ ↦ 1
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ := fun _ ↦ 1
  let Y : ∀ i, EuclideanSpace ℝ (Fin (n i)) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 2)
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.one
  let β : Euc 1 := 0
  let γ : Euc 1 := WithLp.toLp 2 (fun _ ↦ 1)
  let η : ℝ := 1
  let μ : ℝ := 1 / 1000
  let v : Euc 1 := WithLp.toLp 2 (fun _ ↦ μ / γ 0)
  let w : Euc 1 × Euc 1 :=
    (WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)), WithLp.toLp 2 (fun _ ↦ (749 / 1000 : ℝ)))
  have hγ : ∀ i, 0 < γ i := fun _ ↦ one_pos
  have hv : ∀ i, v i = μ / γ i := fun i ↦ by fin_cases i; rfl
  have hnorm_Z : ‖Z 0‖ = 1 := by rw [l2_opNorm_fin1]; norm_num [Z]
  have hmin_Λ : ∀ [Nonempty (Fin (n 0))],
      minEigenvalue (Λ 0) (hΛ 0).isHermitian = 1 := fun {hNE} ↦ by
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := Matrix.isHermitian_one
    have hev : ∀ k : Fin 1, h1.eigenvalues k = 1 := fun k ↦ by
      have hm := h1.mulVec_eigenvectorBasis k
      have h0 : h1.eigenvectorBasis k 0 ≠ 0 := fun hz ↦ by
        have hnorm := h1.eigenvectorBasis.orthonormal.norm_eq_one k
        have hzero : h1.eigenvectorBasis k = 0 := PiLp.ext fun j ↦ by fin_cases j; exact hz
        rw [hzero, norm_zero] at hnorm; norm_num at hnorm
      have hc := congrFun hm 0
      simp only [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hc
      exact mul_right_cancel₀ h0 (by simpa using hc.symm)
    rw [minEigenvalue_def]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (hev 0))
      ((Finset.le_inf'_iff _ _).mpr fun k _ ↦ (hev k).ge)
  have hbarEta : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) = 1 / 2 := by
    have hnu0 : nuGroup n Z Λ (fun i ↦ (hΛ i).isHermitian) 0 = 1 / 2 := by
      rw [nuGroup_of_pos _ _ _ _ one_pos]; dsimp only; rw [hmin_Λ, hnorm_Z]; norm_num
    rw [weakConvexityBarEta_def, weakConvexityNu_def]
    split_ifs with hm
    · have hsup : Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (nuGroup n Z Λ fun i ↦ (hΛ i).isHermitian) = 1 / 2 := by
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
        · rw [Fin.eq_zero i]; exact hnu0.le
        · exact Finset.le_sup'_of_le _ (Finset.mem_univ 0) hnu0.ge
      rw [hsup]; norm_num
    · exact absurd one_pos hm
  have hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η := by
    rw [hbarEta]; norm_num [η]
  have hΩ : omegaDiag (Z 0) (Λ 0) γ = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) := by
    rw [omegaDiag_def, omegaMat_def]
    ext i j; fin_cases i; fin_cases j; simp [Z, Λ, γ]; norm_num
  have hΩinv : (omegaDiag (Z 0) (Λ 0) γ)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
    rw [hΩ]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; norm_num
  have hG : kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
      (gradGammaLmeNegLogLik n X Z Y Λ) η μ (β, γ, v) w = 0 := by
    rw [kktSystemMap_eq_zero_iff]
    refine ⟨?_, ?_, fun i ↦ by fin_cases i; norm_num [v, γ, μ]⟩
    · ext j; fin_cases j
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        gradBetaLmeNegLogLik_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.zero_apply]
      rw [hΩinv]
      simp [X, Y, β, η, dotProduct, Matrix.mulVec]
    · ext j; fin_cases j
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        gradGammaLmeNegLogLik_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.zero_apply]
      rw [hΩinv]
      simp [X, Z, Y, β, γ, v, η, dotProduct, Matrix.mulVec]; norm_num
  have hsol : relaxedSolMap n X Z Y Λ η μ w = (β, γ) :=
    (relaxedSolMap_eq_iff_kkt n X Z Y Λ hΛ hη (by norm_num [μ]) β γ w).mpr
      ⟨fun i ↦ (hγ i).le, v, fun i ↦ by fin_cases i; norm_num [v, μ, γ], hG⟩
  have hbound := hall 1 1 1 n (fun _ ↦ Nat.one_pos) X Z Y Λ hΛ β γ v w hγ η μ hη
    (by norm_num [μ]) hv hsol hG
  dsimp only at hbound
  have hH₁ : hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1 =
      Matrix.diagonal (fun _ : Fin 1 ↦ (3 / 2 : ℝ)) := by
    rw [hessBetaBetaLmeNegLogLik_def, Fin.sum_univ_one, hΩinv]
    ext i j; fin_cases i; fin_cases j; simp [X, η]; norm_num
  have hH₁_inv : (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) := by
    rw [hH₁]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; norm_num
  have hR : hessGammaBetaLmeNegLogLik n X Z Y Λ β γ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
    rw [hessGammaBetaLmeNegLogLik_def, hessBetaGammaLmeNegLogLik_def, Fin.sum_univ_one, hΩinv]
    ext i j; fin_cases i; fin_cases j
    simp [X, Z, Y, β]
  have hH₂ : hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1 =
      Matrix.diagonal (fun _ : Fin 1 ↦ (11 / 8 : ℝ)) := by
    rw [hessGammaGammaLmeNegLogLik_def, Fin.sum_univ_one, hΩinv]
    ext i j; fin_cases i; fin_cases j
    simp [X, Z, Y, β, η, Matrix.vecMulVec_apply]; norm_num
  have hS_inv : ((hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1) -
      (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)ᵀ *
      (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
      hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (24 / 29 : ℝ)) := by
    rw [hH₂, hR, hH₁_inv]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hH₁R : (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
      hessGammaBetaLmeNegLogLik n X Z Y Λ β γ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 3 : ℝ)) := by
    rw [hH₁_inv, hR]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hrhs_eq : η * (1 + ‖(hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
        hessGammaBetaLmeNegLogLik n X Z Y Λ β γ‖ ^ 2) *
      max ‖(hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹‖
        ‖((hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1) -
          (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)ᵀ *
          (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
          hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)⁻¹‖ = 80 / 87 := by
    rw [hH₁R, hS_inv, hH₁_inv, l2_opNorm_fin1, l2_opNorm_fin1, l2_opNorm_fin1]
    norm_num [η]
  rw [hrhs_eq] at hbound
  have hH_pd : (lmeRegHessian n X Z Y Λ η β γ).PosDef :=
    posDef_lmeRegHessian n X Z Y Λ hΛ (fun i ↦ (hγ i).le) hη
  rw [lmeRegHessian_fromBlocks, ← transpose_hessGammaBetaLmeNegLogLik] at hH_pd
  have hcongr := toBlocks₁₁_kktSystemInverseMatrix_congr_eq hH_pd (by norm_num [μ]) hγ hv
  rw [transpose_hessGammaBetaLmeNegLogLik, ← lmeRegHessian_fromBlocks] at hcongr
  have hPH_inv : (μ⁻¹ • Matrix.diagonal γ.ofLp ^ 2 +
      ((hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1) -
        (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)ᵀ *
        (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
        hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)⁻¹)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (29 / 29024 : ℝ)) := by
    rw [hS_inv]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [μ, γ]; norm_num
  have hB_eq : ((hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1) -
      (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)ᵀ *
      (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
      hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)⁻¹ -
      ((hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1) -
        (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)ᵀ *
        (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
        hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)⁻¹ *
      (μ⁻¹ • Matrix.diagonal γ.ofLp ^ 2 +
        ((hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1) -
          (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)ᵀ *
          (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
          hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)⁻¹)⁻¹ *
      ((hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1) -
        (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)ᵀ *
        (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
        hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (750 / 907 : ℝ)) := by
    rw [hPH_inv, hS_inv]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  set M := (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η β γ) γ v).toBlocks₁₁
  have hM_val : M = Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 1 ↦ (688 / 907 : ℝ)))
      (Matrix.diagonal (fun _ : Fin 1 ↦ (-250 / 907 : ℝ)))
      (Matrix.diagonal (fun _ : Fin 1 ↦ (-250 / 907 : ℝ)))
      (Matrix.diagonal (fun _ : Fin 1 ↦ (750 / 907 : ℝ))) := by
    dsimp only [M]
    have hRtH₁ : (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)ᵀ *
        (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ =
        Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 3 : ℝ)) := by
      rw [hR, hH₁_inv]; ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [hcongr, ← transpose_hessGammaBetaLmeNegLogLik, hB_eq, hH₁R, hRtH₁, hH₁_inv,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  let u : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (2 : ℝ)))
  have hu_sq : ‖u‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [u]; norm_num
  have hMu_sq : ‖(EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).symm ((η • M) *ᵥ u.ofLp)‖ ^ 2 =
      4473844 / 822649 := by
    have hmul : (η • M) *ᵥ u.ofLp = Sum.elim (fun _ ↦ (-1188 / 907 : ℝ))
        (fun _ ↦ (1750 / 907 : ℝ)) := by
      rw [hM_val, show η = 1 from rfl, one_smul, ← Sum.elim_comp_inl_inr u.ofLp,
        Matrix.fromBlocks_mulVec]
      ext (i | i) <;> fin_cases i <;> simp [u] <;> norm_num
    rw [EuclideanSpace.norm_sq_eq, hmul, Fintype.sum_sum_type]; simp; norm_num
  have hnorm_le := pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.l2_opNorm_mulVec (η • M) u) 2
  rw [mul_pow, hMu_sq, hu_sq] at hnorm_le
  have hbound_sq : ‖η • M‖ ^ 2 ≤ (80 / 87 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbound 2
  nlinarith

/-- Strong `\eqref{eq:S lip bd 1}` bound $\|\eta M\| \le \frac{\eta}{\eta - \bar\eta}$
without the $1 + \|H_1^{-1} R\|^2$ factor, via $0 \prec M \preceq H^{-1} \preceq
(\eta - \bar\eta)^{-1} I$. -/
theorem norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_inv_sub {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ v : Euc q} (hγ : ∀ i, 0 < γ i)
    {η μ : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (hv : ∀ i, v i = μ / γ i) :
    ‖η • (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η β γ) γ v).toBlocks₁₁‖ ≤
      η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) := by
  have hγ_nn : (β, γ) ∈ nonnegCone p q := fun i ↦ (hγ i).le
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  have hdiff_pos : 0 < η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) := sub_pos.mpr hη
  have hH_pd := posDef_lmeRegHessian n X Z Y Λ hΛ hγ_nn hη
  have hH_blocks : (Matrix.fromBlocks (hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)
      (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)
      (hessGammaBetaLmeNegLogLik n X Z Y Λ β γ)ᵀ
      (hessGammaGammaLmeNegLogLik n X Z Y Λ β γ + η • 1)).PosDef := by
    rw [transpose_hessGammaBetaLmeNegLogLik, ← lmeRegHessian_fromBlocks]
    exact hH_pd
  obtain ⟨hM_pd, hdiff_psd⟩ :=
    toBlocks₁₁_kktSystemInverseMatrix_posDef_and_le hH_blocks hμ hγ hv
  rw [transpose_hessGammaBetaLmeNegLogLik, ← lmeRegHessian_fromBlocks] at hM_pd hdiff_psd
  have hM_le_Hinv : ‖(kktSystemInverseMatrix
      (lmeRegHessian n X Z Y Λ η β γ) γ v).toBlocks₁₁‖ ≤
      ‖(lmeRegHessian n X Z Y Λ η β γ)⁻¹‖ :=
    l2_opNorm_le_of_posSemidef_le hM_pd.posSemidef hdiff_psd
  have hHinv_le : ‖(lmeRegHessian n X Z Y Λ η β γ)⁻¹‖ ≤
      (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))⁻¹ := by
    refine l2_opNorm_le_of_posSemidef_quad_le hH_pd.inv.posSemidef (inv_pos.mpr hdiff_pos).le
      fun y ↦ ?_
    exact quad_inv_le_inv_min_mul_quad hH_pd hdiff_pos (fun z ↦ by
      rw [lmeRegHessian_def]
      exact mul_dotProduct_le_hessLmeDiagNegLogLik_add_eta n X Z Y Λ hΛ hγ_nn z) y
  rw [norm_smul, Real.norm_of_nonneg hη_pos.le, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hM_le_Hinv.trans hHinv_le) hη_pos.le

/-- Exact `\eqref{eq:S lip bd 1}` bound from `arXiv:2209.10575v1`, deduced immediately from
`norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_inv_sub`. -/
theorem norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_lip_bd1 {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {β : Euc p} {γ v : Euc q} (hγ : ∀ i, 0 < γ i)
    {η μ : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (hv : ∀ i, v i = μ / γ i) :
    let H := lmeRegHessian n X Z Y Λ η β γ
    let H₁ := hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1
    let R := hessGammaBetaLmeNegLogLik n X Z Y Λ β γ
    ‖η • (kktSystemInverseMatrix H γ v).toBlocks₁₁‖ ≤
      (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) *
        (1 + ‖H₁⁻¹ * R‖ ^ 2) := by
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  have hfrac_nn : 0 ≤ η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) :=
    div_nonneg hη_pos.le (sub_pos.mpr hη).le
  have h1_le : 1 ≤ 1 + ‖(hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
      hessGammaBetaLmeNegLogLik n X Z Y Λ β γ‖ ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  calc ‖η • (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η β γ) γ v).toBlocks₁₁‖
      ≤ η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) :=
        norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_inv_sub n X Z Y Λ hΛ hγ hη hμ hv
    _ = (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) * 1 := (mul_one _).symm
    _ ≤ (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) *
          (1 + ‖(hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
            hessGammaBetaLmeNegLogLik n X Z Y Λ β γ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1_le hfrac_nn

/-- Vertically stacked fixed-effects design matrix $X \in \mathbb{R}^{(\sum_i n_i) \times p}$. -/
def stackedX {m p : ℕ} (n : Fin m → ℕ) (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) :
    Matrix (Σ i, Fin (n i)) (Fin p) ℝ :=
  Matrix.of fun ⟨i, r⟩ c ↦ X i r c

/-- Definitional unfolding of `stackedX`. -/
theorem stackedX_def {m p : ℕ} (n : Fin m → ℕ) (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) :
    stackedX n X = Matrix.of fun ⟨i, r⟩ c ↦ X i r c := by rfl

/-- Entrywise evaluation of `stackedX`. -/
@[simp, grind =]
theorem stackedX_apply {m p : ℕ} (n : Fin m → ℕ) (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (i : Fin m) (r : Fin (n i)) (c : Fin p) : stackedX n X ⟨i, r⟩ c = X i r c := by rfl

/-- Vertically stacked random-effects design matrix $Z \in \mathbb{R}^{(\sum_i n_i) \times q}$. -/
def stackedZ {m q : ℕ} (n : Fin m → ℕ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ) :
    Matrix (Σ i, Fin (n i)) (Fin q) ℝ :=
  Matrix.of fun ⟨i, r⟩ c ↦ Z i r c

/-- Definitional unfolding of `stackedZ`. -/
theorem stackedZ_def {m q : ℕ} (n : Fin m → ℕ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ) :
    stackedZ n Z = Matrix.of fun ⟨i, r⟩ c ↦ Z i r c := by rfl

/-- Entrywise evaluation of `stackedZ`. -/
@[simp, grind =]
theorem stackedZ_apply {m q : ℕ} (n : Fin m → ℕ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (i : Fin m) (r : Fin (n i)) (c : Fin q) : stackedZ n Z ⟨i, r⟩ c = Z i r c := by rfl

private lemma l2_opNorm_block_le_stackedZ {m q : ℕ} (n : Fin m → ℕ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ) (i : Fin m) : ‖Z i‖ ≤ ‖stackedZ n Z‖ := by
  refine l2_opNorm_le_of_mulVec_bound (Z i) (norm_nonneg _) fun u ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    EuclideanSpace.norm_sq_eq]
  have hsum : ∑ k : Fin (n i), ‖(Z i *ᵥ u.ofLp) k‖ ^ 2 ≤
      ‖(EuclideanSpace.equiv (Σ k, Fin (n k)) ℝ).symm (stackedZ n Z *ᵥ u.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    exact (Finset.single_le_sum (f := fun i' ↦ ∑ k : Fin (n i'), ‖(stackedZ n Z *ᵥ u.ofLp)
      ⟨i', k⟩‖ ^ 2) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans_eq' (Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.mulVec, dotProduct, stackedZ_apply])
  exact hsum.trans (by
    simpa [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec (stackedZ n Z) u) 2)

private lemma l2_opNorm_mulVec_toLp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ ‖A‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec A x

private lemma l2_opNorm_diag_mulVec_le {q : ℕ} (d u : Euc q) :
    ‖WithLp.toLp 2 (Matrix.diagonal d.ofLp *ᵥ u.ofLp)‖ ≤ ‖d‖ * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact Finset.single_le_sum (f := fun k ↦ (u k) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

private lemma l2_opNorm_hessGammaBeta_sum_le {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Ωinv : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (res : ∀ i, Euc (n i))
    {c : ℝ} (hc : 0 ≤ c) (hΩ : ∀ i, ‖Ωinv i‖ ≤ c) :
    ‖-∑ i : Fin m, (X i)ᵀ * Ωinv i * Z i *
        Matrix.diagonal ((Z i)ᵀ *ᵥ (Ωinv i *ᵥ (res i).ofLp))‖ ≤
      c ^ 2 * ‖stackedX n X‖ * ‖stackedZ n Z‖ ^ 2 *
        Real.sqrt (∑ i : Fin m, ‖res i‖ ^ 2) := by
  refine l2_opNorm_le_of_mulVec_bound _ (by positivity) fun u ↦ ?_
  let d : Fin m → Euc q := fun i ↦ WithLp.toLp 2 ((Z i)ᵀ *ᵥ (Ωinv i *ᵥ (res i).ofLp))
  let du : Fin m → Euc q := fun i ↦ WithLp.toLp 2 (Matrix.diagonal (d i).ofLp *ᵥ u.ofLp)
  let zdu : ∀ i, Euc (n i) := fun i ↦ WithLp.toLp 2 (Z i *ᵥ (du i).ofLp)
  let wi : ∀ i, Euc (n i) := fun i ↦ WithLp.toLp 2 (Ωinv i *ᵥ (zdu i).ofLp)
  let w : EuclideanSpace ℝ (Σ i, Fin (n i)) := WithLp.toLp 2 fun ⟨i, k⟩ ↦ (wi i) k
  have hRu : (-∑ i : Fin m, (X i)ᵀ * Ωinv i * Z i * Matrix.diagonal (d i).ofLp) *ᵥ u.ofLp =
      -((stackedX n X)ᵀ *ᵥ w.ofLp) := by
    rw [Matrix.neg_mulVec, Matrix.sum_mulVec]
    congr 1; ext row
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Matrix.transpose_apply, stackedX_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∑ k : Fin q, (((X i)ᵀ * Ωinv i * Z i * Matrix.diagonal (d i).ofLp) row k) * u.ofLp k =
      ∑ r : Fin (n i), X i r row * (wi i).ofLp r
    have hmul : ((X i)ᵀ * Ωinv i * Z i * Matrix.diagonal (d i).ofLp) *ᵥ u.ofLp =
        (X i)ᵀ *ᵥ (wi i).ofLp := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, wi, zdu, du]
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hmul row
  have hRu_norm : ‖(EuclideanSpace.equiv (Fin p) ℝ).symm
      ((-∑ i : Fin m, (X i)ᵀ * Ωinv i * Z i * Matrix.diagonal (d i).ofLp) *ᵥ u.ofLp)‖ ≤
      ‖stackedX n X‖ * ‖w‖ := by
    have heq : (EuclideanSpace.equiv (Fin p) ℝ).symm
        ((-∑ i : Fin m, (X i)ᵀ * Ωinv i * Z i * Matrix.diagonal (d i).ofLp) *ᵥ u.ofLp) =
        -((EuclideanSpace.equiv (Fin p) ℝ).symm ((stackedX n X)ᵀ *ᵥ w.ofLp)) := by
      ext row; simp [hRu]
    rw [heq, norm_neg]
    have hXt : ‖(stackedX n X)ᵀ‖ = ‖stackedX n X‖ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose (stackedX n X)
    exact (Matrix.l2_opNorm_mulVec (stackedX n X)ᵀ w).trans_eq (by rw [hXt])
  have hwi_norm : ∀ i : Fin m, ‖wi i‖ ≤ (c ^ 2 * ‖stackedZ n Z‖ ^ 2 * ‖u‖) * ‖res i‖ := by
    intro i
    have hZt : ‖(Z i)ᵀ‖ ≤ ‖stackedZ n Z‖ := by
      have h1 : ‖(Z i)ᵀ‖ = ‖Z i‖ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose (Z i)
      exact h1.trans_le (l2_opNorm_block_le_stackedZ n Z i)
    let oir : Euc (n i) := WithLp.toLp 2 (Ωinv i *ᵥ (res i).ofLp)
    have hstep2 : ‖oir‖ ≤ c * ‖res i‖ :=
      (l2_opNorm_mulVec_toLp (Ωinv i) (res i)).trans (mul_le_mul_of_nonneg_right (hΩ i)
        (norm_nonneg _))
    have hd_norm : ‖d i‖ ≤ ‖stackedZ n Z‖ * c * ‖res i‖ := by
      have hstep1 : ‖d i‖ ≤ ‖(Z i)ᵀ‖ * ‖oir‖ := l2_opNorm_mulVec_toLp (Z i)ᵀ oir
      calc ‖d i‖ ≤ ‖(Z i)ᵀ‖ * (c * ‖res i‖) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (norm_nonneg _))
        _ ≤ ‖stackedZ n Z‖ * (c * ‖res i‖) :=
            mul_le_mul_of_nonneg_right hZt (mul_nonneg hc (norm_nonneg _))
        _ = ‖stackedZ n Z‖ * c * ‖res i‖ := by ring
    have hZ_norm : ‖zdu i‖ ≤ ‖stackedZ n Z‖ * (‖d i‖ * ‖u‖) :=
      (l2_opNorm_mulVec_toLp (Z i) (du i)).trans
        (mul_le_mul (l2_opNorm_block_le_stackedZ n Z i) (l2_opNorm_diag_mulVec_le (d i) u)
          (norm_nonneg _) (norm_nonneg _))
    have hΩ_step : ‖wi i‖ ≤ c * (‖stackedZ n Z‖ * (‖d i‖ * ‖u‖)) :=
      (l2_opNorm_mulVec_toLp (Ωinv i) (zdu i)).trans (mul_le_mul (hΩ i) hZ_norm (norm_nonneg _) hc)
    calc ‖wi i‖ ≤ c * (‖stackedZ n Z‖ * ((‖stackedZ n Z‖ * c * ‖res i‖) * ‖u‖)) :=
          hΩ_step.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_norm (norm_nonneg _))
              (norm_nonneg _)) hc)
      _ = (c ^ 2 * ‖stackedZ n Z‖ ^ 2 * ‖u‖) * ‖res i‖ := by ring
  have hw_norm : ‖w‖ ≤ c ^ 2 * ‖stackedZ n Z‖ ^ 2 * Real.sqrt (∑ i : Fin m, ‖res i‖ ^ 2) *
      ‖u‖ := by
    have hsum_nn : 0 ≤ ∑ i : Fin m, ‖res i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hw_sq : ‖w‖ ^ 2 ≤
        (c ^ 2 * ‖stackedZ n Z‖ ^ 2 * Real.sqrt (∑ i : Fin m, ‖res i‖ ^ 2) * ‖u‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
      calc ∑ i : Fin m, ∑ k : Fin (n i), ‖w.ofLp ⟨i, k⟩‖ ^ 2
          = ∑ i : Fin m, ‖wi i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.norm_sq_eq]
        _ ≤ ∑ i : Fin m, ((c ^ 2 * ‖stackedZ n Z‖ ^ 2 * ‖u‖) * ‖res i‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hwi_norm i) 2
        _ = (c ^ 2 * ‖stackedZ n Z‖ ^ 2 * ‖u‖) ^ 2 * ∑ i : Fin m, ‖res i‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ = (c ^ 2 * ‖stackedZ n Z‖ ^ 2 * Real.sqrt (∑ i : Fin m, ‖res i‖ ^ 2) * ‖u‖) ^ 2 := by
            simp only [mul_pow, Real.sq_sqrt hsum_nn]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hw_sq
  calc ‖(EuclideanSpace.equiv (Fin p) ℝ).symm
        ((-∑ i : Fin m, (X i)ᵀ * Ωinv i * Z i * Matrix.diagonal (d i).ofLp) *ᵥ u.ofLp)‖
      ≤ ‖stackedX n X‖ * ‖w‖ := hRu_norm
    _ ≤ ‖stackedX n X‖ * (c ^ 2 * ‖stackedZ n Z‖ ^ 2 *
          Real.sqrt (∑ i : Fin m, ‖res i‖ ^ 2) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
    _ = (c ^ 2 * ‖stackedX n X‖ * ‖stackedZ n Z‖ ^ 2 *
          Real.sqrt (∑ i : Fin m, ‖res i‖ ^ 2)) * ‖u‖ := by ring

/-- `\eqref{eq:S lip bd 2}` bound on $\|H_1^{-1} R\|$ in terms of $\eta^{-1}$, the smallest
eigenvalue of $\Lambda$, the stacked design norms $\|X\|$ and $\|Z\|$, and the stacked residual norm
$\|r(\beta)\|$. -/
theorem norm_inv_H1_mul_hessGammaBeta_le {m p q : ℕ} [NeZero m] (n : Fin m → ℕ)
    (hn : ∀ i, 0 < n i) (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ) (Y : ∀ i, EuclideanSpace ℝ (Fin (n i)))
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
    (β : Euc p) {γ : Euc q} (hγ : ∀ j, 0 ≤ γ j) {η : ℝ} (hη : 0 < η) :
    let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
    ‖(hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1)⁻¹ *
        hessGammaBetaLmeNegLogLik n X Z Y Λ β γ‖ ≤
      η⁻¹ * (minEigenvalue (Matrix.blockDiagonal' Λ)
        (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian))⁻¹ ^ 2 *
        ‖stackedX n X‖ * ‖stackedZ n Z‖ ^ 2 * ‖residualVec n X Y β‖ := by
  let instNE : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
  set Λblk : Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℝ := Matrix.blockDiagonal' Λ
  have hΛblk_herm : Λblk.IsHermitian := isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian
  set lamMin : ℝ := minEigenvalue Λblk hΛblk_herm
  have hΛblk_pd : Λblk.PosDef := by
    have h0 : blockOmega n (fun _ ↦ (0 : Matrix _ (Fin 0) ℝ)) Λ 0 = Λblk := by
      rw [blockOmega_def]; congr 1; ext i j k; simp [omegaMat_def]
    exact h0 ▸ posDef_blockOmega n _ Λ 0 hΛ Matrix.PosSemidef.zero
  have hlamMin_pos : 0 < lamMin := minEigenvalue_pos hΛblk_pd
  set H₁ : Matrix (Fin p) (Fin p) ℝ := hessBetaBetaLmeNegLogLik n X Z Λ γ + η • 1
  have hHββ_psd : (hessBetaBetaLmeNegLogLik n X Z Λ γ).PosSemidef := by
    rw [hessBetaBetaLmeNegLogLik_def]
    refine Finset.sum_induction _ (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (posDef_omegaDiag (Z i) (Λ i) γ (hΛ i) hγ).inv.posSemidef.conjTranspose_mul_mul_same (X i)
  have hH₁_pd : H₁.PosDef := Matrix.PosDef.posSemidef_add hHββ_psd (Matrix.PosDef.one.smul hη)
  have hH₁inv_norm : ‖H₁⁻¹‖ ≤ η⁻¹ := by
    refine l2_opNorm_le_of_posSemidef_quad_le hH₁_pd.inv.posSemidef (inv_pos.mpr hη).le fun y ↦ ?_
    refine quad_inv_le_inv_min_mul_quad hH₁_pd hη (fun z ↦ ?_) y
    have hnn : 0 ≤ dotProduct z (hessBetaBetaLmeNegLogLik n X Z Λ γ *ᵥ z) := by
      simpa [star_trivial] using hHββ_psd.dotProduct_mulVec_nonneg z
    dsimp only [H₁]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    linarith
  set R : Matrix (Fin p) (Fin q) ℝ := hessGammaBetaLmeNegLogLik n X Z Y Λ β γ
  have hΩinv_norm : ∀ i : Fin m, ‖(omegaDiag (Z i) (Λ i) γ)⁻¹‖ ≤ lamMin⁻¹ := fun i ↦ by
    have hΩi_pd := posDef_omegaDiag (Z i) (Λ i) γ (hΛ i) hγ
    refine l2_opNorm_le_of_posSemidef_quad_le hΩi_pd.inv.posSemidef
      (inv_pos.mpr hlamMin_pos).le fun y ↦ ?_
    refine quad_inv_le_inv_min_mul_quad hΩi_pd hlamMin_pos (fun z ↦ ?_) y
    let zblk : EuclideanSpace ℝ (Σ k, Fin (n k)) :=
      WithLp.toLp 2 fun ⟨k, r⟩ ↦ if hk : k = i then z (Fin.cast (congrArg n hk) r) else 0
    have hz_norm : ‖zblk‖ ^ 2 = dotProduct z z := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
      have hterm : ∀ k : Fin m, ∑ r : Fin (n k), ‖zblk.ofLp ⟨k, r⟩‖ ^ 2 =
          if k = i then dotProduct z z else 0 := fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp [zblk, dotProduct, sq]
        · simp [zblk, hk]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hdot_blk : dotProduct zblk.ofLp (Λblk *ᵥ zblk.ofLp) = dotProduct z (Λ i *ᵥ z) := by
      have hσ : ∀ u v : (Σ k, Fin (n k)) → ℝ, dotProduct u (Λblk *ᵥ v) =
          ∑ k : Fin m, dotProduct (fun r ↦ u ⟨k, r⟩) (Λ k *ᵥ fun r ↦ v ⟨k, r⟩) := by
        intro u v
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ congrArg (u ⟨k, r⟩ * ·)
          ?_
        rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun l _ ↦ by
          dsimp only [Λblk]; rw [Matrix.blockDiagonal'_apply_ne Λ r l hk'.symm, zero_mul])
          (by simp)]
        simp [Λblk, Matrix.blockDiagonal'_apply_eq]
      rw [hσ]
      refine (Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)).trans ?_
      · simp [zblk, hk]
      · simp [zblk]
    have hΛ_le_Ω : dotProduct z (Λ i *ᵥ z) ≤ dotProduct z (omegaDiag (Z i) (Λ i) γ *ᵥ z) := by
      have hdiff : dotProduct z (omegaDiag (Z i) (Λ i) γ *ᵥ z) - dotProduct z (Λ i *ᵥ z) =
          dotProduct ((Z i)ᵀ *ᵥ z) (Matrix.diagonal γ.ofLp *ᵥ ((Z i)ᵀ *ᵥ z)) := by
        rw [omegaDiag_def, omegaMat_def, Matrix.add_mulVec, dotProduct_add, add_sub_cancel_right,
          Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose]
      have hpsd : 0 ≤ dotProduct ((Z i)ᵀ *ᵥ z) (Matrix.diagonal γ.ofLp *ᵥ ((Z i)ᵀ *ᵥ z)) := by
        simpa [star_trivial] using
          (Matrix.PosSemidef.diagonal fun j ↦ hγ j).dotProduct_mulVec_nonneg ((Z i)ᵀ *ᵥ z)
      linarith
    have hray := minEigenvalue_mul_norm_sq_le_dotProduct Λblk hΛblk_herm zblk
    rw [hz_norm, hdot_blk] at hray
    exact hray.trans hΛ_le_Ω
  have hR_norm : ‖R‖ ≤ lamMin⁻¹ ^ 2 * ‖stackedX n X‖ * ‖stackedZ n Z‖ ^ 2 *
      ‖residualVec n X Y β‖ := by
    let res : ∀ i, Euc (n i) := fun i ↦ WithLp.toLp 2 (X i *ᵥ β.ofLp - (Y i).ofLp)
    let Ωinv : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun i ↦ (omegaDiag (Z i) (Λ i) γ)⁻¹
    have hΩsymm : ∀ i, (Ωinv i)ᵀ = Ωinv i := fun i ↦ by
      simp only [Ωinv, omegaDiag_def, Matrix.transpose_nonsing_inv, omegaMat_transpose,
        Matrix.diagonal_transpose, (hΛ i).isHermitian.isSymm.eq]
    have hR_eq : R = -∑ i : Fin m, (X i)ᵀ * Ωinv i * Z i *
        Matrix.diagonal ((Z i)ᵀ *ᵥ (Ωinv i *ᵥ (res i).ofLp)) := by
      rw [show R = (hessBetaGammaLmeNegLogLik n X Z Y Λ β γ)ᵀ from
        hessGammaBetaLmeNegLogLik_def n X Z Y Λ β γ, hessBetaGammaLmeNegLogLik_def,
        Matrix.transpose_neg, Matrix.transpose_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Ωinv, omegaDiag_def] at hΩsymm ⊢
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        hΩsymm i, Matrix.mul_assoc, res]
    have hres_sq : Real.sqrt (∑ i : Fin m, ‖res i‖ ^ 2) = ‖residualVec n X Y β‖ := by
      have hsq : ∑ i : Fin m, ‖res i‖ ^ 2 = ‖residualVec n X Y β‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [res, residualVec_apply]
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hR_eq, ← hres_sq]
    exact l2_opNorm_hessGammaBeta_sum_le n X Z Ωinv res (inv_pos.mpr hlamMin_pos).le hΩinv_norm
  exact (Matrix.l2_opNorm_mul H₁⁻¹ R).trans <|
    (mul_le_mul hH₁inv_norm hR_norm (norm_nonneg _) (inv_pos.mpr hη).le).trans_eq (by ring)

end NormBounds

end Papers.arxiv_2209_10575
