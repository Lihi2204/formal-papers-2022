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
public import Papers.arxiv_2209_10575.SolutionJacobianBounds
public import Papers.arxiv_2209_10575.WeakConvexity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Primal-Dual KKT Solution Map, Implicit Differentiability, and Operator-Norm Bounds

Formalization under standard Lean axioms of the primal-dual KKT solution mapping
$\widehat{\mathcal{S}}_{\eta,\mu}$, local $C^r$ smoothness and explicit Jacobian formulas under
strict complementary slackness, global $C^r$ smoothness for $\mu > 0$, $\ell^2$ Fréchet derivative
norm estimates, and an explicit counterexample refuting global differentiability when $\mu = 0$
(Aravkin, Burke, Sholokhov, and Zheng, `arXiv:2209.10575v1`).

## Main declarations

- **Primal-dual KKT mapping (`\eqref{eq:hSS}`)**: `kktSolMap`, `kktSolMap_def`, `kktSolMap_fst`,
  `kktSolMap_snd_fst`, `kktSolMap_eq_iff`, `kktSystemMap_kktSolMap`, `kktSolMap_nonneg`,
  `kktSolMap_pos_of_pos`.
- **Local implicit differentiability (`thm:diff sol map`)**:
  `contDiffAt_kktSolMap_of_strictComplementarySlackness`,
  `contDiffAt_relaxedSolMap_of_strictComplementarySlackness`,
  `eventually_strictComplementarySlackness_kktSolMap`,
  `hasStrictFDerivAt_kktSolMap_of_strictComplementarySlackness`,
  `fderiv_kktSolMap_eq_kktSystemInverseMatrix`,
  `hasStrictFDerivAt_relaxedSolMap_of_strictComplementarySlackness`,
  `fderiv_relaxedSolMap_eq_toBlocks₁₁`,
  `exists_open_nhds_contDiffOn_kktSolMap_and_relaxedSolMap`.
- **Global smoothness (`0 < μ`) and norm bounds**: `contDiff_kktSolMap_of_pos`,
  `contDiff_relaxedSolMap_of_pos`, `fderiv_relaxedSolMap_L2_eq`, `norm_fderiv_relaxedSolMap_L2_eq`,
  `opNorm_fderiv_relaxedSolMap_L2_le_repaired`, `opNorm_fderiv_relaxedSolMap_L2_le`,
  `opNorm_fderiv_relaxedSolMap_L2_le_lip_bd1`, `opNorm_fderiv_relaxedSolMap_L2_le_lip_bd2`,
  `opNorm_fderiv_relaxedSolMap_prod_le`.
- **Erratum disproof (`μ = 0`)**: `not_differentiableAt_relaxedSolMap_of_mu_zero`,
  `not_differentiableAt_kktSolMap_of_mu_zero`.

## Source correspondence

`FS-Theory.tex` (`arXiv:2209.10575v1`), Section 5.4:
`\eqref{eq:hSS}` (L1739–1743), `thm:diff sol map` (L1734–1774), `\eqref{eq:grad S bound}`,
`\eqref{eq:S lip bd 1}`, and `\eqref{eq:S lip bd 2}` (L1811–1887).

## Formalization notes

- `thm:diff sol map` (`FS-Theory.tex:1772–1773`) claims global $C^1$ differentiability on
  $\mathbb{R}^p \times \mathbb{R}^q$ without qualification. This fails at $\mu = 0$ when strict
  complementary slackness fails ($\hat\gamma_i = \hat v_i = 0$);
  `not_differentiableAt_relaxedSolMap_of_mu_zero` and `not_differentiableAt_kktSolMap_of_mu_zero`
  build an explicit $(1,1,1,1)$ model with $\mathcal{S}_{\eta,0}(0,t) = (0, \max(0,t))$.
- `FS-Theory.tex:1736` writes $(\eta,\mu) \in \mathbb{R}_+ \times \mathbb{R}_+$ rather than
  `weakConvexityBarEta n Z Λ _ < η` and `0 ≤ μ` (or `0 < μ`).
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped Topology Matrix.Norms.L2Operator

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

section ModelParams

variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-! ### Primal-Dual KKT Solution Mapping (`\eqref{eq:hSS}`) -/

/-- Primal-dual KKT solution mapping $\widehat{\mathcal{S}}_{\eta,\mu}(\tilde\beta, \tilde\gamma)
= (\hat\beta, \hat\gamma, \hat v)$ extending `relaxedSolMap` with its unique nonnegative KKT
multiplier $\hat v \in \mathbb{R}_+^q$. -/
noncomputable def kktSolMap (η μ : ℝ) (w : Euc p × Euc q) : Euc p × Euc q × Euc q :=
  let x := relaxedSolMap n X Z Y Λ η μ w
  (x.1, x.2, by
    classical
    exact if h : ∃ v : Euc q, (∀ i, 0 ≤ v i) ∧ kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
        (gradGammaLmeNegLogLik n X Z Y Λ) η μ (x.1, x.2, v) w = 0 then h.choose else 0)

/-- Definitional unfolding of `kktSolMap`. -/
theorem kktSolMap_def (η μ : ℝ) (w : Euc p × Euc q) :
    kktSolMap n X Z Y Λ η μ w =
      let x := relaxedSolMap n X Z Y Λ η μ w
      (x.1, x.2, @dite _ (∃ v : Euc q, (∀ i, 0 ≤ v i) ∧ kktSystemMap
          (gradBetaLmeNegLogLik n X Z Y Λ) (gradGammaLmeNegLogLik n X Z Y Λ) η μ (x.1, x.2, v) w
          = 0) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)) := by rfl

/-- First primal component $\hat\beta$ of `kktSolMap` agrees unconditionally with
`relaxedSolMap`. -/
@[simp, grind =] theorem kktSolMap_fst (η μ : ℝ) (w : Euc p × Euc q) :
    (kktSolMap n X Z Y Λ η μ w).1 = (relaxedSolMap n X Z Y Λ η μ w).1 := by rfl

/-- Second primal component $\hat\gamma$ of `kktSolMap` agrees unconditionally with
`relaxedSolMap`. -/
@[simp, grind =] theorem kktSolMap_snd_fst (η μ : ℝ) (w : Euc p × Euc q) :
    (kktSolMap n X Z Y Λ η μ w).2.1 = (relaxedSolMap n X Z Y Λ η μ w).2 := by rfl

private lemma kktSolMap_v_spec (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    (∀ i, 0 ≤ (kktSolMap n X Z Y Λ η μ w).2.2 i) ∧
      kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
        (gradGammaLmeNegLogLik n X Z Y Λ) η μ (kktSolMap n X Z Y Λ η μ w) w = 0 := by
  have hex := (existsUnique_kktMultiplier_relaxedSolMap n X Z Y Λ hΛ hη hμ w).exists
  rw [kktSolMap_def]; dsimp only; split_ifs with h; exacts [h.choose_spec, absurd hex h]

/-- Characterization `\eqref{eq:hSS}`: `z = kktSolMap ... w` if and only if `z.2.1` and
`z.2.2` are entrywise nonnegative and `kktSystemMap ... z w = 0`. -/
theorem kktSolMap_eq_iff (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (z : Euc p × Euc q × Euc q) (w : Euc p × Euc q) :
    z = kktSolMap n X Z Y Λ η μ w ↔
      (∀ i, 0 ≤ z.2.1 i) ∧ (∀ i, 0 ≤ z.2.2 i) ∧
        kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
          (gradGammaLmeNegLogLik n X Z Y Λ) η μ z w = 0 := by
  refine ⟨?_, ?_⟩
  · rintro rfl; have hv := kktSolMap_v_spec n X Z Y Λ hΛ hη hμ w
    exact ⟨relaxedSolMap_mem_nonnegCone n X Z Y Λ hΛ hη hμ w, hv.1, hv.2⟩
  · rcases z with ⟨β, γ, v⟩; rintro ⟨hγ, hv, hG⟩
    have hsol := (relaxedSolMap_eq_iff_kkt n X Z Y Λ hΛ hη hμ β γ w).mpr ⟨hγ, v, hv, hG⟩
    have hGk : kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ) (gradGammaLmeNegLogLik n X Z Y Λ) η μ
        (β, γ, (kktSolMap n X Z Y Λ η μ w).2.2) w = 0 := by
      have h0 := (kktSolMap_v_spec n X Z Y Λ hΛ hη hμ w).2
      rwa [show kktSolMap n X Z Y Λ η μ w = (β, γ, (kktSolMap n X Z Y Λ η μ w).2.2) from
        Prod.ext (by rw [kktSolMap_fst, hsol]) (Prod.ext (by rw [kktSolMap_snd_fst, hsol]) rfl)]
        at h0
    exact Prod.ext (by rw [kktSolMap_fst, hsol])
      (Prod.ext (by rw [kktSolMap_snd_fst, hsol]) (kktMultiplier_unique hG hGk))

/-- `kktSolMap` solves the KKT residual equation `kktSystemMap ... = 0`. -/
theorem kktSystemMap_kktSolMap (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ)
      (gradGammaLmeNegLogLik n X Z Y Λ) η μ (kktSolMap n X Z Y Λ η μ w) w = 0 :=
  (kktSolMap_v_spec n X Z Y Λ hΛ hη hμ w).2

/-- Entrywise nonnegativity of the `γ` and `v` components of `kktSolMap`. -/
theorem kktSolMap_nonneg (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    (∀ i, 0 ≤ (kktSolMap n X Z Y Λ η μ w).2.1 i) ∧
      (∀ i, 0 ≤ (kktSolMap n X Z Y Λ η μ w).2.2 i) :=
  ⟨relaxedSolMap_mem_nonnegCone n X Z Y Λ hΛ hη hμ w,
    (kktSolMap_v_spec n X Z Y Λ hΛ hη hμ w).1⟩

/-- Strict positivity, multiplier formula `v i = μ / γ i`, and automatic strict complementary
slackness for `kktSolMap` when `0 < μ`. -/
theorem kktSolMap_pos_of_pos (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (w : Euc p × Euc q) :
    let z := kktSolMap n X Z Y Λ η μ w
    (∀ i, 0 < z.2.1 i) ∧ (∀ i, 0 < z.2.2 i) ∧ (∀ i, z.2.2 i = μ / z.2.1 i) ∧
      StrictComplementarySlackness z.2.1 z.2.2 := by
  intro z; obtain ⟨hγ, hv⟩ := kktSolMap_nonneg n X Z Y Λ hΛ hη hμ.le w
  have hcompl : ∀ i, z.2.2 i * z.2.1 i = μ := ((kktSystemMap_eq_zero_iff
    (gradBetaLmeNegLogLik n X Z Y Λ) (gradGammaLmeNegLogLik n X Z Y Λ) η μ z.1 w.1 z.2.1 z.2.2
    w.2).mp (kktSystemMap_kktSolMap n X Z Y Λ hΛ hη hμ.le w)).2.2
  obtain ⟨hγ_pos, hv_pos, hscs⟩ := strictComplementarySlackness_of_mul_eq_pos hγ hv hμ hcompl
  exact ⟨hγ_pos, hv_pos, fun i ↦ eq_div_of_mul_eq (hγ_pos i).ne' (hcompl i), hscs⟩

/-! ### Local Implicit Function Theorem and Derivative Formulas (`thm:diff sol map`) -/

private noncomputable def kktResidualAtParam (η μ : ℝ)
    (u : (Euc p × Euc q) × (Euc p × Euc q × Euc q)) : Euc p × Euc q × Euc q :=
  kktSystemMap (gradBetaLmeNegLogLik n X Z Y Λ) (gradGammaLmeNegLogLik n X Z Y Λ) η μ u.2 u.1

private lemma contDiffAt_kktResidualAtParam {r : WithTop ℕ∞} (hΛ : ∀ i, (Λ i).PosDef)
    (η μ : ℝ) {w₀ : Euc p × Euc q} {z₀ : Euc p × Euc q × Euc q} (hz₀ : ∀ i, 0 ≤ z₀.2.1 i) :
    ContDiffAt ℝ r (kktResidualAtParam n X Z Y Λ η μ) (w₀, z₀) :=
  (contDiffAt_kktSystemMap_lme (r := r) n X Z Y Λ η μ w₀
    (nonnegCone_subset_lmePosDefDomain n Z Λ hΛ hz₀)).comp (w₀, z₀)
    (ContinuousLinearEquiv.prodComm ℝ (Euc p × Euc q) (Euc p × Euc q × Euc q)).contDiff.contDiffAt

private noncomputable def lmeHessCLM (z₀ : Euc p × Euc q × Euc q) :
    (Euc p × Euc q) →L[ℝ] (Euc p × Euc q) :=
  EuclideanSpace.sumEquivProd.toContinuousLinearMap.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (hessLmeDiagNegLogLik n X Z Y Λ z₀.1 z₀.2.1)).comp
      EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap)

private lemma hasStrictFDerivAt_kktResidualAtParam (hΛ : ∀ i, (Λ i).PosDef) (η μ : ℝ)
    {w₀ : Euc p × Euc q} {z₀ : Euc p × Euc q × Euc q} (hz₀ : ∀ i, 0 ≤ z₀.2.1 i) :
    let D := lmeHessCLM n X Z Y Λ z₀
    let swapL : ((Euc p × Euc q) × (Euc p × Euc q × Euc q)) →L[ℝ]
        ((Euc p × Euc q × Euc q) × (Euc p × Euc q)) :=
      (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)
    HasStrictFDerivAt (kktResidualAtParam n X Z Y Λ η μ)
      ((fderivKktSystemMap ((ContinuousLinearMap.fst ℝ (Euc p) (Euc q)).comp D)
        ((ContinuousLinearMap.snd ℝ (Euc p) (Euc q)).comp D) η z₀).comp swapL) (w₀, z₀) := by
  intro D swapL; exact (fderivKktSystemMap_lme n X Z Y Λ η μ w₀
    (nonnegCone_subset_lmePosDefDomain n Z Λ hΛ hz₀)).comp (w₀, z₀) swapL.hasStrictFDerivAt

private lemma fderiv_kktResidualAtParam_comp_inl (hΛ : ∀ i, (Λ i).PosDef) (η μ : ℝ)
    {w₀ : Euc p × Euc q} {z₀ : Euc p × Euc q × Euc q} (hz₀ : ∀ i, 0 ≤ z₀.2.1 i)
    (dw : Euc p × Euc q) :
    (fderiv ℝ (kktResidualAtParam n X Z Y Λ η μ) (w₀, z₀) ∘L
      ContinuousLinearMap.inl ℝ (Euc p × Euc q) (Euc p × Euc q × Euc q)) dw =
      (-(η • dw.1), -(η • dw.2), 0) := by
  rw [(hasStrictFDerivAt_kktResidualAtParam n X Z Y Λ hΛ η μ (w₀ := w₀) hz₀).hasFDerivAt.fderiv]
  ext i <;> simp [← Prod.zero_eq_mk]

private noncomputable def kktLeftCLE (hΛ : ∀ i, (Λ i).PosDef) {η : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    {z₀ : Euc p × Euc q × Euc q} (hzγ : ∀ i, 0 ≤ z₀.2.1 i) (hzv : ∀ i, 0 ≤ z₀.2.2 i)
    (hscs : StrictComplementarySlackness z₀.2.1 z₀.2.2) :
    (Euc p × Euc q × Euc q) ≃L[ℝ] (Euc p × Euc q × Euc q) :=
  let J := jacobianKktSystemMap (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1) z₀.2.1 z₀.2.2
  let eJ := J.toEuclideanCLE ((Matrix.isUnit_iff_isUnit_det J).mp
    ((isUnit_jacobianKktSystemMap_lme_iff n X Z Y Λ hΛ hzγ hzv hη).mpr hscs)).ne_zero
  (kktTripleEquiv p q).trans (eJ.trans (kktTripleEquiv p q).symm)

private lemma fderiv_kktResidualAtParam_comp_inr_eq (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (w₀ : Euc p × Euc q) {z₀ : Euc p × Euc q × Euc q}
    (hzγ : ∀ i, 0 ≤ z₀.2.1 i) (hzv : ∀ i, 0 ≤ z₀.2.2 i)
    (hscs : StrictComplementarySlackness z₀.2.1 z₀.2.2) :
    fderiv ℝ (kktResidualAtParam n X Z Y Λ η μ) (w₀, z₀) ∘L
        ContinuousLinearMap.inr ℝ (Euc p × Euc q) (Euc p × Euc q × Euc q) =
      (kktLeftCLE n X Z Y Λ hΛ hη hzγ hzv hscs :
        (Euc p × Euc q × Euc q) →L[ℝ] (Euc p × Euc q × Euc q)) := by
  rw [(hasStrictFDerivAt_kktResidualAtParam n X Z Y Λ hΛ η μ (w₀ := w₀) hzγ).hasFDerivAt.fderiv]
  apply ContinuousLinearMap.ext; intro dz
  have hleft : fderivKktSystemMap
      ((ContinuousLinearMap.fst ℝ (Euc p) (Euc q)).comp (lmeHessCLM n X Z Y Λ z₀))
      ((ContinuousLinearMap.snd ℝ (Euc p) (Euc q)).comp (lmeHessCLM n X Z Y Λ z₀))
      η z₀ (dz, 0) = fderivKktSystemMapLeft
        ((ContinuousLinearMap.fst ℝ (Euc p) (Euc q)).comp (lmeHessCLM n X Z Y Λ z₀))
        ((ContinuousLinearMap.snd ℝ (Euc p) (Euc q)).comp (lmeHessCLM n X Z Y Λ z₀))
        η z₀ dz := by ext <;> simp
  apply (kktTripleEquiv p q).injective
  change kktTripleEquiv p q (fderivKktSystemMap _ _ η z₀ (dz, 0)) =
    kktTripleEquiv p q (kktLeftCLE n X Z Y Λ hΛ hη hzγ hzv hscs dz)
  rw [hleft]; dsimp only [lmeHessCLM, kktLeftCLE, ContinuousLinearEquiv.trans_apply]
  rw [fderivKktSystemMapLeft_lme_eq_jacobian n X Z Y Λ η z₀ dz,
    ContinuousLinearEquiv.apply_symm_apply, Matrix.toEuclideanCLE_apply]

private lemma kktLeftCLE_symm_apply (hΛ : ∀ i, (Λ i).PosDef) {η : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    {z₀ : Euc p × Euc q × Euc q} (hzγ : ∀ i, 0 ≤ z₀.2.1 i) (hzv : ∀ i, 0 ≤ z₀.2.2 i)
    (hscs : StrictComplementarySlackness z₀.2.1 z₀.2.2) (y : Euc p × Euc q × Euc q) :
    (kktLeftCLE n X Z Y Λ hΛ hη hzγ hzv hscs).symm y =
      (kktTripleEquiv p q).symm (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1) z₀.2.1 z₀.2.2)
        (kktTripleEquiv p q y)) := by
  dsimp only [kktLeftCLE]
  simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
    Matrix.toEuclideanCLE_symm_apply,
    inv_jacobianKktSystemMap_lme_eq n X Z Y Λ hΛ (β := z₀.1) hzγ hzv hη hscs]; rfl

private lemma kktResidualAtParam_inr_isInvertible (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w₀ : Euc p × Euc q}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w₀).2.1 (kktSolMap n X Z Y Λ η μ w₀).2.2) :
    (fderiv ℝ (kktResidualAtParam n X Z Y Λ η μ) (w₀, kktSolMap n X Z Y Λ η μ w₀) ∘L
      ContinuousLinearMap.inr ℝ (Euc p × Euc q) (Euc p × Euc q × Euc q)).IsInvertible := by
  have hz := kktSolMap_nonneg n X Z Y Λ hΛ hη hμ w₀
  rw [fderiv_kktResidualAtParam_comp_inr_eq n X Z Y Λ hΛ hη w₀ hz.1 hz.2 hscs]
  exact ContinuousLinearMap.isInvertible_equiv

private lemma eventually_implicitFunction_eq_kktSolMap (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w₀ : Euc p × Euc q}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w₀).2.1 (kktSolMap n X Z Y Λ η μ w₀).2.2) :
    let hz := kktSolMap_nonneg n X Z Y Λ hΛ hη hμ w₀
    let cdf := contDiffAt_kktResidualAtParam (r := ⊤) n X Z Y Λ hΛ η μ (w₀ := w₀) hz.1
    let if₂ := kktResidualAtParam_inr_isInvertible n X Z Y Λ hΛ hη hμ hscs
    let z := cdf.implicitFunction (by simp) if₂
    ∀ᶠ w in 𝓝 w₀,
      z w = kktSolMap n X Z Y Λ η μ w ∧
        StrictComplementarySlackness
          (kktSolMap n X Z Y Λ η μ w).2.1 (kktSolMap n X Z Y Λ η μ w).2.2 := by
  intro hz cdf if₂ z
  let z₀ := kktSolMap n X Z Y Λ η μ w₀
  have hG_ev : ∀ᶠ w in 𝓝 w₀, kktResidualAtParam n X Z Y Λ η μ (w, z w) = 0 :=
    (cdf.eventually_apply_implicitFunction (by simp) if₂).mono
      fun _ hw ↦ hw.trans (kktSystemMap_kktSolMap n X Z Y Λ hΛ hη hμ w₀)
  have hz_cont := (cdf.contDiffAt_implicitFunction (by simp) if₂).continuousAt
  have hz_self : z w₀ = z₀ := cdf.implicitFunction_apply_self (by simp) if₂
  have hcoord : ∀ i : Fin q, ∀ᶠ w in 𝓝 w₀,
      0 ≤ (z w).2.1 i ∧ 0 ≤ (z w).2.2 i ∧ 0 < (z w).2.2 i + (z w).2.1 i := fun i ↦ by
    have hcont2 : ContinuousAt (fun w ↦ (z w).2) w₀ := continuous_snd.continuousAt.comp hz_cont
    rcases lt_or_ge 0 (z₀.2.1 i) with hγ_pos | hγ_le
    · have hev : ∀ᶠ w in 𝓝 w₀, 0 < (z w).2.1 i :=
        ((EuclideanSpace.proj i).continuous.continuousAt.comp
          (continuous_fst.continuousAt.comp hcont2)).eventually
          (lt_mem_nhds (by simpa [hz_self] using hγ_pos))
      filter_upwards [hev, hG_ev] with w hwγ hwG
      have hc := ((kktSystemMap_eq_zero_iff _ _ _ _ _ _ _ _ _).mp hwG).2.2 i
      exact ⟨hwγ.le, by nlinarith, add_pos_of_nonneg_of_pos (by nlinarith) hwγ⟩
    · have hv_pos : 0 < z₀.2.2 i := by
        linarith [le_antisymm hγ_le (hz.1 i), strictComplementarySlackness_iff.mp hscs i]
      have hev : ∀ᶠ w in 𝓝 w₀, 0 < (z w).2.2 i :=
        ((EuclideanSpace.proj i).continuous.continuousAt.comp
          (continuous_snd.continuousAt.comp hcont2)).eventually
          (lt_mem_nhds (by simpa [hz_self] using hv_pos))
      filter_upwards [hev, hG_ev] with w hwv hwG
      have hc := ((kktSystemMap_eq_zero_iff _ _ _ _ _ _ _ _ _).mp hwG).2.2 i
      exact ⟨by nlinarith, hwv.le, add_pos_of_pos_of_nonneg hwv (by nlinarith)⟩
  filter_upwards [hG_ev, Filter.eventually_all.mpr hcoord] with w hwG hwc
  have heq := (kktSolMap_eq_iff n X Z Y Λ hΛ hη hμ (z w) w).mpr
    ⟨fun i ↦ (hwc i).1, fun i ↦ (hwc i).2.1, hwG⟩
  exact ⟨heq, strictComplementarySlackness_iff.mpr fun i ↦ heq ▸ (hwc i).2.2⟩

/-- Local $C^r$ smoothness (for every `r : WithTop ℕ∞`) of the primal-dual KKT solution mapping
`kktSolMap` at any `w₀` satisfying `StrictComplementarySlackness`. -/
theorem contDiffAt_kktSolMap_of_strictComplementarySlackness {r : WithTop ℕ∞}
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w₀ : Euc p × Euc q}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w₀).2.1 (kktSolMap n X Z Y Λ η μ w₀).2.2) :
    ContDiffAt ℝ r (kktSolMap n X Z Y Λ η μ) w₀ := by
  let hz := kktSolMap_nonneg n X Z Y Λ hΛ hη hμ w₀
  let cdf := contDiffAt_kktResidualAtParam (r := ⊤) n X Z Y Λ hΛ η μ (w₀ := w₀) hz.1
  have htop := cdf.contDiffAt_implicitFunction (by simp)
    (kktResidualAtParam_inr_isInvertible n X Z Y Λ hΛ hη hμ hscs)
  exact (htop.congr_of_eventuallyEq (Filter.Eventually.mono
    (eventually_implicitFunction_eq_kktSolMap n X Z Y Λ hΛ hη hμ hscs)
    fun _ h ↦ h.1.symm)).of_le le_top

/-- Local $C^r$ smoothness (for every `r : WithTop ℕ∞`) of the primal solution mapping
`relaxedSolMap` at any `w₀` satisfying `StrictComplementarySlackness`. -/
theorem contDiffAt_relaxedSolMap_of_strictComplementarySlackness {r : WithTop ℕ∞}
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w₀ : Euc p × Euc q}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w₀).2.1 (kktSolMap n X Z Y Λ η μ w₀).2.2) :
    ContDiffAt ℝ r (relaxedSolMap n X Z Y Λ η μ) w₀ := by
  have hk := contDiffAt_kktSolMap_of_strictComplementarySlackness (r := r) n X Z Y Λ hΛ hη hμ hscs
  exact (hk.fst.prodMk hk.snd.fst).congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    Prod.ext (kktSolMap_fst n X Z Y Λ η μ w).symm (kktSolMap_snd_fst n X Z Y Λ η μ w).symm)

/-- Strict complementary slackness persists on a neighborhood of any `w₀` at which it holds. -/
theorem eventually_strictComplementarySlackness_kktSolMap (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w₀ : Euc p × Euc q}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w₀).2.1 (kktSolMap n X Z Y Λ η μ w₀).2.2) :
    ∀ᶠ w in 𝓝 w₀, StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w).2.1 (kktSolMap n X Z Y Λ η μ w).2.2 :=
  (eventually_implicitFunction_eq_kktSolMap n X Z Y Λ hΛ hη hμ hscs).mono fun _ h ↦ h.2

/-- Strict Fréchet differentiability and exact KKT inverse derivative formula for `kktSolMap` at
any point `w₀` satisfying `StrictComplementarySlackness`. -/
theorem hasStrictFDerivAt_kktSolMap_of_strictComplementarySlackness
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w₀ : Euc p × Euc q}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w₀).2.1 (kktSolMap n X Z Y Λ η μ w₀).2.2) :
    let z₀ := kktSolMap n X Z Y Λ η μ w₀
    let pad : (Euc p × Euc q) →L[ℝ] (Euc p × Euc q × Euc q) :=
      (ContinuousLinearMap.fst ℝ (Euc p) (Euc q)).prod
        ((ContinuousLinearMap.snd ℝ (Euc p) (Euc q)).prod 0)
    let L : (Euc p × Euc q) →L[ℝ] (Euc p × Euc q × Euc q) :=
      (kktTripleEquiv p q).symm.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (η • kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1)
            z₀.2.1 z₀.2.2)).comp
          ((kktTripleEquiv p q).toContinuousLinearMap.comp pad))
    HasStrictFDerivAt (kktSolMap n X Z Y Λ η μ) L w₀ := by
  intro z₀ pad L
  let hz := kktSolMap_nonneg n X Z Y Λ hΛ hη hμ w₀
  let cdf := contDiffAt_kktResidualAtParam (r := ⊤) n X Z Y Λ hΛ η μ (w₀ := w₀) hz.1
  have hs := (cdf.hasStrictFDerivAt_implicitFunction (by simp)
    (kktResidualAtParam_inr_isInvertible n X Z Y Λ hΛ hη hμ hscs)).congr_of_eventuallyEq
    (Filter.Eventually.mono
      (eventually_implicitFunction_eq_kktSolMap n X Z Y Λ hΛ hη hμ hscs) fun _ h ↦ h.1)
  have hL : -(fderiv ℝ (kktResidualAtParam n X Z Y Λ η μ) (w₀, z₀) ∘L
      ContinuousLinearMap.inr ℝ (Euc p × Euc q) (Euc p × Euc q × Euc q)).inverse ∘L
      (fderiv ℝ (kktResidualAtParam n X Z Y Λ η μ) (w₀, z₀) ∘L
        ContinuousLinearMap.inl ℝ (Euc p × Euc q) (Euc p × Euc q × Euc q)) = L := by
    apply ContinuousLinearMap.ext; intro dw
    rw [neg_apply, ContinuousLinearMap.comp_apply,
      fderiv_kktResidualAtParam_comp_inr_eq n X Z Y Λ hΛ (μ := μ) hη w₀ hz.1 hz.2 hscs,
      ContinuousLinearMap.inverse_equiv,
      fderiv_kktResidualAtParam_comp_inl n X Z Y Λ hΛ η μ hz.1 dw,
      ContinuousLinearEquiv.coe_coe, kktLeftCLE_symm_apply n X Z Y Λ hΛ hη hz.1 hz.2 hscs]
    have hneg : -(kktTripleEquiv p q (-(η • dw.1), -(η • dw.2), (0 : Euc q))) =
        η • kktTripleEquiv p q (pad dw) := by
      apply PiLp.ext; rintro ((i | j) | k) <;> simp [pad]
    rw [← map_neg, ← map_neg, hneg, map_smul, map_smul]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      map_smul, smul_apply]; rfl
  rw [hL] at hs; exact hs

/-- Explicit Jacobian formula for `fderiv ℝ (kktSolMap ...) w₀` under `kktTripleEquiv` and
`StrictComplementarySlackness`. -/
theorem fderiv_kktSolMap_eq_kktSystemInverseMatrix (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w₀ : Euc p × Euc q}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w₀).2.1 (kktSolMap n X Z Y Λ η μ w₀).2.2)
    (dw : Euc p × Euc q) :
    let z₀ := kktSolMap n X Z Y Λ η μ w₀
    kktTripleEquiv p q (fderiv ℝ (kktSolMap n X Z Y Λ η μ) w₀ dw) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (η • kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1) z₀.2.1 z₀.2.2)
        (WithLp.toLp 2 (Sum.elim (EuclideanSpace.sumEquivProd.symm dw).ofLp (0 : Fin q → ℝ))) := by
  intro z₀
  rw [(hasStrictFDerivAt_kktSolMap_of_strictComplementarySlackness
    n X Z Y Λ hΛ hη hμ hscs).hasFDerivAt.fderiv]
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  congr 1; apply PiLp.ext; rintro ((i | j) | k) <;> simp [kktTripleEquiv_apply]

/-- Strict Fréchet differentiability of `relaxedSolMap` at any `w₀` satisfying
`StrictComplementarySlackness`, with Jacobian equal to
$\eta ((\nabla G_{\eta,\mu})^{-1})_{11}$. -/
theorem hasStrictFDerivAt_relaxedSolMap_of_strictComplementarySlackness
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w₀ : Euc p × Euc q}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w₀).2.1 (kktSolMap n X Z Y Λ η μ w₀).2.2) :
    let z₀ := kktSolMap n X Z Y Λ η μ w₀
    HasStrictFDerivAt (relaxedSolMap n X Z Y Λ η μ)
      (EuclideanSpace.sumEquivProd.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (η • (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1)
            z₀.2.1 z₀.2.2).toBlocks₁₁)).comp
          EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap)) w₀ := by
  intro z₀
  let π₁₂ : (Euc p × Euc q × Euc q) →L[ℝ] (Euc p × Euc q) :=
    (ContinuousLinearMap.fst ℝ (Euc p) (Euc q × Euc q)).prod
      ((ContinuousLinearMap.fst ℝ (Euc q) (Euc q)).comp
        (ContinuousLinearMap.snd ℝ (Euc p) (Euc q × Euc q)))
  have hk := hasStrictFDerivAt_kktSolMap_of_strictComplementarySlackness n X Z Y Λ hΛ hη hμ hscs
  have hs := (π₁₂.hasStrictFDerivAt.comp w₀ hk).congr_of_eventuallyEq (Eventually.of_forall fun w ↦
    Prod.ext (kktSolMap_fst n X Z Y Λ η μ w).symm (kktSolMap_snd_fst n X Z Y Λ η μ w).symm)
  have hL : π₁₂.comp (fderiv ℝ (kktSolMap n X Z Y Λ η μ) w₀) =
      EuclideanSpace.sumEquivProd.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (η • (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1)
            z₀.2.1 z₀.2.2).toBlocks₁₁)).comp
          EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext; intro dw
    apply (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin p) (κ := Fin q)).symm.injective
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    let df := fderiv ℝ (kktSolMap n X Z Y Λ η μ) w₀ dw
    have hkt := kktTripleEquiv_apply df.1 df.2.1 df.2.2
    have hf' : ∀ x : Fin p ⊕ Fin q, Sum.elim df.1.ofLp df.2.1.ofLp x =
        ((η • (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1)
          z₀.2.1 z₀.2.2).toBlocks₁₁) *ᵥ (EuclideanSpace.sumEquivProd.symm dw).ofLp) x := by
      intro x
      have hf := congrFun (congrArg WithLp.ofLp
        (fderiv_kktSolMap_eq_kktSystemInverseMatrix n X Z Y Λ hΛ hη hμ hscs dw)) (Sum.inl x)
      change (kktTripleEquiv p q df).ofLp (Sum.inl x) = _ at hf
      rw [hkt, Sum.elim_inl] at hf; rw [hf, Matrix.ofLp_toEuclideanCLM]; dsimp only [z₀]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
        Matrix.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.of_apply]
    apply PiLp.ext; rintro (i | j)
    · simpa [π₁₂, df, Matrix.smul_mulVec] using hf' (Sum.inl i)
    · simpa [π₁₂, df, Matrix.smul_mulVec] using hf' (Sum.inr j)
  rw [← hL, hk.hasFDerivAt.fderiv]; exact hs

/-- Exact Jacobian formula `fderiv ℝ (relaxedSolMap ...) w₀` as
$\eta ((\nabla G_{\eta,\mu})^{-1})_{11}$ conjugated by `EuclideanSpace.sumEquivProd`. -/
theorem fderiv_relaxedSolMap_eq_toBlocks₁₁ (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w₀ : Euc p × Euc q}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w₀).2.1 (kktSolMap n X Z Y Λ η μ w₀).2.2) :
    let z₀ := kktSolMap n X Z Y Λ η μ w₀
    fderiv ℝ (relaxedSolMap n X Z Y Λ η μ) w₀ =
      EuclideanSpace.sumEquivProd.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (η • (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1)
            z₀.2.1 z₀.2.2).toBlocks₁₁)).comp
          EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap) :=
  (hasStrictFDerivAt_relaxedSolMap_of_strictComplementarySlackness
    n X Z Y Λ hΛ hη hμ hscs).hasFDerivAt.fderiv

/-- Neighborhood form of `thm:diff sol map` (`FS-Theory.tex:1748–1771`): around any `w₀`
satisfying strict complementary slackness, there exists an open neighborhood `U` on which
`kktSolMap` and `relaxedSolMap` are $C^r$ and strict complementary slackness persists. -/
theorem exists_open_nhds_contDiffOn_kktSolMap_and_relaxedSolMap {r : WithTop ℕ∞}
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w₀ : Euc p × Euc q}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w₀).2.1 (kktSolMap n X Z Y Λ η μ w₀).2.2) :
    ∃ U : Set (Euc p × Euc q), IsOpen U ∧ w₀ ∈ U ∧
      ContDiffOn ℝ r (kktSolMap n X Z Y Λ η μ) U ∧
      ContDiffOn ℝ r (relaxedSolMap n X Z Y Λ η μ) U ∧
      ∀ w ∈ U, StrictComplementarySlackness
        (kktSolMap n X Z Y Λ η μ w).2.1 (kktSolMap n X Z Y Λ η μ w).2.2 := by
  obtain ⟨U, hU_sub, hU_open, hw₀_U⟩ := mem_nhds_iff.mp
    (eventually_strictComplementarySlackness_kktSolMap n X Z Y Λ hΛ hη hμ hscs)
  exact ⟨U, hU_open, hw₀_U,
    fun w hw ↦ (contDiffAt_kktSolMap_of_strictComplementarySlackness
      n X Z Y Λ hΛ hη hμ (hU_sub hw)).contDiffWithinAt,
    fun w hw ↦ (contDiffAt_relaxedSolMap_of_strictComplementarySlackness
      n X Z Y Λ hΛ hη hμ (hU_sub hw)).contDiffWithinAt, fun _ hw ↦ hU_sub hw⟩

/-! ### Global Smoothness (`0 < μ`) and Operator-Norm Bounds -/

/-- Global $C^r$ smoothness of the primal-dual KKT solution mapping `kktSolMap` on all of
`Euc p × Euc q` when `0 < μ` (and `η > weakConvexityBarEta`). -/
theorem contDiff_kktSolMap_of_pos {r : WithTop ℕ∞} (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 < μ) :
    ContDiff ℝ r (kktSolMap n X Z Y Λ η μ) :=
  contDiff_iff_contDiffAt.mpr fun w ↦
    contDiffAt_kktSolMap_of_strictComplementarySlackness n X Z Y Λ hΛ hη hμ.le
      (kktSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ w).2.2.2

/-- Global $C^r$ smoothness of the primal solution mapping `relaxedSolMap` on all of
`Euc p × Euc q` when `0 < μ` (and `η > weakConvexityBarEta`). -/
theorem contDiff_relaxedSolMap_of_pos {r : WithTop ℕ∞} (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 < μ) :
    ContDiff ℝ r (relaxedSolMap n X Z Y Λ η μ) :=
  contDiff_iff_contDiffAt.mpr fun w ↦
    contDiffAt_relaxedSolMap_of_strictComplementarySlackness n X Z Y Λ hΛ hη hμ.le
      (kktSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ w).2.2.2

/-- Exact Fréchet derivative of the $\ell^2$-lifted solution map on `WithLp 2 (Euc p × Euc q)`
under strict complementary slackness, conjugated by `PiLp.sumPiLpEquivProdLpPiLp`. -/
theorem fderiv_relaxedSolMap_L2_eq (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w : WithLp 2 (Euc p × Euc q)}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w.ofLp).2.1 (kktSolMap n X Z Y Λ η μ w.ofLp).2.2) :
    let z₀ := kktSolMap n X Z Y Λ η μ w.ofLp
    let eSum : EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃ₗᵢ[ℝ] WithLp 2 (Euc p × Euc q) :=
      PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin p ⊕ Fin q ↦ ℝ)
    fderiv ℝ (fun u : WithLp 2 (Euc p × Euc q) ↦
        WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ u.ofLp)) w =
      (eSum.toContinuousLinearEquiv : _ →L[ℝ] _).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (η • (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1)
            z₀.2.1 z₀.2.2).toBlocks₁₁)).comp
          (eSum.symm.toContinuousLinearEquiv : _ →L[ℝ] _)) := by
  intro z₀ eSum
  let eProd := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)
  have hf_L2 : HasFDerivAt (fun u : WithLp 2 (Euc p × Euc q) ↦
      WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ u.ofLp)) _ w :=
    eProd.symm.toContinuousLinearMap.hasFDerivAt.comp w
      ((hasStrictFDerivAt_relaxedSolMap_of_strictComplementarySlackness
        n X Z Y Λ hΛ hη hμ hscs).hasFDerivAt.comp w eProd.toContinuousLinearMap.hasFDerivAt)
  rw [hf_L2.fderiv]; apply ContinuousLinearMap.ext; intro _; rfl

/-- Exact equality between the $\ell^2$ operator norm of `fderiv ℝ S_L2 w` and the matrix $\ell^2$
operator norm `‖η • (kktSystemInverseMatrix ...).toBlocks₁₁‖`. -/
theorem norm_fderiv_relaxedSolMap_L2_eq (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) {w : WithLp 2 (Euc p × Euc q)}
    (hscs : StrictComplementarySlackness
      (kktSolMap n X Z Y Λ η μ w.ofLp).2.1 (kktSolMap n X Z Y Λ η μ w.ofLp).2.2) :
    let z₀ := kktSolMap n X Z Y Λ η μ w.ofLp
    ‖fderiv ℝ (fun u : WithLp 2 (Euc p × Euc q) ↦
        WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ u.ofLp)) w‖ =
      ‖η • (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1)
        z₀.2.1 z₀.2.2).toBlocks₁₁‖ := by
  intro z₀
  let eSum : EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃ₗᵢ[ℝ] WithLp 2 (Euc p × Euc q) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin p ⊕ Fin q ↦ ℝ)
  rw [fderiv_relaxedSolMap_L2_eq n X Z Y Λ hΛ hη hμ hscs,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp eSum,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ eSum.symm,
    Matrix.l2_opNorm_toEuclideanCLM]

/-- Repaired `\eqref{eq:grad S bound}` operator-norm estimate for the $\ell^2$ Fréchet derivative
of `relaxedSolMap` when `0 < μ`. -/
theorem opNorm_fderiv_relaxedSolMap_L2_le_repaired (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (w : WithLp 2 (Euc p × Euc q)) :
    let x := relaxedSolMap n X Z Y Λ η μ w.ofLp
    let H₁ := hessBetaBetaLmeNegLogLik n X Z Λ x.2 + η • 1
    let R := hessGammaBetaLmeNegLogLik n X Z Y Λ x.1 x.2
    let H₂ := hessGammaGammaLmeNegLogLik n X Z Y Λ x.1 x.2 + η • 1
    let Hhat₂ := (H₂ - Rᵀ * H₁⁻¹ * R)⁻¹
    ‖fderiv ℝ (fun u : WithLp 2 (Euc p × Euc q) ↦
        WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ u.ofLp)) w‖ ≤
      η * (1 + ‖H₁⁻¹ * R‖) ^ 2 * max ‖H₁⁻¹‖ ‖Hhat₂‖ := by
  obtain ⟨hγ, -, hv, hscs⟩ := kktSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ w.ofLp
  rw [norm_fderiv_relaxedSolMap_L2_eq n X Z Y Λ hΛ hη hμ.le hscs]
  exact norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_repaired n X Z Y Λ hΛ hγ hη hμ hv

/-- Strong `\eqref{eq:S lip bd 1}` bound `‖fderiv ℝ S_L2 w‖ ≤ η / (η - barEta)` when `0 < μ`. -/
theorem opNorm_fderiv_relaxedSolMap_L2_le (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (w : WithLp 2 (Euc p × Euc q)) :
    ‖fderiv ℝ (fun u : WithLp 2 (Euc p × Euc q) ↦
        WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ u.ofLp)) w‖ ≤
      η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) := by
  obtain ⟨hγ, -, hv, hscs⟩ := kktSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ w.ofLp
  rw [norm_fderiv_relaxedSolMap_L2_eq n X Z Y Λ hΛ hη hμ.le hscs]
  exact norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_inv_sub n X Z Y Λ hΛ hγ hη hμ hv

/-- `\eqref{eq:S lip bd 1}` bound on `‖fderiv ℝ S_L2 w‖` when `0 < μ`. -/
theorem opNorm_fderiv_relaxedSolMap_L2_le_lip_bd1 (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (w : WithLp 2 (Euc p × Euc q)) :
    let x := relaxedSolMap n X Z Y Λ η μ w.ofLp
    let H₁ := hessBetaBetaLmeNegLogLik n X Z Λ x.2 + η • 1
    let R := hessGammaBetaLmeNegLogLik n X Z Y Λ x.1 x.2
    ‖fderiv ℝ (fun u : WithLp 2 (Euc p × Euc q) ↦
        WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ u.ofLp)) w‖ ≤
      (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) *
        (1 + ‖H₁⁻¹ * R‖ ^ 2) := by
  obtain ⟨hγ, -, hv, hscs⟩ := kktSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ w.ofLp
  rw [norm_fderiv_relaxedSolMap_L2_eq n X Z Y Λ hΛ hη hμ.le hscs]
  exact norm_smul_toBlocks₁₁_kktSystemInverseMatrix_le_lip_bd1 n X Z Y Λ hΛ hγ hη hμ hv

/-- Combined `\eqref{eq:S lip bd 1}` and `\eqref{eq:S lip bd 2}` bound on `‖fderiv ℝ S_L2 w‖`
in terms of $\mu_{\min}(\Lambda)$, stacked design norms $\|X\|$ and $\|Z\|$, and stacked residual
norm $\|r(\hat\beta)\|$ when `0 < μ`. -/
theorem opNorm_fderiv_relaxedSolMap_L2_le_lip_bd2 [NeZero m] (hn : ∀ i, 0 < n i)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (w : WithLp 2 (Euc p × Euc q)) :
    let _ : Nonempty (Σ i, Fin (n i)) := ⟨⟨0, ⟨0, hn 0⟩⟩⟩
    let x := relaxedSolMap n X Z Y Λ η μ w.ofLp
    let lamMin := minEigenvalue (Matrix.blockDiagonal' Λ)
      (isHermitian_blockDiagonal' n Λ fun i ↦ (hΛ i).isHermitian)
    ‖fderiv ℝ (fun u : WithLp 2 (Euc p × Euc q) ↦
        WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ u.ofLp)) w‖ ≤
      (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) *
        (1 + (η⁻¹ * lamMin⁻¹ ^ 2 * ‖stackedX n X‖ * ‖stackedZ n Z‖ ^ 2 *
          ‖residualVec n X Y x.1‖) ^ 2) := by
  intro _ x lamMin
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  have h2 := norm_inv_H1_mul_hessGammaBeta_le n hn X Z Y Λ hΛ x.1
    (fun j ↦ (relaxedSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ w.ofLp j).le) hη_pos
  exact (opNorm_fderiv_relaxedSolMap_L2_le_lip_bd1 n X Z Y Λ hΛ hη hμ w).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h2 2))
      (div_nonneg hη_pos.le (sub_pos.mpr hη).le))

/-- Product-space operator-norm bound for `fderiv ℝ (relaxedSolMap n X Z Y Λ η μ) w` directly on
`Euc p × Euc q` when `0 < μ`. -/
theorem opNorm_fderiv_relaxedSolMap_prod_le (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 < μ) (w : Euc p × Euc q) :
    ‖fderiv ℝ (relaxedSolMap n X Z Y Λ η μ) w‖ ≤
      Real.sqrt 2 * (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) := by
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dw ↦ ?_
  let eSum : EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃ₗᵢ[ℝ] WithLp 2 (Euc p × Euc q) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin p ⊕ Fin q ↦ ℝ)
  have hscs := (kktSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ w).2.2.2
  have hL2 := opNorm_fderiv_relaxedSolMap_L2_le n X Z Y Λ hΛ hη hμ (WithLp.toLp 2 w)
  rw [norm_fderiv_relaxedSolMap_L2_eq n X Z Y Λ hΛ hη hμ.le hscs] at hL2
  have hprod_le : ∀ y : Euc p × Euc q, ‖y‖ ≤ ‖WithLp.toLp 2 y‖ := fun y ↦ by
    rw [Prod.norm_def]
    refine max_le (le_of_sq_le_sq ?_ (norm_nonneg _)) (le_of_sq_le_sq ?_ (norm_nonneg _)) <;>
      rw [WithLp.prod_norm_sq_eq_of_L2]
    exacts [le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)]
  have htoLp_le : ‖WithLp.toLp 2 dw‖ ≤ Real.sqrt 2 * ‖dw‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt zero_le_two, two_mul, Prod.norm_def]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2)
  let z₀ := kktSolMap n X Z Y Λ η μ w
  let M := η • (kktSystemInverseMatrix (lmeRegHessian n X Z Y Λ η z₀.1 z₀.2.1)
    z₀.2.1 z₀.2.2).toBlocks₁₁
  calc ‖fderiv ℝ (relaxedSolMap n X Z Y Λ η μ) w dw‖
      ≤ ‖WithLp.toLp 2 (fderiv ℝ (relaxedSolMap n X Z Y Λ η μ) w dw)‖ := hprod_le _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (eSum.symm (WithLp.toLp 2 dw))‖ := by
        rw [← eSum.norm_map]; congr 2
        rw [fderiv_relaxedSolMap_eq_toBlocks₁₁ n X Z Y Λ hΛ hη hμ.le hscs]; rfl
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖eSum.symm (WithLp.toLp 2 dw)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖M‖ * ‖WithLp.toLp 2 dw‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, eSum.symm.norm_map]
    _ ≤ Real.sqrt 2 * (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) *
          ‖dw‖ := (mul_le_mul hL2 htoLp_le (norm_nonneg _)
            (div_nonneg hη_pos.le (sub_pos.mpr hη).le)).trans_eq (by ring)

end ModelParams

/-! ### Source Erratum Counterexample at `μ = 0` (`FS-Theory.tex:1772–1773`) -/

/-- Explicit counterexample refuting the blanket global $C^1$ claim for `relaxedSolMap` in
`thm:diff sol map` (`FS-Theory.tex:1772–1773`) at $\mu = 0$: for `(m, p, q, n₁) = (1, 1, 1, 1)`
with `X = 0, Z = 0, Y = 0, Λ = 1, η = 1, μ = 0`, we have
`relaxedSolMap ... (0, t) = (0, max 0 t)`, which is not differentiable at `(0, 0)`. -/
theorem not_differentiableAt_relaxedSolMap_of_mu_zero :
    ¬ ∀ (m p q : ℕ) [NeZero m] [NeZero p] [NeZero q] (n : Fin m → ℕ), (∀ i, 0 < n i) →
      ∀ (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
      (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ},
      weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η → 0 ≤ μ →
      Differentiable ℝ (relaxedSolMap n X Z Y Λ η μ) := by
  intro hall
  let n : Fin 1 → ℕ := fun _ ↦ 1
  let X : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ := fun _ ↦ 0
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ := fun _ ↦ 0
  let Y : ∀ i, EuclideanSpace ℝ (Fin (n i)) := fun _ ↦ 0
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ ⟨Matrix.isHermitian_one, fun x hx ↦ by
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (Finsupp.ext fun j ↦ by fin_cases j; exact h0)
    simpa [Λ, Finsupp.sum_fintype, mul_assoc] using mul_self_pos.mpr hx0⟩
  have hbar : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) = 0 := by
    have hnu : nuGroup n Z Λ (fun i ↦ (hΛ i).isHermitian) 0 = 0 := by
      rw [nuGroup_of_pos _ _ _ _ one_pos]; dsimp [Z]; rw [norm_zero]; norm_num
    have hwnu : weakConvexityNu n Z Λ (fun i ↦ (hΛ i).isHermitian) = 0 := by
      rw [weakConvexityNu_def]; split_ifs with hm
      · exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (Fin.eq_zero i).symm ▸ hnu.le)
          (hnu ▸ Finset.le_sup' (nuGroup n Z Λ fun i ↦ (hΛ i).isHermitian) (Finset.mem_univ 0))
      · exact absurd one_pos hm
    rw [weakConvexityBarEta_def, hwnu, mul_zero]
  have hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < (1 : ℝ) := hbar ▸ zero_lt_one
  have hsol : ∀ t : ℝ, relaxedSolMap n X Z Y Λ 1 0 (0, WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) =
      (0, WithLp.toLp 2 (fun _ : Fin 1 ↦ max 0 t)) := fun t ↦ by
    refine (relaxedSolMap_eq_iff_kkt n X Z Y Λ hΛ hη le_rfl (0 : Euc 1)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ max 0 t)) (0, WithLp.toLp 2 (fun _ : Fin 1 ↦ t))).mpr
      ⟨fun _ ↦ le_max_left 0 t, WithLp.toLp 2 (fun _ : Fin 1 ↦ max 0 (-t)),
        fun _ ↦ le_max_left 0 (-t), ?_⟩
    rw [kktSystemMap_eq_zero_iff]
    refine ⟨by ext i; simp [gradBetaLmeNegLogLik_def, X], ?_, fun _ ↦ ?_⟩
    · ext i
      have h0 : gradGammaLmeNegLogLik n X Z Y Λ 0
          (WithLp.toLp 2 fun _ : Fin 1 ↦ max 0 t) i = 0 := by
        simp [gradGammaLmeNegLogLik_apply, Z]
      simp only [PiLp.sub_apply, PiLp.add_apply, one_smul, h0, zero_add, WithLp.ofLp_zero,
        Pi.zero_apply]
      rcases le_total t 0 with ht | ht <;>
        [rw [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht)];
          rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht)]] <;> ring
    · rcases le_total t 0 with ht | ht <;>
        [simp [max_eq_left ht]; simp [max_eq_left (neg_nonpos.mpr ht)]]
  let emb : ℝ →L[ℝ] (Euc 1 × Euc 1) :=
    (0 : ℝ →L[ℝ] Euc 1).prod ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ))
  let proj : (Euc 1 × Euc 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ (Euc 1) (Euc 1))
  have hcomp_diff :
      DifferentiableAt ℝ (fun t : ℝ ↦ 2 * proj (relaxedSolMap n X Z Y Λ 1 0 (emb t)) - t) 0 :=
    (((proj.differentiableAt.comp _
      ((hall 1 1 1 n (fun _ ↦ Nat.one_pos) X Z Y Λ hΛ hη le_rfl) (emb 0))).const_mul 2).comp
      0 emb.differentiableAt).sub differentiableAt_id
  have habs_eq : (fun t : ℝ ↦ 2 * proj (relaxedSolMap n X Z Y Λ 1 0 (emb t)) - t) = abs := by
    funext t; change 2 * proj (relaxedSolMap n X Z Y Λ 1 0 (0, WithLp.toLp 2 (fun _ ↦ t))) - t = _
    rw [hsol t]
    simp only [proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply]
    rcases le_total t 0 with ht | ht
    · rw [max_eq_left ht, abs_of_nonpos ht]; ring
    · rw [max_eq_right ht, abs_of_nonneg ht]; ring
  exact not_differentiableAt_abs_zero (habs_eq ▸ hcomp_diff)

/-- Corollary of `not_differentiableAt_relaxedSolMap_of_mu_zero`: the primal-dual KKT map
`kktSolMap` also fails to be globally differentiable when `μ = 0`. -/
theorem not_differentiableAt_kktSolMap_of_mu_zero :
    ¬ ∀ (m p q : ℕ) [NeZero m] [NeZero p] [NeZero q] (n : Fin m → ℕ), (∀ i, 0 < n i) →
      ∀ (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
      (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ},
      weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η → 0 ≤ μ →
      Differentiable ℝ (kktSolMap n X Z Y Λ η μ) := by
  intro hall
  refine not_differentiableAt_relaxedSolMap_of_mu_zero
    fun m p q hm hp hq n hn X Z Y Λ hΛ η μ hη hμ w ↦ ?_
  have hk := hall m p q n hn X Z Y Λ hΛ hη hμ w
  exact (hk.fst.prodMk hk.snd.fst).congr_of_eventuallyEq (Eventually.of_forall fun u ↦
    Prod.ext (kktSolMap_fst n X Z Y Λ η μ u).symm (kktSolMap_snd_fst n X Z Y Λ η μ u).symm)

/-- Literal `fderiv` counterexample refuting `\eqref{eq:grad S bound}` with prefactor
$1 + \|H_1^{-1} R\|^2$ on `‖fderiv ℝ (fun u ↦ WithLp.toLp 2 (relaxedSolMap ... u.ofLp)) w‖`
(`FS-Theory.tex:1811–1815`) under all standing LME assumptions. -/
theorem not_opNorm_fderiv_relaxedSolMap_L2_le_one_add_sq :
    ¬ ∀ (m p q : ℕ) [NeZero m] [NeZero p] [NeZero q] (n : Fin m → ℕ), (∀ i, 0 < n i) →
      ∀ (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
      (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ},
      weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η → 0 < μ →
      ∀ w : WithLp 2 (Euc p × Euc q),
        let x := relaxedSolMap n X Z Y Λ η μ w.ofLp
        let H₁ := hessBetaBetaLmeNegLogLik n X Z Λ x.2 + η • 1
        let R := hessGammaBetaLmeNegLogLik n X Z Y Λ x.1 x.2
        let H₂ := hessGammaGammaLmeNegLogLik n X Z Y Λ x.1 x.2 + η • 1
        let Hhat₂ := (H₂ - Rᵀ * H₁⁻¹ * R)⁻¹
        ‖fderiv ℝ (fun u : WithLp 2 (Euc p × Euc q) ↦
            WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ u.ofLp)) w‖ ≤
          η * (1 + ‖H₁⁻¹ * R‖ ^ 2) * max ‖H₁⁻¹‖ ‖Hhat₂‖ := by
  intro hall
  refine not_norm_smul_toBlocks₁₁_le_one_add_sq fun m p q hm hp hq n hn X Z Y Λ hΛ β γ v w
      hγ η μ hη hμ hv hsol hG ↦ ?_
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ by rw [hv i]; exact div_nonneg hμ.le (hγ i).le
  have hz₀ : (β, γ, v) = kktSolMap n X Z Y Λ η μ w :=
    (kktSolMap_eq_iff n X Z Y Λ hΛ hη hμ.le (β, γ, v) w).mpr
      ⟨fun i ↦ (hγ i).le, hv_nn, hG⟩
  have hscs : StrictComplementarySlackness (kktSolMap n X Z Y Λ η μ w).2.1
      (kktSolMap n X Z Y Λ η μ w).2.2 :=
    (kktSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ w).2.2.2
  have hbd := hall m p q n hn X Z Y Λ hΛ hη hμ (WithLp.toLp 2 w)
  dsimp only at hbd
  rw [norm_fderiv_relaxedSolMap_L2_eq n X Z Y Λ hΛ hη hμ.le hscs, ← hz₀] at hbd
  rwa [hsol] at hbd

end Papers.arxiv_2209_10575
