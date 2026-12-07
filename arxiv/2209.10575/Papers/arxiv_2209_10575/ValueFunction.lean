module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v2), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.RelaxationExistence
public import Papers.arxiv_2209_10575.WeakConvexity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2209_10575.KktInvertibility
import Papers.arxiv_2209_10575.LikelihoodDerivatives
import Papers.arxiv_2209_10575.LogBarrier
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Continuity, Level Boundedness, Differentiability, and Smoothness of the Relaxed Value Function

Formalization under standard Lean axioms of the global Lipschitz continuity of the relaxed inner
solution mapping $\mathcal{S}_{\eta,\mu}$, continuity of the optimal value function $u_{\eta,\mu}$,
local uniform level boundedness of $\mathcal{L}_{\eta,\mu}$, continuous differentiability ($C^1$)
of $u_{\eta,\mu}$ with gradient $\nabla u_{\eta,\mu}(w) = \eta (w - \mathcal{S}_{\eta,\mu}(w))$,
and global Lipschitz continuity of $\nabla u_{\eta,\mu}$ for all $\mu \ge 0$ and $\eta > \bar\eta$
(Aravkin, Burke, Sholokhov, and Zheng, `arXiv:2209.10575v2`).

## Main declarations

- **Lipschitz continuity of the solution map**: `norm_relaxedSolMap_sub_le`,
  `lipschitzWith_relaxedSolMap`, `norm_relaxedSolMap_sub_le_prod`,
  `lipschitzWith_relaxedSolMap_prod`, `continuous_relaxedSolMap`.
- **Continuity of the value function**: `relaxedValueFun_sub_le`, `relaxedValueFun_sub_le_prod`,
  `continuous_relaxedValueFun`.
- **Local uniform level boundedness**: `exists_norm_le_of_relaxedInnerObj_le_near`.
- **Differentiability and $C^1$ Lipschitz-gradient smoothness**: `hasGradientAt_relaxedValueFun`,
  `hasFDerivAt_relaxedValueFun`, `fderiv_relaxedValueFun`, `gradient_relaxedValueFun`,
  `norm_gradient_relaxedValueFun_sub_le`, `lipschitzWith_gradient_relaxedValueFun`,
  `contDiff_one_relaxedValueFun_L2`, `contDiff_one_relaxedValueFun`.
- **Non-vacuity witness**: `exists_valueFun_witness`.

## Source correspondence

Read against `FS-Theory.tex` (`arXiv:2209.10575v2`):

- Section 5.3 (`\label{thm:u cont}`): `continuous_relaxedSolMap`, `continuous_relaxedValueFun`.
- Section 5.3 (`\label{lem:level bdd}`): `exists_norm_le_of_relaxedInnerObj_le_near`.
- Section 5.3 (`\label{thm:u diff}`, `\eqref{eq:grad u}`): `hasGradientAt_relaxedValueFun`,
  `hasFDerivAt_relaxedValueFun`, `gradient_relaxedValueFun`, `contDiff_one_relaxedValueFun_L2`,
  `contDiff_one_relaxedValueFun`.
- Section 5.4 (global Lipschitz continuity of $\mathcal{S}_{\eta,\mu}$ and
  $\nabla u_{\eta,\mu}$, extended here directly to all $\mu \ge 0$):
  `norm_relaxedSolMap_sub_le`, `lipschitzWith_relaxedSolMap`,
  `norm_gradient_relaxedValueFun_sub_le`, `lipschitzWith_gradient_relaxedValueFun`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped ComplexOrder Gradient Matrix.Norms.L2Operator RealInnerProductSpace Topology

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Private Hilbert-Product and Quadratic-Coupling Helpers -/

private lemma prod_norm_le_toLp {p q : ℕ} (x : Euc p × Euc q) :
    ‖x‖ ≤ ‖WithLp.toLp 2 x‖ := by
  have h1 : ‖x.1‖ ≤ ‖WithLp.toLp 2 x‖ := by
    have hsq : ‖x.1‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖x.1‖ ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2
      linarith [sq_nonneg ‖x.2‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have h2 : ‖x.2‖ ≤ ‖WithLp.toLp 2 x‖ := by
    have hsq : ‖x.2‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖x.2‖ ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2
      linarith [sq_nonneg ‖x.1‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  rw [Prod.norm_def]
  exact max_le h1 h2

private lemma toLp_norm_le_sqrt_two_mul {p q : ℕ} (x : Euc p × Euc q) :
    ‖WithLp.toLp 2 x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  have h1 : ‖x.1‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖x.2‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt zero_le_two, two_mul]
    change ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖x‖ ^ 2
    exact add_le_add
      (sq_le_sq' (by linarith [norm_nonneg x.1, norm_nonneg x]) h1)
      (sq_le_sq' (by linarith [norm_nonneg x.2, norm_nonneg x]) h2)
  exact le_of_sq_le_sq hsq (by positivity)

private lemma couplingQuad_eq_half_mul_norm_sq {p q : ℕ} (η : ℝ) (u v : Euc p × Euc q) :
    couplingQuad η (u.1 - v.1) (u.2 - v.2) =
      (η / 2) * ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 := by
  rw [couplingQuad_def, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma couplingQuad_sub_couplingQuad {p q : ℕ} (η : ℝ) (x w₁ w₂ : Euc p × Euc q) :
    couplingQuad η (x.1 - w₂.1) (x.2 - w₂.2) - couplingQuad η (x.1 - w₁.1) (x.2 - w₁.2) =
      η * ⟪WithLp.toLp 2 w₁ - WithLp.toLp 2 x, WithLp.toLp 2 w₂ - WithLp.toLp 2 w₁⟫ +
        (η / 2) * ‖WithLp.toLp 2 w₂ - WithLp.toLp 2 w₁‖ ^ 2 := by
  rw [couplingQuad_eq_half_mul_norm_sq, couplingQuad_eq_half_mul_norm_sq]
  let xL : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 x
  let w₁L : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 w₁
  let w₂L : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 w₂
  have hdiff : xL - w₂L = (xL - w₁L) - (w₂L - w₁L) := by abel
  have hsq : ‖xL - w₂L‖ ^ 2 =
      ‖xL - w₁L‖ ^ 2 - 2 * ⟪xL - w₁L, w₂L - w₁L⟫ + ‖w₂L - w₁L‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real]
  have hinner : -⟪xL - w₁L, w₂L - w₁L⟫ = ⟪w₁L - xL, w₂L - w₁L⟫ := by
    rw [← inner_neg_left, neg_sub]
  change (η / 2) * ‖xL - w₂L‖ ^ 2 - (η / 2) * ‖xL - w₁L‖ ^ 2 =
    η * ⟪w₁L - xL, w₂L - w₁L⟫ + (η / 2) * ‖w₂L - w₁L‖ ^ 2
  rw [hsq]
  calc (η / 2) * (‖xL - w₁L‖ ^ 2 - 2 * ⟪xL - w₁L, w₂L - w₁L⟫ + ‖w₂L - w₁L‖ ^ 2) -
        (η / 2) * ‖xL - w₁L‖ ^ 2
      = η * (-⟪xL - w₁L, w₂L - w₁L⟫) + (η / 2) * ‖w₂L - w₁L‖ ^ 2 := by ring
    _ = η * ⟪w₁L - xL, w₂L - w₁L⟫ + (η / 2) * ‖w₂L - w₁L‖ ^ 2 := by rw [hinner]

private lemma couplingQuad_four_point {p q : ℕ} (η : ℝ) (x₁ x₂ w₁ w₂ : Euc p × Euc q) :
    (couplingQuad η (x₂.1 - w₁.1) (x₂.2 - w₁.2) -
        couplingQuad η (x₁.1 - w₁.1) (x₁.2 - w₁.2)) +
      (couplingQuad η (x₁.1 - w₂.1) (x₁.2 - w₂.2) -
        couplingQuad η (x₂.1 - w₂.1) (x₂.2 - w₂.2)) =
      η * ⟪WithLp.toLp 2 x₁ - WithLp.toLp 2 x₂, WithLp.toLp 2 w₁ - WithLp.toLp 2 w₂⟫ := by
  let x₁L : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 x₁
  let x₂L : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 x₂
  let w₁L : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 w₁
  let w₂L : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 w₂
  simp only [couplingQuad_eq_half_mul_norm_sq]
  have h1 : ‖x₂L - w₁L‖ ^ 2 - ‖x₁L - w₁L‖ ^ 2 =
      ‖x₂L‖ ^ 2 - ‖x₁L‖ ^ 2 - 2 * ⟪x₂L - x₁L, w₁L⟫ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
  have h2 : ‖x₁L - w₂L‖ ^ 2 - ‖x₂L - w₂L‖ ^ 2 =
      ‖x₁L‖ ^ 2 - ‖x₂L‖ ^ 2 - 2 * ⟪x₁L - x₂L, w₂L⟫ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
  have h3 : ⟪x₁L - x₂L, w₁L - w₂L⟫ = ⟪x₁L - x₂L, w₁L⟫ - ⟪x₁L - x₂L, w₂L⟫ :=
    inner_sub_right _ _ _
  have h4 : ⟪x₂L - x₁L, w₁L⟫ = -⟪x₁L - x₂L, w₁L⟫ := by rw [← inner_neg_left, neg_sub]
  change (η / 2) * ‖x₂L - w₁L‖ ^ 2 - (η / 2) * ‖x₁L - w₁L‖ ^ 2 +
      ((η / 2) * ‖x₁L - w₂L‖ ^ 2 - (η / 2) * ‖x₂L - w₂L‖ ^ 2) =
    η * ⟪x₁L - x₂L, w₁L - w₂L⟫
  calc (η / 2) * ‖x₂L - w₁L‖ ^ 2 - (η / 2) * ‖x₁L - w₁L‖ ^ 2 +
        ((η / 2) * ‖x₁L - w₂L‖ ^ 2 - (η / 2) * ‖x₂L - w₂L‖ ^ 2)
      = (η / 2) * ((‖x₂L - w₁L‖ ^ 2 - ‖x₁L - w₁L‖ ^ 2) +
          (‖x₁L - w₂L‖ ^ 2 - ‖x₂L - w₂L‖ ^ 2)) := by ring
    _ = (η / 2) * ((‖x₂L‖ ^ 2 - ‖x₁L‖ ^ 2 - 2 * (-⟪x₁L - x₂L, w₁L⟫)) +
          (‖x₁L‖ ^ 2 - ‖x₂L‖ ^ 2 - 2 * ⟪x₁L - x₂L, w₂L⟫)) := by rw [h1, h2, h4]
    _ = η * (⟪x₁L - x₂L, w₁L⟫ - ⟪x₁L - x₂L, w₂L⟫) := by ring
    _ = η * ⟪x₁L - x₂L, w₁L - w₂L⟫ := by rw [h3]

private lemma inner_kkt_sol_sub_nonneg {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w y : Euc p × Euc q) (hy : ∀ j, 0 ≤ y.2 j) :
    let x := relaxedSolMap n X Z Y Λ η μ w
    0 ≤ ⟪gradBetaLmeNegLogLik n X Z Y Λ x.1 x.2 + η • (x.1 - w.1), y.1 - x.1⟫ +
      ⟪gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2 +
        (WithLp.toLp 2 fun j : Fin q ↦ -μ / x.2 j) + η • (x.2 - w.2), y.2 - x.2⟫ := by
  intro x
  obtain ⟨hx_nn, v, hv_nn, hG⟩ :=
    (relaxedSolMap_eq_iff_kkt n X Z Y Λ hΛ hη hμ x.1 x.2 w).mp rfl
  obtain ⟨hβ, hγ, hcompl⟩ :=
    (kktSystemMap_eq_zero_iff (gradBetaLmeNegLogLik n X Z Y Λ)
      (gradGammaLmeNegLogLik n X Z Y Λ) η μ x.1 w.1 x.2 v w.2).mp hG
  rw [hβ, inner_zero_left, zero_add]
  have hγ_eq : gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2 + η • (x.2 - w.2) = v :=
    sub_eq_zero.mp hγ
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have hzero : (WithLp.toLp 2 fun j : Fin q ↦ -(0 : ℝ) / x.2 j) = 0 := by ext j; simp
    rw [hzero, add_zero, hγ_eq, PiLp.inner_apply]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rw [sub_mul, mul_comm (x.2 j), hcompl j, sub_zero]
    exact mul_nonneg (hy j) (hv_nn j)
  · have hx_pos : ∀ j, 0 < x.2 j := relaxedSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ_pos w
    have hv_eq : v = WithLp.toLp 2 fun j : Fin q ↦ μ / x.2 j :=
      PiLp.ext fun j ↦ eq_div_of_mul_eq (hx_pos j).ne' (hcompl j)
    have hvanish : gradGammaLmeNegLogLik n X Z Y Λ x.1 x.2 +
        (WithLp.toLp 2 fun j : Fin q ↦ -μ / x.2 j) + η • (x.2 - w.2) = 0 := by
      rw [add_right_comm, hγ_eq, hv_eq]
      ext j
      simp [neg_div]
    rw [hvanish, inner_zero_left]

/-! ### Global Lipschitz Continuity of `relaxedSolMap` -/

section SolMapLipschitz

/-- Global Lipschitz norm estimate for the relaxed inner solution map
$\mathcal{S}_{\eta,\mu}$ in `WithLp 2 (Euc p × Euc q)` for all $\mu \ge 0$ and
$\eta > \bar\eta$. -/
theorem norm_relaxedSolMap_sub_le {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w₁ w₂ : Euc p × Euc q) :
    ‖WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₁) -
        WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₂)‖ ≤
      (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) *
        ‖WithLp.toLp 2 w₁ - WithLp.toLp 2 w₂‖ := by
  set barEta := weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  have hmod_pos : 0 < η - barEta := sub_pos.mpr hη
  let x₁ := relaxedSolMap n X Z Y Λ η μ w₁
  let x₂ := relaxedSolMap n X Z Y Λ η μ w₂
  have hx₁_nn : ∀ j, 0 ≤ x₁.2 j := relaxedSolMap_mem_nonnegCone n X Z Y Λ hΛ hη hμ w₁
  have hx₂_nn : ∀ j, 0 ≤ x₂.2 j := relaxedSolMap_mem_nonnegCone n X Z Y Λ hΛ hη hμ w₂
  have hx₁_pos : 0 < μ → ∀ j, 0 < x₁.2 j := fun hμp ↦
    relaxedSolMap_pos_of_pos n X Z Y Λ hΛ hη hμp w₁
  have hx₂_pos : 0 < μ → ∀ j, 0 < x₂.2 j := fun hμp ↦
    relaxedSolMap_pos_of_pos n X Z Y Λ hΛ hη hμp w₂
  have hfo₁ := relaxedInnerObj_strongConvex_firstOrder (η := η) n X Z Y Λ hΛ hμ w₁ x₁ x₂
    hx₁_nn hx₂_nn hx₁_pos hx₂_pos
  have hfo₂ := relaxedInnerObj_strongConvex_firstOrder (η := η) n X Z Y Λ hΛ hμ w₂ x₂ x₁
    hx₂_nn hx₁_nn hx₂_pos hx₁_pos
  have hkkt₁ := inner_kkt_sol_sub_nonneg n X Z Y Λ hΛ hη hμ w₁ x₂ hx₂_nn
  have hkkt₂ := inner_kkt_sol_sub_nonneg n X Z Y Λ hΛ hη hμ w₂ x₁ hx₁_nn
  let x₁L : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 x₁
  let x₂L : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 x₂
  let w₁L : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 w₁
  let w₂L : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 w₂
  have hnorm₁ : ‖x₂.1 - x₁.1‖ ^ 2 + ‖x₂.2 - x₁.2‖ ^ 2 = ‖x₁L - x₂L‖ ^ 2 := by
    rw [norm_sub_rev x₁L x₂L, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hnorm₂ : ‖x₁.1 - x₂.1‖ ^ 2 + ‖x₁.2 - x₂.2‖ ^ 2 = ‖x₁L - x₂L‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hsum : (η - barEta) * ‖x₁L - x₂L‖ ^ 2 ≤
      (couplingQuad η (x₂.1 - w₁.1) (x₂.2 - w₁.2) -
        couplingQuad η (x₁.1 - w₁.1) (x₁.2 - w₁.2)) +
      (couplingQuad η (x₁.1 - w₂.1) (x₁.2 - w₂.2) -
        couplingQuad η (x₂.1 - w₂.1) (x₂.2 - w₂.2)) := by
    change _ ≤ _ at hfo₁ hfo₂
    rw [hnorm₁] at hfo₁
    rw [hnorm₂] at hfo₂
    linarith
  rw [couplingQuad_four_point] at hsum
  have hcs : η * ⟪x₁L - x₂L, w₁L - w₂L⟫ ≤ η * ‖x₁L - x₂L‖ * ‖w₁L - w₂L‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hη_pos.le
  have hquad : (η - barEta) * ‖x₁L - x₂L‖ ^ 2 ≤ η * ‖x₁L - x₂L‖ * ‖w₁L - w₂L‖ :=
    hsum.trans hcs
  by_cases h0 : ‖x₁L - x₂L‖ = 0
  · change ‖x₁L - x₂L‖ ≤ (η / (η - barEta)) * ‖w₁L - w₂L‖
    rw [h0]
    exact mul_nonneg (div_nonneg hη_pos.le hmod_pos.le) (norm_nonneg _)
  · have hpos : 0 < ‖x₁L - x₂L‖ := (norm_nonneg _).lt_of_ne' h0
    have hlin : (η - barEta) * ‖x₁L - x₂L‖ ≤ η * ‖w₁L - w₂L‖ := by
      refine le_of_mul_le_mul_right ?_ hpos
      calc ((η - barEta) * ‖x₁L - x₂L‖) * ‖x₁L - x₂L‖
          = (η - barEta) * ‖x₁L - x₂L‖ ^ 2 := by ring
        _ ≤ η * ‖x₁L - x₂L‖ * ‖w₁L - w₂L‖ := hquad
        _ = (η * ‖w₁L - w₂L‖) * ‖x₁L - x₂L‖ := by ring
    change ‖x₁L - x₂L‖ ≤ (η / (η - barEta)) * ‖w₁L - w₂L‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hmod_pos]
    linarith

/-- Global `LipschitzWith` continuity of the lifted solution mapping on
`WithLp 2 (Euc p × Euc q)` with Lipschitz constant `η / (η - barEta)`. -/
theorem lipschitzWith_relaxedSolMap {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) :
    LipschitzWith
      ⟨η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)),
        div_nonneg ((weakConvexityBarEta_nonneg n Z Λ _).trans hη.le) (sub_pos.mpr hη).le⟩
      (fun w : WithLp 2 (Euc p × Euc q) ↦
        WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₁.ofLp) -
      WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₂.ofLp)‖ ≤
    (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) * ‖w₁ - w₂‖
  simpa only [WithLp.toLp_ofLp] using
    norm_relaxedSolMap_sub_le n X Z Y Λ hΛ hη hμ w₁.ofLp w₂.ofLp

/-- Convenience Lipschitz norm bound for `relaxedSolMap` directly on `Euc p × Euc q`. -/
theorem norm_relaxedSolMap_sub_le_prod {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w₁ w₂ : Euc p × Euc q) :
    ‖relaxedSolMap n X Z Y Λ η μ w₁ - relaxedSolMap n X Z Y Λ η μ w₂‖ ≤
      Real.sqrt 2 *
        (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) * ‖w₁ - w₂‖ := by
  set C : ℝ := η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))
  have hC_nn : 0 ≤ C :=
    div_nonneg ((weakConvexityBarEta_nonneg n Z Λ _).trans hη.le) (sub_pos.mpr hη).le
  calc ‖relaxedSolMap n X Z Y Λ η μ w₁ - relaxedSolMap n X Z Y Λ η μ w₂‖
      ≤ ‖WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₁ -
          relaxedSolMap n X Z Y Λ η μ w₂)‖ := prod_norm_le_toLp _
    _ = ‖WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₁) -
          WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₂)‖ := by rw [WithLp.toLp_sub]
    _ ≤ C * ‖WithLp.toLp 2 w₁ - WithLp.toLp 2 w₂‖ :=
        norm_relaxedSolMap_sub_le n X Z Y Λ hΛ hη hμ w₁ w₂
    _ = C * ‖WithLp.toLp 2 (w₁ - w₂)‖ := by rw [WithLp.toLp_sub]
    _ ≤ C * (Real.sqrt 2 * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left (toLp_norm_le_sqrt_two_mul _) hC_nn
    _ = Real.sqrt 2 * C * ‖w₁ - w₂‖ := by ring

/-- Global `LipschitzWith` continuity of `relaxedSolMap` directly on `Euc p × Euc q`. -/
theorem lipschitzWith_relaxedSolMap_prod {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) :
    LipschitzWith
      ⟨Real.sqrt 2 *
          (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))),
        mul_nonneg (Real.sqrt_nonneg 2)
          (div_nonneg ((weakConvexityBarEta_nonneg n Z Λ _).trans hη.le)
            (sub_pos.mpr hη).le)⟩
      (relaxedSolMap n X Z Y Λ η μ) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_relaxedSolMap_sub_le_prod n X Z Y Λ hΛ hη hμ w₁ w₂

/-- Continuity of the solution mapping $\mathcal{S}_{\eta,\mu}$ on `Euc p × Euc q` for all
$\mu \ge 0$ and $\eta > \bar\eta$. -/
theorem continuous_relaxedSolMap {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) :
    Continuous (relaxedSolMap n X Z Y Λ η μ) :=
  (lipschitzWith_relaxedSolMap_prod n X Z Y Λ hΛ hη hμ).continuous

end SolMapLipschitz

/-! ### Continuity of the Optimal Value Function `relaxedValueFun` -/

section ValueFunContinuity

/-- Fundamental quadratic upper sandwich for `relaxedValueFun` in `WithLp 2 (Euc p × Euc q)`:
$u_{\eta,\mu}(w_2) - u_{\eta,\mu}(w_1) \le
\eta \langle w_1 - \mathcal{S}_{\eta,\mu}(w_1), w_2 - w_1\rangle +
\frac{\eta}{2} \|w_2 - w_1\|^2$. -/
theorem relaxedValueFun_sub_le {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w₁ w₂ : WithLp 2 (Euc p × Euc q)) :
    relaxedValueFun n X Z Y Λ η μ w₂.ofLp - relaxedValueFun n X Z Y Λ η μ w₁.ofLp ≤
      η * ⟪w₁ - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₁.ofLp), w₂ - w₁⟫ +
        (η / 2) * ‖w₂ - w₁‖ ^ 2 := by
  let x₁ : Euc p × Euc q := relaxedSolMap n X Z Y Λ η μ w₁.ofLp
  have h1_eq : (relaxedValueFun n X Z Y Λ η μ w₁.ofLp : EReal) =
      relaxedInnerObj n X Z Y Λ η μ x₁ w₁.ofLp :=
    coe_relaxedValueFun_eq n X Z Y Λ hΛ hη hμ w₁.ofLp
  have h2_le : (relaxedValueFun n X Z Y Λ η μ w₂.ofLp : EReal) ≤
      relaxedInnerObj n X Z Y Λ η μ x₁ w₂.ofLp :=
    coe_relaxedValueFun_le n X Z Y Λ hΛ hη hμ w₂.ofLp x₁
  have h1_top : relaxedInnerObj n X Z Y Λ η μ x₁ w₁.ofLp ≠ ⊤ :=
    relaxedInnerObj_relaxedSolMap_ne_top n X Z Y Λ hΛ hη hμ w₁.ofLp
  have hB_top : logBarrier q μ x₁.2 ≠ ⊤ := fun htop ↦ h1_top <| by
    rw [relaxedInnerObj_def, htop, EReal.coe_add_top, EReal.top_add_coe]
  let b : ℝ := (logBarrier q μ x₁.2).toReal
  have hB_coe : logBarrier q μ x₁.2 = (b : EReal) :=
    (EReal.coe_toReal hB_top (logBarrier_ne_bot q μ x₁.2)).symm
  have hr1 : relaxedValueFun n X Z Y Λ η μ w₁.ofLp =
      lmeDiagNegLogLik n X Z Y Λ x₁.1 x₁.2 + b +
        couplingQuad η (x₁.1 - w₁.ofLp.1) (x₁.2 - w₁.ofLp.2) := by
    rw [← EReal.coe_eq_coe_iff, h1_eq, relaxedInnerObj_def, hB_coe, EReal.coe_add, EReal.coe_add]
  have hr2 : relaxedValueFun n X Z Y Λ η μ w₂.ofLp ≤
      lmeDiagNegLogLik n X Z Y Λ x₁.1 x₁.2 + b +
        couplingQuad η (x₁.1 - w₂.ofLp.1) (x₁.2 - w₂.ofLp.2) := by
    rw [← EReal.coe_le_coe_iff]
    refine h2_le.trans_eq ?_
    rw [relaxedInnerObj_def, hB_coe, EReal.coe_add, EReal.coe_add]
  have hsub : relaxedValueFun n X Z Y Λ η μ w₂.ofLp - relaxedValueFun n X Z Y Λ η μ w₁.ofLp ≤
      couplingQuad η (x₁.1 - w₂.ofLp.1) (x₁.2 - w₂.ofLp.2) -
        couplingQuad η (x₁.1 - w₁.ofLp.1) (x₁.2 - w₁.ofLp.2) := by linarith
  simpa only [WithLp.toLp_ofLp] using hsub.trans_eq
    (couplingQuad_sub_couplingQuad η x₁ w₁.ofLp w₂.ofLp)

/-- Convenience quadratic upper sandwich for `relaxedValueFun` directly on `Euc p × Euc q`. -/
theorem relaxedValueFun_sub_le_prod {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w₁ w₂ : Euc p × Euc q) :
    let x₁ := relaxedSolMap n X Z Y Λ η μ w₁
    relaxedValueFun n X Z Y Λ η μ w₂ - relaxedValueFun n X Z Y Λ η μ w₁ ≤
      η * (⟪w₁.1 - x₁.1, w₂.1 - w₁.1⟫ + ⟪w₁.2 - x₁.2, w₂.2 - w₁.2⟫) +
        (η / 2) * (‖w₂.1 - w₁.1‖ ^ 2 + ‖w₂.2 - w₁.2‖ ^ 2) := by
  have h := relaxedValueFun_sub_le n X Z Y Λ hΛ hη hμ (WithLp.toLp 2 w₁) (WithLp.toLp 2 w₂)
  rw [WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2] at h
  exact h

/-- Continuity of the optimal value function $u_{\eta,\mu}$ on `Euc p × Euc q` for all
$\mu \ge 0$ and $\eta > \bar\eta$. -/
theorem continuous_relaxedValueFun {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) :
    Continuous (relaxedValueFun n X Z Y Λ η μ) := by
  let uL2 : WithLp 2 (Euc p × Euc q) → ℝ := fun w ↦ relaxedValueFun n X Z Y Λ η μ w.ofLp
  let SL2 : WithLp 2 (Euc p × Euc q) → WithLp 2 (Euc p × Euc q) := fun w ↦
    WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp)
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  let C : ℝ := η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))
  have hC_nn : 0 ≤ C := div_nonneg hη_pos.le (sub_pos.mpr hη).le
  have huL2_cont : Continuous uL2 := by
    rw [Metric.continuous_iff]
    intro w₁ ε hε
    let M : ℝ := η * (‖w₁ - SL2 w₁‖ + (1 + C)) + η / 2 + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun w₂ hw₂ ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hw_lt1 : ‖w₂ - w₁‖ < 1 := by simpa only [dist_eq_norm] using hw₂.trans_le (min_le_left _ _)
    have hw_ltε : ‖w₂ - w₁‖ < ε / M := by
      simpa only [dist_eq_norm] using hw₂.trans_le (min_le_right _ _)
    have hS : ‖SL2 w₁ - SL2 w₂‖ ≤ C * ‖w₁ - w₂‖ := by
      simpa only [SL2, WithLp.toLp_ofLp] using
        norm_relaxedSolMap_sub_le n X Z Y Λ hΛ hη hμ w₁.ofLp w₂.ofLp
    have hdiff2 : ‖w₂ - SL2 w₂‖ ≤ ‖w₁ - SL2 w₁‖ + (1 + C) := by
      calc ‖w₂ - SL2 w₂‖
          = ‖(w₁ - SL2 w₁) + ((w₂ - w₁) + (SL2 w₁ - SL2 w₂))‖ := by abel_nf
        _ ≤ ‖w₁ - SL2 w₁‖ + ‖(w₂ - w₁) + (SL2 w₁ - SL2 w₂)‖ := norm_add_le _ _
        _ ≤ ‖w₁ - SL2 w₁‖ + (‖w₂ - w₁‖ + ‖SL2 w₁ - SL2 w₂‖) :=
            add_le_add le_rfl (norm_add_le _ _)
        _ ≤ ‖w₁ - SL2 w₁‖ + (1 + C) := by
            have h1 : ‖w₂ - w₁‖ ≤ 1 := hw_lt1.le
            have h2 : ‖SL2 w₁ - SL2 w₂‖ ≤ C * 1 := by
              rw [norm_sub_rev w₁ w₂] at hS
              exact hS.trans (mul_le_mul_of_nonneg_left hw_lt1.le hC_nn)
            linarith
    have hup : uL2 w₂ - uL2 w₁ ≤ M * ‖w₂ - w₁‖ := by
      have h1 : uL2 w₂ - uL2 w₁ ≤ η * ⟪w₁ - SL2 w₁, w₂ - w₁⟫ + (η / 2) * ‖w₂ - w₁‖ ^ 2 :=
        relaxedValueFun_sub_le n X Z Y Λ hΛ hη hμ w₁ w₂
      have hcs : ⟪w₁ - SL2 w₁, w₂ - w₁⟫ ≤ ‖w₁ - SL2 w₁‖ * ‖w₂ - w₁‖ := real_inner_le_norm _ _
      have hsq : ‖w₂ - w₁‖ ^ 2 ≤ 1 * ‖w₂ - w₁‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hw_lt1.le (norm_nonneg _)
      have h2 : η * ‖w₁ - SL2 w₁‖ * ‖w₂ - w₁‖ + (η / 2) * ‖w₂ - w₁‖ ≤ M * ‖w₂ - w₁‖ := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp [M]; linarith [mul_nonneg hη_pos.le (by positivity : 0 ≤ 1 + C)]
      linarith [mul_le_mul_of_nonneg_left hcs hη_pos.le,
        mul_le_mul_of_nonneg_left hsq (div_nonneg hη_pos.le zero_le_two)]
    have hlo : uL2 w₁ - uL2 w₂ ≤ M * ‖w₂ - w₁‖ := by
      have h1 : uL2 w₁ - uL2 w₂ ≤ η * ⟪w₂ - SL2 w₂, w₁ - w₂⟫ + (η / 2) * ‖w₁ - w₂‖ ^ 2 :=
        relaxedValueFun_sub_le n X Z Y Λ hΛ hη hμ w₂ w₁
      have hcs : ⟪w₂ - SL2 w₂, w₁ - w₂⟫ ≤ ‖w₂ - SL2 w₂‖ * ‖w₁ - w₂‖ := real_inner_le_norm _ _
      rw [norm_sub_rev w₁ w₂] at h1 hcs
      have hsq : ‖w₂ - w₁‖ ^ 2 ≤ 1 * ‖w₂ - w₁‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hw_lt1.le (norm_nonneg _)
      have h3 : η * ‖w₂ - SL2 w₂‖ * ‖w₂ - w₁‖ ≤ η * (‖w₁ - SL2 w₁‖ + (1 + C)) * ‖w₂ - w₁‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hdiff2 hη_pos.le
      have h4 : η * (‖w₁ - SL2 w₁‖ + (1 + C)) * ‖w₂ - w₁‖ + (η / 2) * ‖w₂ - w₁‖ ≤
          M * ‖w₂ - w₁‖ := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp [M]; linarith
      linarith [mul_le_mul_of_nonneg_left hcs hη_pos.le,
        mul_le_mul_of_nonneg_left hsq (div_nonneg hη_pos.le zero_le_two)]
    have hM_lt : M * ‖w₂ - w₁‖ < ε := (mul_lt_mul_of_pos_left hw_ltε hM_pos).trans_eq
      (mul_div_cancel₀ ε hM_pos.ne')
    exact ⟨by linarith, by linarith⟩
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)
  have hcomp : relaxedValueFun n X Z Y Λ η μ = uL2 ∘ e.symm := by
    ext w
    simp [uL2, e]
  rw [hcomp]
  exact huL2_cont.comp e.symm.continuous

end ValueFunContinuity

/-! ### Local Uniform Level Boundedness of `relaxedInnerObj` -/

section LocalLevelBoundedness

/-- Local uniform level boundedness of $x \mapsto \mathcal{L}_{\eta,\mu}(x, w)$: for every
$w_0 \in \mathbb{R}^p \times \mathbb{R}^q$ and $\rho \in \mathbb{R}$, sublevel sets
$\{x \mid \mathcal{L}_{\eta,\mu}(x, w) \le \rho\}$ remain uniformly bounded for all $w$ near
$w_0$. -/
theorem exists_norm_le_of_relaxedInnerObj_le_near {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w₀ : Euc p × Euc q) (ρ : ℝ) :
    ∃ ν > 0, ∃ ε > 0, ∀ w ∈ Metric.ball w₀ ε, ∀ x : Euc p × Euc q,
      relaxedInnerObj n X Z Y Λ η μ x w ≤ (ρ : EReal) → ‖x‖ ≤ ν := by
  set barEta := weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  have hmod_pos : 0 < η - barEta := sub_pos.mpr hη
  let xHat : Euc p × Euc q := (w₀.1, WithLp.toLp 2 fun _ : Fin q ↦ 1)
  have hxHat_pos : ∀ j : Fin q, 0 < xHat.2 j := fun _ ↦ zero_lt_one
  let g₀ : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2
    (gradBetaLmeNegLogLik n X Z Y Λ xHat.1 xHat.2 + η • (xHat.1 - w₀.1),
     gradGammaLmeNegLogLik n X Z Y Λ xHat.1 xHat.2 +
       (WithLp.toLp 2 fun j : Fin q ↦ -μ / xHat.2 j) + η • (xHat.2 - w₀.2))
  let C₀ : ℝ := lmeDiagNegLogLik n X Z Y Λ xHat.1 xHat.2 +
    (if 0 < μ then -μ * ∑ j : Fin q, Real.log (xHat.2 j / μ) else 0)
  let C₁ : ℝ := ‖g₀‖ + η * Real.sqrt 2
  let α : ℝ := (η - barEta) / 2
  have hα_pos : 0 < α := half_pos hmod_pos
  let xHatL : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 xHat
  let ν : ℝ := max 1 (‖xHatL‖ + Real.sqrt (max 0 (2 * (ρ - C₀ + C₁ ^ 2 / (2 * α)) / α)))
  refine ⟨ν, lt_of_lt_of_le zero_lt_one (le_max_left _ _), 1, zero_lt_one, fun w hw x hx ↦ ?_⟩
  have hx_nn : ∀ j, 0 ≤ x.2 j := by
    by_contra hnot
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · exact EReal.coe_ne_top ρ
        (top_le_iff.mp (relaxedInnerObj_eq_top_of_zero n X Z Y Λ η w hnot ▸ hx))
    · have hnot_pos : ¬ ∀ j, 0 < x.2 j := fun hp ↦ hnot fun j ↦ (hp j).le
      exact EReal.coe_ne_top ρ
        (top_le_iff.mp (relaxedInnerObj_eq_top_of_pos n X Z Y Λ η hμ_pos w hnot_pos ▸ hx))
  have hx_pos : 0 < μ → ∀ j, 0 < x.2 j := fun hμ_pos ↦ by
    by_contra hnot
    exact EReal.coe_ne_top ρ
      (top_le_iff.mp (relaxedInnerObj_eq_top_of_pos n X Z Y Λ η hμ_pos w hnot ▸ hx))
  have hfo := relaxedInnerObj_strongConvex_firstOrder (η := η) n X Z Y Λ hΛ hμ w xHat x
    (fun j ↦ (hxHat_pos j).le) hx_nn (fun _ ↦ hxHat_pos) hx_pos
  have hx_real : lmeDiagNegLogLik n X Z Y Λ x.1 x.2 +
      (if 0 < μ then -μ * ∑ j : Fin q, Real.log (x.2 j / μ) else 0) +
      couplingQuad η (x.1 - w.1) (x.2 - w.2) ≤ ρ := by
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · simp only [lt_irrefl, ↓reduceIte, add_zero]
      rw [relaxedInnerObj_eq_coe_of_zero n X Z Y Λ η w hx_nn, EReal.coe_le_coe_iff] at hx
      exact hx
    · simp only [hμ_pos, ↓reduceIte]
      rw [relaxedInnerObj_eq_coe_of_pos n X Z Y Λ η hμ_pos w (hx_pos hμ_pos),
        EReal.coe_le_coe_iff] at hx
      exact hx
  let gw : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2
    (gradBetaLmeNegLogLik n X Z Y Λ xHat.1 xHat.2 + η • (xHat.1 - w.1),
     gradGammaLmeNegLogLik n X Z Y Λ xHat.1 xHat.2 +
       (WithLp.toLp 2 fun j : Fin q ↦ -μ / xHat.2 j) + η • (xHat.2 - w.2))
  let xL : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 x
  have hgw_eq : gw = g₀ + η • (WithLp.toLp 2 w₀ - WithLp.toLp 2 w) := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp only [gw, g₀, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring
  have hgw_norm : ‖gw‖ ≤ C₁ := by
    rw [hgw_eq]
    have hw_dist : ‖w₀ - w‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hw; exact hw.le
    have hwL : ‖WithLp.toLp 2 w₀ - WithLp.toLp 2 w‖ ≤ Real.sqrt 2 := by
      rw [← WithLp.toLp_sub]
      exact (toLp_norm_le_sqrt_two_mul _).trans
        (mul_le_mul_of_nonneg_left hw_dist (Real.sqrt_nonneg 2) |>.trans_eq (mul_one _))
    calc ‖g₀ + η • (WithLp.toLp 2 w₀ - WithLp.toLp 2 w)‖
        ≤ ‖g₀‖ + ‖η • (WithLp.toLp 2 w₀ - WithLp.toLp 2 w)‖ := norm_add_le _ _
      _ = ‖g₀‖ + η * ‖WithLp.toLp 2 w₀ - WithLp.toLp 2 w‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      _ ≤ C₁ := by dsimp [C₁]; linarith [mul_le_mul_of_nonneg_left hwL hη_pos.le]
  have hinner_gw : -C₁ * ‖xL - xHatL‖ ≤ ⟪gw, xL - xHatL⟫ := by
    have hcs : -⟪gw, xL - xHatL⟫ ≤ ‖gw‖ * ‖xL - xHatL‖ := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    have hmul : ‖gw‖ * ‖xL - xHatL‖ ≤ C₁ * ‖xL - xHatL‖ :=
      mul_le_mul_of_nonneg_right hgw_norm (norm_nonneg _)
    linarith
  have hinner_eq : ⟪gradBetaLmeNegLogLik n X Z Y Λ xHat.1 xHat.2 + η • (xHat.1 - w.1),
        x.1 - xHat.1⟫ +
      ⟪gradGammaLmeNegLogLik n X Z Y Λ xHat.1 xHat.2 +
        (WithLp.toLp 2 fun j : Fin q ↦ -μ / xHat.2 j) + η • (xHat.2 - w.2), x.2 - xHat.2⟫ =
      ⟪gw, xL - xHatL⟫ := by
    rw [WithLp.prod_inner_apply]; rfl
  have hnorm_sq : ‖x.1 - xHat.1‖ ^ 2 + ‖x.2 - xHat.2‖ ^ 2 = ‖xL - xHatL‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hκ_nn : 0 ≤ couplingQuad η (xHat.1 - w.1) (xHat.2 - w.2) :=
    couplingQuad_nonneg hη_pos.le _ _
  have hquad_d : C₀ - C₁ * ‖xL - xHatL‖ + α * ‖xL - xHatL‖ ^ 2 ≤ ρ := by
    change _ ≤ _ at hfo
    rw [hinner_eq, hnorm_sq] at hfo
    dsimp only [C₀, α, barEta]
    linarith
  have hcomp_sq : (α / 2) * ‖xL - xHatL‖ ^ 2 - C₁ ^ 2 / (2 * α) ≤
      α * ‖xL - xHatL‖ ^ 2 - C₁ * ‖xL - xHatL‖ := by
    have hpos : 0 ≤ (α / 2) * (‖xL - xHatL‖ - C₁ / α) ^ 2 := by positivity
    have hid : (α / 2) * (‖xL - xHatL‖ - C₁ / α) ^ 2 =
        (α / 2) * ‖xL - xHatL‖ ^ 2 - C₁ * ‖xL - xHatL‖ + C₁ ^ 2 / (2 * α) := by
      field_simp [hα_pos.ne']; ring
    linarith
  have hd_sq : ‖xL - xHatL‖ ^ 2 ≤ max 0 (2 * (ρ - C₀ + C₁ ^ 2 / (2 * α)) / α) := by
    have h1 : (α / 2) * ‖xL - xHatL‖ ^ 2 ≤ ρ - C₀ + C₁ ^ 2 / (2 * α) := by linarith
    exact ((le_div_iff₀ hα_pos).mpr (by linarith)).trans (le_max_right 0 _)
  calc ‖x‖ ≤ ‖xL‖ := prod_norm_le_toLp x
    _ = ‖xHatL + (xL - xHatL)‖ := by abel_nf
    _ ≤ ‖xHatL‖ + ‖xL - xHatL‖ := norm_add_le _ _
    _ ≤ ‖xHatL‖ + Real.sqrt (max 0 (2 * (ρ - C₀ + C₁ ^ 2 / (2 * α)) / α)) :=
        add_le_add le_rfl (Real.le_sqrt_of_sq_le hd_sq)
    _ ≤ ν := le_max_right _ _

end LocalLevelBoundedness

/-! ### Continuous Differentiability ($C^1$) and Lipschitz Gradient of `relaxedValueFun` -/

section ValueFunDifferentiability

/-- Exact Fréchet gradient (`HasGradientAt`) of $u_{\eta,\mu}$ on the Hilbert space
`WithLp 2 (Euc p × Euc q)` for all $\mu \ge 0$ and $\eta > \bar\eta$:
$\nabla u_{\eta,\mu}(w) = \eta (w - \mathcal{S}_{\eta,\mu}(w))$. -/
theorem hasGradientAt_relaxedValueFun {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : WithLp 2 (Euc p × Euc q)) :
    HasGradientAt (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp)
      (η • (w - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp))) w := by
  let uL2 : WithLp 2 (Euc p × Euc q) → ℝ := fun u ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp
  let SL2 : WithLp 2 (Euc p × Euc q) → WithLp 2 (Euc p × Euc q) := fun u ↦
    WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ u.ofLp)
  let g₀ : WithLp 2 (Euc p × Euc q) := η • (w - SL2 w)
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  let C : ℝ := η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))
  have hC_nn : 0 ≤ C := div_nonneg hη_pos.le (sub_pos.mpr hη).le
  let M : ℝ := η * (1 + C) + η / 2
  have hM_pos : 0 < M := by positivity
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds w (div_pos hc hM_pos)] with u hu
  have hu_dist : ‖u - w‖ < c / M := by simpa only [Metric.mem_ball, dist_eq_norm] using hu
  have hinner_eq : ⟪g₀, u - w⟫ = η * ⟪w - SL2 w, u - w⟫ := by
    change ⟪η • (w - SL2 w), u - w⟫ = _
    rw [inner_smul_left, conj_trivial]
  have hup : uL2 u - uL2 w - ⟪g₀, u - w⟫ ≤ M * ‖u - w‖ ^ 2 := by
    have h1 : uL2 u - uL2 w ≤ η * ⟪w - SL2 w, u - w⟫ + (η / 2) * ‖u - w‖ ^ 2 :=
      relaxedValueFun_sub_le n X Z Y Λ hΛ hη hμ w u
    have hnn : 0 ≤ η * (1 + C) * ‖u - w‖ ^ 2 := by positivity
    have hle : (η / 2) * ‖u - w‖ ^ 2 ≤ M * ‖u - w‖ ^ 2 := by
      dsimp [M]; linarith
    linarith
  have hlo : -(uL2 u - uL2 w - ⟪g₀, u - w⟫) ≤ M * ‖u - w‖ ^ 2 := by
    have h1 : uL2 w - uL2 u ≤ η * ⟪u - SL2 u, w - u⟫ + (η / 2) * ‖w - u‖ ^ 2 :=
      relaxedValueFun_sub_le n X Z Y Λ hΛ hη hμ u w
    have hneg1 : ⟪u - SL2 u, w - u⟫ = -⟪u - SL2 u, u - w⟫ := by
      rw [← inner_neg_right, neg_sub]
    have hS : ‖SL2 w - SL2 u‖ ≤ C * ‖w - u‖ := by
      simpa only [SL2, WithLp.toLp_ofLp] using
        norm_relaxedSolMap_sub_le n X Z Y Λ hΛ hη hμ w.ofLp u.ofLp
    have hcs : ⟪(w - u) - (SL2 w - SL2 u), u - w⟫ ≤ (1 + C) * ‖u - w‖ ^ 2 := by
      calc ⟪(w - u) - (SL2 w - SL2 u), u - w⟫
          ≤ ‖(w - u) - (SL2 w - SL2 u)‖ * ‖u - w‖ := real_inner_le_norm _ _
        _ ≤ (‖w - u‖ + ‖SL2 w - SL2 u‖) * ‖u - w‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (‖w - u‖ + C * ‖w - u‖) * ‖u - w‖ :=
            mul_le_mul_of_nonneg_right (add_le_add le_rfl hS) (norm_nonneg _)
        _ = (1 + C) * ‖u - w‖ ^ 2 := by rw [norm_sub_rev w u]; ring
    have hlin : ⟪w - SL2 w, u - w⟫ - ⟪u - SL2 u, u - w⟫ =
        ⟪(w - u) - (SL2 w - SL2 u), u - w⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [norm_sub_rev w u, hneg1, mul_neg] at h1
    have hmul : η * ⟪w - SL2 w, u - w⟫ - η * ⟪u - SL2 u, u - w⟫ ≤ η * (1 + C) * ‖u - w‖ ^ 2 := by
      rw [← mul_sub, hlin]
      exact (mul_le_mul_of_nonneg_left hcs hη_pos.le).trans_eq (by ring)
    calc -(uL2 u - uL2 w - ⟪g₀, u - w⟫)
        = (uL2 w - uL2 u) + η * ⟪w - SL2 w, u - w⟫ := by rw [hinner_eq]; ring
      _ ≤ (-(η * ⟪u - SL2 u, u - w⟫) + (η / 2) * ‖u - w‖ ^ 2) + η * ⟪w - SL2 w, u - w⟫ :=
          add_le_add h1 le_rfl
      _ = (η * ⟪w - SL2 w, u - w⟫ - η * ⟪u - SL2 u, u - w⟫) + (η / 2) * ‖u - w‖ ^ 2 := by ring
      _ ≤ η * (1 + C) * ‖u - w‖ ^ 2 + (η / 2) * ‖u - w‖ ^ 2 := add_le_add hmul le_rfl
      _ = M * ‖u - w‖ ^ 2 := by dsimp [M]; ring
  have habs : ‖uL2 u - uL2 w - ⟪g₀, u - w⟫‖ ≤ M * ‖u - w‖ ^ 2 := by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hup⟩
  calc ‖uL2 u - uL2 w - ⟪g₀, u - w⟫‖
      ≤ M * ‖u - w‖ ^ 2 := habs
    _ = (M * ‖u - w‖) * ‖u - w‖ := by ring
    _ ≤ c * ‖u - w‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_left hu_dist.le hM_pos.le).trans_eq
          (mul_div_cancel₀ c hM_pos.ne')

/-- Exact Fréchet derivative (`HasFDerivAt`) of `relaxedValueFun` directly on `Euc p × Euc q`. -/
theorem hasFDerivAt_relaxedValueFun {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    HasFDerivAt (relaxedValueFun n X Z Y Λ η μ)
      ((innerSL ℝ (η • (w.1 - (relaxedSolMap n X Z Y Λ η μ w).1))).coprod
        (innerSL ℝ (η • (w.2 - (relaxedSolMap n X Z Y Λ η μ w).2)))) w := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)
  have hgrad := (hasGradientAt_relaxedValueFun n X Z Y Λ hΛ hη hμ (WithLp.toLp 2 w)).hasFDerivAt
  refine (hgrad.comp w e.symm.toContinuousLinearMap.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨d₁, d₂⟩ ↦ ?_)
  simp only [e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.coprod_apply, innerSL_apply_apply, WithLp.prod_inner_apply,
    WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]

/-- Explicit Fréchet derivative formula `fderiv ℝ (relaxedValueFun n X Z Y Λ η μ) w`. -/
theorem fderiv_relaxedValueFun {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : Euc p × Euc q) :
    fderiv ℝ (relaxedValueFun n X Z Y Λ η μ) w =
      (innerSL ℝ (η • (w.1 - (relaxedSolMap n X Z Y Λ η μ w).1))).coprod
        (innerSL ℝ (η • (w.2 - (relaxedSolMap n X Z Y Λ η μ w).2))) :=
  (hasFDerivAt_relaxedValueFun n X Z Y Λ hΛ hη hμ w).fderiv

/-- Explicit Hilbert-space gradient formula
$\nabla u_{\eta,\mu}(w) = \eta (w - \mathcal{S}_{\eta,\mu}(w))$ on
`WithLp 2 (Euc p × Euc q)`. -/
theorem gradient_relaxedValueFun {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : WithLp 2 (Euc p × Euc q)) :
    gradient (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp) w =
      η • (w - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp)) :=
  (hasGradientAt_relaxedValueFun n X Z Y Λ hΛ hη hμ w).gradient

/-- Global Lipschitz norm estimate for the gradient of $u_{\eta,\mu}$ on
`WithLp 2 (Euc p × Euc q)` for all $\mu \ge 0$ and $\eta > \bar\eta$:
$\|\nabla u_{\eta,\mu}(w_1) - \nabla u_{\eta,\mu}(w_2)\| \le
\eta \left(1 + \frac{\eta}{\eta - \bar\eta}\right) \|w_1 - w_2\|$. -/
theorem norm_gradient_relaxedValueFun_sub_le {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w₁ w₂ : WithLp 2 (Euc p × Euc q)) :
    ‖gradient (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp) w₁ -
        gradient (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp) w₂‖ ≤
      η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) *
        ‖w₁ - w₂‖ := by
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  rw [gradient_relaxedValueFun n X Z Y Λ hΛ hη hμ w₁,
    gradient_relaxedValueFun n X Z Y Λ hΛ hη hμ w₂, ← smul_sub]
  have hS : ‖WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₁.ofLp) -
      WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₂.ofLp)‖ ≤
      (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) * ‖w₁ - w₂‖ := by
    simpa only [WithLp.toLp_ofLp] using
      norm_relaxedSolMap_sub_le n X Z Y Λ hΛ hη hμ w₁.ofLp w₂.ofLp
  have hrew : (w₁ - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₁.ofLp)) -
      (w₂ - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₂.ofLp)) =
      (w₁ - w₂) - (WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₁.ofLp) -
        WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₂.ofLp)) := by abel
  rw [norm_smul, Real.norm_of_nonneg hη_pos.le, hrew]
  calc η * ‖(w₁ - w₂) - (WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₁.ofLp) -
          WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₂.ofLp))‖
      ≤ η * (‖w₁ - w₂‖ + ‖WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₁.ofLp) -
          WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w₂.ofLp)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hη_pos.le
    _ ≤ η * (‖w₁ - w₂‖ +
          (η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hS) hη_pos.le
    _ = η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) *
          ‖w₁ - w₂‖ := by ring

/-- Global `LipschitzWith` continuity of the gradient of $u_{\eta,\mu}$ on
`WithLp 2 (Euc p × Euc q)` for all $\mu \ge 0$ and $\eta > \bar\eta$. -/
theorem lipschitzWith_gradient_relaxedValueFun {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) :
    LipschitzWith
      ⟨η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))),
        mul_nonneg ((weakConvexityBarEta_nonneg n Z Λ _).trans hη.le)
          (add_nonneg zero_le_one
            (div_nonneg ((weakConvexityBarEta_nonneg n Z Λ _).trans hη.le)
              (sub_pos.mpr hη).le))⟩
      (gradient (fun u : WithLp 2 (Euc p × Euc q) ↦
        relaxedValueFun n X Z Y Λ η μ u.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_gradient_relaxedValueFun_sub_le n X Z Y Λ hΛ hη hμ w₁ w₂

/-- Continuous differentiability (`ContDiff ℝ 1`) of $u_{\eta,\mu}$ on
`WithLp 2 (Euc p × Euc q)`. -/
theorem contDiff_one_relaxedValueFun_L2 {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) :
    ContDiff ℝ 1
      (fun w : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ w.ofLp) := by
  let uL2 : WithLp 2 (Euc p × Euc q) → ℝ := fun w ↦ relaxedValueFun n X Z Y Λ η μ w.ofLp
  have hdiff : Differentiable ℝ uL2 := fun w ↦
    (hasGradientAt_relaxedValueFun n X Z Y Λ hΛ hη hμ w).hasFDerivAt.differentiableAt
  have hfderiv : fderiv ℝ uL2 = fun w ↦
      innerSL ℝ (η • (w - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp))) := by
    ext w d
    have hf := (hasGradientAt_relaxedValueFun n X Z Y Λ hΛ hη hμ w).hasFDerivAt.fderiv
    rw [hf]; rfl
  have hg_cont : Continuous fun w : WithLp 2 (Euc p × Euc q) ↦
      η • (w - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp)) :=
    ((continuous_id (X := WithLp 2 (Euc p × Euc q))).sub
      (lipschitzWith_relaxedSolMap n X Z Y Λ hΛ hη hμ).continuous).const_smul η
  refine contDiff_one_iff_fderiv.mpr ⟨hdiff, ?_⟩
  rw [hfderiv]
  exact (innerSL ℝ (E := WithLp 2 (Euc p × Euc q))).continuous.comp hg_cont

/-- Continuous differentiability (`ContDiff ℝ 1`) of $u_{\eta,\mu}$ on `Euc p × Euc q` for all
$\mu \ge 0$ and $\eta > \bar\eta$. -/
theorem contDiff_one_relaxedValueFun {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) :
    ContDiff ℝ 1 (relaxedValueFun n X Z Y Λ η μ) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)
  exact (contDiff_one_relaxedValueFun_L2 n X Z Y Λ hΛ hη hμ).comp e.symm.contDiff

end ValueFunDifferentiability

/-! ### Non-Vacuity Witness -/

section Witness

private lemma minEigenvalue_one_fin2 :
    minEigenvalue (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one = 1 := by
  apply le_antisymm
  · let e : Euc 2 := EuclideanSpace.single 0 1
    have hnorm : ‖e‖ ^ 2 = 1 := by simp [e]
    have hdot : dotProduct e.ofLp ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e.ofLp) = 1 := by
      rw [Matrix.one_mulVec, ← hnorm, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hle := minEigenvalue_mul_norm_sq_le_dotProduct
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one e
    rwa [hnorm, mul_one, hdot] at hle
  · rw [minEigenvalue_def, Finset.le_inf'_iff]; intro k _
    let h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
    let v : Euc 2 := h1.eigenvectorBasis k
    have hv1 : ‖v‖ = 1 := h1.eigenvectorBasis.orthonormal.norm_eq_one k
    have hmul : v.ofLp = (h1.eigenvalues k) • v.ofLp := by
      simpa [Matrix.one_mulVec] using h1.mulVec_eigenvectorBasis k
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h0 ↦ by
      have : v = 0 := WithLp.ofLp_injective 2 h0; rw [this, norm_zero] at hv1; norm_num at hv1)
    exact (mul_right_cancel₀ hj (by
      simpa [one_mul, Pi.smul_apply, smul_eq_mul] using congrFun hmul j)).le

/-- Nontrivial (`m = 2, p = 2, q = 2`) non-vacuity witness verifying
`hasGradientAt_relaxedValueFun`, `lipschitzWith_gradient_relaxedValueFun`,
`lipschitzWith_relaxedSolMap`, and `contDiff_one_relaxedValueFun` for
`η = 2 > weakConvexityBarEta = 1` and `μ = 1`. -/
theorem exists_valueFun_witness :
    ∃ (n : Fin 2 → ℕ)
      (X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ)
      (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (hΛ : ∀ i, (Λ i).PosDef) (η μ : ℝ) (K_S K_grad : NNReal),
      0 < weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) ∧
      weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧
      0 < μ ∧
      (K_S : ℝ) = η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)) ∧
      (K_grad : ℝ) =
        η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) ∧
      LipschitzWith K_S (fun w : WithLp 2 (Euc 2 × Euc 2) ↦
        WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp)) ∧
      (∀ w : WithLp 2 (Euc 2 × Euc 2),
        HasGradientAt
          (fun u : WithLp 2 (Euc 2 × Euc 2) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp)
          (η • (w - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp))) w) ∧
      LipschitzWith K_grad (gradient (fun u : WithLp 2 (Euc 2 × Euc 2) ↦
        relaxedValueFun n X Z Y Λ η μ u.ofLp)) ∧
      ContDiff ℝ 1 (relaxedValueFun n X Z Y Λ η μ) := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Y : ∀ i, EuclideanSpace ℝ (Fin (n i)) := fun _ ↦ 0
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hΛ_herm : ∀ i, (Λ i).IsHermitian := fun i ↦ (hΛ i).isHermitian
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    refine le_antisymm Matrix.l2_opNorm_one_le ?_
    have h0 := Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    rwa [Matrix.one_apply_eq, norm_one] at h0
  have hnuGroup_eq : ∀ i : Fin 2, nuGroup n Z Λ hΛ_herm i = (1 / 2 : ℝ) := fun i ↦ by
    rw [nuGroup_of_pos n Z Λ hΛ_herm (i := i) Nat.zero_lt_two]
    dsimp [Z, Λ, n]; rw [minEigenvalue_one_fin2, hnorm_one]; norm_num
  have hnu_eq : weakConvexityNu n Z Λ hΛ_herm = (1 / 2 : ℝ) := by
    rw [weakConvexityNu_def]
    split_ifs with hm
    · exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hnuGroup_eq i).le)
        ((hnuGroup_eq 0) ▸ Finset.le_sup' (nuGroup n Z Λ hΛ_herm) (Finset.mem_univ 0))
    · exact absurd Nat.zero_lt_two hm
  have hbarEta_eq : weakConvexityBarEta n Z Λ hΛ_herm = 1 := by
    rw [weakConvexityBarEta_def, hnu_eq]; norm_num
  have hη : weakConvexityBarEta n Z Λ hΛ_herm < (2 : ℝ) := by rw [hbarEta_eq]; exact one_lt_two
  let K_S : NNReal := ⟨2 / (2 - weakConvexityBarEta n Z Λ hΛ_herm),
    div_nonneg zero_le_two (sub_pos.mpr hη).le⟩
  let K_grad : NNReal := ⟨2 * (1 + 2 / (2 - weakConvexityBarEta n Z Λ hΛ_herm)), by
    have hsub : 0 < 2 - weakConvexityBarEta n Z Λ hΛ_herm := sub_pos.mpr hη
    positivity⟩
  exact ⟨n, X, Z, Y, Λ, hΛ, 2, 1, K_S, K_grad,
    by rw [hbarEta_eq]; exact one_pos, hη, one_pos, rfl, rfl,
    lipschitzWith_relaxedSolMap n X Z Y Λ hΛ hη zero_le_one,
    hasGradientAt_relaxedValueFun n X Z Y Λ hΛ hη zero_le_one,
    lipschitzWith_gradient_relaxedValueFun n X Z Y Λ hΛ hη zero_le_one,
    contDiff_one_relaxedValueFun n X Z Y Λ hΛ hη zero_le_one⟩

end Witness

end Papers.arxiv_2209_10575
