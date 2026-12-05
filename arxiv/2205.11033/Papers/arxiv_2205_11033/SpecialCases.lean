module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, "Augmented Newton
   Method for Optimization: Global Linear Rate and Momentum Interpretation", arXiv:2205.11033
   (v1), https://arxiv.org/abs/2205.11033. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2205_11033.Algorithms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Topology.Instances.Matrix

/-!
# Limiting Behavior and Special Cases of Penalty and Augmented Newton Methods

This module formalizes under standard Lean axioms the asymptotic limiting behavior as
$\rho \to \infty$, the sharp singular-Hessian counterexample, Levenberg and Levenberg–Marquardt
specializations, Polyak heavy-ball momentum reformulation, and one-dimensional root-finding
formulas from Section 3.3 of Md Sarowar Morshed, *Augmented Newton Method for Optimization: Global
Linear Rate and Momentum Interpretation* (`arXiv:2205.11033v1`).

## Main declarations

- `Papers.arxiv_2205_11033.pinv_transpose_mul_self_mul_transpose`,
  `Papers.arxiv_2205_11033.tendsto_inv_smul_one_add_transpose_mul_self_inv_mul_transpose`,
  `Papers.arxiv_2205_11033.weightedNewtonStep`,
  `Papers.arxiv_2205_11033.tendsto_pnmStep_atTop_weightedNewtonStep`,
  `Papers.arxiv_2205_11033.tendsto_anmStep_atTop_weightedNewtonStep`,
  `Papers.arxiv_2205_11033.exists_pnmStep_anmStep_tendsto_ne_dampedNewtonStep`: Tikhonov
  pseudoinverse limit, sharp $G$-weighted minimum-norm limiting Newton step, exact agreement with
  `dampedNewtonStep` when $\mathbf{H}(x_k) \succ 0$ or $G = c I$, and a two-dimensional quadratic
  counterexample for singular $\mathbf{H}(x_k)$ and anisotropic $G \succ 0$.
- `Papers.arxiv_2205_11033.levenbergStep`, `Papers.arxiv_2205_11033.augLevenbergStep`,
  `Papers.arxiv_2205_11033.diagHessian`, `Papers.arxiv_2205_11033.levenbergMarquardtStep`,
  `Papers.arxiv_2205_11033.augLevenbergMarquardtStep`,
  `Papers.arxiv_2205_11033.momentumMatrix`,
  `Papers.arxiv_2205_11033.scalarPnmRootStep`, `Papers.arxiv_2205_11033.scalarAnmRootStep`:
  Levenberg, Levenberg–Marquardt, heavy-ball momentum, and scalar root-finding specializations.

## Source correspondence

- Section 3.3, Lemma 9, Equations
  (30)–(32) and (310) (`\label{als:an:30}`–`\label{als:an:32}`):
  `pinv_transpose_mul_self_mul_transpose`,
  `tendsto_inv_smul_one_add_transpose_mul_self_inv_mul_transpose`, `weightedNewtonStep`,
  `tendsto_pnmStep_atTop_weightedNewtonStep`, `weightedNewtonStep_isProjectedNewtonSol`,
  `tendsto_anmStep_atTop_weightedNewtonStep`,
  `tendsto_pnmStep_atTop_dampedNewtonStep_of_posDef`,
  `tendsto_anmStep_atTop_dampedNewtonStep_of_posDef`,
  `tendsto_pnmStep_atTop_dampedNewtonStep_of_smul_one`,
  `tendsto_anmStep_atTop_dampedNewtonStep_of_smul_one`,
  `exists_pnmStep_anmStep_tendsto_ne_dampedNewtonStep`.
- Section 3.3, Equations (33)–(37) (`\label{als:an:33}`–`\label{als:an:37}`) and scalar
  root-finding updates: `levenbergStep`, `augLevenbergStep`, `diagHessian`,
  `levenbergMarquardtStep`, `augLevenbergMarquardtStep`, `momentumMatrix`,
  `anmStep_eq_pnmStep_add_momentumMatrix`, `scalarPnmRootStep`, `scalarAnmRootStep`,
  `pnmStep_fin_one_eq_scalarPnmRootStep`, `anmStep_fin_one_eq_scalarAnmRootStep`.

## Formalization Notes

- In `arXiv:2205.11033v1`, Lemma 9 (`\label{als:an:lem:9}`, Equations (30)–(32)) claims that as
  $\rho \to \infty$, both PNM and ANM converge to the Euclidean Moore–Penrose damped Newton step
  $x_k - \frac{1}{L}\mathbf{H}^\dagger(x_k)\nabla f(x_k)$. In Equation (31), the derivation rewrites
  $G^{-1/2}(Y_k^\top Y_k)^\dagger Y_k^\top$ for $Y_k = \mathbf{H}^{1/2}(x_k)G^{-1/2}$ as
  $G^{1/2}(G^{1/2}\mathbf{H}(x_k)G^{1/2})^\dagger G^{1/2}\mathbf{H}^{1/2}(x_k)$ and cancels with
  $\mathbf{H}^{\dagger/2}(x_k)$ to obtain $\mathbf{H}^\dagger(x_k)$, which does not hold when
  $\mathbf{H}(x_k)$ is singular and $G \succ 0$ is anisotropic (additionally, the ANM limit in
  Equation (32) uses Assumption 3 so that $\frac{1}{\rho}\mathbf{K}(x_k)G(x_k - x_{k-1}) \to 0$).
  In general under Assumptions 2 and 3, both PNM and ANM converge as $\rho \to \infty$ to the
  $G$-weighted minimum-norm projected Newton update `weightedNewtonStep`
  ($x_k - \frac{1}{L} G^{-1/2}(G^{-1/2}\mathbf{H}(x_k)G^{-1/2})^\dagger G^{-1/2}\nabla f(x_k)$),
  which solves the projected Newton system (`weightedNewtonStep_isProjectedNewtonSol`) and agrees
  with `dampedNewtonStep` whenever $\mathbf{H}(x_k) \succ 0$ or $G = c I$ ($c > 0$), while
  `exists_pnmStep_anmStep_tendsto_ne_dampedNewtonStep` gives a concrete two-dimensional convex
  quadratic satisfying all standing assumptions and Assumptions 1–3 where the common limit differs
  from `dampedNewtonStep`.
-/

@[expose] public section

namespace Papers.arxiv_2205_11033

open Filter Topology
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Tikhonov pseudoinverse limit, weighted Newton limit, and singular-Hessian witness -/

/-- Normal-equation Moore–Penrose identity `(Yᵀ * Y).pinv * Yᵀ = Y.pinv` for any real matrix `Y`.
-/
theorem pinv_transpose_mul_self_mul_transpose {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    (Yᵀ * Y).pinv * Yᵀ = Y.pinv := by
  let S : Matrix (Fin n) (Fin n) ℝ := Yᴴ * Y
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (A := Y)]
  change S.pinv * Yᴴ = Y.pinv
  have hS : S.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Y
  have hSY : S * Y.pinv = Yᴴ := Matrix.conjTranspose_mul_self_mul_pinv Y
  have hYS : Y.pinvᴴ * S = Y := by
    have h := congrArg Matrix.conjTranspose hSY
    rwa [Matrix.conjTranspose_mul, hS.isHermitian.eq, Matrix.conjTranspose_conjTranspose] at h
  have hYX : Y * (S.pinv * Yᴴ) = Y * Y.pinv := by
    calc Y * (S.pinv * Yᴴ) = (Y.pinvᴴ * S) * (S.pinv * (S * Y.pinv)) := by rw [hYS, hSY]
      _ = Y.pinvᴴ * (S * S.pinv * S) * Y.pinv := by simp only [Matrix.mul_assoc]
      _ = (Y.pinvᴴ * S) * Y.pinv := by rw [Matrix.mul_pinv_mul_self, ← Matrix.mul_assoc]
      _ = Y * Y.pinv := by rw [hYS]
  refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨by rw [hYX, Matrix.mul_pinv_mul_self], ?_, ?_, ?_⟩
  · calc (S.pinv * Yᴴ) * Y * (S.pinv * Yᴴ) = (S.pinv * S * S.pinv) * Yᴴ := by
            simp only [S, Matrix.mul_assoc]
      _ = S.pinv * Yᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hYX]; exact Matrix.isHermitian_mul_pinv Y
  · rw [Matrix.mul_assoc]; exact Matrix.isHermitian_pinv_mul S

/-- Tikhonov regularization limit: as `ρ → ∞`, `(ρ⁻¹ • 1 + Yᵀ * Y)⁻¹ * Yᵀ` converges to `Y.pinv`.
-/
theorem tendsto_inv_smul_one_add_transpose_mul_self_inv_mul_transpose {m n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    Tendsto (fun ρ : ℝ ↦ (ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + Yᵀ * Y)⁻¹ * Yᵀ)
      Filter.atTop (𝓝 Y.pinv) := by
  let S : Matrix (Fin n) (Fin n) ℝ := Yᵀ * Y
  have htr : Yᵀ = Yᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial (A := Y)).symm
  have hS : S.PosSemidef := by
    simpa only [S, htr] using Matrix.posSemidef_conjTranspose_mul_self Y
  let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  have hC : C.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hCC : C ^ 2 = S := by rw [sq, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have hSY : S * Y.pinv = Yᵀ := by
    simpa only [S, htr] using Matrix.conjTranspose_mul_self_mul_pinv Y
  have hClim : Tendsto (fun ε : ℝ ↦ (C ^ 2 + ε • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * C)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 C.pinv) := by
    rw [pinv_eq_covariancePseudoInverse_of_posSemidef hC]
    exact Matrix.tendsto_inv_sq_add_smul_mul hC
  have hinv_atTop : Tendsto (fun ρ : ℝ ↦ ρ⁻¹) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      Filter.eventually_atTop.mpr ⟨1, fun ρ hρ ↦ inv_pos.mpr (zero_lt_one.trans_le hρ)⟩⟩
  have hcomp : Tendsto
      (fun ρ : ℝ ↦ ((C ^ 2 + ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * C) * (C * Y.pinv))
      Filter.atTop (𝓝 (C.pinv * (C * Y.pinv))) :=
    ((continuous_id.matrix_mul continuous_const).tendsto C.pinv).comp (hClim.comp hinv_atTop)
  have htarget : C.pinv * (C * Y.pinv) = Y.pinv := by
    calc C.pinv * (C * Y.pinv) = (C.pinv * C.pinv * C) * C * Y.pinv := by
            rw [pinv_mul_pinv_mul_of_posSemidef hC, Matrix.mul_assoc]
      _ = S.pinv * (C * C * Y.pinv) := by
            rw [pinv_sqrt_mul_pinv_sqrt_of_posSemidef hS]; simp only [Matrix.mul_assoc]
      _ = Y.pinv := by rw [← sq, hCC, hSY, pinv_transpose_mul_self_mul_transpose Y]
  rw [← htarget]
  refine hcomp.congr fun ρ ↦ ?_
  rw [add_comm (C ^ 2), hCC, Matrix.mul_assoc, ← Matrix.mul_assoc C C, ← sq, hCC, hSY]

/-- The $G$-weighted minimum-norm projected Newton update
$x_k - \frac{1}{L} G^{-1/2}\bigl(G^{-1/2}\mathbf{H}(x_k)G^{-1/2}\bigr)^\dagger G^{-1/2}
\nabla f(x_k)$, which is the sharp $\rho \to \infty$ limit of both `pnmStep` and `anmStep`. -/
noncomputable def weightedNewtonStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) (x_k : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x_k - L⁻¹ •
    ((CFC.sqrt G)⁻¹ * ((CFC.sqrt G)⁻¹ * hessianMatrix f x_k * (CFC.sqrt G)⁻¹).pinv *
      (CFC.sqrt G)⁻¹).toEuclideanLin (gradient f x_k)

/-- Definitional unfolding of `weightedNewtonStep`. -/
theorem weightedNewtonStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L : ℝ) (x_k : EuclideanSpace ℝ (Fin n)) :
    weightedNewtonStep f G L x_k = x_k - L⁻¹ •
      ((CFC.sqrt G)⁻¹ * ((CFC.sqrt G)⁻¹ * hessianMatrix f x_k * (CFC.sqrt G)⁻¹).pinv *
        (CFC.sqrt G)⁻¹).toEuclideanLin (gradient f x_k) := rfl

private lemma posDef_sqrt_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    (CFC.sqrt G).PosDef := by
  have hpsd : (CFC.sqrt G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  refine hpsd.posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
  have hpos := hG.det_pos
  rw [← CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma regInvMatrix_eq_sqrt_inv_congr {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    regInvMatrix f G ρ x_k = (CFC.sqrt G)⁻¹ *
      (ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (CFC.sqrt G)⁻¹ * hessianMatrix f x_k * (CFC.sqrt G)⁻¹)⁻¹ * (CFC.sqrt G)⁻¹ := by
  let S := CFC.sqrt G
  have hS : S.PosDef := posDef_sqrt_of_posDef hG
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hApsd : (S⁻¹ * hessianMatrix f x_k * S⁻¹).PosSemidef := by
    have h := hH.mul_mul_conjTranspose_same S⁻¹
    rwa [hS.inv.isHermitian.eq] at h
  have hIdet : IsUnit (ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) +
      S⁻¹ * hessianMatrix f x_k * S⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.PosDef.one.smul (inv_pos.mpr hρ)).add_posSemidef hApsd).isUnit
  have hfac : ρ⁻¹ • G + hessianMatrix f x_k =
      S * (ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + S⁻¹ * hessianMatrix f x_k * S⁻¹) * S := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]; congr 1
    calc hessianMatrix f x_k = (S * S⁻¹) * hessianMatrix f x_k * (S⁻¹ * S) := by
            rw [S.mul_nonsing_inv hSdet, S.nonsing_inv_mul hSdet, Matrix.one_mul, Matrix.mul_one]
      _ = S * (S⁻¹ * hessianMatrix f x_k * S⁻¹) * S := by simp only [Matrix.mul_assoc]
  rw [regInvMatrix_def]; refine Matrix.inv_eq_right_inv ?_
  calc (ρ⁻¹ • G + hessianMatrix f x_k) *
        (S⁻¹ * (ρ⁻¹ • 1 + S⁻¹ * hessianMatrix f x_k * S⁻¹)⁻¹ * S⁻¹)
      = S * (ρ⁻¹ • 1 + S⁻¹ * hessianMatrix f x_k * S⁻¹) * (S * S⁻¹) *
          (ρ⁻¹ • 1 + S⁻¹ * hessianMatrix f x_k * S⁻¹)⁻¹ * S⁻¹ := by
          rw [hfac]; simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [S.mul_nonsing_inv hSdet, Matrix.mul_one, Matrix.mul_assoc S,
            (ρ⁻¹ • 1 + S⁻¹ * hessianMatrix f x_k * S⁻¹).mul_nonsing_inv hIdet, Matrix.mul_one,
            S.mul_nonsing_inv hSdet]

/-- On `LinearMap.range (hessianMatrix f x_k).toEuclideanLin`, `regInvMatrix f G ρ x_k` converges as
`ρ → ∞` to `R * (R * hessianMatrix f x_k * R).pinv * R` with `R = (CFC.sqrt G)⁻¹`. -/
theorem tendsto_regInvMatrix_toEuclideanLin_of_mem_range {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {x_k w : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef)
    (hw : w ∈ LinearMap.range (hessianMatrix f x_k).toEuclideanLin) :
    Tendsto (fun ρ : ℝ ↦ (regInvMatrix f G ρ x_k).toEuclideanLin w) Filter.atTop
      (𝓝 (((CFC.sqrt G)⁻¹ * ((CFC.sqrt G)⁻¹ * hessianMatrix f x_k * (CFC.sqrt G)⁻¹).pinv *
        (CFC.sqrt G)⁻¹).toEuclideanLin w)) := by
  let H := hessianMatrix f x_k
  let S_H := CFC.sqrt H
  let R := (CFC.sqrt G)⁻¹
  let Y := S_H * R
  have hSHt : S_Hᵀ = S_H := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq]
  have hRt : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (posDef_sqrt_of_posDef hG).inv.isHermitian.eq]
  have hYt : Yᵀ = R * S_H := by simp only [Y, Matrix.transpose_mul, hSHt, hRt]
  have hYtY : Yᵀ * Y = R * H * R := by
    calc Yᵀ * Y = R * (S_H * S_H) * R := by rw [hYt]; simp only [Y, Matrix.mul_assoc]
      _ = R * H * R := by rw [CFC.sqrt_mul_sqrt_self H hH.nonneg]
  rw [← hH.range_toEuclideanLin_sqrt] at hw
  obtain ⟨u, rfl⟩ := hw
  have hlimRY : Tendsto (fun ρ : ℝ ↦ R * ((ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + Yᵀ * Y)⁻¹ * Yᵀ))
      Filter.atTop (𝓝 (R * Y.pinv)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto Y.pinv).comp
      (tendsto_inv_smul_one_add_transpose_mul_self_inv_mul_transpose Y)
  have hlimVec : Tendsto (fun ρ : ℝ ↦
      (R * ((ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + Yᵀ * Y)⁻¹ * Yᵀ)).toEuclideanLin u)
      Filter.atTop (𝓝 ((R * Y.pinv).toEuclideanLin u)) := by
    have hcont : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin u := by
      have h0 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u :=
        Continuous.clm_apply (Matrix.continuous_toEuclideanCLM (ι := Fin n) (𝕜 := ℝ))
          continuous_const
      simpa only [Matrix.toEuclideanCLM_apply] using h0
    exact (hcont.tendsto (R * Y.pinv)).comp hlimRY
  have htarget : (R * Y.pinv).toEuclideanLin u =
      (R * (R * H * R).pinv * R).toEuclideanLin (S_H.toEuclideanLin u) := by
    rw [← pinv_transpose_mul_self_mul_transpose Y, hYtY, hYt]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [← htarget]
  refine hlimVec.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with ρ hρ
  change (R * ((ρ⁻¹ • 1 + Yᵀ * Y)⁻¹ * Yᵀ)).toEuclideanLin u =
    (regInvMatrix f G ρ x_k).toEuclideanLin (S_H.toEuclideanLin u)
  rw [regInvMatrix_eq_sqrt_inv_congr hH hG hρ, ← hYtY, hYt]
  simp only [R, H, S_H, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Sharp PNM limiting theorem: when `(hessianMatrix f x_k).PosSemidef`, `G.PosDef`, and
`IsGradInHessianRange f` hold, `pnmStep f G L ρ x_k` converges as `ρ → ∞` to
`weightedNewtonStep f G L x_k`. -/
theorem tendsto_pnmStep_atTop_weightedNewtonStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hrange : IsGradInHessianRange f) :
    Tendsto (fun ρ : ℝ ↦ pnmStep f G L ρ x_k) Filter.atTop
      (𝓝 (weightedNewtonStep f G L x_k)) :=
  tendsto_const_nhds.sub
    ((tendsto_regInvMatrix_toEuclideanLin_of_mem_range (f := f) hH hG (hrange x_k)).const_smul L⁻¹)

/-- The matrix `R * (R * H * R).pinv * R` with `R = (CFC.sqrt G)⁻¹` is an inner `{1}`-inverse of
`H` whenever `H.PosSemidef` and `G.PosDef`. -/
theorem isInnerInverse_sqrt_inv_mul_pinv_mul_sqrt_inv {n : ℕ}
    {H G : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) (hG : G.PosDef) :
    Matrix.IsInnerInverse H ((CFC.sqrt G)⁻¹ * ((CFC.sqrt G)⁻¹ * H * (CFC.sqrt G)⁻¹).pinv *
      (CFC.sqrt G)⁻¹) := by
  let S := CFC.sqrt G
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp (posDef_sqrt_of_posDef hG).isUnit
  let A := S⁻¹ * H * S⁻¹
  have hH_eq : H = S * A * S := by
    have _ := hH.nonneg
    calc H = (S * S⁻¹) * H * (S⁻¹ * S) := by
          rw [S.mul_nonsing_inv hSdet, S.nonsing_inv_mul hSdet, Matrix.one_mul, Matrix.mul_one]
      _ = S * A * S := by simp only [A, Matrix.mul_assoc]
  rw [Matrix.isInnerInverse_iff]
  calc H * (S⁻¹ * A.pinv * S⁻¹) * H
      = S * A * (S * S⁻¹) * A.pinv * (S⁻¹ * S) * A * S := by
          conv_lhs => rw [hH_eq]
          simp only [Matrix.mul_assoc]
    _ = S * (A * A.pinv * A) * S := by
          rw [S.mul_nonsing_inv hSdet, S.nonsing_inv_mul hSdet, Matrix.mul_one,
            Matrix.mul_assoc _ 1 _, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = H := by rw [Matrix.mul_pinv_mul_self, ← hH_eq]

/-- Under `(hessianMatrix f x_k).PosSemidef`, `G.PosDef`, and `IsGradInHessianRange f`,
`weightedNewtonStep f G L x_k` solves `IsProjectedNewtonSol f L x_k`. -/
theorem weightedNewtonStep_isProjectedNewtonSol {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hrange : IsGradInHessianRange f) :
    IsProjectedNewtonSol f L x_k (weightedNewtonStep f G L x_k) := by
  rw [isProjectedNewtonSol_iff_toEuclideanLin_eq hH, weightedNewtonStep, sub_sub_cancel_left,
    map_neg, map_smul]
  congr 2
  obtain ⟨v, hv⟩ := hrange x_k; rw [← hv]
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin v)
      (isInnerInverse_sqrt_inv_mul_pinv_mul_sqrt_inv hH hG).mul_mul_eq_self

/-- Among all feasible vectors of the projected Newton linear constraint,
`weightedNewtonStep f G L x_k` minimizes the $G$-weighted step norm `y ↦ quadNormSq G (y - x_k)`. -/
theorem isMinOn_quadNormSq_weightedNewtonStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hrange : IsGradInHessianRange f) :
    IsMinOn (fun y ↦ quadNormSq G (y - x_k))
      {y | (hessianMatrix f x_k).toEuclideanLin (y - x_k) = -(L⁻¹ • gradient f x_k)}
      (weightedNewtonStep f G L x_k) := by
  let H := hessianMatrix f x_k
  let S := CFC.sqrt G
  let R := S⁻¹
  let A := R * H * R
  let x_w := weightedNewtonStep f G L x_k
  have hS : S.PosDef := posDef_sqrt_of_posDef hG
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hA : A.PosSemidef := by
    have h := hH.mul_mul_conjTranspose_same R; rwa [hS.inv.isHermitian.eq] at h
  have hx_feas : H.toEuclideanLin (x_w - x_k) = -(L⁻¹ • gradient f x_k) :=
    (weightedNewtonStep_isProjectedNewtonSol hH hG hrange).1
  intro y hy
  change quadNormSq G (x_w - x_k) ≤ quadNormSq G (y - x_k)
  have hHdiff : H.toEuclideanLin (y - x_w) = 0 := by
    rw [show y - x_w = (y - x_k) - (x_w - x_k) by abel, map_sub, hy, hx_feas, sub_self]
  have hASdiff : A.toEuclideanLin (S.toEuclideanLin (y - x_w)) = 0 := by
    have hARS : A * S = R * H := by
      calc A * S = R * H * (R * S) := by simp only [A, Matrix.mul_assoc]
        _ = R * H := by rw [S.nonsing_inv_mul hSdet, Matrix.mul_one]
    have happ := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin (y - x_w)) hARS
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] at happ
    rw [happ, hHdiff, map_zero]
  have horth : ⟪x_w - x_k, G.toEuclideanLin (y - x_w)⟫_ℝ = 0 := by
    have hSR : S * (R * A.pinv * R) = A.pinv * R := by
      calc S * (R * A.pinv * R) = (S * R) * A.pinv * R := by simp only [Matrix.mul_assoc]
        _ = A.pinv * R := by rw [S.mul_nonsing_inv hSdet, Matrix.one_mul]
    have hxw_sub : S.toEuclideanLin (x_w - x_k) =
        -(L⁻¹ • A.pinv.toEuclideanLin (R.toEuclideanLin (gradient f x_k))) := by
      simp only [x_w, weightedNewtonStep, sub_sub_cancel_left, map_neg, map_smul]; congr 2
      simpa only [R, A, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin (gradient f x_k)) hSR
    have hG_apply : G.toEuclideanLin (y - x_w) = S.toEuclideanLin (S.toEuclideanLin (y - x_w)) := by
      have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin (y - x_w))
        (CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg).symm
      simpa only [S, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h0
    let wR := R.toEuclideanLin (gradient f x_k)
    have hApinv : A.pinv.toEuclideanLin wR =
        A.toEuclideanLin ((A.pinv * A.pinv).toEuclideanLin wR) := by
      have hmul : A * (A.pinv * A.pinv) = A.pinv := by
        rw [← Matrix.mul_assoc, (commute_pinv_of_posSemidef hA).eq, Matrix.pinv_mul_self_mul_pinv]
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin wR) hmul.symm
    rw [hG_apply, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian) (x_w - x_k),
      hxw_sub, inner_neg_left, real_inner_smul_left, hApinv,
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian), hASdiff, inner_zero_right,
      mul_zero, neg_zero]
  rw [show y - x_k = (x_w - x_k) + (y - x_w) by abel,
    quadNormSq_add_of_isHermitian hG.isHermitian (x_w - x_k) (y - x_w), horth]
  linarith [quadNormSq_nonneg_of_posSemidef hG.posSemidef (y - x_w)]

/-- Sharp ANM limiting theorem: when `(hessianMatrix f x_k).PosSemidef`, `G.PosDef`,
`IsGradInHessianRange f`, and step regularity at `x_k` hold, `anmStep f G L ρ x_prev x_k` converges
as `ρ → ∞` to `weightedNewtonStep f G L x_k`. -/
theorem tendsto_anmStep_atTop_weightedNewtonStep {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L : ℝ} {x_prev x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef) (hrange : IsGradInHessianRange f)
    (hstep : (hessianMatrix f x_k).PosDef ∨
      G.toEuclideanLin (x_k - x_prev) ∈ LinearMap.range (hessianMatrix f x_k).toEuclideanLin) :
    Tendsto (fun ρ : ℝ ↦ anmStep f G L ρ x_prev x_k) Filter.atTop
      (𝓝 (weightedNewtonStep f G L x_k)) := by
  have hw_mem : G.toEuclideanLin (x_k - x_prev) ∈
      LinearMap.range (hessianMatrix f x_k).toEuclideanLin := by
    rcases hstep with hHpos | hmem
    · refine ⟨(hessianMatrix f x_k)⁻¹.toEuclideanLin (G.toEuclideanLin (x_k - x_prev)), ?_⟩
      simpa only [Matrix.toEuclideanCLM_apply] using
        Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hHpos.det_pos.ne'
          (G.toEuclideanLin (x_k - x_prev))
    · exact hmem
  have hmom : Tendsto (fun ρ : ℝ ↦
      ρ⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin (G.toEuclideanLin (x_k - x_prev)))
      Filter.atTop (𝓝 0) := by
    simpa only [zero_smul] using tendsto_inv_atTop_zero.smul
      (tendsto_regInvMatrix_toEuclideanLin_of_mem_range (f := f) hH hG hw_mem)
  have hsum : Tendsto (fun ρ : ℝ ↦ pnmStep f G L ρ x_k +
        ρ⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin (G.toEuclideanLin (x_k - x_prev)))
      Filter.atTop (𝓝 (weightedNewtonStep f G L x_k)) := by
    simpa only [add_zero] using (tendsto_pnmStep_atTop_weightedNewtonStep hH hG hrange).add hmom
  refine hsum.congr fun ρ ↦ ?_
  simp only [anmStep_def, pnmStep_def, map_sub, map_smul]; abel

/-- When `(hessianMatrix f x_k).PosDef` and `G.PosDef`, `weightedNewtonStep f G L x_k` coincides
with `dampedNewtonStep f L⁻¹ x_k`. -/
theorem weightedNewtonStep_eq_dampedNewtonStep_of_posDef {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    {x_k : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x_k).PosDef) (hG : G.PosDef) :
    weightedNewtonStep f G L x_k = dampedNewtonStep f L⁻¹ x_k := by
  have hinv : (CFC.sqrt G)⁻¹ * ((CFC.sqrt G)⁻¹ * hessianMatrix f x_k * (CFC.sqrt G)⁻¹).pinv *
      (CFC.sqrt G)⁻¹ = (hessianMatrix f x_k)⁻¹ :=
    (Matrix.isInnerInverse_iff_eq_inv hH.isUnit).mp
      (isInnerInverse_sqrt_inv_mul_pinv_mul_sqrt_inv hH.posSemidef hG)
  rw [weightedNewtonStep, dampedNewtonStep_def, hinv, Matrix.IsUnit.pinv_eq_inv hH.isUnit]

/-- When `(hessianMatrix f x_k).PosDef` and `G.PosDef`, `pnmStep f G L ρ x_k` converges as `ρ → ∞`
to `dampedNewtonStep f L⁻¹ x_k`. -/
theorem tendsto_pnmStep_atTop_dampedNewtonStep_of_posDef {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    {x_k : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x_k).PosDef) (hG : G.PosDef) :
    Tendsto (fun ρ : ℝ ↦ pnmStep f G L ρ x_k) Filter.atTop
      (𝓝 (dampedNewtonStep f L⁻¹ x_k)) := by
  have hmem : gradient f x_k ∈ LinearMap.range (hessianMatrix f x_k).toEuclideanLin := by
    refine ⟨(hessianMatrix f x_k)⁻¹.toEuclideanLin (gradient f x_k), ?_⟩
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hH.det_pos.ne' (gradient f x_k)
  rw [← weightedNewtonStep_eq_dampedNewtonStep_of_posDef hH hG, weightedNewtonStep]
  exact tendsto_const_nhds.sub
    ((tendsto_regInvMatrix_toEuclideanLin_of_mem_range (f := f) hH.posSemidef hG hmem).const_smul
      L⁻¹)

/-- When `(hessianMatrix f x_k).PosDef` and `G.PosDef`, `anmStep f G L ρ x_prev x_k` converges as
`ρ → ∞` to `dampedNewtonStep f L⁻¹ x_k`. -/
theorem tendsto_anmStep_atTop_dampedNewtonStep_of_posDef {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    {x_prev x_k : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x_k).PosDef) (hG : G.PosDef) :
    Tendsto (fun ρ : ℝ ↦ anmStep f G L ρ x_prev x_k) Filter.atTop
      (𝓝 (dampedNewtonStep f L⁻¹ x_k)) := by
  have hw_mem : G.toEuclideanLin (x_k - x_prev) ∈
      LinearMap.range (hessianMatrix f x_k).toEuclideanLin := by
    refine ⟨(hessianMatrix f x_k)⁻¹.toEuclideanLin (G.toEuclideanLin (x_k - x_prev)), ?_⟩
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hH.det_pos.ne'
        (G.toEuclideanLin (x_k - x_prev))
  have hmom : Tendsto (fun ρ : ℝ ↦
      ρ⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin (G.toEuclideanLin (x_k - x_prev)))
      Filter.atTop (𝓝 0) := by
    simpa only [zero_smul] using tendsto_inv_atTop_zero.smul
      (tendsto_regInvMatrix_toEuclideanLin_of_mem_range (f := f) hH.posSemidef hG hw_mem)
  have hsum : Tendsto (fun ρ : ℝ ↦ pnmStep f G L ρ x_k +
        ρ⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin (G.toEuclideanLin (x_k - x_prev)))
      Filter.atTop (𝓝 (dampedNewtonStep f L⁻¹ x_k)) := by
    simpa only [add_zero] using (tendsto_pnmStep_atTop_dampedNewtonStep_of_posDef hH hG).add hmom
  refine hsum.congr fun ρ ↦ ?_
  simp only [anmStep_def, pnmStep_def, map_sub, map_smul]; abel

private lemma pinv_smul_real {m n : ℕ} (a : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    (a • M).pinv = a⁻¹ • M.pinv := by
  by_cases ha : a = 0
  · simp [ha]
  · refine (Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩).symm
    · calc (a • M) * (a⁻¹ • M.pinv) * (a • M) = (a * (a⁻¹ * a)) • (M * M.pinv * M) := by
            simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = a • M := by rw [inv_mul_cancel₀ ha, mul_one, Matrix.mul_pinv_mul_self]
    · calc (a⁻¹ • M.pinv) * (a • M) * (a⁻¹ • M.pinv)
          = (a⁻¹ * (a * a⁻¹)) • (M.pinv * M * M.pinv) := by
              simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = a⁻¹ • M.pinv := by rw [mul_inv_cancel₀ ha, mul_one, Matrix.pinv_mul_self_mul_pinv]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]
      exact Matrix.isHermitian_mul_pinv M
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
      exact Matrix.isHermitian_pinv_mul M

/-- For any isotropic scaling `G = c • 1` with `0 < c`, `weightedNewtonStep f (c • 1) L x_k`
coincides with `dampedNewtonStep f L⁻¹ x_k`. -/
theorem weightedNewtonStep_smul_one_eq_dampedNewtonStep {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {c : ℝ} (hc : 0 < c) (L : ℝ)
    (x_k : EuclideanSpace ℝ (Fin n)) :
    weightedNewtonStep f (c • (1 : Matrix (Fin n) (Fin n) ℝ)) L x_k =
      dampedNewtonStep f L⁻¹ x_k := by
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsqrt : CFC.sqrt (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.sqrt c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine CFC.sqrt_unique ?_ (Matrix.PosDef.one.smul (Real.sqrt_pos.mpr hc)).posSemidef.nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hc.le]
  have hinv : (Real.sqrt c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (Real.sqrt c)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hsc,
        one_smul])
  have hmat :
      (CFC.sqrt (c • (1 : Matrix (Fin n) (Fin n) ℝ)))⁻¹ *
          ((CFC.sqrt (c • (1 : Matrix (Fin n) (Fin n) ℝ)))⁻¹ * hessianMatrix f x_k *
            (CFC.sqrt (c • (1 : Matrix (Fin n) (Fin n) ℝ)))⁻¹).pinv *
          (CFC.sqrt (c • (1 : Matrix (Fin n) (Fin n) ℝ)))⁻¹ =
        (hessianMatrix f x_k).pinv := by
    rw [hsqrt, hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [pinv_smul_real, smul_smul]
    have hmul : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ *
        (((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹)⁻¹) = 1 := by
      field_simp [hsc]
    rw [hmul, one_smul]
  rw [weightedNewtonStep, dampedNewtonStep_def, hmat]

/-- For `G = c • 1` with `0 < c`, `(hessianMatrix f x_k).PosSemidef`, and
`IsGradInHessianRange f`, `pnmStep f (c • 1) L ρ x_k` converges as `ρ → ∞` to `dampedNewtonStep`.
-/
theorem tendsto_pnmStep_atTop_dampedNewtonStep_of_smul_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c L : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hc : 0 < c) (hH : (hessianMatrix f x_k).PosSemidef) (hrange : IsGradInHessianRange f) :
    Tendsto (fun ρ : ℝ ↦ pnmStep f (c • (1 : Matrix (Fin n) (Fin n) ℝ)) L ρ x_k) Filter.atTop
      (𝓝 (dampedNewtonStep f L⁻¹ x_k)) := by
  rw [← weightedNewtonStep_smul_one_eq_dampedNewtonStep f hc L x_k]
  exact tendsto_pnmStep_atTop_weightedNewtonStep hH (Matrix.PosDef.one.smul hc) hrange

/-- For `G = c • 1` with `0 < c`, `(hessianMatrix f x_k).PosSemidef`,
`IsGradInHessianRange f`, and step regularity at `x_k`, `anmStep f (c • 1) L ρ x_prev x_k`
converges as `ρ → ∞` to `dampedNewtonStep f L⁻¹ x_k`. -/
theorem tendsto_anmStep_atTop_dampedNewtonStep_of_smul_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c L : ℝ} {x_prev x_k : EuclideanSpace ℝ (Fin n)}
    (hc : 0 < c) (hH : (hessianMatrix f x_k).PosSemidef) (hrange : IsGradInHessianRange f)
    (hstep : (hessianMatrix f x_k).PosDef ∨
      (c • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin (x_k - x_prev) ∈
        LinearMap.range (hessianMatrix f x_k).toEuclideanLin) :
    Tendsto (fun ρ : ℝ ↦ anmStep f (c • (1 : Matrix (Fin n) (Fin n) ℝ)) L ρ x_prev x_k)
      Filter.atTop (𝓝 (dampedNewtonStep f L⁻¹ x_k)) := by
  rw [← weightedNewtonStep_smul_one_eq_dampedNewtonStep f hc L x_k]
  exact tendsto_anmStep_atTop_weightedNewtonStep hH (Matrix.PosDef.one.smul hc) hrange hstep

private def singularQuadVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]

private noncomputable def singularQuadObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ⟪singularQuadVec, x⟫_ℝ ^ 2

private def singularQuadHess : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 4]]

private lemma inner_singularQuadVec (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪singularQuadVec, x⟫_ℝ = x 0 + 2 * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [singularQuadVec]; ring

private lemma hasGradientAt_singularQuadObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt singularQuadObj
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) singularQuadHess x) x := by
  have h1d : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ⟪singularQuadVec, x⟫_ℝ
      ⟪singularQuadVec, x⟫_ℝ := by
    refine ((hasDerivAt_pow 2 ⟪singularQuadVec, x⟫_ℝ).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hlin : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪singularQuadVec, z⟫_ℝ)
      singularQuadVec x :=
    hasGradientAt_iff_hasFDerivAt.mpr ((innerSL ℝ singularQuadVec).hasFDerivAt.congr_fderiv
      (by ext v; simp))
  have hcomp := HasDerivAt.comp_hasGradientAt
    (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪singularQuadVec, z⟫_ℝ) h1d hlin
  have heq : ⟪singularQuadVec, x⟫_ℝ • singularQuadVec =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) singularQuadHess x := by
    rw [inner_singularQuadVec]
    ext i; fin_cases i <;>
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, singularQuadHess,
        singularQuadVec]; ring
  change HasGradientAt ((fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ∘ fun z ↦ ⟪singularQuadVec, z⟫_ℝ)
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) singularQuadHess x) x
  simpa only [← heq] using hcomp

private lemma gradient_singularQuadObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient singularQuadObj x =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) singularQuadHess x :=
  (hasGradientAt_singularQuadObj x).gradient

private lemma hessianMatrix_singularQuadObj (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix singularQuadObj x = singularQuadHess := by
  have hfderiv : HasFDerivAt (gradient singularQuadObj)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) singularQuadHess) x :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      singularQuadHess).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall gradient_singularQuadObj)
  rw [hessianMatrix_def, hfderiv.fderiv, StarAlgEquiv.symm_apply_apply]

private lemma pinv_of_isHermitian_mul_self_eq_smul {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {s : ℝ} (hB : B.IsHermitian) (hs : s ≠ 0) (hBB : B * B = s • B) :
    B.pinv = (s ^ 2)⁻¹ • B := by
  have h1 : B * ((s ^ 2)⁻¹ • B) * B = B := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hBB, Matrix.smul_mul, hBB, smul_smul, smul_smul]
    have hmul : (s ^ 2)⁻¹ * s * s = 1 := by field_simp [hs]
    rw [hmul, one_smul]
  have h2 : ((s ^ 2)⁻¹ • B) * B * ((s ^ 2)⁻¹ • B) = (s ^ 2)⁻¹ • B := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hBB, smul_smul, Matrix.smul_mul, hBB, smul_smul,
      smul_smul]
    congr 1; field_simp [hs]
  refine (Matrix.IsMoorePenroseInverse.eq_pinv ⟨h1, h2, ?_, ?_⟩).symm
  · rw [Matrix.mul_smul, hBB, smul_smul]; exact hB.smul (IsSelfAdjoint.all _)
  · rw [Matrix.smul_mul, hBB, smul_smul]; exact hB.smul (IsSelfAdjoint.all _)

/-- Two-dimensional convex quadratic counterexample showing that when `hessianMatrix f x_k` is
positive semidefinite (rank one) and `G` is anisotropic positive definite, all standing convexity,
smoothness, minimizer-existence, relative smoothness/convexity, gradient-range, and step-regularity
assumptions hold, yet both `pnmStep f G 1 ρ x_k` and `anmStep f G 1 ρ x_prev x_k` converge as
`ρ → ∞` to `WithLp.toLp 2 ![8 / 9, -4 / 9] ≠ dampedNewtonStep f 1⁻¹ x_k`. -/
theorem exists_pnmStep_anmStep_tendsto_ne_dampedNewtonStep :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
      (x_prev x_k x_lim : EuclideanSpace ℝ (Fin 2)),
      (∀ x, f x = (1 / 2 : ℝ) * (x 0 + 2 * x 1) ^ 2) ∧
      G = Matrix.diagonal ![2, 1] ∧
      x_prev = WithLp.toLp 2 ![1 / 2, -2] ∧
      x_k = WithLp.toLp 2 ![1, 0] ∧
      x_lim = WithLp.toLp 2 ![8 / 9, -4 / 9] ∧
      ConvexOn ℝ Set.univ f ∧
      Differentiable ℝ f ∧
      Differentiable ℝ (gradient f) ∧
      (∃ xStar, IsMinOn f Set.univ xStar) ∧
      G.PosDef ∧
      IsRelSmoothConvexOn f Set.univ 1 1 ∧
      IsGradInHessianRange f ∧
      G.toEuclideanLin (x_k - x_prev) ∈ LinearMap.range (hessianMatrix f x_k).toEuclideanLin ∧
      Tendsto (fun ρ : ℝ ↦ pnmStep f G 1 ρ x_k) Filter.atTop (𝓝 x_lim) ∧
      Tendsto (fun ρ : ℝ ↦ anmStep f G 1 ρ x_prev x_k) Filter.atTop (𝓝 x_lim) ∧
      dampedNewtonStep f 1⁻¹ x_k = WithLp.toLp 2 ![4 / 5, -2 / 5] ∧
      x_lim ≠ dampedNewtonStep f 1⁻¹ x_k := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let x_prev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -2]
  let x_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x_lim : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![8 / 9, -4 / 9]
  have hf_val : ∀ x : EuclideanSpace ℝ (Fin 2),
      singularQuadObj x = (1 / 2 : ℝ) * (x 0 + 2 * x 1) ^ 2 := fun x ↦ by
    rw [singularQuadObj, inner_singularQuadVec]
  have hdf : Differentiable ℝ singularQuadObj := fun z ↦
    (hasGradientAt_singularQuadObj z).differentiableAt
  have hdg : Differentiable ℝ (gradient singularQuadObj) := by
    rw [funext gradient_singularQuadObj]
    exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) singularQuadHess).differentiable
  have hquad_hess : ∀ u : EuclideanSpace ℝ (Fin 2),
      quadNormSq singularQuadHess u = (u 0 + 2 * u 1) ^ 2 := fun u ↦ by
    rw [quadNormSq_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, singularQuadHess]; ring
  have hgrad_inner : ∀ y u : EuclideanSpace ℝ (Fin 2),
      ⟪gradient singularQuadObj y, u⟫_ℝ = (y 0 + 2 * y 1) * (u 0 + 2 * u 1) := fun y u ↦ by
    rw [gradient_singularQuadObj, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, singularQuadHess]; ring
  have hrel : IsRelSmoothConvexOn singularQuadObj Set.univ 1 1 := by
    refine ⟨by norm_num, by norm_num, fun x _ y _ ↦ ?_⟩
    rw [hessianMatrix_singularQuadObj, hf_val x, hf_val y, hgrad_inner y (x - y),
      hquad_hess (x - y)]
    simp only [PiLp.sub_apply]
    constructor <;> linarith [show (1 / 2 : ℝ) * (x 0 + 2 * x 1) ^ 2 =
      (1 / 2 : ℝ) * (y 0 + 2 * y 1) ^ 2 + (y 0 + 2 * y 1) * (x 0 - y 0 + 2 * (x 1 - y 1)) +
        (1 / 2 : ℝ) * (x 0 - y 0 + 2 * (x 1 - y 1)) ^ 2 by ring]
  have hconv : ConvexOn ℝ Set.univ singularQuadObj := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ (fun z _ ↦ hdf z)
      (fun z _ ↦ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        singularQuadHess).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall gradient_singularQuadObj))
      (fun _ _ v ↦ ?_)
    rw [real_inner_comm, Matrix.toEuclideanCLM_apply, ← quadNormSq_def, hquad_hess]; positivity
  have hmin : IsMinOn singularQuadObj Set.univ 0 := fun z _ ↦ by
    change singularQuadObj 0 ≤ singularQuadObj z
    rw [hf_val z, hf_val 0]; simp only [PiLp.zero_apply]; norm_num; positivity
  have hG : G.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hrange : IsGradInHessianRange singularQuadObj := fun z ↦ by
    rw [hessianMatrix_singularQuadObj, gradient_singularQuadObj, Matrix.toEuclideanCLM_apply]
    exact ⟨z, rfl⟩
  have hstep_mem : G.toEuclideanLin (x_k - x_prev) ∈
      LinearMap.range (hessianMatrix singularQuadObj x_k).toEuclideanLin := by
    rw [hessianMatrix_singularQuadObj]
    refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩
    ext i; fin_cases i <;>
      simp [G, x_k, x_prev, singularQuadHess, Matrix.toLpLin_apply, Matrix.mulVec_diagonal];
      norm_num
  have hHpsd : (hessianMatrix singularQuadObj x_k).PosSemidef :=
    posSemidef_hessianMatrix hconv hdf (hdg x_k)
  have hsqrtG : CFC.sqrt G = Matrix.diagonal ![Real.sqrt 2, 1] := by
    refine CFC.sqrt_unique (by ext i j; fin_cases i <;> fin_cases j <;> simp [G]) ?_
    refine (Matrix.PosDef.diagonal fun i ↦ ?_).posSemidef.nonneg
    fin_cases i
    · exact Real.sqrt_pos.mpr (by norm_num)
    · norm_num
  have hsqrtG_inv : (CFC.sqrt G)⁻¹ = Matrix.diagonal ![(Real.sqrt 2)⁻¹, 1] := by
    rw [hsqrtG]; refine Matrix.inv_eq_right_inv ?_
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp [hs2]
  have hs2_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs2_mul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by simpa [sq] using hs2_sq
  let A0 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![1 / 2, (Real.sqrt 2)⁻¹ * 2], ![(Real.sqrt 2)⁻¹ * 2, 4]]
  have hA_eq : (CFC.sqrt G)⁻¹ * singularQuadHess * (CFC.sqrt G)⁻¹ = A0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A0, hsqrtG_inv, singularQuadHess, Matrix.mul_apply, Fin.sum_univ_two, hs2_mul]; ring
  have hA_pinv : ((CFC.sqrt G)⁻¹ * singularQuadHess * (CFC.sqrt G)⁻¹).pinv = (4 / 81 : ℝ) • A0 := by
    rw [hA_eq]
    have hAA : A0 * A0 = (9 / 2 : ℝ) • A0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A0, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> linarith [hs2_sq]
    have hAH : A0.IsHermitian :=
      Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A0]
    rw [pinv_of_isHermitian_mul_self_eq_smul hAH (by norm_num) hAA]; norm_num
  have hprod_A0 : (CFC.sqrt G)⁻¹ * ((4 / 81 : ℝ) • A0) * (CFC.sqrt G)⁻¹ =
      Matrix.of ![![1 / 81, 4 / 81], ![4 / 81, 16 / 81]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A0, hsqrtG_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hs2_sq, hs2_mul]
  have hw_eq : weightedNewtonStep singularQuadObj G 1 x_k = x_lim := by
    rw [weightedNewtonStep, hessianMatrix_singularQuadObj, gradient_singularQuadObj, hA_pinv,
      hprod_A0]
    ext i; fin_cases i <;>
      simp [x_k, x_lim, singularQuadHess, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hpnm_lim : Tendsto (fun ρ : ℝ ↦ pnmStep singularQuadObj G 1 ρ x_k) Filter.atTop
      (𝓝 x_lim) := hw_eq ▸ tendsto_pnmStep_atTop_weightedNewtonStep hHpsd hG hrange
  have hanm_lim : Tendsto (fun ρ : ℝ ↦ anmStep singularQuadObj G 1 ρ x_prev x_k) Filter.atTop
      (𝓝 x_lim) :=
    hw_eq ▸ tendsto_anmStep_atTop_weightedNewtonStep hHpsd hG hrange (Or.inr hstep_mem)
  have hH_pinv : singularQuadHess.pinv = (1 / 25 : ℝ) • singularQuadHess := by
    have hHH : singularQuadHess * singularQuadHess = (5 : ℝ) • singularQuadHess := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [singularQuadHess, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hHHerm : singularQuadHess.IsHermitian :=
      Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [singularQuadHess]
    rw [pinv_of_isHermitian_mul_self_eq_smul hHHerm (by norm_num) hHH]; norm_num
  have hdamped : dampedNewtonStep singularQuadObj 1⁻¹ x_k = WithLp.toLp 2 ![4 / 5, -2 / 5] := by
    rw [dampedNewtonStep_def, hessianMatrix_singularQuadObj, gradient_singularQuadObj, hH_pinv]
    ext i; fin_cases i <;>
      simp [x_k, singularQuadHess, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hne : x_lim ≠ dampedNewtonStep singularQuadObj 1⁻¹ x_k := by
    rw [hdamped]; intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [x_lim] at h0; norm_num at h0
  exact ⟨singularQuadObj, G, x_prev, x_k, x_lim, hf_val, rfl, rfl, rfl, rfl, hconv, hdf, hdg,
    ⟨0, hmin⟩, hG, hrel, hrange, hstep_mem, hpnm_lim, hanm_lim, hdamped, hne⟩

/-! ### 2. Levenberg, Levenberg–Marquardt, momentum, and scalar root-finding specializations -/

/-- Levenberg update obtained by setting $G = I$ in `pnmStep`. -/
noncomputable def levenbergStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_k : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  pnmStep f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x_k

/-- Definitional unfolding of `levenbergStep`. -/
theorem levenbergStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_k : EuclideanSpace ℝ (Fin n)) :
    levenbergStep f L ρ x_k = pnmStep f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x_k := rfl

/-- Explicit inverse-matrix formula
$x_k - \frac{1}{L}\bigl(\frac{1}{\rho}I + \mathbf{H}(x_k)\bigr)^{-1}\nabla f(x_k)$ for
`levenbergStep`. -/
theorem levenbergStep_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_k : EuclideanSpace ℝ (Fin n)) :
    levenbergStep f L ρ x_k =
      x_k - L⁻¹ • ((ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) +
        hessianMatrix f x_k)⁻¹).toEuclideanLin (gradient f x_k) := rfl

/-- As `ρ → ∞`, `levenbergStep f L ρ x_k` converges to `dampedNewtonStep f L⁻¹ x_k` whenever
`(hessianMatrix f x_k).PosSemidef` and `IsGradInHessianRange f`. -/
theorem tendsto_levenbergStep_atTop_dampedNewtonStep {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} {x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hrange : IsGradInHessianRange f) :
    Tendsto (fun ρ : ℝ ↦ levenbergStep f L ρ x_k) Filter.atTop
      (𝓝 (dampedNewtonStep f L⁻¹ x_k)) := by
  simpa only [levenbergStep, one_smul] using
    tendsto_pnmStep_atTop_dampedNewtonStep_of_smul_one zero_lt_one hH hrange

/-- Augmented Levenberg update obtained by setting $G = I$ in `anmStep`. -/
noncomputable def augLevenbergStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_prev x_k : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  anmStep f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x_prev x_k

/-- Definitional unfolding of `augLevenbergStep`. -/
theorem augLevenbergStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    augLevenbergStep f L ρ x_prev x_k =
      anmStep f (1 : Matrix (Fin n) (Fin n) ℝ) L ρ x_prev x_k := rfl

/-- Expanded two-term formula
$x_k - \frac{1}{L}(\frac{1}{\rho}I + \mathbf{H}(x_k))^{-1}\nabla f(x_k) +
\frac{1}{\rho}(\frac{1}{\rho}I + \mathbf{H}(x_k))^{-1}(x_k - x_{k-1})$ for `augLevenbergStep`. -/
theorem augLevenbergStep_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    augLevenbergStep f L ρ x_prev x_k =
      x_k - L⁻¹ • ((ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) +
          hessianMatrix f x_k)⁻¹).toEuclideanLin (gradient f x_k) +
        ρ⁻¹ • ((ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) +
          hessianMatrix f x_k)⁻¹).toEuclideanLin (x_k - x_prev) := by
  simp only [augLevenbergStep, anmStep_def, regInvMatrix_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply, map_sub, map_smul]; abel

/-- As `ρ → ∞`, `augLevenbergStep f L ρ x_prev x_k` converges to `dampedNewtonStep f L⁻¹ x_k`
whenever `(hessianMatrix f x_k).PosSemidef`, `IsGradInHessianRange f`, and step regularity hold. -/
theorem tendsto_augLevenbergStep_atTop_dampedNewtonStep {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} {x_prev x_k : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x_k).PosSemidef) (hrange : IsGradInHessianRange f)
    (hstep : (hessianMatrix f x_k).PosDef ∨
      x_k - x_prev ∈ LinearMap.range (hessianMatrix f x_k).toEuclideanLin) :
    Tendsto (fun ρ : ℝ ↦ augLevenbergStep f L ρ x_prev x_k) Filter.atTop
      (𝓝 (dampedNewtonStep f L⁻¹ x_k)) := by
  have hstep' : (hessianMatrix f x_k).PosDef ∨
      ((1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin (x_k - x_prev) ∈
        LinearMap.range (hessianMatrix f x_k).toEuclideanLin := by
    simpa only [one_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] using hstep
  simpa only [augLevenbergStep, one_smul] using
    tendsto_anmStep_atTop_dampedNewtonStep_of_smul_one zero_lt_one hH hrange hstep'

/-- Diagonal of the Hessian matrix $\mathbf{D}_k = \mathrm{diag}(\mathbf{H}(x_k))$. -/
noncomputable def diagHessian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (Matrix.diag (hessianMatrix f x_k))

/-- Definitional unfolding of `diagHessian`. -/
theorem diagHessian_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x_k : EuclideanSpace ℝ (Fin n)) :
    diagHessian f x_k = Matrix.diagonal (Matrix.diag (hessianMatrix f x_k)) := rfl

/-- Levenberg–Marquardt update obtained by setting $G = \mathrm{diag}(\mathbf{H}(x_k))$ in
`pnmStep`. -/
noncomputable def levenbergMarquardtStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_k : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  pnmStep f (diagHessian f x_k) L ρ x_k

/-- Definitional unfolding of `levenbergMarquardtStep`. -/
theorem levenbergMarquardtStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_k : EuclideanSpace ℝ (Fin n)) :
    levenbergMarquardtStep f L ρ x_k = pnmStep f (diagHessian f x_k) L ρ x_k := rfl

/-- Explicit inverse-matrix formula
$x_k - \frac{1}{L}\bigl(\frac{1}{\rho}\mathrm{diag}(\mathbf{H}(x_k)) +
\mathbf{H}(x_k)\bigr)^{-1}\nabla f(x_k)$ for `levenbergMarquardtStep`. -/
theorem levenbergMarquardtStep_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_k : EuclideanSpace ℝ (Fin n)) :
    levenbergMarquardtStep f L ρ x_k =
      x_k - L⁻¹ • ((ρ⁻¹ • diagHessian f x_k + hessianMatrix f x_k)⁻¹).toEuclideanLin
        (gradient f x_k) := rfl

/-- Augmented Levenberg–Marquardt update obtained by setting $G = \mathrm{diag}(\mathbf{H}(x_k))$ in
`anmStep`. -/
noncomputable def augLevenbergMarquardtStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_prev x_k : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  anmStep f (diagHessian f x_k) L ρ x_prev x_k

/-- Definitional unfolding of `augLevenbergMarquardtStep`. -/
theorem augLevenbergMarquardtStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    augLevenbergMarquardtStep f L ρ x_prev x_k =
      anmStep f (diagHessian f x_k) L ρ x_prev x_k := rfl

/-- Expanded two-term formula
$x_k - \frac{1}{L}(\frac{1}{\rho}\mathbf{D}_k + \mathbf{H}(x_k))^{-1}\nabla f(x_k) +
\frac{1}{\rho}(\frac{1}{\rho}\mathbf{D}_k + \mathbf{H}(x_k))^{-1}\mathbf{D}_k(x_k - x_{k-1})$ for
`augLevenbergMarquardtStep`. -/
theorem augLevenbergMarquardtStep_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L ρ : ℝ)
    (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    augLevenbergMarquardtStep f L ρ x_prev x_k =
      x_k - L⁻¹ • ((ρ⁻¹ • diagHessian f x_k + hessianMatrix f x_k)⁻¹).toEuclideanLin
          (gradient f x_k) +
        ρ⁻¹ • ((ρ⁻¹ • diagHessian f x_k + hessianMatrix f x_k)⁻¹ *
          diagHessian f x_k).toEuclideanLin (x_k - x_prev) := by
  simp only [augLevenbergMarquardtStep, anmStep_def, regInvMatrix_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_sub, map_smul]; abel

/-- Adaptive Polyak heavy-ball momentum matrix
$\Theta(x_k) = \frac{1}{\rho}\bigl(\frac{1}{\rho}G + \mathbf{H}(x_k)\bigr)^{-1}G$. -/
noncomputable def momentumMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x_k : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ρ⁻¹ • (regInvMatrix f G ρ x_k * G)

/-- Definitional unfolding of `momentumMatrix`. -/
theorem momentumMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x_k : EuclideanSpace ℝ (Fin n)) :
    momentumMatrix f G ρ x_k = ρ⁻¹ • (regInvMatrix f G ρ x_k * G) := rfl

/-- Resolvent representation `momentumMatrix f G ρ x_k = 1 - regInvMatrix f G ρ x_k *
hessianMatrix f x_k` when `(hessianMatrix f x_k).PosSemidef`, `G.PosDef`, and `0 < ρ`. -/
theorem momentumMatrix_eq_one_sub_regInvMatrix_mul_hessian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x_k : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x_k).PosSemidef) (hG : G.PosDef)
    (hρ : 0 < ρ) :
    momentumMatrix f G ρ x_k = 1 - regInvMatrix f G ρ x_k * hessianMatrix f x_k := by
  rw [regInvMatrix_mul_hessianMatrix hH hG hρ, momentumMatrix, sub_sub_cancel]

/-- Heavy-ball momentum decomposition of `anmStep`:
$x_{k+1} = x_k - \frac{1}{L}\mathbf{K}(x_k)\nabla f(x_k) + \Theta(x_k)(x_k - x_{k-1})$. -/
theorem anmStep_eq_sub_add_momentumMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    anmStep f G L ρ x_prev x_k =
      x_k - L⁻¹ • (regInvMatrix f G ρ x_k).toEuclideanLin (gradient f x_k) +
        (momentumMatrix f G ρ x_k).toEuclideanLin (x_k - x_prev) := by
  simp only [anmStep_def, momentumMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_sub,
    map_smul, LinearMap.smul_apply, LinearMap.comp_apply, smul_sub]
  abel

/-- The Augmented Newton step equals the Penalty Newton step plus the heavy-ball momentum term
`(momentumMatrix f G ρ x_k).toEuclideanLin (x_k - x_prev)`. -/
theorem anmStep_eq_pnmStep_add_momentumMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x_prev x_k : EuclideanSpace ℝ (Fin n)) :
    anmStep f G L ρ x_prev x_k =
      pnmStep f G L ρ x_k + (momentumMatrix f G ρ x_k).toEuclideanLin (x_k - x_prev) :=
  anmStep_eq_sub_add_momentumMatrix f G L ρ x_prev x_k

/-- One-dimensional Penalty Newton root-finding update
$x_k - \frac{\rho g(x_k)}{1 + \rho g'(x_k)}$ for solving $g(x) = 0$. -/
noncomputable def scalarPnmRootStep (g : ℝ → ℝ) (ρ x_k : ℝ) : ℝ :=
  x_k - (ρ * g x_k) / (1 + ρ * deriv g x_k)

/-- Definitional unfolding of `scalarPnmRootStep`. -/
theorem scalarPnmRootStep_def (g : ℝ → ℝ) (ρ x_k : ℝ) :
    scalarPnmRootStep g ρ x_k = x_k - (ρ * g x_k) / (1 + ρ * deriv g x_k) := rfl

/-- One-dimensional Augmented Newton root-finding update
$x_k - \frac{\rho g(x_k)}{1 + \rho g'(x_k)} + \frac{x_k - x_{k-1}}{1 + \rho g'(x_k)}$ for solving
$g(x) = 0$. -/
noncomputable def scalarAnmRootStep (g : ℝ → ℝ) (ρ x_prev x_k : ℝ) : ℝ :=
  x_k - (ρ * g x_k) / (1 + ρ * deriv g x_k) + (x_k - x_prev) / (1 + ρ * deriv g x_k)

/-- Definitional unfolding of `scalarAnmRootStep`. -/
theorem scalarAnmRootStep_def (g : ℝ → ℝ) (ρ x_prev x_k : ℝ) :
    scalarAnmRootStep g ρ x_prev x_k =
      x_k - (ρ * g x_k) / (1 + ρ * deriv g x_k) + (x_k - x_prev) / (1 + ρ * deriv g x_k) := rfl

private lemma gradient_comp_coord_fin_one {F g : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hderiv : deriv F = g) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ F (y 0)) x =
      g (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  have h1d : HasDerivAt F (g (x 0)) (x 0) := hderiv ▸ (hF (x 0)).hasDerivAt
  have hproj : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      ext v; simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [hlin]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  exact (HasDerivAt.comp_hasGradientAt (g := fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
    h1d hproj).gradient

private lemma hessianMatrix_comp_coord_fin_one {F g : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hg : Differentiable ℝ g) (hderiv : deriv F = g) (x : EuclideanSpace ℝ (Fin 1)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ F (y 0)) x =
      deriv g (x 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hsc := ((hg (x 0)).hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).smul_const
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hfderiv : HasFDerivAt (gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ F (y 0)))
      (deriv g (x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
    refine (hsc.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ gradient_comp_coord_fin_one hF hderiv z)
    ext v i; fin_cases i; simp [EuclideanSpace.single, mul_comm]
  rw [hessianMatrix_def, hfderiv.fderiv, map_smul]
  change deriv g (x 0) • (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).symm 1 = _
  rw [map_one]

private lemma regInvMatrix_comp_coord_fin_one {F g : ℝ → ℝ} {ρ : ℝ}
    {x_k : EuclideanSpace ℝ (Fin 1)} (hF : Differentiable ℝ F) (hg : Differentiable ℝ g)
    (hderiv : deriv F = g) (hρ : 0 < ρ) (hden : 1 + ρ * deriv g (x_k 0) ≠ 0) :
    regInvMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ F (y 0)) 1 ρ x_k =
      (ρ / (1 + ρ * deriv g (x_k 0))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [regInvMatrix_def, hessianMatrix_comp_coord_fin_one hF hg hderiv x_k, ← add_smul]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hmul : (ρ⁻¹ + deriv g (x_k 0)) * (ρ / (1 + ρ * deriv g (x_k 0))) = 1 := by
    field_simp [hρ.ne', hden]
  rw [hmul, one_smul]

/-- On `EuclideanSpace ℝ (Fin 1)` with unit metric `G = 1` and `L = 1`, `pnmStep` applied to an
antiderivative `F` of `g` (`deriv F = g`) recovers `scalarPnmRootStep g ρ (x_k 0)`. -/
theorem pnmStep_fin_one_eq_scalarPnmRootStep {F g : ℝ → ℝ} {ρ : ℝ}
    {x_k : EuclideanSpace ℝ (Fin 1)} (hderiv : deriv F = g) (hF : Differentiable ℝ F)
    (hg : Differentiable ℝ g) (hρ : 0 < ρ) (hden : 1 + ρ * deriv g (x_k 0) ≠ 0) :
    (pnmStep (fun y : EuclideanSpace ℝ (Fin 1) ↦ F (y 0)) 1 1 ρ x_k) 0 =
      scalarPnmRootStep g ρ (x_k 0) := by
  rw [pnmStep_def, regInvMatrix_comp_coord_fin_one hF hg hderiv hρ hden,
    gradient_comp_coord_fin_one hF hderiv x_k, scalarPnmRootStep]
  simp [EuclideanSpace.single]; ring

/-- On `EuclideanSpace ℝ (Fin 1)` with unit metric `G = 1` and `L = 1`, `anmStep` applied to an
antiderivative `F` of `g` (`deriv F = g`) recovers `scalarAnmRootStep g ρ (x_prev 0) (x_k 0)`. -/
theorem anmStep_fin_one_eq_scalarAnmRootStep {F g : ℝ → ℝ} {ρ : ℝ}
    {x_prev x_k : EuclideanSpace ℝ (Fin 1)} (hderiv : deriv F = g) (hF : Differentiable ℝ F)
    (hg : Differentiable ℝ g) (hρ : 0 < ρ) (hden : 1 + ρ * deriv g (x_k 0) ≠ 0) :
    (anmStep (fun y : EuclideanSpace ℝ (Fin 1) ↦ F (y 0)) 1 1 ρ x_prev x_k) 0 =
      scalarAnmRootStep g ρ (x_prev 0) (x_k 0) := by
  rw [anmStep_eq_pnmStep_add_momentumMatrix, PiLp.add_apply,
    pnmStep_fin_one_eq_scalarPnmRootStep hderiv hF hg hρ hden, momentumMatrix,
    regInvMatrix_comp_coord_fin_one hF hg hderiv hρ hden, Matrix.mul_one, smul_smul,
    scalarPnmRootStep, scalarAnmRootStep]
  have hcancel : ρ⁻¹ * (ρ / (1 + ρ * deriv g (x_k 0))) = (1 + ρ * deriv g (x_k 0))⁻¹ := by
    field_simp [hρ.ne', hden]
  rw [hcancel]; simp [div_eq_mul_inv, mul_comm]

end Papers.arxiv_2205_11033
