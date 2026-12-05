module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Ehsan Arabi, Dimitra
   Panagou, "Fixed-Time Parameter Adaptation for Safe Control Synthesis", arXiv:2204.10453 (v2),
   https://arxiv.org/abs/2204.10453. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10453.SafetyCounterexamples
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Numerical Case Study I: "Shoot the Gap" Single-Integrator System

This module formalizes under standard Lean axioms the 2D single-integrator dynamical model,
full-rank and rank-deficient regressors, control Lyapunov function, elliptic control barrier
functions, CLF-CBF-QP controller, and intended-domain closed-loop joint instantiations of
`Theorem 2`, `Corollary 1`, and `Theorem 4` for the Section 5.1 ("Shoot the Gap") case study of
Black, Arabi, and Panagou, *Fixed-Time Parameter Adaptation for Safe Control Synthesis*
(`arXiv:2204.10453v2`).

## Main declarations

- `shootGapDrift`, `shootGapControlMat`, `shootGapFullRankRegressor`, `shootGapRankDefRegressor`,
  `shootGapNullVec`, `shootGapRowVec`, `contDiff_shootGapFullRankRegressor`,
  `nullSpace_shootGapFullRankRegressor_eq_bot`, `isIdentifiableAt_shootGapFullRank`,
  `le_minNonzeroSingularValue_shootGapFullRankRegressor`,
  `maxSingularValue_shootGapFullRankRegressor_le`, `contDiff_shootGapRankDefRegressor`,
  `det_shootGapRankDefRegressor`, `mem_nullSpace_shootGapRankDefRegressor`,
  `isUnidentifiableAt_shootGapRankDef`, `not_isPersistentlyExcited_shootGapRankDef`,
  `nullSpace_shootGapRankDefRegressor_eq_span`, `rowSpace_shootGapRankDefRegressor_eq_span`,
  `minNonzeroSingularValue_shootGapRankDefRegressor`,
  `maxSingularValue_shootGapRankDefRegressor`, `shootGapCLF`, `shootGapEllipseCBF`,
  `continuous_shootGapFullRankRegressor`, `continuous_shootGapRankDefRegressor`,
  `continuous_shootGapEllipseCBF`, `differentiable_shootGapEllipseCBF`, `shootGapQPCost`,
  `IsShootGapQPFeasible`, `exists_feasible_shootGapQP_symmetricEllipses`,
  `shootGap_fullRank_joint_safety_and_adaptation`, and
  `shootGap_rankDef_joint_safety_and_adaptation`.

## Source correspondence

- Source file: `root_colorless.tex` (`arXiv:2204.10453v2`), Section 5.1
  ("Shoot the Gap": A Comparative Study, Eqs. (33)–(34e)): `shootGapDrift`, `shootGapControlMat`,
  `shootGapFullRankRegressor`, `shootGapRankDefRegressor`, `shootGapCLF`, `shootGapEllipseCBF`,
  `shootGapQPCost`, `IsShootGapQPFeasible`, `exists_feasible_shootGapQP_symmetricEllipses`,
  `shootGap_fullRank_joint_safety_and_adaptation`, `shootGap_rankDef_joint_safety_and_adaptation`.
-/

@[expose] public section

open Filter Function Matrix Metric Set Topology
open scoped NNReal
namespace Papers.arxiv_2204_10453

/-! ## 1. Section 5.1: 2D "Shoot the Gap" Single-Integrator System -/

section ShootTheGap

/-- Zero drift vector field $f(z) = 0$ for the 2D single-integrator dynamics Eq. (33). -/
def shootGapDrift : Euc 2 → Euc 2 := fun _ ↦ 0

/-- Definitional equality for `shootGapDrift`. -/
theorem shootGapDrift_def (z : Euc 2) : shootGapDrift z = 0 := rfl

/-- Unit identity control matrix $g(z) = I_2$ for Eq. (33). -/
def shootGapControlMat : Euc 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

/-- Definitional equality for `shootGapControlMat`. -/
theorem shootGapControlMat_def (z : Euc 2) : shootGapControlMat z = 1 := rfl

@[simp, grind =]
theorem shootGapControlMat_apply (z u : Euc 2) :
    (shootGapControlMat z).toEuclideanLin u = u := by
  simp [shootGapControlMat]

private lemma ofLp_proj_contDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun z : Euc d ↦ z.ofLp i) :=
  (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff

private lemma ofLp_proj_hasFDerivAt {d : ℕ} (i : Fin d) (z : Euc d) :
    HasFDerivAt (fun x : Euc d ↦ x.ofLp i) (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) z :=
  (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).hasFDerivAt

/-- Full-rank regressor $\Delta_F(z) = K_\Delta\,\mathrm{diag}(1 + \sin^2(2\pi f_1 x),
1 + \cos^2(2\pi f_2 y))$ from Section 5.1. -/
noncomputable def shootGapFullRankRegressor (KΔ f₁ f₂ : ℝ) (z : Euc 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  KΔ • Matrix.diagonal ![1 + Real.sin (2 * Real.pi * f₁ * z.ofLp 0) ^ 2,
    1 + Real.cos (2 * Real.pi * f₂ * z.ofLp 1) ^ 2]

/-- Definitional equality for `shootGapFullRankRegressor`. -/
theorem shootGapFullRankRegressor_def (KΔ f₁ f₂ : ℝ) (z : Euc 2) :
    shootGapFullRankRegressor KΔ f₁ f₂ z =
      KΔ • Matrix.diagonal ![1 + Real.sin (2 * Real.pi * f₁ * z.ofLp 0) ^ 2,
        1 + Real.cos (2 * Real.pi * f₂ * z.ofLp 1) ^ 2] := rfl

@[simp, grind =]
theorem shootGapFullRankRegressor_entry (KΔ f₁ f₂ : ℝ) (z : Euc 2) (i j : Fin 2) :
    shootGapFullRankRegressor KΔ f₁ f₂ z i j =
      if i = j then KΔ * (if i = 0 then 1 + Real.sin (2 * Real.pi * f₁ * z.ofLp 0) ^ 2
        else 1 + Real.cos (2 * Real.pi * f₂ * z.ofLp 1) ^ 2) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [shootGapFullRankRegressor]

@[simp, grind =]
theorem shootGapFullRankRegressor_apply (KΔ f₁ f₂ : ℝ) (z w : Euc 2) :
    (shootGapFullRankRegressor KΔ f₁ f₂ z).toEuclideanLin w =
      !₂[KΔ * (1 + Real.sin (2 * Real.pi * f₁ * z.ofLp 0) ^ 2) * w.ofLp 0,
        KΔ * (1 + Real.cos (2 * Real.pi * f₂ * z.ofLp 1) ^ 2) * w.ofLp 1] := by
  apply WithLp.ofLp_injective 2; ext i
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
  fin_cases i <;>
    simp [shootGapFullRankRegressor_entry, mul_assoc]

@[simp, grind =]
theorem shootGapFullRankRegressor_transpose (KΔ f₁ f₂ : ℝ) (z : Euc 2) :
    (shootGapFullRankRegressor KΔ f₁ f₂ z)ᵀ = shootGapFullRankRegressor KΔ f₁ f₂ z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shootGapFullRankRegressor]

/-- Smoothness ($C^\infty$) of `shootGapFullRankRegressor` on $\mathbb{R}^2$. -/
theorem contDiff_shootGapFullRankRegressor (KΔ f₁ f₂ : ℝ) :
    let _ := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℝ)
    ContDiff ℝ ⊤ (shootGapFullRankRegressor KΔ f₁ f₂) := by
  classical
  let _ := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℝ)
  change ContDiff ℝ ⊤ (fun z : Euc 2 ↦ (fun i j : Fin 2 ↦
    shootGapFullRankRegressor KΔ f₁ f₂ z i j))
  rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
  have heq : (fun z : Euc 2 ↦ shootGapFullRankRegressor KΔ f₁ f₂ z i j) =
      fun z ↦ if i = j then KΔ * (if i = 0 then 1 + Real.sin (2 * Real.pi * f₁ * z.ofLp 0) ^ 2
        else 1 + Real.cos (2 * Real.pi * f₂ * z.ofLp 1) ^ 2) else 0 := by
    ext z; exact shootGapFullRankRegressor_entry KΔ f₁ f₂ z i j
  rw [heq]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte]
      exact contDiff_const.mul (contDiff_const.add
        ((contDiff_const.mul (ofLp_proj_contDiff 0)).sin.pow 2))
    · simp only [hi0, ↓reduceIte]
      exact contDiff_const.mul (contDiff_const.add
        ((contDiff_const.mul (ofLp_proj_contDiff 1)).cos.pow 2))
  · simp [hij, contDiff_const]

/-- Continuity of `shootGapFullRankRegressor` on $\mathbb{R}^2$. -/
theorem continuous_shootGapFullRankRegressor (KΔ f₁ f₂ : ℝ) :
    let _ := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℝ)
    Continuous (shootGapFullRankRegressor KΔ f₁ f₂) := by
  let _ := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℝ)
  exact (contDiff_shootGapFullRankRegressor KΔ f₁ f₂).continuous

private lemma shootGapFullRank_diag_bounds (f₁ f₂ : ℝ) (z : Euc 2) (i : Fin 2) :
    1 ≤ (![1 + Real.sin (2 * Real.pi * f₁ * z.ofLp 0) ^ 2,
      1 + Real.cos (2 * Real.pi * f₂ * z.ofLp 1) ^ 2] : Fin 2 → ℝ) i ∧
    (![1 + Real.sin (2 * Real.pi * f₁ * z.ofLp 0) ^ 2,
      1 + Real.cos (2 * Real.pi * f₂ * z.ofLp 1) ^ 2] : Fin 2 → ℝ) i ≤ 2 := by
  fin_cases i
  · dsimp
    exact ⟨by linarith [sq_nonneg (Real.sin (2 * Real.pi * f₁ * z.ofLp 0))],
      by linarith [Real.sin_sq_le_one (2 * Real.pi * f₁ * z.ofLp 0)]⟩
  · dsimp
    exact ⟨by linarith [sq_nonneg (Real.cos (2 * Real.pi * f₂ * z.ofLp 1))],
      by linarith [Real.cos_sq_le_one (2 * Real.pi * f₂ * z.ofLp 1)]⟩

/-- When $K_\Delta \ne 0$, $\Delta_F(z)$ has trivial nullspace at every $z \in \mathbb{R}^2$. -/
theorem nullSpace_shootGapFullRankRegressor_eq_bot {KΔ : ℝ} (hK : KΔ ≠ 0) (f₁ f₂ : ℝ) (z : Euc 2) :
    nullSpace (shootGapFullRankRegressor KΔ f₁ f₂ z) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw
  rw [mem_nullSpace_iff] at hw
  have hcoord := congrArg WithLp.ofLp hw
  apply WithLp.ofLp_injective 2; ext i
  have hi := congrFun hcoord i
  simp only [Matrix.toLpLin_apply, shootGapFullRankRegressor, Matrix.smul_mulVec,
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hi
  have h1 : 1 ≤ (![1 + Real.sin (2 * Real.pi * f₁ * z.ofLp 0) ^ 2,
      1 + Real.cos (2 * Real.pi * f₂ * z.ofLp 1) ^ 2] : Fin 2 → ℝ) i :=
    (shootGapFullRank_diag_bounds f₁ f₂ z i).1
  rw [mul_assoc] at hi
  rcases mul_eq_zero.mp hi with hK0 | hdw0
  · exact absurd hK0 hK
  · rcases mul_eq_zero.mp hdw0 with hd0 | hw0
    · exfalso; rw [← mul_assoc] at hd0; linarith
    · simpa using hw0

/-- When $K_\Delta \ne 0$, the system with regressor $\Delta_F$ is globally identifiable at every
`(z, u, θStar)`. -/
theorem isIdentifiableAt_shootGapFullRank {KΔ : ℝ} (hK : KΔ ≠ 0) (f₁ f₂ : ℝ)
    (z u θStar : Euc 2) :
    IsIdentifiableAt shootGapDrift shootGapControlMat (shootGapFullRankRegressor KΔ f₁ f₂)
      z u θStar :=
  (isIdentifiableAt_iff_nullSpace_eq_bot shootGapDrift shootGapControlMat
    (shootGapFullRankRegressor KΔ f₁ f₂) z u θStar).mpr
    (nullSpace_shootGapFullRankRegressor_eq_bot hK f₁ f₂ z)

private lemma norm_shootGapFullRankRegressor_apply_bounds {KΔ : ℝ} (hK : 0 < KΔ) (f₁ f₂ : ℝ)
    (z w : Euc 2) :
    KΔ * ‖w‖ ≤ ‖(shootGapFullRankRegressor KΔ f₁ f₂ z).toEuclideanLin w‖ ∧
    ‖(shootGapFullRankRegressor KΔ f₁ f₂ z).toEuclideanLin w‖ ≤ (2 * KΔ) * ‖w‖ := by
  set d : Fin 2 → ℝ := ![1 + Real.sin (2 * Real.pi * f₁ * z.ofLp 0) ^ 2,
    1 + Real.cos (2 * Real.pi * f₂ * z.ofLp 1) ^ 2]
  have hsq : ‖(shootGapFullRankRegressor KΔ f₁ f₂ z).toEuclideanLin w‖ ^ 2 =
      ∑ i : Fin 2, (KΔ * d i * w.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [shootGapFullRankRegressor, d, Matrix.toLpLin_apply, Matrix.smul_mulVec,
      Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    ring
  have hlow_sq :
      (KΔ * ‖w‖) ^ 2 ≤ ‖(shootGapFullRankRegressor KΔ f₁ f₂ z).toEuclideanLin w‖ ^ 2 := by
    rw [hsq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd : 1 ≤ d i := (shootGapFullRank_diag_bounds f₁ f₂ z i).1
    have hKd : KΔ ^ 2 ≤ (KΔ * d i) ^ 2 := by
      rw [mul_pow]
      have hd_sq : 1 ≤ d i ^ 2 := by nlinarith
      nlinarith [sq_nonneg KΔ]
    have hwi : ‖w.ofLp i‖ ^ 2 = w.ofLp i ^ 2 := by simp [Real.norm_eq_abs]
    rw [hwi, show (KΔ * d i * w.ofLp i) ^ 2 = (KΔ * d i) ^ 2 * w.ofLp i ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hKd (sq_nonneg _)
  have hup_sq :
      ‖(shootGapFullRankRegressor KΔ f₁ f₂ z).toEuclideanLin w‖ ^ 2 ≤ (2 * KΔ * ‖w‖) ^ 2 := by
    rw [hsq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd : d i ≤ 2 := (shootGapFullRank_diag_bounds f₁ f₂ z i).2
    have hd0 : 1 ≤ d i := (shootGapFullRank_diag_bounds f₁ f₂ z i).1
    have hKd : (KΔ * d i) ^ 2 ≤ (2 * KΔ) ^ 2 := by
      rw [mul_pow, mul_pow]
      have hd_sq : d i ^ 2 ≤ 2 ^ 2 := by nlinarith
      calc KΔ ^ 2 * d i ^ 2 ≤ KΔ ^ 2 * 2 ^ 2 := mul_le_mul_of_nonneg_left hd_sq (sq_nonneg KΔ)
        _ = 2 ^ 2 * KΔ ^ 2 := by ring
    have hwi : ‖w.ofLp i‖ ^ 2 = w.ofLp i ^ 2 := by simp [Real.norm_eq_abs]
    rw [hwi, show (KΔ * d i * w.ofLp i) ^ 2 = (KΔ * d i) ^ 2 * w.ofLp i ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hKd (sq_nonneg _)
  exact ⟨(pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hlow_sq,
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hup_sq⟩

/-- Uniform lower bound $K_\Delta \le \underline{\sigma}(\Delta_F(z))$ for $K_\Delta > 0$. -/
theorem le_minNonzeroSingularValue_shootGapFullRankRegressor {KΔ : ℝ} (hK : 0 < KΔ) (f₁ f₂ : ℝ)
    (z : Euc 2) :
    KΔ ≤ minNonzeroSingularValue (shootGapFullRankRegressor KΔ f₁ f₂ z) := by
  have hne : shootGapFullRankRegressor KΔ f₁ f₂ z ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    have hd1 : 1 ≤ 1 + Real.sin (2 * Real.pi * f₁ * z.ofLp 0) ^ 2 :=
      (shootGapFullRank_diag_bounds f₁ f₂ z 0).1
    simp only [shootGapFullRankRegressor, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, smul_eq_mul, Matrix.zero_apply] at h00
    nlinarith
  rw [minNonzeroSingularValue_def]
  split_ifs with h0
  · exact absurd h0 hne
  · set A := (shootGapFullRankRegressor KΔ f₁ f₂ z).toEuclideanLin
    set r := Module.finrank ℝ (LinearMap.range A)
    have hlin : A ≠ 0 :=
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).map_ne_zero_iff.mpr hne
    have hr_pos : 0 < r := Nat.pos_of_ne_zero <| by
      rwa [ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    have hfin2 : Module.finrank ℝ (Euc 2) = 2 := by simp
    have hr_le : r ≤ 2 := hfin2 ▸ A.finrank_range_le
    set i0 : Fin (Module.finrank ℝ (Euc 2)) := ⟨r - 1, by omega⟩
    have hnorm : ‖A.rightSingularBasis i0‖ = 1 := A.rightSingularBasis.norm_eq_one i0
    have hlow :=
      (norm_shootGapFullRankRegressor_apply_bounds hK f₁ f₂ z (A.rightSingularBasis i0)).1
    rw [hnorm, mul_one, A.norm_apply_rightSingularBasis i0] at hlow
    exact hlow

/-- Uniform upper bound $\sigma_{\max}(\Delta_F(z)) \le 2 K_\Delta$ for $K_\Delta > 0$. -/
theorem maxSingularValue_shootGapFullRankRegressor_le {KΔ : ℝ} (hK : 0 < KΔ) (f₁ f₂ : ℝ)
    (z : Euc 2) :
    maxSingularValue (shootGapFullRankRegressor KΔ f₁ f₂ z) ≤ 2 * KΔ := by
  rw [maxSingularValue_def]
  exact LinearMap.singularValues_le_of_norm_apply_le (by positivity)
    (fun w ↦ (norm_shootGapFullRankRegressor_apply_bounds hK f₁ f₂ z w).2) 0

/-- Rank-deficient regressor
$\Delta_D(z) = \begin{bmatrix} -ax & -2ax \\ -(a/2)x & -ax \end{bmatrix}$ from Section 5.1
(paper uses $a = 1/2$). -/
noncomputable def shootGapRankDefRegressor (a : ℝ) (z : Euc 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(a * z.ofLp 0), -(2 * a * z.ofLp 0)],
              ![-(a / 2 * z.ofLp 0), -(a * z.ofLp 0)]]

/-- Definitional equality for `shootGapRankDefRegressor`. -/
theorem shootGapRankDefRegressor_def (a : ℝ) (z : Euc 2) :
    shootGapRankDefRegressor a z =
      Matrix.of ![![-(a * z.ofLp 0), -(2 * a * z.ofLp 0)],
                  ![-(a / 2 * z.ofLp 0), -(a * z.ofLp 0)]] := rfl

@[simp, grind =]
theorem shootGapRankDefRegressor_entry (a : ℝ) (z : Euc 2) (i j : Fin 2) :
    shootGapRankDefRegressor a z i j =
      match i, j with
      | 0, 0 => -(a * z.ofLp 0)
      | 0, 1 => -(2 * a * z.ofLp 0)
      | 1, 0 => -(a / 2 * z.ofLp 0)
      | 1, 1 => -(a * z.ofLp 0) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Constant nonzero nullspace vector $[2, -1]^T \in \mathbb{R}^2$ for
`shootGapRankDefRegressor`. -/
def shootGapNullVec : Euc 2 := !₂[2, -1]

/-- Definitional equality for `shootGapNullVec`. -/
theorem shootGapNullVec_def : shootGapNullVec = !₂[2, -1] := rfl

@[simp, grind =]
theorem shootGapNullVec_ofLp_zero : shootGapNullVec.ofLp 0 = 2 := rfl

@[simp, grind =]
theorem shootGapNullVec_ofLp_one : shootGapNullVec.ofLp 1 = -1 := rfl

/-- Constant rowspace generator $[1, 2]^T \in \mathbb{R}^2$ for `shootGapRankDefRegressor`. -/
def shootGapRowVec : Euc 2 := !₂[1, 2]

/-- Definitional equality for `shootGapRowVec`. -/
theorem shootGapRowVec_def : shootGapRowVec = !₂[1, 2] := rfl

@[simp, grind =]
theorem shootGapRowVec_ofLp_zero : shootGapRowVec.ofLp 0 = 1 := rfl

@[simp, grind =]
theorem shootGapRowVec_ofLp_one : shootGapRowVec.ofLp 1 = 2 := rfl

@[simp, grind =]
theorem shootGapRankDefRegressor_apply (a : ℝ) (z w : Euc 2) :
    (shootGapRankDefRegressor a z).toEuclideanLin w =
      (-(a * z.ofLp 0) * (w.ofLp 0 + 2 * w.ofLp 1)) • !₂[1, (1 / 2 : ℝ)] := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;>
    simp [shootGapRankDefRegressor, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> ring

@[simp, grind =]
theorem shootGapRankDefRegressor_transpose_apply (a : ℝ) (z w : Euc 2) :
    (shootGapRankDefRegressor a z)ᵀ.toEuclideanLin w =
      (-(a * z.ofLp 0) * (w.ofLp 0 + (1 / 2 : ℝ) * w.ofLp 1)) • shootGapRowVec := by
  apply WithLp.ofLp_injective 2; ext i
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two]
  fin_cases i <;>
    simp [shootGapRankDefRegressor_entry, shootGapRowVec] <;> ring

theorem shootGapNullVec_ne_zero : shootGapNullVec ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  simp at h0

theorem shootGapRowVec_ne_zero : shootGapRowVec ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  simp at h0

/-- Smoothness ($C^\infty$) of `shootGapRankDefRegressor`. -/
theorem contDiff_shootGapRankDefRegressor (a : ℝ) :
    let _ := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℝ)
    ContDiff ℝ ⊤ (shootGapRankDefRegressor a) := by
  let _ := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℝ)
  change ContDiff ℝ ⊤ (fun z : Euc 2 ↦ (fun i j : Fin 2 ↦ shootGapRankDefRegressor a z i j))
  rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
  fin_cases i <;> fin_cases j <;> simp only [shootGapRankDefRegressor, Matrix.of_apply]
  · exact (contDiff_const.mul (ofLp_proj_contDiff 0)).neg
  · exact (contDiff_const.mul (ofLp_proj_contDiff 0)).neg
  · exact (contDiff_const.mul (ofLp_proj_contDiff 0)).neg
  · exact (contDiff_const.mul (ofLp_proj_contDiff 0)).neg

/-- Continuity of `shootGapRankDefRegressor`. -/
theorem continuous_shootGapRankDefRegressor (a : ℝ) :
    let _ := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℝ)
    Continuous (shootGapRankDefRegressor a) := by
  let _ := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℝ)
  exact (contDiff_shootGapRankDefRegressor a).continuous

/-- $\det(\Delta_D(z)) = 0$ everywhere. -/
@[simp, grind =]
theorem det_shootGapRankDefRegressor (a : ℝ) (z : Euc 2) :
    (shootGapRankDefRegressor a z).det = 0 := by
  simp [shootGapRankDefRegressor, Matrix.det_fin_two]; ring

/-- $[2, -1]^T \in \mathcal{N}(\Delta_D(z))$ for every $a$ and every $z \in \mathbb{R}^2$. -/
theorem mem_nullSpace_shootGapRankDefRegressor (a : ℝ) (z : Euc 2) :
    shootGapNullVec ∈ nullSpace (shootGapRankDefRegressor a z) := by
  rw [mem_nullSpace_iff]
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;> simp [shootGapRankDefRegressor, shootGapNullVec, Matrix.toLpLin_apply] <;> ring

/-- $\Delta_D$ is unidentifiable at every `(z, u, θStar)`. -/
theorem isUnidentifiableAt_shootGapRankDef (a : ℝ) (z u θStar : Euc 2) :
    IsUnidentifiableAt shootGapDrift shootGapControlMat (shootGapRankDefRegressor a)
      z u θStar := by
  refine isUnidentifiableAt_of_nontrivial_nullSpace fun hbot ↦ shootGapNullVec_ne_zero ?_
  have hw := mem_nullSpace_shootGapRankDefRegressor a z
  rw [hbot] at hw
  exact hw

/-- Along any trajectory $z : \mathbb{R} \to \mathbb{R}^2$, $t \mapsto \Delta_D(z(t))^T$ is not
persistently excited. -/
theorem not_isPersistentlyExcited_shootGapRankDef (a : ℝ) (z : ℝ → Euc 2) :
    ¬ IsPersistentlyExcited (fun t ↦ (shootGapRankDefRegressor a (z t))ᵀ) :=
  not_isPersistentlyExcited_transpose_of_common_nullVec shootGapNullVec_ne_zero
    fun t _ ↦ mem_nullSpace_shootGapRankDefRegressor a (z t)

private lemma shootGapRankDefRegressor_apply_eq (a : ℝ) (z w : Euc 2) :
    (shootGapRankDefRegressor a z).toEuclideanLin w =
      (-(a * z.ofLp 0) * (w.ofLp 0 + 2 * w.ofLp 1)) • !₂[1, (1 / 2 : ℝ)] := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;>
    simp [shootGapRankDefRegressor, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> ring

/-- Away from $x = 0$ (and for $a \ne 0$), $\mathcal{N}(\Delta_D(z))$ equals the constant 1D
subspace $\mathbb{R} \cdot [2, -1]^T$. -/
theorem nullSpace_shootGapRankDefRegressor_eq_span {a : ℝ} (ha : a ≠ 0) {z : Euc 2}
    (hx : z.ofLp 0 ≠ 0) :
    nullSpace (shootGapRankDefRegressor a z) = Submodule.span ℝ {shootGapNullVec} := by
  apply le_antisymm
  · intro w hw
    rw [mem_nullSpace_iff, shootGapRankDefRegressor_apply_eq] at hw
    have hc0 := congrFun (congrArg WithLp.ofLp hw) 0
    simp only [WithLp.ofLp_smul, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
      WithLp.ofLp_zero, Pi.zero_apply] at hc0
    have hax : -(a * z.ofLp 0) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha hx)
    have hlin : w.ofLp 0 + 2 * w.ofLp 1 = 0 := (mul_eq_zero.mp hc0).resolve_left hax
    have hweq : w = (-w.ofLp 1) • shootGapNullVec := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i
      · simp [shootGapNullVec]; linarith
      · simp [shootGapNullVec]
    rw [hweq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact mem_nullSpace_shootGapRankDefRegressor a z

/-- Away from $x = 0$ (and for $a \ne 0$), $\mathrm{row}(\Delta_D(z))$ equals the constant 1D
subspace $\mathbb{R} \cdot [1, 2]^T$. -/
theorem rowSpace_shootGapRankDefRegressor_eq_span {a : ℝ} (ha : a ≠ 0) {z : Euc 2}
    (hx : z.ofLp 0 ≠ 0) :
    rowSpace (shootGapRankDefRegressor a z) = Submodule.span ℝ {shootGapRowVec} := by
  rw [rowSpace_def, nullSpace_shootGapRankDefRegressor_eq_span ha hx]
  apply le_antisymm
  · intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have horth := hw shootGapNullVec (Submodule.subset_span (Set.mem_singleton _))
    have hinn : inner ℝ shootGapNullVec w = 2 * w.ofLp 0 - w.ofLp 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [shootGapNullVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hinn] at horth
    have hweq : w = w.ofLp 0 • shootGapRowVec := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [shootGapRowVec]; linarith
    rw [hweq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
    rintro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp [shootGapNullVec, shootGapRowVec, dotProduct, Fin.sum_univ_two]

private lemma norm_sq_shootGapRankDefRegressor_rowVec (a : ℝ) (z : Euc 2) :
    ‖(shootGapRankDefRegressor a z).toEuclideanLin shootGapRowVec‖ =
      (5 / 2 : ℝ) * |a * z.ofLp 0| * ‖shootGapRowVec‖ := by
  have hrow_norm : ‖shootGapRowVec‖ = Real.sqrt 5 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, shootGapRowVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hvec_norm : ‖(!₂[1, (1 / 2 : ℝ)] : Euc 2)‖ = Real.sqrt (5 / 4 : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    norm_num
  have happly : (shootGapRankDefRegressor a z).toEuclideanLin shootGapRowVec =
      (-(5 * (a * z.ofLp 0))) • !₂[1, (1 / 2 : ℝ)] := by
    rw [shootGapRankDefRegressor_apply_eq]
    congr 1
    simp [shootGapRowVec]; ring
  rw [happly, norm_smul, Real.norm_eq_abs, hvec_norm, hrow_norm]
  have h54 : Real.sqrt (5 / 4 : ℝ) = Real.sqrt 5 / 2 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  rw [h54, abs_neg, abs_mul (5 : ℝ) (a * z.ofLp 0), abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  ring

private lemma singularValues_shootGapRankDefRegressor {a : ℝ} (ha : a ≠ 0) {z : Euc 2}
    (hx : z.ofLp 0 ≠ 0) :
    (shootGapRankDefRegressor a z).toEuclideanLin.singularValues =
      Finsupp.single 0 ((5 / 2 : ℝ) * |a * z.ofLp 0|) ∧
    Module.finrank ℝ (LinearMap.range (shootGapRankDefRegressor a z).toEuclideanLin) = 1 := by
  set M := shootGapRankDefRegressor a z
  set A := M.toEuclideanLin
  have hker : Module.finrank ℝ (LinearMap.ker A) = 1 := by
    change Module.finrank ℝ (nullSpace M) = 1
    rw [nullSpace_shootGapRankDefRegressor_eq_span ha hx]
    exact finrank_span_singleton shootGapNullVec_ne_zero
  have hfin2 : Module.finrank ℝ (Euc 2) = 2 := by simp
  have hrange : Module.finrank ℝ (LinearMap.range A) = 1 := by
    have hsum := A.finrank_range_add_finrank_ker
    rw [hker, hfin2] at hsum
    omega
  have hnorm_row : ‖shootGapRowVec‖ ≠ 0 := norm_ne_zero_iff.mpr shootGapRowVec_ne_zero
  let x₀ : Euc 2 := ‖shootGapRowVec‖⁻¹ • shootGapRowVec
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀, norm_smul, hnorm_row]
  have hA_on_row : ‖A x₀‖ = (5 / 2 : ℝ) * |a * z.ofLp 0| := by
    rw [show A x₀ = ‖shootGapRowVec‖⁻¹ • A shootGapRowVec by simp [x₀],
      norm_smul, norm_inv, norm_norm, norm_sq_shootGapRankDefRegressor_rowVec,
      mul_left_comm, mul_assoc, inv_mul_cancel₀ hnorm_row, mul_one]
  have h_all : ∀ w : Euc 2, ‖A w‖ ≤ ((5 / 2 : ℝ) * |a * z.ofLp 0|) * ‖w‖ := by
    intro w
    have hproj : A w = A (rowProj M w) := (toEuclideanLin_rowProj M w).symm
    have hmem : rowProj M w ∈ Submodule.span ℝ {shootGapRowVec} := by
      rw [← rowSpace_shootGapRankDefRegressor_eq_span ha hx]; exact rowProj_mem M w
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [hproj, ← hc, map_smul, norm_smul, Real.norm_eq_abs, norm_sq_shootGapRankDefRegressor_rowVec]
    have hrow_norm_le : |c| * ‖shootGapRowVec‖ ≤ ‖w‖ := by
      calc |c| * ‖shootGapRowVec‖ = ‖c • shootGapRowVec‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖rowProj M w‖ := by rw [hc]
        _ ≤ ‖w‖ := by
          change ‖(rowSpace M).starProjection w‖ ≤ ‖w‖
          exact (rowSpace M).norm_starProjection_apply_le w
    calc |c| * ((5 / 2 : ℝ) * |a * z.ofLp 0| * ‖shootGapRowVec‖)
        = ((5 / 2 : ℝ) * |a * z.ofLp 0|) * (|c| * ‖shootGapRowVec‖) := by ring
      _ ≤ ((5 / 2 : ℝ) * |a * z.ofLp 0|) * ‖w‖ :=
        mul_le_mul_of_nonneg_left hrow_norm_le (by positivity)
  have hσ0_le : A.singularValues 0 ≤ (5 / 2 : ℝ) * |a * z.ofLp 0| :=
    LinearMap.singularValues_le_of_norm_apply_le (by positivity) h_all 0
  have h_le_σ0 : (5 / 2 : ℝ) * |a * z.ofLp 0| ≤ A.singularValues 0 := by
    have h0 := A.norm_apply_le_singularValues_mul_norm (n := 0) (x := x₀)
      (by
        rw [OrthonormalBasis.mem_spanIndices_iff]
        intro i hi; exact absurd (Nat.zero_le (i : ℕ)) hi)
    rw [hx₀, mul_one, hA_on_row] at h0
    exact h0
  have hσ0 : A.singularValues 0 = (5 / 2 : ℝ) * |a * z.ofLp 0| := le_antisymm hσ0_le h_le_σ0
  refine ⟨Finsupp.ext fun i ↦ ?_, hrange⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using hσ0
  · rw [Finsupp.single_eq_of_ne hi.ne',
      A.singularValues_eq_zero_iff_le_finrank_range.mpr (by omega)]

/-- Exact minimum nonzero singular value $\underline{\sigma}(\Delta_D(z)) = \frac{5}{2}|ax|$ when
$a \ne 0$ and $x \ne 0$. -/
theorem minNonzeroSingularValue_shootGapRankDefRegressor {a : ℝ} (ha : a ≠ 0) {z : Euc 2}
    (hx : z.ofLp 0 ≠ 0) :
    minNonzeroSingularValue (shootGapRankDefRegressor a z) = (5 / 2 : ℝ) * |a * z.ofLp 0| := by
  have hne : shootGapRankDefRegressor a z ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    simp only [shootGapRankDefRegressor, Matrix.of_apply, Matrix.cons_val_zero, neg_eq_zero,
      mul_eq_zero, Matrix.zero_apply] at h00
    rcases h00 with ha0 | hx0
    · exact ha ha0
    · exact hx hx0
  obtain ⟨hsv, hrank⟩ := singularValues_shootGapRankDefRegressor ha hx
  rw [minNonzeroSingularValue_def]
  split_ifs with h0
  · exact absurd h0 hne
  · rw [hrank, Nat.sub_self, hsv]; simp

/-- Exact maximum singular value $\sigma_{\max}(\Delta_D(z)) = \frac{5}{2}|ax|$ when
$a \ne 0$ and $x \ne 0$. -/
theorem maxSingularValue_shootGapRankDefRegressor {a : ℝ} (ha : a ≠ 0) {z : Euc 2}
    (hx : z.ofLp 0 ≠ 0) :
    maxSingularValue (shootGapRankDefRegressor a z) = (5 / 2 : ℝ) * |a * z.ofLp 0| := by
  obtain ⟨hsv, _⟩ := singularValues_shootGapRankDefRegressor ha hx
  rw [maxSingularValue_def, hsv]
  simp

/-- Goal-convergence CLF $V(z) = K_V(x^2 + y^2)$ from Section 5.1. -/
def shootGapCLF (KV : ℝ) (z : Euc 2) : ℝ := KV * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2)

/-- Definitional equality for `shootGapCLF`. -/
theorem shootGapCLF_def (KV : ℝ) (z : Euc 2) :
    shootGapCLF KV z = KV * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) := rfl

theorem shootGapCLF_eq_mul_norm_sq (KV : ℝ) (z : Euc 2) :
    shootGapCLF KV z = KV * ‖z‖ ^ 2 := by
  rw [shootGapCLF, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

theorem contDiff_shootGapCLF (KV : ℝ) : ContDiff ℝ ⊤ (shootGapCLF KV) := by
  change ContDiff ℝ ⊤ (fun z : Euc 2 ↦ KV * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2))
  exact contDiff_const.mul
    (((ofLp_proj_contDiff 0).pow 2).add ((ofLp_proj_contDiff 1).pow 2))

theorem shootGapCLF_nonneg {KV : ℝ} (hKV : 0 ≤ KV) (z : Euc 2) : 0 ≤ shootGapCLF KV z := by
  rw [shootGapCLF_eq_mul_norm_sq]; positivity

theorem shootGapCLF_eq_zero_iff {KV : ℝ} (hKV : 0 < KV) (z : Euc 2) :
    shootGapCLF KV z = 0 ↔ z = 0 := by
  rw [shootGapCLF_eq_mul_norm_sq, mul_eq_zero]
  simp [hKV.ne']

theorem hasFDerivAt_shootGapCLF (KV : ℝ) (z : Euc 2) :
    HasFDerivAt (shootGapCLF KV)
      ((2 * KV) • ((z.ofLp 0) • (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ) +
        (z.ofLp 1) • (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ))) z := by
  have h0 := (ofLp_proj_hasFDerivAt 0 z).pow 2
  have h1 := (ofLp_proj_hasFDerivAt 1 z).pow 2
  have hsum := (h0.add h1).const_mul KV
  refine hsum.congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, smul_eq_mul]
  change KV * (2 • z.ofLp 0 ^ (2 - 1) * (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ) v +
      2 • z.ofLp 1 ^ (2 - 1) * (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ) v) =
    2 * KV * (z.ofLp 0 * (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ) v +
      z.ofLp 1 * (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ) v)
  simp only [EuclideanSpace.proj, PiLp.proj_apply, nsmul_eq_mul]
  norm_num; ring

@[simp, grind =]
theorem lieDeriv_shootGapCLF (KV : ℝ) (z : Euc 2) :
    lieDeriv (shootGapCLF KV) shootGapDrift z = 0 := by
  rw [lieDeriv_def, shootGapDrift_def]; simp

@[simp, grind =]
theorem lieDerivMat_shootGapCLF (KV : ℝ) (z u : Euc 2) :
    lieDerivMat (shootGapCLF KV) shootGapControlMat z u = 2 * KV * inner ℝ z u := by
  rw [lieDerivMat_def, shootGapControlMat_apply, (hasFDerivAt_shootGapCLF KV z).fderiv,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- Elliptic obstacle CBF $h_i(z) = \frac{(x - x_i)^2}{a^2} + \frac{(y - y_i)^2}{b^2} - 1$
from Section 5.1. -/
noncomputable def shootGapEllipseCBF (xᵢ yᵢ a b : ℝ) (z : Euc 2) : ℝ :=
  (z.ofLp 0 - xᵢ) ^ 2 / a ^ 2 + (z.ofLp 1 - yᵢ) ^ 2 / b ^ 2 - 1

/-- Definitional equality for `shootGapEllipseCBF`. -/
theorem shootGapEllipseCBF_def (xᵢ yᵢ a b : ℝ) (z : Euc 2) :
    shootGapEllipseCBF xᵢ yᵢ a b z =
      (z.ofLp 0 - xᵢ) ^ 2 / a ^ 2 + (z.ofLp 1 - yᵢ) ^ 2 / b ^ 2 - 1 := rfl

theorem contDiff_shootGapEllipseCBF (xᵢ yᵢ a b : ℝ) :
    ContDiff ℝ ⊤ (shootGapEllipseCBF xᵢ yᵢ a b) := by
  change ContDiff ℝ ⊤ (fun z : Euc 2 ↦
    (z.ofLp 0 - xᵢ) ^ 2 / a ^ 2 + (z.ofLp 1 - yᵢ) ^ 2 / b ^ 2 - 1)
  exact (((((ofLp_proj_contDiff 0).sub contDiff_const).pow 2).div_const _).add
    ((((ofLp_proj_contDiff 1).sub contDiff_const).pow 2).div_const _)).sub contDiff_const

/-- Continuity of `shootGapEllipseCBF`. -/
theorem continuous_shootGapEllipseCBF (xᵢ yᵢ a b : ℝ) :
    Continuous (shootGapEllipseCBF xᵢ yᵢ a b) :=
  (contDiff_shootGapEllipseCBF xᵢ yᵢ a b).continuous

/-- Differentiability of `shootGapEllipseCBF`. -/
theorem differentiable_shootGapEllipseCBF (xᵢ yᵢ a b : ℝ) :
    Differentiable ℝ (shootGapEllipseCBF xᵢ yᵢ a b) :=
  (contDiff_shootGapEllipseCBF xᵢ yᵢ a b).differentiable (by simp)

theorem hasFDerivAt_shootGapEllipseCBF (xᵢ yᵢ a b : ℝ) (z : Euc 2) :
    HasFDerivAt (shootGapEllipseCBF xᵢ yᵢ a b)
      ((2 * (z.ofLp 0 - xᵢ) / a ^ 2) • (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ) +
        (2 * (z.ofLp 1 - yᵢ) / b ^ 2) • (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ)) z := by
  have h0 := (((ofLp_proj_hasFDerivAt 0 z).sub_const xᵢ).pow 2).const_mul (a ^ 2)⁻¹
  have h1 := (((ofLp_proj_hasFDerivAt 1 z).sub_const yᵢ).pow 2).const_mul (b ^ 2)⁻¹
  have hsub := (h0.add h1).sub_const 1
  have hfn : (fun x : Euc 2 ↦ (a ^ 2)⁻¹ * (x.ofLp 0 - xᵢ) ^ 2 +
      (b ^ 2)⁻¹ * (x.ofLp 1 - yᵢ) ^ 2 - 1) = shootGapEllipseCBF xᵢ yᵢ a b := by
    ext x; simp [shootGapEllipseCBF, div_eq_inv_mul]
  have hsub' : HasFDerivAt (shootGapEllipseCBF xᵢ yᵢ a b)
      ((a ^ 2)⁻¹ • (2 • (z.ofLp 0 - xᵢ) ^ (2 - 1)) • (EuclideanSpace.proj 0 : Euc 2 →L[ℝ] ℝ) +
        (b ^ 2)⁻¹ • (2 • (z.ofLp 1 - yᵢ) ^ (2 - 1)) • (EuclideanSpace.proj 1 : Euc 2 →L[ℝ] ℝ))
      z := by
    rw [← hfn]
    exact hsub.congr_fderiv rfl
  refine hsub'.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.proj, PiLp.proj_apply, nsmul_eq_mul]
  norm_num; ring

@[simp, grind =]
theorem lieDeriv_shootGapEllipseCBF (xᵢ yᵢ a b : ℝ) (z : Euc 2) :
    lieDeriv (shootGapEllipseCBF xᵢ yᵢ a b) shootGapDrift z = 0 := by
  rw [lieDeriv_def, shootGapDrift_def]; simp

@[simp, grind =]
theorem lieDerivMat_shootGapEllipseCBF (xᵢ yᵢ a b : ℝ) (z u : Euc 2) :
    lieDerivMat (shootGapEllipseCBF xᵢ yᵢ a b) shootGapControlMat z u =
      2 * (z.ofLp 0 - xᵢ) / a ^ 2 * u.ofLp 0 + 2 * (z.ofLp 1 - yᵢ) / b ^ 2 * u.ofLp 1 := by
  rw [lieDerivMat_def, shootGapControlMat_apply,
    (hasFDerivAt_shootGapEllipseCBF xᵢ yᵢ a b z).fderiv]
  simp

theorem lieDerivCol_shootGapEllipseCBF (xᵢ yᵢ a b : ℝ)
    (Δ : Euc 2 → Matrix (Fin 2) (Fin 2) ℝ) (z : Euc 2) (j : Fin 2) :
    lieDerivCol (shootGapEllipseCBF xᵢ yᵢ a b) Δ z j =
      2 * (z.ofLp 0 - xᵢ) / a ^ 2 * Δ z 0 j + 2 * (z.ofLp 1 - yᵢ) / b ^ 2 * Δ z 1 j := by
  rw [lieDerivCol_def, (hasFDerivAt_shootGapEllipseCBF xᵢ yᵢ a b z).fderiv]
  simp [Matrix.toLpLin_apply]

theorem fderiv_shootGapEllipseCBF_ne_zero_of_ne {xᵢ yᵢ a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {z : Euc 2} (hz : z ≠ !₂[xᵢ, yᵢ]) :
    fderiv ℝ (shootGapEllipseCBF xᵢ yᵢ a b) z ≠ 0 := by
  rw [(hasFDerivAt_shootGapEllipseCBF xᵢ yᵢ a b z).fderiv]
  intro h0
  have h00 := DFunLike.congr_fun h0 (EuclideanSpace.single 0 1)
  have h01 := DFunLike.congr_fun h0 (EuclideanSpace.single 1 1)
  have hp0 : (2 * (z.ofLp 0 - xᵢ) / a ^ 2) = 0 := by
    simpa [EuclideanSpace.single] using h00
  have hp1 : (2 * (z.ofLp 1 - yᵢ) / b ^ 2) = 0 := by
    simpa [EuclideanSpace.single] using h01
  have hz0 : z.ofLp 0 = xᵢ := by
    rcases div_eq_zero_iff.mp hp0 with hmul | ha0
    · rcases mul_eq_zero.mp hmul with h2 | hsub
      · norm_num at h2
      · linarith
    · exact absurd (sq_eq_zero_iff.mp ha0) ha
  have hz1 : z.ofLp 1 = yᵢ := by
    rcases div_eq_zero_iff.mp hp1 with hmul | hb0
    · rcases mul_eq_zero.mp hmul with h2 | hsub
      · norm_num at h2
      · linarith
    · exact absurd (sq_eq_zero_iff.mp hb0) hb
  apply hz
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i
  · simp [hz0]
  · simp [hz1]

theorem fderiv_shootGapEllipseCBF_ne_zero {xᵢ yᵢ a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {z : Euc 2} (hz : shootGapEllipseCBF xᵢ yᵢ a b z = 0) :
    fderiv ℝ (shootGapEllipseCBF xᵢ yᵢ a b) z ≠ 0 := by
  refine fderiv_shootGapEllipseCBF_ne_zero_of_ne ha hb fun heq ↦ ?_
  have hval : shootGapEllipseCBF xᵢ yᵢ a b !₂[xᵢ, yᵢ] = -1 := by
    simp [shootGapEllipseCBF]
  rw [heq, hval] at hz
  linarith

theorem safeSet_shootGapEllipseCBF_subset (xᵢ yᵢ a b : ℝ) :
    safeSet (shootGapEllipseCBF xᵢ yᵢ a b) ⊆ {z : Euc 2 | z ≠ !₂[xᵢ, yᵢ]} := by
  intro z hz heq
  rw [mem_safeSet_iff, heq] at hz
  have hval : shootGapEllipseCBF xᵢ yᵢ a b !₂[xᵢ, yᵢ] = -1 := by
    simp [shootGapEllipseCBF]
  linarith

/-- On `D = {z | z ≠ !₂[xᵢ, yᵢ]}`, `shootGapEllipseCBF` is a valid control barrier function for
unconstrained control `U = Set.univ` and any regressor `Δ` and parameter `θStar`. -/
theorem isControlBarrierFunction_shootGapEllipseCBF {xᵢ yᵢ a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (Δ : Euc 2 → Matrix (Fin 2) (Fin 2) ℝ) (θStar : Euc 2) :
    IsControlBarrierFunction shootGapDrift shootGapControlMat Δ θStar Set.univ
      {z : Euc 2 | z ≠ !₂[xᵢ, yᵢ]} (shootGapEllipseCBF xᵢ yᵢ a b) := by
  refine isControlBarrierFunction_of_exists_control
    ((contDiff_shootGapEllipseCBF xᵢ yᵢ a b).of_le le_top)
    (safeSet_shootGapEllipseCBF_subset xᵢ yᵢ a b)
    ⟨continuous_id, rfl, strictMono_id⟩ fun z hz ↦ ?_
  have hne : 2 * (z.ofLp 0 - xᵢ) / a ^ 2 ≠ 0 ∨ 2 * (z.ofLp 1 - yᵢ) / b ^ 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i
    · have h0 := hall.1
      rw [div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at h0
      rcases h0 with (h2 | hx0) | ha0
      · norm_num at h2
      · simp; linarith
      · exact absurd ha0 ha
    · have h1 := hall.2
      rw [div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at h1
      rcases h1 with (h2 | hy0) | hb0
      · norm_num at h2
      · simp; linarith
      · exact absurd hb0 hb
  set gx : ℝ := 2 * (z.ofLp 0 - xᵢ) / a ^ 2
  set gy : ℝ := 2 * (z.ofLp 1 - yᵢ) / b ^ 2
  set dnorm : ℝ := gx ^ 2 + gy ^ 2
  have hd_pos : 0 < dnorm := by
    rcases hne with hx0 | hy0
    · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hx0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hy0)
  set rhs : ℝ := -(shootGapEllipseCBF xᵢ yᵢ a b z) -
    lieDerivMat (shootGapEllipseCBF xᵢ yᵢ a b) Δ z θStar
  refine ⟨(rhs / dnorm) • !₂[gx, gy], Set.mem_univ _, ?_⟩
  rw [lieDeriv_shootGapEllipseCBF, zero_add, lieDerivMat_shootGapEllipseCBF]
  have hdot : gx * ((rhs / dnorm) * gx) + gy * ((rhs / dnorm) * gy) = rhs := by
    calc gx * ((rhs / dnorm) * gx) + gy * ((rhs / dnorm) * gy)
        = (rhs / dnorm) * (gx ^ 2 + gy ^ 2) := by ring
      _ = rhs := by rw [← show gx ^ 2 + gy ^ 2 = dnorm from rfl, div_mul_cancel₀ _ hd_pos.ne']
  change -shootGapEllipseCBF xᵢ yᵢ a b z ≤
    lieDerivMat (shootGapEllipseCBF xᵢ yᵢ a b) Δ z θStar +
      (gx * ((rhs / dnorm) • !₂[gx, gy]).ofLp 0 + gy * ((rhs / dnorm) • !₂[gx, gy]).ofLp 1)
  have hu0 : ((rhs / dnorm) • (!₂[gx, gy] : Euc 2)).ofLp 0 = (rhs / dnorm) * gx := by simp
  have hu1 : ((rhs / dnorm) • (!₂[gx, gy] : Euc 2)).ofLp 1 = (rhs / dnorm) * gy := by simp
  rw [hu0, hu1, hdot]
  dsimp only [rhs]; linarith

/-- Both the origin $0$, the initial position $[0, -5]^T$, and the entire centerline $x = 0$ lie
strictly inside the safe sets of symmetric gap obstacles at $(-2, 0)$ and $(2, 0)$ with
semi-axes $(1, 1)$. -/
theorem corridor_mem_safeInterior_symmetricEllipses (z : Euc 2) (hz : z.ofLp 0 = 0) :
    z ∈ safeInterior (shootGapEllipseCBF (-2) 0 1 1) ∧
    z ∈ safeInterior (shootGapEllipseCBF 2 0 1 1) := by
  simp only [mem_safeInterior_iff, shootGapEllipseCBF, hz]
  constructor <;> nlinarith [sq_nonneg (z.ofLp 1)]

/-- Origin `[0, 0]ᵀ` and start `[0, -5]ᵀ` lie in the strict safe interior of both symmetric
obstacles `(-2, 0)` and `(2, 0)` with semi-axes `(1, 1)`. -/
theorem origin_and_start_mem_safeInterior_symmetricEllipses :
    ((0 : Euc 2) ∈ safeInterior (shootGapEllipseCBF (-2) 0 1 1) ∧
      (0 : Euc 2) ∈ safeInterior (shootGapEllipseCBF 2 0 1 1)) ∧
    ((!₂[0, -5] : Euc 2) ∈ safeInterior (shootGapEllipseCBF (-2) 0 1 1) ∧
      (!₂[0, -5] : Euc 2) ∈ safeInterior (shootGapEllipseCBF 2 0 1 1)) :=
  ⟨corridor_mem_safeInterior_symmetricEllipses 0 (by simp),
    corridor_mem_safeInterior_symmetricEllipses !₂[0, -5] (by simp)⟩

/-- CLF-CBF-QP objective Eq. (34a):
$\frac{1}{2}\langle u, Q u \rangle + q_0 \delta_0^2 + \sum_{i=1}^q p_i \delta_i^2$. -/
noncomputable def shootGapQPCost {m q : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (q₀ : ℝ)
    (pVec : Fin q → ℝ) (u : Euc m) (δ₀ : ℝ) (δ : Fin q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ u (Q.toEuclideanLin u) + q₀ * δ₀ ^ 2 + ∑ i : Fin q, pVec i * δ i ^ 2

/-- Definitional equality for `shootGapQPCost`. -/
theorem shootGapQPCost_def {m q : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (q₀ : ℝ)
    (pVec : Fin q → ℝ) (u : Euc m) (δ₀ : ℝ) (δ : Fin q → ℝ) :
    shootGapQPCost Q q₀ pVec u δ₀ δ =
      (1 / 2 : ℝ) * inner ℝ u (Q.toEuclideanLin u) + q₀ * δ₀ ^ 2 +
        ∑ i : Fin q, pVec i * δ i ^ 2 := rfl

/-- CLF-CBF-QP feasibility predicate (Eqs. (34b)–(34e)): input box bounds
`|u_j| ≤ uBar j`, barrier relaxation bounds `1 ≤ δ_i`, relaxed FxT-CLF decay constraint,
and CBF safety constraints. -/
def IsShootGapQPFeasible {n m q : ℕ}
    (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (V : Euc n → ℝ) (h : Fin q → (Euc n → ℝ))
    (uBar : Fin m → ℝ) (c₁ c₂ γ₁ γ₂ φV : ℝ) (φh : Fin q → ℝ) (x : Euc n)
    (u : Euc m) (δ₀ : ℝ) (δ : Fin q → ℝ) : Prop :=
  (∀ j : Fin m, -uBar j ≤ u.ofLp j ∧ u.ofLp j ≤ uBar j) ∧
  (∀ i : Fin q, 1 ≤ δ i) ∧
  lieDeriv V f x + lieDerivMat V g x u + φV ≤
    δ₀ - c₁ * (V x) ^ γ₁ - c₂ * (V x) ^ γ₂ ∧
  (∀ i : Fin q, lieDeriv (h i) f x + lieDerivMat (h i) g x u + φh i ≥ -(δ i * h i x))

/-- Definitional equality for `IsShootGapQPFeasible`. -/
theorem isShootGapQPFeasible_def {n m q : ℕ}
    (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (V : Euc n → ℝ) (h : Fin q → (Euc n → ℝ))
    (uBar : Fin m → ℝ) (c₁ c₂ γ₁ γ₂ φV : ℝ) (φh : Fin q → ℝ) (x : Euc n)
    (u : Euc m) (δ₀ : ℝ) (δ : Fin q → ℝ) :
    IsShootGapQPFeasible f g V h uBar c₁ c₂ γ₁ γ₂ φV φh x u δ₀ δ =
      ((∀ j : Fin m, -uBar j ≤ u.ofLp j ∧ u.ofLp j ≤ uBar j) ∧
        (∀ i : Fin q, 1 ≤ δ i) ∧
        lieDeriv V f x + lieDerivMat V g x u + φV ≤
          δ₀ - c₁ * (V x) ^ γ₁ - c₂ * (V x) ^ γ₂ ∧
        (∀ i : Fin q, lieDeriv (h i) f x + lieDerivMat (h i) g x u + φh i ≥
          -(δ i * h i x))) := rfl

/-- Feasibility of the CLF-CBF-QP whenever a box-admissible control satisfies the CBF
constraints: choosing sufficiently large `δ₀` always satisfies the relaxed CLF constraint. -/
theorem exists_feasible_shootGapQP_of_cbf_feasible {n m q : ℕ}
    (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin m) ℝ)
    (V : Euc n → ℝ) (h : Fin q → (Euc n → ℝ))
    (uBar : Fin m → ℝ) (c₁ c₂ γ₁ γ₂ φV : ℝ) (φh : Fin q → ℝ) (x : Euc n)
    (hcbf : ∃ (u : Euc m) (δ : Fin q → ℝ),
      (∀ j : Fin m, -uBar j ≤ u.ofLp j ∧ u.ofLp j ≤ uBar j) ∧
      (∀ i : Fin q, 1 ≤ δ i) ∧
      (∀ i : Fin q, lieDeriv (h i) f x + lieDerivMat (h i) g x u + φh i ≥ -(δ i * h i x))) :
    ∃ u δ₀ δ, IsShootGapQPFeasible f g V h uBar c₁ c₂ γ₁ γ₂ φV φh x u δ₀ δ := by
  obtain ⟨u, δ, hu, hδ, hsafe⟩ := hcbf
  refine ⟨u, lieDeriv V f x + lieDerivMat V g x u + φV + c₁ * (V x) ^ γ₁ + c₂ * (V x) ^ γ₂,
    δ, hu, hδ, le_of_eq (by ring), hsafe⟩

/-- Concrete non-vacuity witness for the Shoot-the-Gap CLF-CBF-QP on the paper's symmetric
elliptic obstacles at `(-2, 0)` and `(2, 0)` with start state `z = [0, -5]ᵀ`, `KV = 1`,
box bounds `uBar = 5`, and bounded compensation terms `|φh i| ≤ 25`. -/
theorem exists_feasible_shootGapQP_symmetricEllipses
    (KV c₁ c₂ γ₁ γ₂ φV : ℝ) (φh : Fin 2 → ℝ) (hφh : ∀ i, -25 ≤ φh i) :
    let hObs : Fin 2 → (Euc 2 → ℝ) :=
      ![shootGapEllipseCBF (-2) 0 1 1, shootGapEllipseCBF 2 0 1 1]
    ∃ u δ₀ δ, IsShootGapQPFeasible shootGapDrift shootGapControlMat
      (shootGapCLF KV) hObs (fun _ ↦ 5) c₁ c₂ γ₁ γ₂ φV φh (!₂[0, -5]) u δ₀ δ := by
  intro hObs
  refine exists_feasible_shootGapQP_of_cbf_feasible shootGapDrift shootGapControlMat
    (shootGapCLF KV) hObs (fun _ ↦ 5) c₁ c₂ γ₁ γ₂ φV φh (!₂[0, -5]) ?_
  refine ⟨0, fun _ ↦ 1, fun _ ↦ by simp, fun _ ↦ le_rfl, fun i ↦ ?_⟩
  have hval : 25 ≤ hObs i (!₂[0, -5]) := by
    fin_cases i <;> simp [hObs, shootGapEllipseCBF] <;> norm_num
  have hlie : lieDeriv (hObs i) shootGapDrift (!₂[0, -5]) = 0 := by
    fin_cases i <;> simp [hObs]
  have hmat : lieDerivMat (hObs i) shootGapControlMat (!₂[0, -5]) 0 = 0 := by
    fin_cases i <;> simp [hObs]
  rw [hlie, hmat, zero_add, zero_add, one_mul]
  linarith [hφh i]

private lemma diag_ones2_eq_one : Matrix.diagonal (![1, 1] : Fin 2 → ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma lambdaMax_diag_ones2 (hd : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i) :
    lambdaMax ((Matrix.posDef_diagonal_iff).mpr hd).isHermitian = 1 := by
  rw [lambdaMax_diagonal]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
    (Finset.le_sup' (![1, 1] : Fin 2 → ℝ) (Finset.mem_univ 0))

private lemma cor1DiagEta_ones2_le (hd : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i)
    {a b μ s : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 2 < μ) (hs : 0 < s)
    (Θ : Set (Euc 2)) {t : ℝ} (ht : 0 ≤ t) :
    cor1DiagEta hd a b μ s Θ t ≤ √2 * paramSetDiam Θ := by
  let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
  let kV := fxtKV hΓ s
  have hkV : 0 < kV := fxtKV_pos hΓ hs
  have hc₁ : 0 < fxtC1 a μ kV := fxtC1_pos ha hkV
  have hc₂ : 0 < fxtC2 b μ kV := fxtC2_pos hb hkV
  have hμ_pos : 0 < μ := by linarith
  have hϑ_nn : 0 ≤ paramSetDiam Θ := paramSetDiam_nonneg Θ
  have hinv1 : (Matrix.diagonal (![1, 1] : Fin 2 → ℝ))⁻¹ = 1 := by rw [diag_ones2_eq_one, inv_one]
  have hV0 : cor1InitEnergy (Matrix.diagonal (![1, 1] : Fin 2 → ℝ)) (paramSetDiam Θ) =
      (paramSetDiam Θ) ^ 2 := by
    rw [cor1InitEnergy_def, inner_smul_onesVec_inv_diagonal_eq_trace, hinv1, Matrix.trace_one,
      Fintype.card_fin]; ring
  have hle0 : cor1DiagEta hd a b μ s Θ t ≤ cor1DiagEta hd a b μ s Θ 0 := by
    rw [cor1DiagEta_def, cor1DiagEta_def]
    exact antitone_cor1Eta hΓ hc₁ hc₂ hμ_pos le_rfl ht ht
  refine hle0.trans_eq ?_
  rw [cor1DiagEta_def, hV0, cor1Eta_def, lambdaMax_diag_ones2 hd, mul_one,
    cor1Angle_def, mul_zero, sub_zero, max_eq_left (cor1Xi_nonneg (sq_nonneg _)),
    cor1Xi_def, Real.tan_arctan]
  have hprod : √(fxtC2 b μ kV / fxtC1 a μ kV) * √(fxtC1 a μ kV / fxtC2 b μ kV) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hc₂.le hc₁.le), div_mul_div_cancel₀ hc₁.ne',
      div_self hc₂.ne', Real.sqrt_one]
  rw [← mul_assoc, hprod, one_mul, ← Real.rpow_mul (sq_nonneg _),
    one_div_mul_cancel hμ_pos.ne', Real.rpow_one, Real.sqrt_mul zero_le_two, Real.sqrt_sq hϑ_nn]

private lemma isBounded_and_paramSetDiam_box2 {θMin θMax : Fin 2 → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hBox : ∀ i, θMin i ≤ θMax i) (hw : ∀ i, θMax i - θMin i ≤ D) :
    let Θ : Set (Euc 2) := {θ | ∀ i, θMin i ≤ θ.ofLp i ∧ θ.ofLp i ≤ θMax i}
    Bornology.IsBounded Θ ∧ paramSetDiam Θ ≤ D := by
  intro Θ
  let R : ℝ := √(∑ i : Fin 2, (max |θMin i| |θMax i|) ^ 2)
  have hΘ_bdd : Bornology.IsBounded Θ := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun θ hθ ↦ ?_⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_le_sq, abs_abs,
      abs_of_nonneg (le_trans (abs_nonneg (θMin i)) (le_max_left |θMin i| |θMax i|))]
    exact abs_le.mpr ⟨by linarith [(hθ i).1, neg_abs_le (θMin i), le_max_left |θMin i| |θMax i|],
      by linarith [(hθ i).2, le_abs_self (θMax i), le_max_right |θMin i| |θMax i|]⟩
  have hθ0_mem : (WithLp.toLp 2 θMin : Euc 2) ∈ Θ := fun i ↦ ⟨le_rfl, hBox i⟩
  refine ⟨hΘ_bdd, ?_⟩
  rw [paramSetDiam_def]
  refine csSup_le ⟨0, _, hθ0_mem, _, hθ0_mem, by rw [sub_self, supNorm_zero]⟩ ?_
  rintro _ ⟨θ₁, h₁, θ₂, h₂, rfl⟩
  rw [supNorm_le_iff hD]; intro i
  change |θ₁.ofLp i - θ₂.ofLp i| ≤ D
  exact abs_le.mpr ⟨by linarith [(h₁ i).1, (h₂ i).2, hw i], by linarith [(h₁ i).2, (h₂ i).1, hw i]⟩

private lemma tanSqDecay_pi_div_four_le_one {t : ℝ} (ht : 0 ≤ t) :
    tanSqDecay (Real.pi / 4) (1 / 2) t ≤ 1 := by
  rw [tanSqDecay_def]
  set φ := max (Real.pi / 4 - 1 / 2 * t) 0
  have hφ_nn : 0 ≤ φ := le_max_right _ _
  have hφ_le : φ ≤ Real.pi / 4 := max_le (by linarith) (by linarith [Real.pi_pos])
  have htan_nn : 0 ≤ Real.tan φ :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hφ_nn (by linarith [Real.pi_pos])
  have htan_le : Real.tan φ ≤ 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_div_two_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_div_two_pos], by linarith [Real.pi_pos]⟩ hφ_le
  nlinarith

/-- **Section 5.1 Full-Rank Intended-Domain Joint Instantiation**:
On the 2D single-integrator system (`shootGapDrift`, `shootGapControlMat`) with full-rank
regressor $\Delta_F = \mathrm{shootGapFullRankRegressor}\;1\;1\;1$, symmetric elliptic obstacle
barrier $h = \mathrm{shootGapEllipseCBF}\;(-2)\;0\;1\;1$, parameter box $\Theta = [0, 1]^2$, true
parameter $\theta^* = [1, 0]^\top \in \Theta$, non-stationary closed-loop fixed-time adaptation
trajectory $\hat{\theta}(t)$ starting at $\hat{\theta}(0) = 0 \ne \theta^*$, and corridor state
$x(t) \equiv [0, -5]^\top$, all hypotheses and conclusions of rate-measurement regression,
`Theorem 2`, `Corollary 1`, and `Theorem 4` (`adaptive_safety_raCBFBoxProjectedNu`) hold
jointly. -/
theorem shootGap_fullRank_joint_safety_and_adaptation :
    let d : Fin 2 → ℝ := ![1, 1]
    let hd : ∀ i, 0 < d i := fun i ↦ by fin_cases i <;> simp [d]
    let Δ := shootGapFullRankRegressor 1 1 1
    let h := shootGapEllipseCBF (-2) 0 1 1
    let θMin : Fin 2 → ℝ := ![0, 0]
    let θMax : Fin 2 → ℝ := ![1, 1]
    let Θ : Set (Euc 2) := {θ | ∀ i, θMin i ≤ θ.ofLp i ∧ θ.ofLp i ≤ θMax i}
    let θStar : Euc 2 := !₂[1, 0]
    let x : ℝ → Euc 2 := fun _ ↦ !₂[0, -5]
    let u : ℝ → Euc 2 := fun _ ↦ !₂[-1, 0]
    let θHat : ℝ → Euc 2 := fun t ↦ !₂[1 - tanSqDecay (Real.pi / 4) (1 / 2) t, 0]
    let v : ℝ → Euc 2 := rateMeasurementVec shootGapDrift shootGapControlMat Δ x (fun _ ↦ 0) u θHat
    θHat 0 ≠ θStar ∧
    IsRankRelaxedRegression Δ x (fun t ↦ Δ (x t)) v θStar θHat ∧
    (∃ Tc ∈ Icc 0 (fxtDiagTimeBound hd 1 1 4 1), ∀ t ≥ Tc,
      θHat t ∈ omegaSet Δ Θ (x t) θStar ∧
      (Δ (x t)).toEuclideanLin (θHat t) = (Δ (x t)).toEuclideanLin θStar) ∧
    (∀ t ≥ 0, supNorm (rowProj (Δ (x t)) (paramError θStar (θHat t))) ≤
      cor1DiagEta hd 1 1 4 1 Θ t) ∧
    (∀ t ≥ 0, x t ∈ shrunkenSafeSet h (Matrix.diagonal d)
      (cor1DiagEta hd 1 1 4 1 Θ t • onesVec 2)) ∧
    (∀ t ≥ 0, x t ∈ safeSet h) ∧
    (∀ t ≥ fxtDiagTimeBound hd 1 1 4 1,
      shrunkenSafeSet h (Matrix.diagonal d) (cor1DiagEta hd 1 1 4 1 Θ t • onesVec 2) =
        safeSet h) := by
  intro d hd Δ h θMin θMax Θ θStar x u θHat v
  have hBox : ∀ i, θMin i ≤ θMax i := fun i ↦ by fin_cases i <;> simp [θMin, θMax]
  let _ := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℝ)
  let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
  have htan0 : tanSqDecay (Real.pi / 4) (1 / 2) 0 = 1 := by
    rw [tanSqDecay_def, mul_zero, sub_zero, max_eq_left (by linarith [Real.pi_pos]),
      Real.tan_pi_div_four, one_pow]
  have hne0 : θHat 0 ≠ θStar := fun heq ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    dsimp only [θHat, θStar] at h0
    rw [htan0] at h0
    norm_num at h0
  have hΔ_θStar : (Δ (!₂[0, -5])).toEuclideanLin θStar = !₂[1, 0] := by
    rw [shootGapFullRankRegressor_apply]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [θStar]
  have hode : ∀ t ≥ 0, (0 : Euc 2) =
      uncertainField shootGapDrift shootGapControlMat Δ (u t) θStar (x t) := fun _ _ ↦ by
    rw [uncertainField_def, shootGapDrift_def, shootGapControlMat_apply, hΔ_θStar]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [u]
  have hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x
      (uncertainField shootGapDrift shootGapControlMat Δ (u t) θStar (x t)) (Ici t) t :=
    fun t ht ↦ by rw [← hode t ht]; exact hasDerivWithinAt_const t (Ici t) _
  have hv_eq : ∀ t ≥ 0, (Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) = v t := fun t ht ↦
    rateMeasurementVec_eq_toEuclideanLin_paramError (θHat := θHat) (xDot := fun _ ↦ 0) (hode t ht)
  have hθHat_bdd : Bornology.IsBounded (θHat '' Ici 0) := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hle : tanSqDecay (Real.pi / 4) (1 / 2) t ≤ 1 := tanSqDecay_pi_div_four_le_one ht
    have hnn : 0 ≤ tanSqDecay (Real.pi / 4) (1 / 2) t := sq_nonneg _
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    simp only [θHat, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_le_one.mpr (by nlinarith)
  have hreg_ass : IsRankRelaxedRegression Δ x (fun t ↦ Δ (x t)) v θStar θHat :=
    isRankRelaxedRegression_rateMeasurements continuous_const continuous_const
      (continuous_shootGapFullRankRegressor 1 1 1) (xDot := fun _ ↦ 0) hode
      (fun _ ↦ (Set.finite_singleton (0 : Euc 2)).isBounded.subset
        (by rintro _ ⟨_, _, rfl⟩; rfl))
      (fun _ ↦ (Set.finite_singleton (!₂[-1, 0] : Euc 2)).isBounded.subset
        (by rintro _ ⟨_, _, rfl⟩; rfl))
      (fun _ ↦ hθHat_bdd)
  have hθ_deriv_at : ∀ t ≥ 0, HasDerivAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) 1 1 4 (Δ (x t)) (v t)) t := fun t ht ↦ by
    have hmode := hasDerivAt_fxt_const_mode (Matrix.diagonal d) (Δ (!₂[0, -5])) θStar 0 !₂[1, 0]
      (a := 1) (b := 1) (s := 1) (κ := 1) (c := 1) (a₀ := Real.pi / 4) (r := 1 / 2)
      zero_lt_one zero_lt_one (by norm_num) (by linarith [Real.pi_pos]) (map_zero _)
      (by rw [show (!₂[1, 0] : Euc 2) = θStar from rfl, hΔ_θStar, EuclideanSpace.norm_eq]; simp)
      (by rw [diag_ones2_eq_one, shootGapFullRankRegressor_transpose];
          apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
            simp [Δ, shootGapFullRankRegressor, Matrix.mulVec_diagonal])
      (by norm_num) (by norm_num) ht
    have hfn : θHat = fun τ ↦ θStar + 0 - (1 * tanSqDecay (Real.pi / 4) (1 / 2) τ) • !₂[1, 0] := by
      ext τ i; fin_cases i <;> simp [θHat, θStar]
    dsimp only at hmode
    rw [← hv_eq t ht]; dsimp only [x]
    rwa [← hfn, ← congrFun hfn t] at hmode
  have hθ_cont : ContinuousOn θHat (Ici 0) :=
    fun t ht ↦ (hθ_deriv_at t ht).continuousAt.continuousWithinAt
  have hθ_deriv : ∀ t ≥ 0, HasDerivWithinAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) 1 1 4 (Δ (x t)) (v t)) (Ici t) t :=
    fun t ht ↦ (hθ_deriv_at t ht).hasDerivWithinAt
  have hnull0 : nullSpace (Δ (x 0)) = ⊥ :=
    nullSpace_shootGapFullRankRegressor_eq_bot one_ne_zero 1 1 _
  have hsing : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      1 ≤ minNonzeroSingularValue (Δ (x t)) :=
    fun t _ _ ↦ le_minNonzeroSingularValue_shootGapFullRankRegressor zero_lt_one 1 1 (x t)
  have hθStar_box : ∀ i, θMin i ≤ θStar.ofLp i ∧ θStar.ofLp i ≤ θMax i :=
    fun i ↦ by fin_cases i <;> simp [θStar, θMin, θMax]
  have hθHat0_box : ∀ i, θMin i ≤ (θHat 0).ofLp i ∧ (θHat 0).ofLp i ≤ θMax i :=
    fun i ↦ by dsimp only [θHat]; rw [htan0]; fin_cases i <;> simp [θMin, θMax]
  obtain ⟨hΘ_bdd, hdiam_le⟩ := isBounded_and_paramSetDiam_box2 zero_le_one hBox
    (fun i ↦ by fin_cases i <;> simp [θMin, θMax])
  obtain ⟨Tc, hTc, hthm3⟩ := fxt_parameter_adaptation_global hΓ zero_lt_one zero_lt_one
    (by norm_num) zero_lt_one hv_eq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsing hθ_cont hθ_deriv
  have hcor1 : ∀ t ≥ 0, supNorm (rowProj (Δ (x t)) (paramError θStar (θHat t))) ≤
      cor1DiagEta hd 1 1 4 1 Θ t := fun t ht ↦ by
    rw [cor1DiagEta_def]
    exact supNorm_rowProj_paramError_le_cor1Eta hd zero_lt_one zero_lt_one (by norm_num)
      zero_lt_one hΘ_bdd hθStar_box hθHat0_box hv_eq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsing
      hθ_cont hθ_deriv t ht
  have hη_le : ∀ t ≥ 0, cor1DiagEta hd 1 1 4 1 Θ t ≤ √2 := fun t ht ↦
    (cor1DiagEta_ones2_le hd zero_lt_one zero_lt_one (by norm_num) zero_lt_one Θ ht).trans
      (by nlinarith [hdiam_le, Real.sqrt_pos.mpr zero_lt_two])
  have hη_sq_le : ∀ t ≥ 0, (cor1DiagEta hd 1 1 4 1 Θ t) ^ 2 ≤ 2 := fun t ht ↦ by
    have h1 := pow_le_pow_left₀ (by rw [cor1DiagEta_def]; exact cor1Eta_nonneg _ _ _ _ _ _)
      (hη_le t ht) 2
    rwa [Real.sq_sqrt zero_le_two] at h1
  have hh_z0 : h (!₂[0, -5]) = 28 := by simp [h, shootGapEllipseCBF]; norm_num
  have hbar_ge : ∀ t ≥ 0,
      26 ≤ shrunkenBarrier h (Matrix.diagonal d) (x t)
        (cor1DiagEta hd 1 1 4 1 Θ t • onesVec 2) := fun t ht ↦ by
    rw [shrunkenBarrier_diagonal_onesVec, diag_ones2_eq_one, inv_one, Matrix.trace_one,
      Fintype.card_fin]
    dsimp only [x]; rw [hh_z0]; linarith [hη_sq_le t ht]
  have hx0_safe : x 0 ∈ shrunkenSafeSet h (Matrix.diagonal d)
      (cor1DiagEta hd 1 1 4 1 Θ 0 • onesVec 2) := by
    have hb0 := hbar_ge 0 le_rfl; rw [shrunkenBarrier_def] at hb0
    rw [mem_shrunkenSafeSet_iff]; linarith
  let α : ℝ → ℝ := fun r ↦ 20 * r
  have hα : IsExtendedClassK α :=
    ⟨continuous_const.mul continuous_id, by simp [α], fun r₁ r₂ hr ↦ by dsimp [α]; linarith⟩
  have hsafe := adaptive_safety_raCBFBoxProjectedNu hd (differentiable_shootGapEllipseCBF _ _ _ _)
    hBox hα zero_lt_one zero_lt_one (by norm_num) zero_lt_one hθStar_box hθHat0_box hnull0
    hv_eq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsing hθ_cont hθ_deriv continuousOn_const hx_deriv
    hx0_safe fun t ht ↦ by
      dsimp only
      set η := cor1DiagEta hd 1 1 4 1 Θ
      set ηDot := cor1DiagEtaDot hd 1 1 4 1 Θ
      have htr : Matrix.trace (Matrix.diagonal d)⁻¹ = 2 := by
        rw [diag_ones2_eq_one, inv_one, Matrix.trace_one, Fintype.card_fin]; norm_num
      have hη_nn : 0 ≤ η t := by
        dsimp only [η]; rw [cor1DiagEta_def]; exact cor1Eta_nonneg _ _ _ _ _ _
      have hdot_np : ηDot t ≤ 0 := by
        dsimp only [ηDot]; rw [cor1DiagEtaDot_def]
        exact cor1EtaDot_nonpos hΓ (fxtC1_pos zero_lt_one (fxtKV_pos hΓ zero_lt_one))
          (fxtC2_pos zero_lt_one (fxtKV_pos hΓ zero_lt_one)) (by norm_num) ht
      have hprod_np : Matrix.trace (Matrix.diagonal d)⁻¹ * η t * ηDot t ≤ 0 := by
        rw [htr]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hη_nn hdot_np]
      have hnu_ge : -40 ≤ raCBFBoxProjectedNu h Δ θMin θMax hBox (x t) (θHat t) (η t) := by
        rw [raCBFBoxProjectedNu_def, Fin.sum_univ_two]
        have hc0 : lieDerivCol h Δ (x t) 0 = 4 := by
          dsimp only [h]; rw [lieDerivCol_shootGapEllipseCBF]
          simp [x, Δ, shootGapFullRankRegressor_entry]; norm_num
        have hc1 : -40 ≤ lieDerivCol h Δ (x t) 1 ∧ lieDerivCol h Δ (x t) 1 ≤ 0 := by
          dsimp only [h, Δ, x]
          rw [lieDerivCol_shootGapEllipseCBF]
          simp [shootGapFullRankRegressor_entry]
          constructor <;> nlinarith [Real.cos_sq_le_one (2 * Real.pi * 5),
            sq_nonneg (Real.cos (2 * Real.pi * 5))]
        have hp0a := (Set.projIcc (θMin 0) (θMax 0) (hBox 0) ((θHat t).ofLp 0 - η t)).2
        have hp0b := (Set.projIcc (θMin 0) (θMax 0) (hBox 0) ((θHat t).ofLp 0 + η t)).2
        have hp1a := (Set.projIcc (θMin 1) (θMax 1) (hBox 1) ((θHat t).ofLp 1 - η t)).2
        have hp1b := (Set.projIcc (θMin 1) (θMax 1) (hBox 1) ((θHat t).ofLp 1 + η t)).2
        have hm00 : θMin 0 = 0 := rfl
        have hm10 : θMin 1 = 0 := rfl
        have hM11 : θMax 1 = 1 := rfl
        have hm0 : 0 ≤ min (lieDerivCol h Δ (x t) 0 *
              (Set.projIcc (θMin 0) (θMax 0) (hBox 0) ((θHat t).ofLp 0 - η t) : ℝ))
            (lieDerivCol h Δ (x t) 0 *
              (Set.projIcc (θMin 0) (θMax 0) (hBox 0) ((θHat t).ofLp 0 + η t) : ℝ)) := by
          rw [hc0]; exact le_min (by nlinarith [hp0a.1, hm00]) (by nlinarith [hp0b.1, hm00])
        have hm1 : -40 ≤ min (lieDerivCol h Δ (x t) 1 *
              (Set.projIcc (θMin 1) (θMax 1) (hBox 1) ((θHat t).ofLp 1 - η t) : ℝ))
            (lieDerivCol h Δ (x t) 1 *
              (Set.projIcc (θMin 1) (θMax 1) (hBox 1) ((θHat t).ofLp 1 + η t) : ℝ)) :=
          le_min (by nlinarith [hc1.1, hc1.2, hp1a.1, hp1a.2, hm10, hM11])
            (by nlinarith [hc1.1, hc1.2, hp1b.1, hp1b.2, hm10, hM11])
        linarith
      have hlg : lieDeriv h shootGapDrift (x t) +
          lieDerivMat h shootGapControlMat (x t) (u t) = -4 := by
        dsimp only [h]; rw [lieDeriv_shootGapEllipseCBF, lieDerivMat_shootGapEllipseCBF]
        simp [x, u]; norm_num
      rw [raCBFMargin_def, hlg]
      have hb26 := hbar_ge t ht
      dsimp only [α]
      linarith
  refine ⟨hne0, hreg_ass, ⟨Tc, by rwa [fxtDiagTimeBound_def], fun t ht ↦
    ⟨(hthm3 t ht).2.2.2.2 Θ (Or.inl ⟨hnull0, hθStar_box⟩), (hthm3 t ht).2.2.2.1⟩⟩,
    hcor1, hsafe⟩

/-- **Section 5.1 Rank-Deficient Intended-Domain Joint Instantiation**:
On the 2D single-integrator system (`shootGapDrift`, `shootGapControlMat`) with rank-deficient
regressor $\Delta_D = \mathrm{shootGapRankDefRegressor}\;(2/5)$ ($\det \Delta_D \equiv 0$),
elliptic obstacle barrier $h = \mathrm{shootGapEllipseCBF}\;(-2)\;0\;1\;1$, parameter box
$\Theta = [-2, 2]^2$, $\theta^* = 0 \in \Theta$, non-stationary adaptation trajectory
$\hat{\theta}(t)$ with nonzero unidentifiable nullspace component
$P_{\mathcal{N}(\Delta_D)}\tilde{\theta}(t) = -[2/5, -1/5]^\top \ne 0$, and state
$x(t) \equiv [1, -5]^\top$, all hypotheses and conclusions of `Theorem 2`, `Corollary 1`, and
`Theorem 4` (`adaptive_safety_raCBFUnprojectedNu`) hold jointly. -/
theorem shootGap_rankDef_joint_safety_and_adaptation :
    let d : Fin 2 → ℝ := ![1, 1]
    let hd : ∀ i, 0 < d i := fun i ↦ by fin_cases i <;> simp [d]
    let Δ := shootGapRankDefRegressor (2 / 5)
    let h := shootGapEllipseCBF (-2) 0 1 1
    let Θ : Set (Euc 2) := {θ | ∀ i, -2 ≤ θ.ofLp i ∧ θ.ofLp i ≤ 2}
    let θStar : Euc 2 := 0
    let x : ℝ → Euc 2 := fun _ ↦ !₂[1, -5]
    let u : ℝ → Euc 2 := fun _ ↦ 0
    let w₀ : Euc 2 := (1 / 5 : ℝ) • shootGapNullVec
    let θHat : ℝ → Euc 2 :=
      fun t ↦ w₀ - ((1 / √5) * tanSqDecay (Real.pi / 4) (1 / 2) t) • shootGapRowVec
    let v : ℝ → Euc 2 := rateMeasurementVec shootGapDrift shootGapControlMat Δ x (fun _ ↦ 0) u θHat
    (∀ t ≥ 0, (Δ (x t)).det = 0) ∧
    nullProj (Δ (x 0)) (paramError θStar (θHat 0)) ≠ 0 ∧
    IsRankRelaxedRegression Δ x (fun t ↦ Δ (x t)) v θStar θHat ∧
    (∃ Tc ∈ Icc 0 (fxtDiagTimeBound hd 1 1 4 1), ∀ t ≥ Tc,
      rowProj (Δ (x t)) (paramError θStar (θHat t)) = 0 ∧
      θHat t ∈ paramCoset Δ (x t) θStar) ∧
    (∀ t ≥ 0, supNorm (rowProj (Δ (x t)) (paramError θStar (θHat t))) ≤
      cor1DiagEta hd 1 1 4 1 Θ t) ∧
    (∀ t ≥ 0, x t ∈ shrunkenSafeSet h (Matrix.diagonal d)
      (cor1DiagEta hd 1 1 4 1 Θ t • onesVec 2)) ∧
    (∀ t ≥ 0, x t ∈ safeSet h) ∧
    (∀ t ≥ fxtDiagTimeBound hd 1 1 4 1,
      shrunkenSafeSet h (Matrix.diagonal d) (cor1DiagEta hd 1 1 4 1 Θ t • onesVec 2) =
        safeSet h) := by
  intro d hd Δ h Θ θStar x u w₀ θHat v
  let _ := Matrix.normedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin 2) (n := Fin 2) (α := ℝ)
  let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
  have htan0 : tanSqDecay (Real.pi / 4) (1 / 2) 0 = 1 := by
    rw [tanSqDecay_def, mul_zero, sub_zero, max_eq_left (by linarith [Real.pi_pos]),
      Real.tan_pi_div_four, one_pow]
  have hs5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_gt2 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hw₀_mem : w₀ ∈ nullSpace (Δ (!₂[1, -5])) :=
    Submodule.smul_mem _ _ (mem_nullSpace_shootGapRankDefRegressor (2 / 5) _)
  have hrow_mem : shootGapRowVec ∈ rowSpace (Δ (!₂[1, -5])) := by
    rw [rowSpace_shootGapRankDefRegressor_eq_span (by norm_num) (by simp)]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hnull_ne : nullProj (Δ (x 0)) (paramError θStar (θHat 0)) ≠ 0 := by
    have herr0 : paramError θStar (θHat 0) = -w₀ + (1 / √5) • shootGapRowVec := by
      dsimp only [θHat, θStar]; rw [paramError_def, htan0, mul_one]; abel
    rw [herr0, map_add, map_neg]
    have hp1 : nullProj (Δ (x 0)) w₀ = w₀ := by
      change (nullSpace (Δ (!₂[1, -5]))).starProjection w₀ = w₀
      exact Submodule.starProjection_eq_self_iff.mpr hw₀_mem
    have hp2 : nullProj (Δ (x 0)) ((1 / √5) • shootGapRowVec) = 0 := by
      rw [map_smul, show nullProj (Δ (x 0)) shootGapRowVec = 0 from ?_, smul_zero]
      have hadd := rowProj_add_nullProj (Δ (!₂[1, -5])) shootGapRowVec
      have hrp : rowProj (Δ (!₂[1, -5])) shootGapRowVec = shootGapRowVec :=
        Submodule.starProjection_eq_self_iff.mpr hrow_mem
      rw [hrp] at hadd
      calc nullProj (Δ (x 0)) shootGapRowVec
          = (shootGapRowVec + nullProj (Δ (!₂[1, -5])) shootGapRowVec) - shootGapRowVec := by
            dsimp only [x]; abel
        _ = shootGapRowVec - shootGapRowVec := by rw [hadd]
        _ = 0 := sub_self _
    rw [hp1, hp2, add_zero, neg_ne_zero]
    intro hw0_eq
    have hc := congrFun (congrArg WithLp.ofLp hw0_eq) 0
    simp [w₀, shootGapNullVec] at hc
  have hode : ∀ t ≥ 0, (0 : Euc 2) =
      uncertainField shootGapDrift shootGapControlMat Δ (u t) θStar (x t) := fun _ _ ↦ by
    simp [uncertainField_def, shootGapDrift_def, θStar, u]
  have hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x
      (uncertainField shootGapDrift shootGapControlMat Δ (u t) θStar (x t)) (Ici t) t :=
    fun t ht ↦ by rw [← hode t ht]; exact hasDerivWithinAt_const t (Ici t) _
  have hv_eq : ∀ t ≥ 0, (Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) = v t := fun t ht ↦
    rateMeasurementVec_eq_toEuclideanLin_paramError (θHat := θHat) (xDot := fun _ ↦ 0) (hode t ht)
  have htan_le1 : ∀ t ≥ 0, tanSqDecay (Real.pi / 4) (1 / 2) t ≤ 1 :=
    fun _ ht ↦ tanSqDecay_pi_div_four_le_one ht
  have hθHat_in_Θ : ∀ t ≥ 0, θHat t ∈ Θ := fun t ht i ↦ by
    have hle := htan_le1 t ht
    have hnn : 0 ≤ tanSqDecay (Real.pi / 4) (1 / 2) t := sq_nonneg _
    have hinv_lt : 1 / √5 < (1 / 2 : ℝ) :=
      (div_lt_div_iff₀ hs5_pos zero_lt_two).mpr (by linarith)
    have hinv_nn : (0 : ℝ) ≤ 1 / √5 := by positivity
    fin_cases i <;>
      simp only [θHat, w₀, shootGapNullVec_ofLp_zero, shootGapNullVec_ofLp_one,
        shootGapRowVec_ofLp_zero, shootGapRowVec_ofLp_one, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      constructor <;> nlinarith
  obtain ⟨hΘ_bdd, hdiam_le⟩ := isBounded_and_paramSetDiam_box2 (D := 4) (by norm_num)
    (θMin := ![-2, -2]) (θMax := ![2, 2]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
  have hΘ_eq :
      {θ : Euc 2 | ∀ i, (![-2, -2] : Fin 2 → ℝ) i ≤ θ.ofLp i ∧
        θ.ofLp i ≤ (![2, 2] : Fin 2 → ℝ) i} = Θ := by
    ext θ; constructor <;> intro hθ i <;> have hi := hθ i <;> fin_cases i <;> simpa using hi
  rw [hΘ_eq] at hΘ_bdd hdiam_le
  have hreg_ass : IsRankRelaxedRegression Δ x (fun t ↦ Δ (x t)) v θStar θHat :=
    isRankRelaxedRegression_rateMeasurements continuous_const continuous_const
      (continuous_shootGapRankDefRegressor (2 / 5)) (xDot := fun _ ↦ 0) hode
      (fun _ ↦ (Set.finite_singleton (0 : Euc 2)).isBounded.subset
        (by rintro _ ⟨_, _, rfl⟩; rfl))
      (fun _ ↦ (Set.finite_singleton (0 : Euc 2)).isBounded.subset (by rintro _ ⟨_, _, rfl⟩; rfl))
      (fun _ ↦ hΘ_bdd.subset (by rintro _ ⟨t, ht, rfl⟩; exact hθHat_in_Θ t ht))
  have hθ_deriv_at : ∀ t ≥ 0, HasDerivAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) 1 1 4 (Δ (x t)) (v t)) t := fun t ht ↦ by
    have hMe : ‖(Δ (!₂[1, -5])).toEuclideanLin shootGapRowVec‖ = √5 := by
      rw [norm_sq_shootGapRankDefRegressor_rowVec]
      have hrow_n : ‖shootGapRowVec‖ = √5 := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, shootGapRowVec]; norm_num
      rw [hrow_n]; simp; norm_num
    have hmode := hasDerivAt_fxt_const_mode (Matrix.diagonal d) (Δ (!₂[1, -5])) θStar w₀
      shootGapRowVec (a := 1) (b := 1) (s := √5) (κ := 1) (c := 1 / √5)
      (a₀ := Real.pi / 4) (r := 1 / 2) hs5_pos (by positivity) (by norm_num)
      (by linarith [Real.pi_pos]) (mem_nullSpace_iff.mp hw₀_mem) hMe
      (by rw [diag_ones2_eq_one]
          apply WithLp.ofLp_injective 2; ext i
          fin_cases i <;>
            simp [Δ, shootGapRankDefRegressor, shootGapRowVec, Matrix.toLpLin_apply,
              Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num)
      (by rw [div_mul_cancel₀ 1 hs5_pos.ne', Real.sqrt_one]; ring)
      (by rw [div_mul_cancel₀ 1 hs5_pos.ne', Real.sqrt_one]; ring) ht
    have hfn : θHat = fun τ ↦ θStar + w₀ -
        ((1 / √5) * tanSqDecay (Real.pi / 4) (1 / 2) τ) • shootGapRowVec := by
      ext τ i; simp [θHat, θStar]
    dsimp only at hmode
    rw [← hv_eq t ht]; dsimp only [x]
    rwa [← hfn, ← congrFun hfn t] at hmode
  have hθ_cont : ContinuousOn θHat (Ici 0) :=
    fun t ht ↦ (hθ_deriv_at t ht).continuousAt.continuousWithinAt
  have hθ_deriv : ∀ t ≥ 0, HasDerivWithinAt θHat
      (fxtUpdateLaw (Matrix.diagonal d) 1 1 4 (Δ (x t)) (v t)) (Ici t) t :=
    fun t ht ↦ (hθ_deriv_at t ht).hasDerivWithinAt
  have hsing : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError θStar (θHat t)) ≠ 0 →
      1 ≤ minNonzeroSingularValue (Δ (x t)) := fun t _ _ ↦ by
    rw [minNonzeroSingularValue_shootGapRankDefRegressor (by norm_num) (by simp [x])]
    simp [x]; norm_num
  have hθStar_in_Θ : θStar ∈ Θ := fun i ↦ by fin_cases i <;> simp [θStar]
  have hθHat0_in_Θ : θHat 0 ∈ Θ := hθHat_in_Θ 0 le_rfl
  obtain ⟨Tc, hTc, hthm3⟩ := fxt_parameter_adaptation_global hΓ zero_lt_one zero_lt_one
    (by norm_num) zero_lt_one hv_eq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsing hθ_cont hθ_deriv
  have hcor1 : ∀ t ≥ 0, supNorm (rowProj (Δ (x t)) (paramError θStar (θHat t))) ≤
      cor1DiagEta hd 1 1 4 1 Θ t := fun t ht ↦ by
    rw [cor1DiagEta_def]
    exact supNorm_rowProj_paramError_le_cor1Eta hd zero_lt_one zero_lt_one (by norm_num)
      zero_lt_one hΘ_bdd hθStar_in_Θ hθHat0_in_Θ hv_eq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsing
      hθ_cont hθ_deriv t ht
  have hη_le : ∀ t ≥ 0, cor1DiagEta hd 1 1 4 1 Θ t ≤ 4 * √2 := fun t ht ↦
    (cor1DiagEta_ones2_le hd zero_lt_one zero_lt_one (μ := 4) (by norm_num) zero_lt_one Θ ht).trans
      (by nlinarith [hdiam_le, Real.sqrt_pos.mpr zero_lt_two])
  have hη_sq_le : ∀ t ≥ 0, (cor1DiagEta hd 1 1 4 1 Θ t) ^ 2 ≤ 32 := fun t ht ↦ by
    have h1 := pow_le_pow_left₀ (by rw [cor1DiagEta_def]; exact cor1Eta_nonneg _ _ _ _ _ _)
      (hη_le t ht) 2
    rw [mul_pow, Real.sq_sqrt zero_le_two] at h1; linarith
  have hh_z1 : h (!₂[1, -5]) = 33 := by simp [h, shootGapEllipseCBF]; norm_num
  have hbar_ge : ∀ t ≥ 0,
      1 ≤ shrunkenBarrier h (Matrix.diagonal d) (x t)
        (cor1DiagEta hd 1 1 4 1 Θ t • onesVec 2) := fun t ht ↦ by
    rw [shrunkenBarrier_diagonal_onesVec, diag_ones2_eq_one, inv_one, Matrix.trace_one,
      Fintype.card_fin]
    dsimp only [x]; rw [hh_z1]; linarith [hη_sq_le t ht]
  have hx0_safe : x 0 ∈ shrunkenSafeSet h (Matrix.diagonal d)
      (cor1DiagEta hd 1 1 4 1 Θ 0 • onesVec 2) := by
    have hb0 := hbar_ge 0 le_rfl; rw [shrunkenBarrier_def] at hb0
    rw [mem_shrunkenSafeSet_iff]; linarith
  let α : ℝ → ℝ := fun r ↦ 500 * r
  have hα : IsExtendedClassK α :=
    ⟨continuous_const.mul continuous_id, by simp [α], fun r₁ r₂ hr ↦ by dsimp [α]; linarith⟩
  have hsafe := adaptive_safety_raCBFUnprojectedNu hd (differentiable_shootGapEllipseCBF _ _ _ _)
    hα zero_lt_one zero_lt_one (by norm_num) zero_lt_one hΘ_bdd hθStar_in_Θ hθHat0_in_Θ
    hv_eq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsing hθ_cont hθ_deriv continuousOn_const hx_deriv
    hx0_safe fun t ht ↦ by
      dsimp only
      set η := cor1DiagEta hd 1 1 4 1 Θ
      set ηDot := cor1DiagEtaDot hd 1 1 4 1 Θ
      have htr : Matrix.trace (Matrix.diagonal d)⁻¹ = 2 := by
        rw [diag_ones2_eq_one, inv_one, Matrix.trace_one, Fintype.card_fin]; norm_num
      have hη_nn : 0 ≤ η t := by
        dsimp only [η]; rw [cor1DiagEta_def]; exact cor1Eta_nonneg _ _ _ _ _ _
      have hdot_np : ηDot t ≤ 0 := by
        dsimp only [ηDot]; rw [cor1DiagEtaDot_def]
        exact cor1EtaDot_nonpos hΓ (fxtC1_pos zero_lt_one (fxtKV_pos hΓ zero_lt_one))
          (fxtC2_pos zero_lt_one (fxtKV_pos hΓ zero_lt_one)) (by norm_num) ht
      have hprod_np : Matrix.trace (Matrix.diagonal d)⁻¹ * η t * ηDot t ≤ 0 := by
        rw [htr]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hη_nn hdot_np]
      have hθ_norm : ‖θHat t‖ ≤ 4 := by
        have htΘ := hθHat_in_Θ t ht
        rw [EuclideanSpace.norm_eq]
        have h0 : (θHat t).ofLp 0 ^ 2 ≤ 4 := by nlinarith [(htΘ 0).1, (htΘ 0).2]
        have h1 : (θHat t).ofLp 1 ^ 2 ≤ 4 := by nlinarith [(htΘ 1).1, (htΘ 1).2]
        have hsum : ∑ i : Fin 2, ‖(θHat t).ofLp i‖ ^ 2 ≤ 16 := by
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; linarith
        exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)])
      have hproj_abs : ∀ i : Fin 2, |(rowProj (Δ (x t)) (θHat t)).ofLp i| ≤ 4 := fun i ↦ by
        have hp : ‖rowProj (Δ (x t)) (θHat t)‖ ≤ ‖θHat t‖ :=
          (rowSpace (Δ (x t))).norm_starProjection_apply_le (θHat t)
        exact (PiLp.norm_apply_le _ i).trans (hp.trans hθ_norm)
      have hc0 : lieDerivCol h Δ (x t) 0 = -2 / 5 := by
        dsimp only [h]; rw [lieDerivCol_shootGapEllipseCBF]; simp [x, Δ]; ring
      have hc1 : lieDerivCol h Δ (x t) 1 = -4 / 5 := by
        dsimp only [h]; rw [lieDerivCol_shootGapEllipseCBF]; simp [x, Δ]; ring
      have hη_lt6 : η t ≤ 6 := (hη_le t ht).trans (by
        have hs2 : √2 ≤ (3 / 2 : ℝ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith)
      have hnu_ge : -12 ≤ raCBFUnprojectedNu h Δ (x t) (θHat t) (η t) := by
        rw [raCBFUnprojectedNu_def, Fin.sum_univ_two, hc0, hc1]
        have ha0 := abs_le.mp (hproj_abs 0)
        have ha1 := abs_le.mp (hproj_abs 1)
        rw [show |(-2 / 5 : ℝ)| = 2 / 5 by norm_num, show |(-4 / 5 : ℝ)| = 4 / 5 by norm_num]
        nlinarith
      have hlg : lieDeriv h shootGapDrift (x t) +
          lieDerivMat h shootGapControlMat (x t) (u t) = 0 := by
        dsimp only [h]; rw [lieDeriv_shootGapEllipseCBF, lieDerivMat_shootGapEllipseCBF]
        simp [x, u]
      rw [raCBFMargin_def, hlg]
      have hb1 := hbar_ge t ht
      dsimp only [α]
      linarith
  refine ⟨fun t _ ↦ det_shootGapRankDefRegressor (2 / 5) (x t), hnull_ne, hreg_ass,
    ⟨Tc, by rwa [fxtDiagTimeBound_def], fun t ht ↦ ⟨(hthm3 t ht).1, (hthm3 t ht).2.2.1⟩⟩,
    hcor1, hsafe⟩

end ShootTheGap

end Papers.arxiv_2204_10453
