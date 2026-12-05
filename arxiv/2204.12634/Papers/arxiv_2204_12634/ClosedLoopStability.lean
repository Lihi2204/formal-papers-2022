module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Fisher, Anuradha M. Annaswamy,
   "Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners",
   arXiv:2204.12634, https://arxiv.org/abs/2204.12634. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12634.ErrorModels
public import PaperLib.Analysis.Matrix.HermitianInverse

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Closed-Loop Boundedness and Asymptotic Tracking Engine (`arXiv:2204.12634`)

Formalization of the shared discrete Lyapunov boundedness and state-error convergence analysis
from Appendix B (`b_appendix.tex`) and Appendix D (`d_appendix.tex`) of Fisher and Annaswamy,
*Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners*
(`arXiv:2204.12634`).

## Main declarations

- `lyapStateV`: quadratic state Lyapunov function `V_k^x = x_{pk}ᵀ P x_{pk}`.
- `d1Fn`, `d2Fn`: explicit threshold functions `d₁` and `d₂` from `eqn:d_1` and `eqn:d_2`.
- `lyapStateV_step_eq`, `lyapStateV_step_le`, `lyapStateV_quadratic_threshold`: exact one-step
  Lyapunov increment (`eqn:V_x_increment`) and quadratic outer-shell decrease
  (`eqn:x_mag_quadratic`, `b_appendix.tex:68-120`).
- `bounded_xp_of_normalized_predictionError_tendsto_zero`: repaired boundedness of `x_{pk}`
  (and hence `‖ε_{k+1}‖ → 0`) from `‖ε_{k+1}‖² / max μ (C ‖x_{pk}‖²) → 0` without relying
  on the incomplete sequence dichotomy in `b_appendix.tex:65`.
- `tendsto_norm_stateError_of_predictionError_tendsto_zero`,
  `closedLoop_bounded_and_tendsto_zero`: convergence `‖e_k‖ → 0` from
  `e_{k+1} = A_m e_k + B ε_{k+1}`.
- `b_appendix_disjunction_counterexample`: counterexample showing why the prose sequence
  dichotomy at `b_appendix.tex:65` and `d_appendix.tex:27` does not hold in general.
- `concretePlant_assumptions_witness`: non-vacuity witness satisfying all plant, matching, and
  reference-boundedness assumptions on a nonlinear 2-state controllable system.

## Source correspondence

- `b_appendix.tex:65`, `d_appendix.tex:27`: repaired in
  `bounded_xp_of_normalized_predictionError_tendsto_zero`; counterexample in
  `b_appendix_disjunction_counterexample`
- `eqn:V_x_increment` (`b_appendix.tex:68-85`): `lyapStateV_step_eq`, `lyapStateV_step_le`
- `eqn:x_mag_quadratic`, `eqn:d_1`, `eqn:d_2` (`b_appendix.tex:86-120`): `d1Fn`, `d2Fn`,
  `lyapStateV_quadratic_threshold`
- `b_appendix.tex:122`: `tendsto_norm_stateError_of_predictionError_tendsto_zero`,
  `closedLoop_bounded_and_tendsto_zero`

## Formalization Notes

- `b_appendix.tex:65` and `d_appendix.tex:27` claim that
  `‖ε_{k+1}‖² / max {μ, C ‖x_{pk}‖²} → 0` implies either `‖ε_k‖ → 0` or
  `‖ε_{k+1}‖ / ‖x_{pk}‖ → 0`. This sequence dichotomy fails along alternating subsequences
  (`b_appendix_disjunction_counterexample`). The theorems themselves (`thm:gd_error_bounded`,
  `thm:ht_error_bounded`) remain true and are proved directly in
  `bounded_xp_of_normalized_predictionError_tendsto_zero` via a uniform `δ`-bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_12634

open Filter Matrix Topology

section StateLyapunov

/-- State quadratic Lyapunov function `V^x(x) = xᵀ P x` (`b_appendix.tex:67`). -/
def lyapStateV {n : Type*} [Fintype n] (P : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)

/-- Definitional unfolding of `lyapStateV`. -/
theorem lyapStateV_def {n : Type*} [Fintype n] (P : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    lyapStateV P x = x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := (rfl)

/-- Nonnegativity of `lyapStateV` when `P` is positive definite. -/
theorem lyapStateV_nonneg {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ n) : 0 ≤ lyapStateV P x :=
  hP.posSemidef.dotProduct_mulVec_nonneg x.ofLp

/-- Coefficient `d₁(qMin, a₁, a₂, rRatio) = qMin - 2 a₁ rRatio - 2 a₂ rRatio²`
(`eqn:d_1`, `b_appendix.tex:103-106`). -/
def d1Fn (qMin a1 a2 ratio : ℝ) : ℝ :=
  qMin - 2 * a1 * ratio - 2 * a2 * ratio ^ 2

/-- Definitional unfolding of `d1Fn`. -/
theorem d1Fn_def (qMin a1 a2 ratio : ℝ) :
    d1Fn qMin a1 a2 ratio = qMin - 2 * a1 * ratio - 2 * a2 * ratio ^ 2 := (rfl)

/-- Threshold radius `d₂(a₁, a₂, rmax, c₂)` (`eqn:d_2`, `b_appendix.tex:110-114`). -/
def d2Fn (a1 a2 rmax c2 : ℝ) : ℝ :=
  (Real.sqrt (a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) + c2 / (2 * a2 * rmax ^ 2)) -
    a1 / (2 * a2 * rmax))⁻¹

/-- Definitional unfolding of `d2Fn`. -/
theorem d2Fn_def (a1 a2 rmax c2 : ℝ) :
    d2Fn a1 a2 rmax c2 =
      (Real.sqrt (a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) + c2 / (2 * a2 * rmax ^ 2)) -
        a1 / (2 * a2 * rmax))⁻¹ := (rfl)

private lemma mulVec_dotProduct_eq {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) (x : b → ℝ) (y : a → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotProduct_symm_mulVec_comm {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.IsSymm) (u v : n → ℝ) : u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  rw [dotProduct_comm, mulVec_dotProduct_eq P v u, hP.eq, dotProduct_comm]

/-- Exact one-step expansion of `V_{k+1}^x - V_k^x` (`b_appendix.tex:68-71`). -/
theorem lyapStateV_step_eq {n m : Type*} [Fintype n] [Fintype m]
    {Am P Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hP : P.IsSymm) (hLyap : Amᵀ * P * Am - P = -Q)
    (x xNext : EuclideanSpace ℝ n) (r eps : EuclideanSpace ℝ m)
    (hx : xNext = WithLp.toLp 2 (Am *ᵥ x.ofLp + B *ᵥ (r.ofLp + eps.ofLp))) :
    lyapStateV P xNext - lyapStateV P x =
      -(x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) +
        r.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ r.ofLp) +
        eps.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ eps.ofLp) +
        2 * (x.ofLp ⬝ᵥ ((Amᵀ * P * B) *ᵥ r.ofLp)) +
        2 * (x.ofLp ⬝ᵥ ((Amᵀ * P * B) *ᵥ eps.ofLp)) +
        2 * (r.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ eps.ofLp)) := by
  rw [lyapStateV_def, lyapStateV_def, hx]
  have hof : (WithLp.toLp 2 (Am *ᵥ x.ofLp + B *ᵥ (r.ofLp + eps.ofLp))).ofLp =
      Am *ᵥ x.ofLp + (B *ᵥ r.ofLp + B *ᵥ eps.ofLp) := by
    rw [WithLp.ofLp_toLp, Matrix.mulVec_add]
  rw [hof]
  set u := Am *ᵥ x.ofLp
  set v := B *ᵥ r.ofLp
  set w := B *ᵥ eps.ofLp
  have hcross1 : v ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ v) := dotProduct_symm_mulVec_comm hP v u
  have hcross2 : w ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ w) := dotProduct_symm_mulVec_comm hP w u
  have hcross3 : w ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ w) := dotProduct_symm_mulVec_comm hP w v
  have hexp : (u + (v + w)) ⬝ᵥ (P *ᵥ (u + (v + w))) - x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) =
      (u ⬝ᵥ (P *ᵥ u) - x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)) + v ⬝ᵥ (P *ᵥ v) + w ⬝ᵥ (P *ᵥ w) +
        2 * (u ⬝ᵥ (P *ᵥ v)) + 2 * (u ⬝ᵥ (P *ᵥ w)) + 2 * (v ⬝ᵥ (P *ᵥ w)) := by
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    linarith [hcross1, hcross2, hcross3]
  have hQ : u ⬝ᵥ (P *ᵥ u) - x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) = -(x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by
    have h1 : u ⬝ᵥ (P *ᵥ u) = x.ofLp ⬝ᵥ ((Amᵀ * P * Am) *ᵥ x.ofLp) := by
      dsimp only [u]
      rw [mulVec_dotProduct_eq Am, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [h1, ← dotProduct_sub, ← Matrix.sub_mulVec, hLyap, Matrix.neg_mulVec, dotProduct_neg]
  have hr : v ⬝ᵥ (P *ᵥ v) = r.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ r.ofLp) := by
    dsimp only [v]
    rw [mulVec_dotProduct_eq B, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have heps : w ⬝ᵥ (P *ᵥ w) = eps.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ eps.ofLp) := by
    dsimp only [w]
    rw [mulVec_dotProduct_eq B, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hxr : u ⬝ᵥ (P *ᵥ v) = x.ofLp ⬝ᵥ ((Amᵀ * P * B) *ᵥ r.ofLp) := by
    dsimp only [u, v]
    rw [mulVec_dotProduct_eq Am, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hxe : u ⬝ᵥ (P *ᵥ w) = x.ofLp ⬝ᵥ ((Amᵀ * P * B) *ᵥ eps.ofLp) := by
    dsimp only [u, w]
    rw [mulVec_dotProduct_eq Am, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hre : v ⬝ᵥ (P *ᵥ w) = r.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ eps.ofLp) := by
    dsimp only [v, w]
    rw [mulVec_dotProduct_eq B, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hexp, hQ, hr, heps, hxr, hxe, hre]

section L2Bounds

open scoped Matrix.Norms.L2Operator

private lemma inner_toLp_mulVec_eq {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix a b ℝ) (u : EuclideanSpace ℝ a) (v : EuclideanSpace ℝ b) :
    u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = @inner ℝ (EuclideanSpace ℝ a) _ u (M.toEuclideanLin v) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change u.ofLp i * (M *ᵥ v.ofLp) i = (M *ᵥ v.ofLp) i * u.ofLp i
  ring

/-- L2 operator-norm bound on bilinear forms `|uᵀ M v| ≤ ‖M‖₂ ‖u‖ ‖v‖`. -/
theorem abs_dotProduct_mulVec_le_l2_opNorm {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix a b ℝ) (u : EuclideanSpace ℝ a) (v : EuclideanSpace ℝ b) :
    |u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ ‖M‖ * ‖u‖ * ‖v‖ := by
  rw [inner_toLp_mulVec_eq]
  have hcs := abs_real_inner_le_norm u (M.toEuclideanLin v)
  have hop : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm v
  calc |@inner ℝ (EuclideanSpace ℝ a) _ u (M.toEuclideanLin v)|
      ≤ ‖u‖ * ‖M.toEuclideanLin v‖ := hcs
    _ ≤ ‖u‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg u)
    _ = ‖M‖ * ‖u‖ * ‖v‖ := by ring

private lemma norm_sq_eq_dotProduct {a : Type*} [Fintype a] (x : EuclideanSpace ℝ a) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- Lower eigenvalue bound for `lyapStateV`: `λ_min(P) ‖x‖² ≤ V^x(x)`. -/
theorem minEigenvalue_mul_norm_sq_le_lyapStateV {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ n) :
    (Matrix.isHermitian_iff_isSymm.mpr hP).minEigenvalue * ‖x‖ ^ 2 ≤ lyapStateV P x := by
  rw [lyapStateV_def, norm_sq_eq_dotProduct]
  exact (Matrix.isHermitian_iff_isSymm.mpr hP).minEigenvalue_mul_dotProduct_le x.ofLp

/-- Upper eigenvalue bound for `lyapStateV`: `V^x(x) ≤ λ_max(P) ‖x‖²`. -/
theorem lyapStateV_le_maxEigenvalue_mul_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {P : Matrix n n ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ n) :
    lyapStateV P x ≤ (Matrix.isHermitian_iff_isSymm.mpr hP).maxEigenvalue * ‖x‖ ^ 2 := by
  rw [lyapStateV_def, norm_sq_eq_dotProduct]
  exact (Matrix.isHermitian_iff_isSymm.mpr hP).dotProduct_le_maxEigenvalue_mul x.ofLp

/-- One-step inequality for `V_k^x` (`eqn:V_x_increment`, `b_appendix.tex:73-85`). -/
theorem lyapStateV_step_le {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m]
    {Am P Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hLyap : Amᵀ * P * Am - P = -Q)
    (x xNext : EuclideanSpace ℝ n) (r eps : EuclideanSpace ℝ m) {rmax : ℝ} (hr : ‖r‖ ≤ rmax)
    (hx : xNext = WithLp.toLp 2 (Am *ᵥ x.ofLp + B *ᵥ (r.ofLp + eps.ofLp))) :
    lyapStateV P xNext - lyapStateV P x ≤
      -hQ.isHermitian.minEigenvalue * ‖x‖ ^ 2 +
        2 * ‖Amᵀ * P * B‖ * ‖x‖ * (rmax + ‖eps‖) +
        ‖Bᵀ * P * B‖ * (rmax + ‖eps‖) ^ 2 := by
  have heq := lyapStateV_step_eq hP.isHermitian.isSymm hLyap x xNext r eps hx
  have hQlow : hQ.isHermitian.minEigenvalue * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
    rw [norm_sq_eq_dotProduct]
    exact hQ.isHermitian.minEigenvalue_mul_dotProduct_le x.ofLp
  have hrr : r.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ r.ofLp) ≤ ‖Bᵀ * P * B‖ * rmax ^ 2 := by
    have h1 := (le_abs_self _).trans (abs_dotProduct_mulVec_le_l2_opNorm (Bᵀ * P * B) r r)
    have h2 : ‖r‖ * ‖r‖ ≤ rmax * rmax :=
      mul_le_mul hr hr (norm_nonneg r) ((norm_nonneg r).trans hr)
    calc r.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ r.ofLp)
        ≤ ‖Bᵀ * P * B‖ * (‖r‖ * ‖r‖) := by linarith
      _ ≤ ‖Bᵀ * P * B‖ * (rmax * rmax) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖Bᵀ * P * B‖ * rmax ^ 2 := by ring
  have hee : eps.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ eps.ofLp) ≤ ‖Bᵀ * P * B‖ * ‖eps‖ ^ 2 := by
    have h1 := (le_abs_self _).trans (abs_dotProduct_mulVec_le_l2_opNorm (Bᵀ * P * B) eps eps)
    linarith [show ‖Bᵀ * P * B‖ * ‖eps‖ * ‖eps‖ = ‖Bᵀ * P * B‖ * ‖eps‖ ^ 2 by ring]
  have hxr : x.ofLp ⬝ᵥ ((Amᵀ * P * B) *ᵥ r.ofLp) ≤ ‖Amᵀ * P * B‖ * ‖x‖ * rmax := by
    have h1 := (le_abs_self _).trans (abs_dotProduct_mulVec_le_l2_opNorm (Amᵀ * P * B) x r)
    calc x.ofLp ⬝ᵥ ((Amᵀ * P * B) *ᵥ r.ofLp)
        ≤ (‖Amᵀ * P * B‖ * ‖x‖) * ‖r‖ := h1
      _ ≤ (‖Amᵀ * P * B‖ * ‖x‖) * rmax :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg (norm_nonneg _) (norm_nonneg x))
      _ = ‖Amᵀ * P * B‖ * ‖x‖ * rmax := by ring
  have hxe : x.ofLp ⬝ᵥ ((Amᵀ * P * B) *ᵥ eps.ofLp) ≤ ‖Amᵀ * P * B‖ * ‖x‖ * ‖eps‖ :=
    (le_abs_self _).trans (abs_dotProduct_mulVec_le_l2_opNorm (Amᵀ * P * B) x eps)
  have hre : r.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ eps.ofLp) ≤ ‖Bᵀ * P * B‖ * rmax * ‖eps‖ := by
    have h1 := (le_abs_self _).trans (abs_dotProduct_mulVec_le_l2_opNorm (Bᵀ * P * B) r eps)
    calc r.ofLp ⬝ᵥ ((Bᵀ * P * B) *ᵥ eps.ofLp)
        ≤ ‖Bᵀ * P * B‖ * ‖r‖ * ‖eps‖ := h1
      _ ≤ ‖Bᵀ * P * B‖ * rmax * ‖eps‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) (norm_nonneg eps)
  linarith

/-- Quadratic outer-shell exponential contraction using `d₁` and `d₂`
(`eqn:x_mag_quadratic`, `b_appendix.tex:86-120`). -/
theorem lyapStateV_quadratic_threshold {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m]
    {Am P Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hLyap : Amᵀ * P * Am - P = -Q)
    (x xNext : EuclideanSpace ℝ n) (r eps : EuclideanSpace ℝ m) {rmax c1 c2 : ℝ}
    (hrmax : 0 < rmax) (ha2 : 0 < ‖Bᵀ * P * B‖) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hr : ‖r‖ ≤ rmax)
    (hx : xNext = WithLp.toLp 2 (Am *ᵥ x.ofLp + B *ᵥ (r.ofLp + eps.ofLp)))
    (hxnorm : d2Fn ‖Amᵀ * P * B‖ ‖Bᵀ * P * B‖ rmax c2 ≤ ‖x‖)
    (hd1 : c2 ≤ d1Fn hQ.isHermitian.minEigenvalue ‖Amᵀ * P * B‖ ‖Bᵀ * P * B‖ (‖eps‖ / ‖x‖) - c1) :
    lyapStateV P xNext - lyapStateV P x ≤
      -(c1 / hP.isHermitian.maxEigenvalue) * lyapStateV P x := by
  set a1 := ‖Amᵀ * P * B‖
  set a2 := ‖Bᵀ * P * B‖
  set qMin := hQ.isHermitian.minEigenvalue
  have ha1 : 0 ≤ a1 := norm_nonneg _
  have hinv_pos : 0 < Real.sqrt (a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) + c2 / (2 * a2 * rmax ^ 2)) -
      a1 / (2 * a2 * rmax) := by
    have hrad : a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) <
        a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) + c2 / (2 * a2 * rmax ^ 2) := by
      have hterm : 0 < c2 / (2 * a2 * rmax ^ 2) := by positivity
      linarith
    have hlt := Real.sqrt_lt_sqrt (by positivity) hrad
    have hsq : Real.sqrt (a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2)) = a1 / (2 * a2 * rmax) := by
      rw [show a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) = (a1 / (2 * a2 * rmax)) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    linarith
  have hd2_pos : 0 < d2Fn a1 a2 rmax c2 := by rw [d2Fn_def]; exact inv_pos.mpr hinv_pos
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hd2_pos hxnorm
  have hinv_x : ‖x‖⁻¹ ≤ Real.sqrt (a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) + c2 / (2 * a2 * rmax ^ 2)) -
      a1 / (2 * a2 * rmax) := by
    have h1 := (inv_le_inv₀ hx_pos hd2_pos).mpr hxnorm
    rwa [d2Fn_def, inv_inv] at h1
  have hquad_y : (‖x‖⁻¹ + a1 / (2 * a2 * rmax)) ^ 2 ≤
      a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) + c2 / (2 * a2 * rmax ^ 2) := by
    have hle : ‖x‖⁻¹ + a1 / (2 * a2 * rmax) ≤
        Real.sqrt (a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) + c2 / (2 * a2 * rmax ^ 2)) := by
      linarith
    have hnn : 0 ≤ ‖x‖⁻¹ + a1 / (2 * a2 * rmax) := by positivity
    have hsq := mul_self_le_mul_self hnn hle
    have hsq2 : Real.sqrt (a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) + c2 / (2 * a2 * rmax ^ 2)) *
        Real.sqrt (a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) + c2 / (2 * a2 * rmax ^ 2)) =
        a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) + c2 / (2 * a2 * rmax ^ 2) := by
      rw [← sq, Real.sq_sqrt (by positivity)]
    linarith [show (‖x‖⁻¹ + a1 / (2 * a2 * rmax)) * (‖x‖⁻¹ + a1 / (2 * a2 * rmax)) =
      (‖x‖⁻¹ + a1 / (2 * a2 * rmax)) ^ 2 by ring]
  have hc2_bound : 2 * a1 * rmax * ‖x‖⁻¹ + 2 * a2 * rmax ^ 2 * (‖x‖⁻¹) ^ 2 ≤ c2 := by
    have hclear : (‖x‖⁻¹ + a1 / (2 * a2 * rmax)) ^ 2 - a1 ^ 2 / (4 * a2 ^ 2 * rmax ^ 2) =
        (2 * a1 * rmax * ‖x‖⁻¹ + 2 * a2 * rmax ^ 2 * (‖x‖⁻¹) ^ 2) / (2 * a2 * rmax ^ 2) := by
      field_simp; ring
    have hdiv : (2 * a1 * rmax * ‖x‖⁻¹ + 2 * a2 * rmax ^ 2 * (‖x‖⁻¹) ^ 2) / (2 * a2 * rmax ^ 2) ≤
        c2 / (2 * a2 * rmax ^ 2) := by
      linarith
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * a2 * rmax ^ 2)).mp hdiv
  have hc1_bound : c1 ≤ qMin - 2 * a1 * (‖eps‖ / ‖x‖) - 2 * a2 * (‖eps‖ / ‖x‖) ^ 2 -
      2 * a1 * rmax * ‖x‖⁻¹ - 2 * a2 * rmax ^ 2 * (‖x‖⁻¹) ^ 2 := by
    rw [d1Fn_def] at hd1
    linarith
  have hmul : c1 * ‖x‖ ^ 2 ≤
      qMin * ‖x‖ ^ 2 - 2 * a1 * ‖x‖ * (rmax + ‖eps‖) -
        2 * a2 * (rmax ^ 2 + ‖eps‖ ^ 2) := by
    have hnorm_mul := mul_le_mul_of_nonneg_right hc1_bound (sq_nonneg ‖x‖)
    have hid : (qMin - 2 * a1 * (‖eps‖ / ‖x‖) - 2 * a2 * (‖eps‖ / ‖x‖) ^ 2 -
          2 * a1 * rmax * ‖x‖⁻¹ - 2 * a2 * rmax ^ 2 * (‖x‖⁻¹) ^ 2) * ‖x‖ ^ 2 =
        qMin * ‖x‖ ^ 2 - 2 * a1 * ‖x‖ * (rmax + ‖eps‖) -
          2 * a2 * (rmax ^ 2 + ‖eps‖ ^ 2) := by
      field_simp [hx_pos.ne']; ring
    linarith
  have hstep := lyapStateV_step_le hP hQ hLyap x xNext r eps hr hx
  have hsq2 : (rmax + ‖eps‖) ^ 2 ≤ 2 * (rmax ^ 2 + ‖eps‖ ^ 2) := by
    nlinarith [sq_nonneg (rmax - ‖eps‖)]
  have hstep2 : lyapStateV P xNext - lyapStateV P x ≤
      -(qMin * ‖x‖ ^ 2 - 2 * a1 * ‖x‖ * (rmax + ‖eps‖) - 2 * a2 * (rmax ^ 2 + ‖eps‖ ^ 2)) := by
    have hmul2 : a2 * (rmax + ‖eps‖) ^ 2 ≤ a2 * (2 * (rmax ^ 2 + ‖eps‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq2 ha2.le
    dsimp only [qMin, a1, a2] at hmul2 hstep ⊢
    linarith
  have hVx : lyapStateV P x ≤ hP.isHermitian.maxEigenvalue * ‖x‖ ^ 2 :=
    lyapStateV_le_maxEigenvalue_mul_norm_sq hP.isHermitian.isSymm x
  have hpMax : 0 < hP.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hP.minEigenvalue_pos hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hdiv : lyapStateV P x / hP.isHermitian.maxEigenvalue ≤ ‖x‖ ^ 2 :=
    (div_le_iff₀ hpMax).mpr (by linarith)
  have hfin : -(c1 * ‖x‖ ^ 2) ≤ -(c1 / hP.isHermitian.maxEigenvalue) * lyapStateV P x := by
    have hm := mul_le_mul_of_nonneg_left hdiv hc1.le
    linarith [show c1 * (lyapStateV P x / hP.isHermitian.maxEigenvalue) =
      (c1 / hP.isHermitian.maxEigenvalue) * lyapStateV P x by ring]
  linarith

end L2Bounds

end StateLyapunov

section ConvergenceEngine

open scoped Matrix.Norms.L2Operator

private lemma minEigenvalue_le_maxEigenvalue_of_stein {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {Am P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hLyap : Amᵀ * P * Am - P = -Q) :
    hQ.isHermitian.minEigenvalue ≤ hP.isHermitian.maxEigenvalue := by
  let x : n → ℝ := Pi.single (Classical.arbitrary n) (1 : ℝ)
  have hxx : x ⬝ᵥ x = 1 := by simp [x, dotProduct, Pi.single_apply]
  have h1 := hQ.isHermitian.minEigenvalue_mul_dotProduct_le x
  have h2 := hP.isHermitian.dotProduct_le_maxEigenvalue_mul x
  have hQleP : x ⬝ᵥ (Q *ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) := by
    have hnonneg : 0 ≤ (Am *ᵥ x) ⬝ᵥ (P *ᵥ (Am *ᵥ x)) :=
      hP.posSemidef.dotProduct_mulVec_nonneg _
    have hst : Matrix.steinLinearMap Am P = Q := by
      rw [Matrix.steinLinearMap_apply]
      calc P - Amᵀ * P * Am = -(Amᵀ * P * Am - P) := by abel
        _ = -(-Q) := by rw [hLyap]
        _ = Q := neg_neg Q
    have hstein := Matrix.dotProduct_steinLinearMap_mulVec Am P x
    rw [hst] at hstein
    linarith
  rw [hxx, mul_one] at h1 h2
  linarith

private lemma two_mul_le_quad {a x b : ℝ} (ha : 0 < a) :
    2 * b * x ≤ a * x ^ 2 + b ^ 2 / a := by
  have hsq : 0 ≤ (a * x - b) ^ 2 := sq_nonneg _
  have h1 : 2 * a * b * x ≤ a ^ 2 * x ^ 2 + b ^ 2 := by linarith
  have h2 : (2 * b * x) * a ≤ (a * x ^ 2 + b ^ 2 / a) * a := by
    have heq : (a * x ^ 2 + b ^ 2 / a) * a = a ^ 2 * x ^ 2 + b ^ 2 := by
      field_simp [ha.ne']
    linarith
  exact le_of_mul_le_mul_right h2 ha

private lemma geometric_bounded_of_step {V : ℕ → ℝ} {rho M₀ : ℝ} {K : ℕ}
    (hrho₀ : 0 ≤ rho) (hrho₁ : rho ≤ 1)
    (hstep : ∀ k ≥ K, V (k + 1) ≤ rho * V k + M₀) :
    ∀ k ≥ K, V k ≤ max (V K) (M₀ / (1 - rho)) ∨ rho = 1 := by
  by_cases h1 : rho = 1
  · intro k _; exact Or.inr h1
  · have hlt : rho < 1 := lt_of_le_of_ne hrho₁ h1
    have hpos : 0 < 1 - rho := sub_pos.mpr hlt
    intro k hk
    left
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simp
    | succ m ih =>
      have hk' : K ≤ K + m := Nat.le_add_right K m
      have hs := hstep (K + m) hk'
      have ihm := ih hk'
      set B := max (V K) (M₀ / (1 - rho))
      have hMB : M₀ ≤ (1 - rho) * B :=
        ((div_le_iff₀ hpos).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
      have hmul : rho * V (K + m) ≤ rho * B := mul_le_mul_of_nonneg_left ihm hrho₀
      have hsum : rho * V (K + m) + M₀ ≤ rho * B + (1 - rho) * B := by linarith
      rw [show K + (m + 1) = K + m + 1 by omega]
      linarith

private lemma tendsto_zero_of_contractive_step {W b : ℕ → ℝ} {rho : ℝ}
    (hW : ∀ k, 0 ≤ W k) (hrho₀ : 0 ≤ rho) (hrho₁ : rho < 1)
    (hstep : ∀ k, W (k + 1) ≤ rho * W k + b k) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto W atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1m : 0 < 1 - rho := sub_pos.mpr hrho₁
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hb ((1 - rho) * ε / 2) (by positivity)
  have hbd : ∀ m : ℕ, W (K₁ + m) ≤ rho ^ m * W K₁ + ε / 2 := by
    intro m
    induction m with
    | zero => simp; linarith [hε]
    | succ m ih =>
      have hbm : b (K₁ + m) ≤ (1 - rho) * ε / 2 := by
        have := hK₁ (K₁ + m) (Nat.le_add_right K₁ m)
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans this.le
      have hs := hstep (K₁ + m)
      have hmul := mul_le_mul_of_nonneg_left ih hrho₀
      rw [show K₁ + (m + 1) = K₁ + m + 1 by omega, pow_succ']
      nlinarith
  have hpow : Tendsto (fun m : ℕ ↦ rho ^ m * W K₁) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrho₀ hrho₁).mul_const (W K₁)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by positivity)
  refine ⟨K₁ + M, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : M ≤ M + m := Nat.le_add_right M m
  have hpowM := hM (M + m) hm
  rw [Real.dist_eq, sub_zero] at hpowM
  have hpow_le : rho ^ (M + m) * W K₁ < ε / 2 := (le_abs_self _).trans_lt hpowM
  have hWm := hbd (M + m)
  rw [show K₁ + (M + m) = K₁ + M + m by omega] at hWm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hW _)]
  linarith

/-- Repaired boundedness theorem (`b_appendix.tex:61-123` without the incomplete sequence
dichotomy): if `A_m` is Schur-stable, `‖r_k‖ ≤ rmax`, `x_{p(k+1)} = A_m x_{pk} + B(r_k + ε_{k+1})`,
and `‖ε_{k+1}‖² / max {μ, C ‖x_{pk}‖²} → 0` with `μ > 0, C > 0`, then `‖x_{pk}‖` is bounded
and `‖ε_{k+1}‖ → 0`. -/
theorem bounded_xp_of_normalized_predictionError_tendsto_zero
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {Am : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAm : Am.IsSchurStable) (r epsNext : ℕ → EuclideanSpace ℝ m)
    (xp : ℕ → EuclideanSpace ℝ n) {rmax mu C : ℝ} (hmu : 0 < mu) (hC : 0 < C)
    (hr : ∀ k : ℕ, ‖r k‖ ≤ rmax)
    (hxp : ∀ k : ℕ, xp (k + 1) =
      WithLp.toLp 2 (Am *ᵥ (xp k).ofLp + B *ᵥ ((r k).ofLp + (epsNext k).ofLp)))
    (hlim : Tendsto (fun k : ℕ ↦ ‖epsNext k‖ ^ 2 / max mu (C * ‖xp k‖ ^ 2)) atTop (𝓝 0)) :
    (∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ k : ℕ, ‖xp k‖ ≤ Bx) ∧
      Tendsto (fun k : ℕ ↦ ‖epsNext k‖) atTop (𝓝 0) := by
  classical
  have hbx : ∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ k : ℕ, ‖xp k‖ ≤ Bx := by
    by_cases hn : Nonempty n
    · have := hn
      obtain ⟨P, ⟨hLyap, hP⟩, _⟩ := (pro_dlyap Am).mp hAm (1 : Matrix n n ℝ) Matrix.PosDef.one
      set a1 := ‖Amᵀ * P * B‖
      set a2 := ‖Bᵀ * P * B‖
      set qMin := (Matrix.PosDef.one (n := n) (R := ℝ)).isHermitian.minEigenvalue
      set pMin := hP.isHermitian.minEigenvalue
      set pMax := hP.isHermitian.maxEigenvalue
      have hqPos : 0 < qMin := (Matrix.PosDef.one (n := n) (R := ℝ)).minEigenvalue_pos
      have hpMinPos : 0 < pMin := hP.minEigenvalue_pos
      have hpMaxPos : 0 < pMax :=
        lt_of_lt_of_le hpMinPos hP.isHermitian.minEigenvalue_le_maxEigenvalue
      have hqLeP : qMin ≤ pMax := minEigenvalue_le_maxEigenvalue_of_stein hP Matrix.PosDef.one hLyap
      set delta := min 1 (qMin / (4 * (a1 + a2 + 1)))
      have ha1nn : 0 ≤ a1 := norm_nonneg _
      have ha2nn : 0 ≤ a2 := norm_nonneg _
      have hdeltaPos : 0 < delta := lt_min one_pos (by positivity)
      have hdeltaLe1 : delta ≤ 1 := min_le_left _ _
      have hdeltaSq : delta ^ 2 ≤ delta := by nlinarith [hdeltaPos, hdeltaLe1]
      have hdeltaBd : 2 * a1 * delta + 2 * a2 * delta ^ 2 ≤ qMin / 2 := by
        have hd2 : delta ≤ qMin / (4 * (a1 + a2 + 1)) := min_le_right _ _
        have hsum : 2 * a1 * delta + 2 * a2 * delta ^ 2 ≤ 2 * (a1 + a2 + 1) * delta := by
          nlinarith
        have hq2 : 2 * (a1 + a2 + 1) * delta ≤ qMin / 2 := by
          calc 2 * (a1 + a2 + 1) * delta
              ≤ 2 * (a1 + a2 + 1) * (qMin / (4 * (a1 + a2 + 1))) :=
                mul_le_mul_of_nonneg_left hd2 (by positivity)
            _ = qMin / 2 := by field_simp; ring
        exact hsum.trans hq2
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (delta ^ 2 / C) (by positivity)
      set R0 := rmax + delta * Real.sqrt (mu / C)
      set M0 := 2 * a2 * R0 ^ 2 + 4 * a1 ^ 2 * R0 ^ 2 / qMin
      set eta := qMin / (4 * pMax)
      have hetaPos : 0 < eta := by positivity
      have hetaLe : eta ≤ 1 / 4 := by
        dsimp only [eta]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hstep : ∀ k ≥ K,
          lyapStateV P (xp (k + 1)) ≤ (1 - eta) * lyapStateV P (xp k) + M0 := by
        intro k hk
        have hratio : ‖epsNext k‖ ^ 2 / max mu (C * ‖xp k‖ ^ 2) < delta ^ 2 / C := by
          have hk' := hK k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk'
          exact hk'
        have hmaxPos : 0 < max mu (C * ‖xp k‖ ^ 2) := lt_of_lt_of_le hmu (le_max_left _ _)
        have hepsSq : ‖epsNext k‖ ^ 2 ≤ delta ^ 2 * (mu / C + ‖xp k‖ ^ 2) := by
          have hm := (div_lt_iff₀ hmaxPos).mp hratio
          have hle : max mu (C * ‖xp k‖ ^ 2) ≤ C * (mu / C + ‖xp k‖ ^ 2) := by
            have heq : C * (mu / C) = mu := mul_div_cancel₀ _ hC.ne'
            rw [mul_add, heq]
            exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hmu.le)
          calc ‖epsNext k‖ ^ 2 ≤ (delta ^ 2 / C) * max mu (C * ‖xp k‖ ^ 2) := hm.le
            _ ≤ (delta ^ 2 / C) * (C * (mu / C + ‖xp k‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ = delta ^ 2 * (mu / C + ‖xp k‖ ^ 2) := by field_simp [hC.ne']
        have hepsLe : ‖epsNext k‖ ≤ delta * Real.sqrt (mu / C) + delta * ‖xp k‖ := by
          have hsq : ‖epsNext k‖ ^ 2 ≤ (delta * Real.sqrt (mu / C) + delta * ‖xp k‖) ^ 2 := by
            have h1 : delta ^ 2 * (mu / C) = (delta * Real.sqrt (mu / C)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
            nlinarith [mul_nonneg (mul_nonneg hdeltaPos.le (Real.sqrt_nonneg (mu / C)))
              (mul_nonneg hdeltaPos.le (norm_nonneg (xp k)))]
          exact le_of_sq_le_sq hsq (by positivity)
        have hstepV := lyapStateV_step_le hP Matrix.PosDef.one hLyap (xp k) (xp (k + 1)) (r k)
          (epsNext k) (hr k) (hxp k)
        change lyapStateV P (xp (k + 1)) - lyapStateV P (xp k) ≤
          -qMin * ‖xp k‖ ^ 2 + 2 * a1 * ‖xp k‖ * (rmax + ‖epsNext k‖) +
            a2 * (rmax + ‖epsNext k‖) ^ 2 at hstepV
        have hre : rmax + ‖epsNext k‖ ≤ R0 + delta * ‖xp k‖ := by
          dsimp only [R0]; linarith
        have hrnn : 0 ≤ rmax + ‖epsNext k‖ :=
          add_nonneg ((norm_nonneg (r k)).trans (hr k)) (norm_nonneg _)
        have hsqR : (rmax + ‖epsNext k‖) ^ 2 ≤ 2 * R0 ^ 2 + 2 * delta ^ 2 * ‖xp k‖ ^ 2 := by
          have h1 : (rmax + ‖epsNext k‖) ^ 2 ≤ (R0 + delta * ‖xp k‖) ^ 2 := by
            simpa only [sq] using mul_self_le_mul_self hrnn hre
          nlinarith [sq_nonneg (R0 - delta * ‖xp k‖)]
        have hlinX : 2 * a1 * ‖xp k‖ * (rmax + ‖epsNext k‖) ≤
            2 * a1 * R0 * ‖xp k‖ + 2 * a1 * delta * ‖xp k‖ ^ 2 := by
          have h2a1 : 0 ≤ 2 * a1 * ‖xp k‖ :=
            mul_nonneg (mul_nonneg zero_le_two ha1nn) (norm_nonneg _)
          have hm := mul_le_mul_of_nonneg_left hre h2a1
          linarith
        have hyoung : 2 * a1 * R0 * ‖xp k‖ ≤
            (qMin / 4) * ‖xp k‖ ^ 2 + 4 * a1 ^ 2 * R0 ^ 2 / qMin := by
          have hq := two_mul_le_quad (x := ‖xp k‖) (b := a1 * R0) (by positivity : 0 < qMin / 4)
          have hdiv : (a1 * R0) ^ 2 / (qMin / 4) = 4 * a1 ^ 2 * R0 ^ 2 / qMin := by ring
          linarith
        have ha2mul : a2 * (rmax + ‖epsNext k‖) ^ 2 ≤
            2 * a2 * R0 ^ 2 + 2 * a2 * delta ^ 2 * ‖xp k‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hsqR ha2nn
          linarith
        have hsplit : (2 * a1 * delta + 2 * a2 * delta ^ 2) * ‖xp k‖ ^ 2 ≤
            (qMin / 2) * ‖xp k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hdeltaBd (sq_nonneg _)
        have hcomb : lyapStateV P (xp (k + 1)) - lyapStateV P (xp k) ≤
            -(qMin / 4) * ‖xp k‖ ^ 2 + M0 := by
          have hM0eq : M0 = 2 * a2 * R0 ^ 2 + 4 * a1 ^ 2 * R0 ^ 2 / qMin := (rfl)
          linarith
        have hVx := lyapStateV_le_maxEigenvalue_mul_norm_sq hP.isHermitian.isSymm (xp k)
        change lyapStateV P (xp k) ≤ pMax * ‖xp k‖ ^ 2 at hVx
        have hneg : -(qMin / 4) * ‖xp k‖ ^ 2 ≤ -eta * lyapStateV P (xp k) := by
          have hdiv : lyapStateV P (xp k) / pMax ≤ ‖xp k‖ ^ 2 :=
            (div_le_iff₀ hpMaxPos).mpr (by linarith)
          have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ qMin / 4)
          have heq : (qMin / 4) * (lyapStateV P (xp k) / pMax) = eta * lyapStateV P (xp k) := by
            dsimp only [eta]; ring
          linarith
        linarith
      have hgeom := geometric_bounded_of_step (V := fun k ↦ lyapStateV P (xp k))
        (rho := 1 - eta) (by linarith) (by linarith) hstep
      set Btail := max (lyapStateV P (xp K)) (M0 / (1 - (1 - eta)))
      have hKrange : (Finset.range (K + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
      have hVbd : ∀ k : ℕ, lyapStateV P (xp k) ≤
          max Btail ((Finset.range (K + 1)).sup' hKrange fun j ↦ lyapStateV P (xp j)) := by
        intro k
        by_cases hk : K ≤ k
        · rcases hgeom k hk with hle | heq
          · exact hle.trans (le_max_left _ _)
          · linarith
        · have hklt : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
          exact (Finset.le_sup' (fun j ↦ lyapStateV P (xp j)) hklt).trans (le_max_right _ _)
      set Vmax := max Btail ((Finset.range (K + 1)).sup' hKrange fun j ↦ lyapStateV P (xp j))
      refine ⟨Real.sqrt (Vmax / pMin), Real.sqrt_nonneg _, fun k ↦ ?_⟩
      refine Real.le_sqrt_of_sq_le ?_
      have hlow := minEigenvalue_mul_norm_sq_le_lyapStateV hP.isHermitian.isSymm (xp k)
      change pMin * ‖xp k‖ ^ 2 ≤ lyapStateV P (xp k) at hlow
      exact (le_div_iff₀ hpMinPos).mpr (by linarith [hVbd k])
    · have : IsEmpty n := not_nonempty_iff.mp hn
      refine ⟨0, le_rfl, fun k ↦ ?_⟩
      have hx0 : xp k = 0 := by apply PiLp.ext; intro i; exact isEmptyElim i
      simp [hx0]
  refine ⟨hbx, ?_⟩
  obtain ⟨Bx, _, hBx⟩ := hbx
  set Nmax := max mu (C * Bx ^ 2)
  have hepsSqLim : Tendsto (fun k : ℕ ↦ ‖epsNext k‖ ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ Nmax * (‖epsNext k‖ ^ 2 / max mu (C * ‖xp k‖ ^ 2)))
        atTop (𝓝 0) := by
      simpa using hlim.const_mul Nmax
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hNkPos : 0 < max mu (C * ‖xp k‖ ^ 2) := lt_of_lt_of_le hmu (le_max_left _ _)
    have hNkLe : max mu (C * ‖xp k‖ ^ 2) ≤ Nmax := by
      refine max_le (le_max_left _ _) ?_
      have hsq : ‖xp k‖ ^ 2 ≤ Bx ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) (hBx k)
      exact (mul_le_mul_of_nonneg_left hsq hC.le).trans (le_max_right _ _)
    calc ‖epsNext k‖ ^ 2
        = max mu (C * ‖xp k‖ ^ 2) * (‖epsNext k‖ ^ 2 / max mu (C * ‖xp k‖ ^ 2)) := by
          field_simp [hNkPos.ne']
      _ ≤ Nmax * (‖epsNext k‖ ^ 2 / max mu (C * ‖xp k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hNkLe (by positivity)
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (‖epsNext k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hepsSqLim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- If `e_{k+1} = A_m e_k + B ε_{k+1}` with `A_m` Schur-stable and `‖ε_{k+1}‖ → 0`,
then `‖e_k‖ → 0` (`b_appendix.tex:122`). -/
theorem tendsto_norm_stateError_of_predictionError_tendsto_zero
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {Am : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAm : Am.IsSchurStable) (e : ℕ → EuclideanSpace ℝ n) (epsNext : ℕ → EuclideanSpace ℝ m)
    (he : ∀ k : ℕ, e (k + 1) = WithLp.toLp 2 (Am *ᵥ (e k).ofLp + B *ᵥ (epsNext k).ofLp))
    (heps : Tendsto (fun k : ℕ ↦ ‖epsNext k‖) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ‖e k‖) atTop (𝓝 0) := by
  classical
  by_cases hn : Nonempty n
  · have := hn
    obtain ⟨P, ⟨hLyap, hP⟩, _⟩ := (pro_dlyap Am).mp hAm (1 : Matrix n n ℝ) Matrix.PosDef.one
    set a1 := ‖Amᵀ * P * B‖
    set a2 := ‖Bᵀ * P * B‖
    set qMin := (Matrix.PosDef.one (n := n) (R := ℝ)).isHermitian.minEigenvalue
    set pMin := hP.isHermitian.minEigenvalue
    set pMax := hP.isHermitian.maxEigenvalue
    have hqPos : 0 < qMin := (Matrix.PosDef.one (n := n) (R := ℝ)).minEigenvalue_pos
    have hpMinPos : 0 < pMin := hP.minEigenvalue_pos
    have hpMaxPos : 0 < pMax :=
      lt_of_lt_of_le hpMinPos hP.isHermitian.minEigenvalue_le_maxEigenvalue
    have hqLeP : qMin ≤ pMax := minEigenvalue_le_maxEigenvalue_of_stein hP Matrix.PosDef.one hLyap
    set eta := qMin / (2 * pMax)
    have hetaPos : 0 < eta := by positivity
    have hetaLe : eta ≤ 1 / 2 := by
      dsimp only [eta]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    set Cε := a2 + 2 * a1 ^ 2 / qMin
    have hstepW : ∀ k : ℕ,
        lyapStateV P (e (k + 1)) ≤ (1 - eta) * lyapStateV P (e k) + Cε * ‖epsNext k‖ ^ 2 := by
      intro k
      have hzero : ‖(0 : EuclideanSpace ℝ m)‖ ≤ 0 := by simp
      have hx0 : e (k + 1) =
          WithLp.toLp 2
            (Am *ᵥ (e k).ofLp + B *ᵥ ((0 : EuclideanSpace ℝ m).ofLp + (epsNext k).ofLp)) := by
        simpa using he k
      have hstep := lyapStateV_step_le hP Matrix.PosDef.one hLyap (e k) (e (k + 1)) 0 (epsNext k)
        hzero hx0
      rw [zero_add] at hstep
      change lyapStateV P (e (k + 1)) - lyapStateV P (e k) ≤
        -qMin * ‖e k‖ ^ 2 + 2 * a1 * ‖e k‖ * ‖epsNext k‖ + a2 * ‖epsNext k‖ ^ 2 at hstep
      have hyoung : 2 * a1 * ‖e k‖ * ‖epsNext k‖ ≤
          (qMin / 2) * ‖e k‖ ^ 2 + (2 * a1 ^ 2 / qMin) * ‖epsNext k‖ ^ 2 := by
        have hq := two_mul_le_quad (x := ‖e k‖) (b := a1 * ‖epsNext k‖)
          (by positivity : 0 < qMin / 2)
        have hdiv : (a1 * ‖epsNext k‖) ^ 2 / (qMin / 2) =
            (2 * a1 ^ 2 / qMin) * ‖epsNext k‖ ^ 2 := by ring
        linarith
      have hVe := lyapStateV_le_maxEigenvalue_mul_norm_sq hP.isHermitian.isSymm (e k)
      change lyapStateV P (e k) ≤ pMax * ‖e k‖ ^ 2 at hVe
      have hneg : -(qMin / 2) * ‖e k‖ ^ 2 ≤ -eta * lyapStateV P (e k) := by
        have hdiv : lyapStateV P (e k) / pMax ≤ ‖e k‖ ^ 2 :=
          (div_le_iff₀ hpMaxPos).mpr (by linarith)
        have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ qMin / 2)
        have heq : (qMin / 2) * (lyapStateV P (e k) / pMax) = eta * lyapStateV P (e k) := by
          dsimp only [eta]; ring
        linarith
      have hCε : Cε * ‖epsNext k‖ ^ 2 =
          a2 * ‖epsNext k‖ ^ 2 + (2 * a1 ^ 2 / qMin) * ‖epsNext k‖ ^ 2 := by
        dsimp only [Cε]; ring
      linarith
    have hbLim : Tendsto (fun k : ℕ ↦ Cε * ‖epsNext k‖ ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k : ℕ ↦ ‖epsNext k‖ ^ 2) atTop (𝓝 0) := by
        simpa using heps.pow 2
      simpa using hsq.const_mul Cε
    have hWLim : Tendsto (fun k : ℕ ↦ lyapStateV P (e k)) atTop (𝓝 0) :=
      tendsto_zero_of_contractive_step (fun k ↦ lyapStateV_nonneg hP (e k))
        (by linarith) (by linarith) hstepW hbLim
    have heSqLim : Tendsto (fun k : ℕ ↦ ‖e k‖ ^ 2) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ ↦ pMin⁻¹ * lyapStateV P (e k)) atTop (𝓝 0) := by
        simpa using hWLim.const_mul pMin⁻¹
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ sq_nonneg _) fun k ↦ ?_
      have hlow := minEigenvalue_mul_norm_sq_le_lyapStateV hP.isHermitian.isSymm (e k)
      calc ‖e k‖ ^ 2 ≤ lyapStateV P (e k) / pMin := (le_div_iff₀ hpMinPos).mpr (by linarith)
        _ = pMin⁻¹ * lyapStateV P (e k) := by ring
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp heSqLim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact tendsto_const_nhds.congr fun k ↦ by
      have h0 : e k = 0 := by apply PiLp.ext; intro i; exact isEmptyElim i
      simp [h0]

/-- General closed-loop stability engine (`4_gd_adaptive_control.tex:89`, `b_appendix.tex`,
`d_appendix.tex`): for any adaptive law inside `adaptiveControlLoop` whose prediction error
satisfies `‖ε_{k+1}‖² / N_k → 0`, both the plant state `x_{pk}` is uniformly bounded and the
state tracking error satisfies `‖e_k‖ → 0`. -/
theorem closedLoop_bounded_and_tendsto_zero
    {n m p S : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {Ap Am : Matrix n n ℝ} {B : Matrix n m ℝ} {KStar : Matrix m n ℝ}
    {a : p → EuclideanSpace ℝ m} {f : p → EuclideanSpace ℝ n → ℝ} {M : p → NNReal}
    (hAsn : PlantAssumptions Ap B f M)
    (hAm : Am.IsSchurStable) (hMatch : Am = Ap + B * KStar)
    (r : ℕ → EuclideanSpace ℝ m) {rmax mu : ℝ} (hmu : 0 < mu) (hr : ∀ k : ℕ, ‖r k‖ ≤ rmax)
    (adapt : ℕ → S → Matrix m (n ⊕ p) ℝ → EuclideanSpace ℝ (n ⊕ p) → EuclideanSpace ℝ m →
      S × Matrix m (n ⊕ p) ℝ)
    (xp₀ xm₀ : EuclideanSpace ℝ n) (theta₀ : Matrix m (n ⊕ p) ℝ) (s₀ : S)
    (hlim : Tendsto (fun k : ℕ ↦
      ‖adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k‖ ^ 2 /
        adaptiveNormFactor Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ mu k) atTop (𝓝 0)) :
    (∃ Bx : ℝ, 0 ≤ Bx ∧
      ∀ k : ℕ, ‖adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k‖ ≤ Bx) ∧
      Tendsto (fun k : ℕ ↦
        ‖adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀ k‖) atTop (𝓝 0) := by
  have hB : LinearIndependent ℝ B.col := (plantAssumptions_iff Ap B f M).mp hAsn |>.2.1
  set xp := adaptivePlantState Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀
  set epsNext := adaptivePredictionError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀
  set e := adaptiveStateError Ap B a f Am r adapt xp₀ xm₀ theta₀ s₀
  obtain ⟨C, hC, hphiC⟩ := lem_phi_O_x hAsn
  have hxp : ∀ k : ℕ, xp (k + 1) =
      WithLp.toLp 2 (Am *ᵥ (xp k).ofLp + B *ᵥ ((r k).ofLp + (epsNext k).ofLp)) := fun k ↦ by
    dsimp only [xp, epsNext]
    have hr1 := adaptivePlantState_succ_eq_rearranged a f r adapt xp₀ xm₀ theta₀ s₀ hMatch k
    have heps := adaptivePredictionError_eq_thetaTilde_mulVec a f r adapt xp₀ xm₀ theta₀ s₀
      hB hMatch k
    rw [hr1, heps]
  have hlimC : Tendsto (fun k : ℕ ↦ ‖epsNext k‖ ^ 2 / max mu (C * ‖xp k‖ ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ by positivity) fun k ↦ ?_
    rw [adaptiveNormFactor_def, adaptiveRegressor_def, normFactor_def]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (lt_of_lt_of_le hmu (le_max_left _ _)) ?_
    exact max_le_max_left mu (hphiC (xp k))
  obtain ⟨hbx, hepsLim⟩ :=
    bounded_xp_of_normalized_predictionError_tendsto_zero hAm r epsNext xp hmu hC hr hxp hlimC
  have he : ∀ k : ℕ, e (k + 1) =
      WithLp.toLp 2 (Am *ᵥ (e k).ofLp + B *ᵥ (epsNext k).ofLp) := fun k ↦
    adaptiveStateError_succ_eq_add_predictionError a f r adapt xp₀ xm₀ theta₀ s₀ hB hMatch k
  exact ⟨hbx, tendsto_norm_stateError_of_predictionError_tendsto_zero hAm e epsNext he hepsLim⟩

end ConvergenceEngine

section ErrataAndWitness

/-- Counterexample showing that the sequence dichotomy stated in `b_appendix.tex:65` and
`d_appendix.tex:27` does not hold unconditionally for arbitrary sequences:
`‖ε_{k+1}‖² / max {μ, C ‖x_{pk}‖²} → 0` along an alternating sequence need not imply
`‖ε_{k+1}‖ → 0` or `‖ε_{k+1}‖ / ‖x_{pk}‖ → 0`. -/
theorem b_appendix_disjunction_counterexample :
    let mu : ℝ := 1
    let C : ℝ := 1
    let xpNorm : ℕ → ℝ := fun k ↦ if Even k then (k + 1 : ℝ) else 1 / (k + 1 : ℝ)
    let epsNorm : ℕ → ℝ := fun k ↦ if Even k then (1 : ℝ) else 1 / (k + 1 : ℝ)
    0 < mu ∧ 0 < C ∧
      Tendsto (fun k : ℕ ↦ epsNorm k ^ 2 / max mu (C * xpNorm k ^ 2)) atTop (𝓝 0) ∧
      ¬ Tendsto epsNorm atTop (𝓝 0) ∧
      ¬ Tendsto (fun k : ℕ ↦ epsNorm k / xpNorm k) atTop (𝓝 0) := by
  intro mu C xpNorm epsNorm
  refine ⟨one_pos, one_pos, ?_, ?_, ?_⟩
  · have hbound : ∀ k : ℕ,
        epsNorm k ^ 2 / max mu (C * xpNorm k ^ 2) ≤ (1 : ℝ) / (k + 1 : ℝ) ^ 2 := by
      intro k
      have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      by_cases hk : Even k
      · simp only [epsNorm, xpNorm, hk, ↓reduceIte, one_pow, mu, C, one_mul]
        have hmax : (k + 1 : ℝ) ^ 2 ≤ max 1 ((k + 1 : ℝ) ^ 2) := le_max_right _ _
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hmax
      · simp only [epsNorm, xpNorm, hk, ↓reduceIte, mu, C, one_mul]
        have hmax : (1 : ℝ) ≤ max 1 ((1 / (k + 1 : ℝ)) ^ 2) := le_max_left _ _
        have hdiv : (1 / (k + 1 : ℝ)) ^ 2 / max 1 ((1 / (k + 1 : ℝ)) ^ 2) ≤
            (1 / (k + 1 : ℝ)) ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) one_pos hmax
        simpa [one_div, inv_pow] using hdiv
    have hlim0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [one_div, inv_pow] using h1.pow 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ ↦ by positivity) hbound
  · intro hlim
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
    have h0 := hK (2 * K) (by omega)
    have hev : Even (2 * K) := ⟨K, by ring⟩
    simp only [epsNorm, hev, ↓reduceIte, Real.dist_eq, sub_zero, abs_one] at h0
    norm_num at h0
  · intro hlim
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
    have h1 := hK (2 * K + 1) (by omega)
    have hodd : ¬ Even (2 * K + 1) := by
      rintro ⟨m, hm⟩; omega
    have hne : ((2 * K + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    simp only [epsNorm, xpNorm, hodd, ↓reduceIte, div_self (by positivity :
      1 / (((2 * K + 1 : ℕ) : ℝ) + 1) ≠ 0), Real.dist_eq, sub_zero, abs_one] at h1
    norm_num at h1

/-- Concrete non-vacuity witness for `PlantAssumptions`, Schur-stable `Am`, matching condition,
and bounded reference input on a nonlinear 2-state controllable system. -/
theorem concretePlant_assumptions_witness :
    let Ap : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let KStar : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-1, -1 / 2]]
    let Am : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 1 / 2]]
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ Real.sin (x.ofLp 0)
    let M : Fin 1 → NNReal := fun _ ↦ 1
    let r : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    PlantAssumptions Ap B f M ∧
      Am.IsSchurStable ∧
      Am = Ap + B * KStar ∧
      (∀ k : ℕ, ‖r k‖ ≤ 1) ∧
      a 0 ≠ 0 := by
  intro Ap B KStar Am a f M r
  rw [plantAssumptions_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x
    have hb0 : (B *ᵥ ![1]) ∈ Matrix.reachableSubmodule Ap B := by
      simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule Ap B 0 ![1]
    have hb1 : ((Ap * B) *ᵥ ![1]) ∈ Matrix.reachableSubmodule Ap B := by
      simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule Ap B 1 ![1]
    have hb0_eq : B *ᵥ ![1] = ![0, 1] := by
      ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]
    have hb1_eq : (Ap * B) *ᵥ ![1] = ![1, 1] := by
      ext i; fin_cases i <;> simp [Ap, B, Matrix.mulVec, dotProduct]
    rw [hb0_eq] at hb0
    rw [hb1_eq] at hb1
    have hx_eq : x = (x 0) • (![1, 1] : Fin 2 → ℝ) + (x 1 - x 0) • (![0, 1] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp
    rw [hx_eq]
    exact (Matrix.reachableSubmodule Ap B).add_mem
      ((Matrix.reachableSubmodule Ap B).smul_mem (x 0) hb1)
      ((Matrix.reachableSubmodule Ap B).smul_mem (x 1 - x 0) hb0)
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h1 := congrFun hc 1
    simpa [B, Matrix.col] using h1
  · intro i
    refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, by simp [f]⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    calc |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)|
        ≤ |x.ofLp 0 - y.ofLp 0| := Real.abs_sin_sub_sin_le _ _
      _ ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      _ = dist x y := (dist_eq_norm x y).symm
  · rw [Matrix.isSchurStable_iff]
    have hpow : ∀ k : ℕ, Am ^ (k + 1) = ((1 / 2 : ℝ) ^ k) • Am := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsq : Am * Am = (1 / 2 : ℝ) • Am := by
          ext i j
          fin_cases i <;> fin_cases j <;> norm_num [Am, Matrix.mul_apply]
        calc Am ^ (k + 2) = Am ^ (k + 1) * Am := pow_succ _ _
          _ = (((1 / 2 : ℝ) ^ k) • Am) * Am := by rw [ih]
          _ = ((1 / 2 : ℝ) ^ k) • (Am * Am) := smul_mul_assoc _ _ _
          _ = ((1 / 2 : ℝ) ^ k) • ((1 / 2 : ℝ) • Am) := by rw [hsq]
          _ = ((1 / 2 : ℝ) ^ (k + 1)) • Am := by
              rw [smul_smul, pow_succ']; ring_nf
    have hlim0 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • Am) atTop (𝓝 0) := by
      have hsc := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).smul_const Am
      simpa using hsc
    exact (tendsto_add_atTop_iff_nat 1).mp (hlim0.congr fun k ↦ (hpow k).symm)
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Ap, B, KStar, Am, Matrix.mul_apply]
  · intro k
    have hn : ‖r k‖ = 1 := by
      refine le_antisymm ?_ ?_
      · refine le_of_sq_le_sq ?_ zero_le_one
        rw [PiLp.norm_sq_eq_of_L2]
        simp [r]
      · refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [PiLp.norm_sq_eq_of_L2]
        simp [r]
    exact hn.le
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    simp [a] at h0

end ErrataAndWitness

end Papers.arxiv_2204_12634
