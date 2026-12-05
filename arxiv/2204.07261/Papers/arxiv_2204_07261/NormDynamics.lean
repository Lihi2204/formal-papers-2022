module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Cont, Alain Rossier, RenYuan Xu,
   "Convergence and Implicit Regularization Properties of Gradient Descent for Deep Residual
   Networks", arXiv:2204.07261 (v1), https://arxiv.org/abs/2204.07261. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07261.Hessian

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Weight Norm Dynamics, Neighbouring-Layer Gradients, and Discrete Loss Gronwall Bound

Weight norm functionals along gradient descent, one-step recurrences for rowwise and
neighbouring-layer-difference norms, exact neighbouring-layer gradient difference identity and
dimension-free Frobenius estimate, and the discrete Gronwall bound on the MSE loss along a
bounded-weight gradient descent trajectory.

## Main declarations

- `Papers.arxiv_2204_07261.weightFNorm`, `Papers.arxiv_2204_07261.weightGNorm`,
  `Papers.arxiv_2204_07261.rowWeightFNorm`, `Papers.arxiv_2204_07261.layerDiffGNorm`,
  `Papers.arxiv_2204_07261.vecInfNorm`:
  global and local weight-norm functionals (`\eqref{eq:weight-norms}`) and Euclidean sup-norm.
- `Papers.arxiv_2204_07261.sqrt_rowWeightFNorm_gradStep_le`,
  `Papers.arxiv_2204_07261.sqrt_rowWeightFNorm_gradStep_le_two_exp`,
  `Papers.arxiv_2204_07261.sqrt_rowWeightFNorm_gradStep_le_of_bounded`:
  one-step rowwise Frobenius norm bound (`\ref{lemma-f}`) and bounded-weight recurrence.
- `Papers.arxiv_2204_07261.neighbourXi`,
  `Papers.arxiv_2204_07261.gradient_mseLoss_sub_succ_eq`,
  `Papers.arxiv_2204_07261.norm_neighbourXi_sq_le`,
  `Papers.arxiv_2204_07261.norm_grad_layer_sub_succ_le`,
  `Papers.arxiv_2204_07261.sqrt_layerDiffGNorm_gradStep_le`,
  `Papers.arxiv_2204_07261.layerDiffGNorm_gradStep_le`:
  exact neighbouring-layer gradient identity (`\ref{lem:neighbour-grad}`), repaired remainder
  bound, and repaired neighbouring-layer difference recurrence (`\ref{lemma-g}`).
- `Papers.arxiv_2204_07261.mseLoss_gdTrajectory_le`,
  `Papers.arxiv_2204_07261.mseLoss_gdTrajectory_le_of_segment_bound`:
  discrete Gronwall loss trajectory bounds (`\ref{bound-loss-function}`).

## Source correspondence

Corresponds to `arXiv:2204.07261v1`:
- `sec/3_results.tex`: Weight norms `\eqref{eq:weight-norms}`, `\ref{lemma-f}`,
  `\ref{lemma-g}`, and `\eqref{eq:recurrence-f}`.
- `sec/appendix.tex`: Lemmas `\ref{lem:neighbour-grad}` and `\ref{bound-loss-function}`.

## Formalization Notes

- In `sec/appendix.tex`, Lemma `\ref{lem:neighbour-grad}` bounds `‖ξ_{k,mn}^x‖₂²` using
  `‖α_{k+1} - α_k‖_F²` and `‖α_{k,n}‖₂⁴ ‖h_{k-1}^x‖₂⁴`; the exact remainder `neighbourXi`
  satisfies `norm_neighbourXi_sq_le`, which yields the dimension-free bound
  `norm_grad_layer_sub_succ_le` and Lemma `\ref{lemma-g}` with explicit quadratic residual.
- In `sec/appendix.tex`, Lemma `\ref{bound-loss-function}` omits the unit-norm data hypotheses
  `‖x_i‖ ≤ 1`, `‖y_i‖ ≤ 1` needed for `\ref{app:bound_loss_fct}` and `\ref{app:hessian}`,
  applies `\ref{hessian-lemma}` on `{‖α'‖_F ≤ c_α}` despite only assuming `‖α(t)‖_{F,∞}`, and
  requires `0 < \overbar{c}(t)`. We include unit-norm data, allow `0 ≤ c_bar t`, and prove the
  segment Taylor bound via `hessian_mseLoss_opNorm_le_general`.
-/

public section

noncomputable section

open Matrix
open scoped Gradient Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_07261

/-! ### 1. Weight Norm Functionals and Coordinate Sup-Norm -/

/-- Global squared parameter norm functional `(1 / 2) ∑_{k=1}^L ‖α_k‖_F²`. -/
def weightFNorm {L d : ℕ} (α : ParamSpace L d) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin L, ‖weightLayer α k‖ ^ 2

/-- Definitional expansion of `weightFNorm`. -/
theorem weightFNorm_def {L d : ℕ} (α : ParamSpace L d) :
    weightFNorm α = (1 / 2 : ℝ) * ∑ k : Fin L, ‖weightLayer α k‖ ^ 2 := by rfl

/-- `weightFNorm` is nonnegative. -/
theorem weightFNorm_nonneg {L d : ℕ} (α : ParamSpace L d) : 0 ≤ weightFNorm α := by
  rw [weightFNorm_def]; positivity

/-- `weightFNorm α` equals `(1 / 2) ‖α‖²`. -/
theorem weightFNorm_eq_half_norm_sq {L d : ℕ} (α : ParamSpace L d) :
    weightFNorm α = (1 / 2 : ℝ) * ‖α‖ ^ 2 := by rw [weightFNorm_def, norm_paramSpace_sq]

/-- Global scaled neighbouring-layer difference functional
`(1 / 2) L ∑_{k=0}^{L-2} ‖α_{k+1} - α_k‖_F²`. -/
def weightGNorm {L d : ℕ} (α : ParamSpace L d) : ℝ :=
  (1 / 2 : ℝ) * (L : ℝ) * ∑ k ∈ Finset.range (L - 1),
    if hk : k + 1 < L then
      ‖weightLayer α ⟨k + 1, hk⟩ - weightLayer α ⟨k, Nat.lt_of_succ_lt hk⟩‖ ^ 2
    else 0

/-- Definitional expansion of `weightGNorm`. -/
theorem weightGNorm_def {L d : ℕ} (α : ParamSpace L d) :
    weightGNorm α = (1 / 2 : ℝ) * (L : ℝ) * ∑ k ∈ Finset.range (L - 1),
      if hk : k + 1 < L then
        ‖weightLayer α ⟨k + 1, hk⟩ - weightLayer α ⟨k, Nat.lt_of_succ_lt hk⟩‖ ^ 2
      else 0 := by rfl

/-- `weightGNorm` is nonnegative. -/
theorem weightGNorm_nonneg {L d : ℕ} (α : ParamSpace L d) : 0 ≤ weightGNorm α := by
  rw [weightGNorm_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

/-- Scaled rowwise squared Frobenius norm `(1 / 2) L ‖α_{k,m}‖₂²`. -/
def rowWeightFNorm {L d : ℕ} (α : ParamSpace L d) (k : Fin L) (m : Fin d) : ℝ :=
  (1 / 2 : ℝ) * (L : ℝ) * ‖WithLp.toLp 2 ((weightLayer α k) m)‖ ^ 2

/-- Definitional expansion of `rowWeightFNorm`. -/
theorem rowWeightFNorm_def {L d : ℕ} (α : ParamSpace L d) (k : Fin L) (m : Fin d) :
    rowWeightFNorm α k m =
      (1 / 2 : ℝ) * (L : ℝ) * ‖WithLp.toLp 2 ((weightLayer α k) m)‖ ^ 2 := by rfl

/-- `rowWeightFNorm` is nonnegative. -/
theorem rowWeightFNorm_nonneg {L d : ℕ} (α : ParamSpace L d) (k : Fin L) (m : Fin d) :
    0 ≤ rowWeightFNorm α k m := by rw [rowWeightFNorm_def]; positivity

/-- Square root identity `√(rowWeightFNorm α k m) = √(L / 2) ‖α_{k,m}‖₂`. -/
theorem sqrt_rowWeightFNorm_eq {L d : ℕ} (α : ParamSpace L d) (k : Fin L) (m : Fin d) :
    Real.sqrt (rowWeightFNorm α k m) =
      Real.sqrt ((L : ℝ) / 2) * ‖WithLp.toLp 2 ((weightLayer α k) m)‖ := by
  rw [rowWeightFNorm_def, show (1 / 2 : ℝ) * (L : ℝ) * ‖WithLp.toLp 2 ((weightLayer α k) m)‖ ^ 2 =
      ((L : ℝ) / 2) * ‖WithLp.toLp 2 ((weightLayer α k) m)‖ ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- Scaled neighbouring-layer difference functional `(1 / 2) L² ‖α_{k+1} - α_k‖_F²`. -/
def layerDiffGNorm {L d : ℕ} (α : ParamSpace L d) (k : ℕ) (hk : k + 1 < L) : ℝ :=
  (1 / 2 : ℝ) * (L : ℝ) ^ 2 *
    ‖weightLayer α ⟨k + 1, hk⟩ - weightLayer α ⟨k, Nat.lt_of_succ_lt hk⟩‖ ^ 2

/-- Definitional expansion of `layerDiffGNorm`. -/
theorem layerDiffGNorm_def {L d : ℕ} (α : ParamSpace L d) (k : ℕ) (hk : k + 1 < L) :
    layerDiffGNorm α k hk = (1 / 2 : ℝ) * (L : ℝ) ^ 2 *
      ‖weightLayer α ⟨k + 1, hk⟩ - weightLayer α ⟨k, Nat.lt_of_succ_lt hk⟩‖ ^ 2 := by rfl

/-- `layerDiffGNorm` is nonnegative. -/
theorem layerDiffGNorm_nonneg {L d : ℕ} (α : ParamSpace L d) (k : ℕ) (hk : k + 1 < L) :
    0 ≤ layerDiffGNorm α k hk := by rw [layerDiffGNorm_def]; positivity

/-- Square root identity `√(layerDiffGNorm α k hk) = (L / √2) ‖α_{k+1} - α_k‖_F`. -/
theorem sqrt_layerDiffGNorm_eq {L d : ℕ} (α : ParamSpace L d) (k : ℕ) (hk : k + 1 < L) :
    Real.sqrt (layerDiffGNorm α k hk) = ((L : ℝ) / Real.sqrt 2) *
      ‖weightLayer α ⟨k + 1, hk⟩ - weightLayer α ⟨k, Nat.lt_of_succ_lt hk⟩‖ := by
  rw [layerDiffGNorm_def, show (1 / 2 : ℝ) * (L : ℝ) ^ 2 *
      ‖weightLayer α ⟨k + 1, hk⟩ - weightLayer α ⟨k, Nat.lt_of_succ_lt hk⟩‖ ^ 2 =
      (((L : ℝ) / Real.sqrt 2) *
        ‖weightLayer α ⟨k + 1, hk⟩ - weightLayer α ⟨k, Nat.lt_of_succ_lt hk⟩‖) ^ 2 by
      rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]; ring,
    Real.sqrt_sq (mul_nonneg (div_nonneg (Nat.cast_nonneg L) (Real.sqrt_nonneg 2)) (norm_nonneg _))]

/-- Coordinate sup-norm `‖v‖_∞ := max_m |v_m|` on `EuclideanSpace ℝ (Fin d)`. -/
def vecInfNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ := ‖v.ofLp‖

/-- Definitional expansion of `vecInfNorm`. -/
theorem vecInfNorm_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : vecInfNorm v = ‖v.ofLp‖ := by rfl

/-- `vecInfNorm` is nonnegative. -/
theorem vecInfNorm_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ vecInfNorm v := by
  rw [vecInfNorm_def]; exact norm_nonneg _

/-- Every coordinate satisfies `|v m| ≤ vecInfNorm v`. -/
theorem abs_apply_le_vecInfNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    |v m| ≤ vecInfNorm v := by
  rw [vecInfNorm_def, ← Real.norm_eq_abs]; exact norm_le_pi_norm v.ofLp m

/-- Coordinate sup-norm is bounded above by the Euclidean norm: `vecInfNorm v ≤ ‖v‖`. -/
theorem vecInfNorm_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : vecInfNorm v ≤ ‖v‖ := by
  rw [vecInfNorm_def, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro m; rw [Real.norm_eq_abs]
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg v)).mp ?_
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ m)

/-! ### 2. One-Step Rowwise Norm Bound (`lemma-f`) -/

/-- One-step gradient descent recurrence for `√(rowWeightFNorm α k m)`. -/
theorem sqrt_rowWeightFNorm_gradStep_le {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {η : ℝ} (hη : 0 ≤ η) (x y : Fin N → EuclideanSpace ℝ (Fin d))
    (α : ParamSpace L d) (k : Fin L) (m : Fin d) :
    Real.sqrt (rowWeightFNorm (gradStep σ (deltaScale L) x y η α) k m) ≤
      Real.sqrt (rowWeightFNorm α k m) +
        (Real.sqrt 2)⁻¹ * η *
          Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ^ 2 *
              vecInfNorm (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)) ^ 2) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (Fin.pos k).ne'
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let rowGrad : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 ((weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k) m)
  have hrow_eq : WithLp.toLp 2 ((weightLayer (gradStep σ (deltaScale L) x y η α) k) m) =
      WithLp.toLp 2 ((weightLayer α k) m) - η • rowGrad := by ext n; simp [gradStep_def, rowGrad]
  have htri : Real.sqrt (rowWeightFNorm (gradStep σ (deltaScale L) x y η α) k m) ≤
      Real.sqrt (rowWeightFNorm α k m) + Real.sqrt ((L : ℝ) / 2) * η * ‖rowGrad‖ := by
    rw [sqrt_rowWeightFNorm_eq, sqrt_rowWeightFNorm_eq, hrow_eq]
    have hnorm := (norm_sub_le (WithLp.toLp 2 ((weightLayer α k) m)) (η • rowGrad)).trans_eq
      (by rw [norm_smul, Real.norm_of_nonneg hη])
    exact (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)).trans_eq (by ring)
  refine htri.trans (add_le_add le_rfl ?_)
  by_cases hN : N = 0
  · subst hN
    have hzero : rowGrad = 0 := by
      ext n; simp [rowGrad, weightLayer_apply,
        gradient_mseLoss_apply σ (deltaScale L) hσ.contDiff x y α k m n]
    rw [hzero, norm_zero, mul_zero]; positivity
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have hcoord : ∀ n : Fin d, (rowGrad n) ^ 2 ≤
        (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N,
          (hiddenState σ (deltaScale L) α (x i) k.1 n) ^ 2 *
            vecInfNorm (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)) ^ 2 := fun n ↦ by
      let f : Fin N → ℝ := fun i ↦ hiddenState σ (deltaScale L) α (x i) k.1 n *
        deriv σ ((weightLayer α k *ᵥ (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m) *
        backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m
      have hrow_n : rowGrad n = (deltaScale L / (N : ℝ)) * ∑ i : Fin N, f i := by
        simp [rowGrad, weightLayer_apply,
          gradient_mseLoss_apply σ (deltaScale L) hσ.contDiff x y α k m n, f]
      have hcs : (∑ i : Fin N, f i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, (f i) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
      have hcoeff : (deltaScale L / (N : ℝ)) ^ 2 * (N : ℝ) = (L : ℝ)⁻¹ * (N : ℝ)⁻¹ := by
        rw [div_pow, deltaScale_sq hL]; field_simp [hNpos.ne']
      rw [hrow_n, mul_pow]
      refine ((mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq
        (by rw [← mul_assoc, hcoeff])).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
      have hd1 : (deriv σ ((weightLayer α k *ᵥ
          (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hσ.abs_deriv_le _) 2
      have hG : (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m) ^ 2 ≤
          vecInfNorm (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_vecInfNorm
          (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)) m) 2
      rw [show (f i) ^ 2 = ((hiddenState σ (deltaScale L) α (x i) k.1 n) ^ 2 *
          (deriv σ ((weightLayer α k *ᵥ
            (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m)) ^ 2) *
          (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m) ^ 2 by dsimp [f]; ring]
      exact mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) hd1) hG (sq_nonneg _) (sq_nonneg _)
    have hnorm_sq : ‖rowGrad‖ ^ 2 ≤ (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ^ 2 *
          vecInfNorm (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum fun n _ ↦ hcoord n).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]
    have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ^ 2 *
          vecInfNorm (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)) ^ 2 := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt zero_le_two, Real.sq_sqrt hnn]
    exact (mul_le_mul_of_nonneg_left hnorm_sq (by positivity)).trans_eq (by field_simp [hLpos.ne'])

/-- Sharp bounded-weight corollary of the one-step rowwise norm bound with `exp (2 * c_α)`. -/
theorem sqrt_rowWeightFNorm_gradStep_le_two_exp {N L d : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c_α η : ℝ} (hc : 0 ≤ c_α) (hη : 0 ≤ η)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L) (hx : ∀ i, ‖x i‖ ≤ 1)
    (k : Fin L) (m : Fin d) :
    Real.sqrt (rowWeightFNorm (gradStep σ (deltaScale L) x y η α) k m) ≤
      Real.sqrt (rowWeightFNorm α k m) +
        Real.exp (2 * c_α) * η * Real.sqrt (mseLoss σ (deltaScale L) x y α) := by
  refine (sqrt_rowWeightFNorm_gradStep_le hσ hη x y α k m).trans (add_le_add le_rfl ?_)
  have hitem : ∀ i : Fin N,
      ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ^ 2 *
        vecInfNorm (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)) ^ 2 ≤
        2 * Real.exp (4 * c_α) * sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) :=
    fun i ↦ by
      have hh : ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ≤ Real.exp c_α := by
        simpa using (norm_hiddenState_le_exp hσ hc hα (x i) k.1).trans
          (mul_le_mul_of_nonneg_right (hx i) (Real.exp_pos _).le)
      have hG : vecInfNorm (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)) ≤
          Real.exp c_α * ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ :=
        (vecInfNorm_le_norm _).trans (norm_backpropSens_le hσ hc hα (x i) (y i) (k.1 + 1))
      have hprod := (mul_le_mul hh hG (vecInfNorm_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [← mul_assoc, ← Real.exp_add, show c_α + c_α = 2 * c_α by ring])
      have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (vecInfNorm_nonneg _)) hprod 2
      have hsl : ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ ^ 2 =
          2 * sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) := by
        rw [sampleLoss_def, norm_sub_rev]; ring
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, hsl] at hsq
      rw [show (2 : ℕ) * (2 * c_α) = 4 * c_α by ring] at hsq; linarith
  have hsum : (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ^ 2 *
        vecInfNorm (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)) ^ 2 ≤
      2 * Real.exp (4 * c_α) * mseLoss σ (deltaScale L) x y α := by
    rw [mseLoss_def]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hitem i)
      (by positivity)).trans_eq (by rw [← Finset.mul_sum]; ring)
  have hsqrt : Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ^ 2 *
        vecInfNorm (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)) ^ 2) ≤
      Real.sqrt 2 * Real.exp (2 * c_α) * Real.sqrt (mseLoss σ (deltaScale L) x y α) := by
    refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show Real.exp (4 * c_α) = (Real.exp (2 * c_α)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; ring, Real.sqrt_sq (Real.exp_pos _).le]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  exact (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq (by field_simp [hs2.ne'])

/-- Bounded-weight corollary of the one-step rowwise norm bound matching `exp (2.1 * c_α)`. -/
theorem sqrt_rowWeightFNorm_gradStep_le_of_bounded {N L d : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) {c_α η : ℝ} (hc : 0 ≤ c_α) (hη : 0 ≤ η)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L) (hx : ∀ i, ‖x i‖ ≤ 1)
    (k : Fin L) (m : Fin d) :
    Real.sqrt (rowWeightFNorm (gradStep σ (deltaScale L) x y η α) k m) ≤
      Real.sqrt (rowWeightFNorm α k m) +
        Real.exp (2.1 * c_α) * η * Real.sqrt (mseLoss σ (deltaScale L) x y α) := by
  refine (sqrt_rowWeightFNorm_gradStep_le_two_exp hσ hc hη hα hx k m).trans ?_
  have hexp : Real.exp (2 * c_α) ≤ Real.exp (2.1 * c_α) := Real.exp_le_exp.mpr (by linarith)
  have hmse : 0 ≤ Real.sqrt (mseLoss σ (deltaScale L) x y α) := Real.sqrt_nonneg _
  gcongr

/-! ### 3. Neighbouring-Layer Gradient Difference (`lem:neighbour-grad`, `lemma-g`) -/

/-- Exact second-order remainder vector `ξ_{k,mn}^{x,(L)}` in the neighbouring-layer gradient
difference identity. -/
def neighbourXi {L d : ℕ} (σ : ℝ → ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k + 1 < L) (m n : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  let k₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin L := ⟨k + 1, hk⟩
  let h₀ := hiddenState σ (deltaScale L) α x k; let h₁ := hiddenState σ (deltaScale L) α x (k + 1)
  WithLp.toLp 2 fun r ↦ h₀ n * deriv σ ((weightLayer α k₀ *ᵥ h₀.ofLp) m) *
      deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) r) * α (k₁, r, m) -
    (if r = m then sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp)) n *
      deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) m) else 0)

/-- Definitional expansion of `neighbourXi`. -/
theorem neighbourXi_def {L d : ℕ} (σ : ℝ → ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k + 1 < L) (m n : Fin d) :
    neighbourXi σ α x hk m n =
      let k₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin L := ⟨k + 1, hk⟩
      let h₀ := hiddenState σ (deltaScale L) α x k
      let h₁ := hiddenState σ (deltaScale L) α x (k + 1)
      WithLp.toLp 2 fun r ↦ h₀ n * deriv σ ((weightLayer α k₀ *ᵥ h₀.ofLp) m) *
          deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) r) * α (k₁, r, m) -
        (if r = m then sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp)) n *
          deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) m) else 0) := by rfl

/-- Coordinate evaluation of `neighbourXi`. -/
@[simp, grind =]
theorem neighbourXi_apply {L d : ℕ} (σ : ℝ → ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k + 1 < L) (m n r : Fin d) :
    neighbourXi σ α x hk m n r =
      let k₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin L := ⟨k + 1, hk⟩
      let h₀ := hiddenState σ (deltaScale L) α x k
      let h₁ := hiddenState σ (deltaScale L) α x (k + 1)
      h₀ n * deriv σ ((weightLayer α k₀ *ᵥ h₀.ofLp) m) *
        deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) r) * α (k₁, r, m) -
      (if r = m then sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp)) n *
        deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) m) else 0) := by rfl

private lemma backpropSens_succ_eq {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x y : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k + 1 < L) (m : Fin d) :
    backpropSens σ δ α x y (k + 1) m = backpropSens σ δ α x y (k + 2) m + δ * ∑ r : Fin d,
      deriv σ ((weightLayer α ⟨k + 1, hk⟩ *ᵥ (hiddenState σ δ α x (k + 1)).ofLp) r) *
        α (⟨k + 1, hk⟩, r, m) * backpropSens σ δ α x y (k + 2) r := by
  rw [backpropSens_apply, jacobianMat_lt σ δ α x hk, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  let w : Fin d → ℝ := (jacobianMat σ δ α x (k + 2))ᵀ *ᵥ (resnetOutput σ δ α x - y).ofLp
  change ∑ r : Fin d, (layerJac σ δ α x ⟨k + 1, hk⟩)ᵀ m r * w r = _
  have hsum : ∑ r : Fin d, (layerJac σ δ α x ⟨k + 1, hk⟩)ᵀ m r * w r =
      ∑ r : Fin d, ((if r = m then w m else 0) +
        δ * (deriv σ ((weightLayer α ⟨k + 1, hk⟩ *ᵥ (hiddenState σ δ α x (k + 1)).ofLp) r) *
          α (⟨k + 1, hk⟩, r, m) * backpropSens σ δ α x y (k + 2) r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, layerJac_apply, weightLayer_apply, backpropSens_apply]
    dsimp [w]; split_ifs with hr <;> [subst hr; skip] <;> ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]; simp [w, Finset.sum_ite_eq']

/-- Exact neighbouring-layer gradient difference identity (`lem:neighbour-grad`). -/
theorem gradient_mseLoss_sub_succ_eq {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d)
    {k : ℕ} (hk : k + 1 < L) (m n : Fin d) :
    let k₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin L := ⟨k + 1, hk⟩
    ∇ (mseLoss σ (deltaScale L) x y) α (k₀, m, n) -
      ∇ (mseLoss σ (deltaScale L) x y) α (k₁, m, n) =
      (deltaScale L / (N : ℝ)) * ∑ i : Fin N,
        hiddenState σ (deltaScale L) α (x i) k n *
          (deriv σ ((weightLayer α k₀ *ᵥ (hiddenState σ (deltaScale L) α (x i) k).ofLp) m) -
            deriv σ
              ((weightLayer α k₁ *ᵥ (hiddenState σ (deltaScale L) α (x i) (k + 1)).ofLp) m)) *
          backpropSens σ (deltaScale L) α (x i) (y i) (k + 2) m +
      (deltaScale L ^ 2 / (N : ℝ)) * ∑ i : Fin N,
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (backpropSens σ (deltaScale L) α (x i) (y i) (k + 2))
          (neighbourXi σ α (x i) hk m n) := by
  intro k₀ k₁
  rw [gradient_mseLoss_apply σ (deltaScale L) hσ.contDiff x y α k₀ m n,
    gradient_mseLoss_apply σ (deltaScale L) hσ.contDiff x y α k₁ m n,
    ← mul_sub, ← Finset.sum_sub_distrib]
  have hsample : ∀ i : Fin N,
      hiddenState σ (deltaScale L) α (x i) k₀.1 n *
          deriv σ ((weightLayer α k₀ *ᵥ (hiddenState σ (deltaScale L) α (x i) k₀.1).ofLp) m) *
          backpropSens σ (deltaScale L) α (x i) (y i) (k₀.1 + 1) m -
        hiddenState σ (deltaScale L) α (x i) k₁.1 n *
          deriv σ ((weightLayer α k₁ *ᵥ (hiddenState σ (deltaScale L) α (x i) k₁.1).ofLp) m) *
          backpropSens σ (deltaScale L) α (x i) (y i) (k₁.1 + 1) m =
        hiddenState σ (deltaScale L) α (x i) k n *
            (deriv σ ((weightLayer α k₀ *ᵥ (hiddenState σ (deltaScale L) α (x i) k).ofLp) m) -
              deriv σ ((weightLayer α k₁ *ᵥ
                (hiddenState σ (deltaScale L) α (x i) (k + 1)).ofLp) m)) *
            backpropSens σ (deltaScale L) α (x i) (y i) (k + 2) m +
          deltaScale L * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
            (backpropSens σ (deltaScale L) α (x i) (y i) (k + 2))
            (neighbourXi σ α (x i) hk m n) := fun i ↦ by
    have hh1 : hiddenState σ (deltaScale L) α (x i) (k + 1) n =
        hiddenState σ (deltaScale L) α (x i) k n +
          deltaScale L * sigmaCoordwise σ (WithLp.toLp 2
            (weightLayer α k₀ *ᵥ (hiddenState σ (deltaScale L) α (x i) k).ofLp)) n := by
      rw [hiddenState_succ σ (deltaScale L) α (x i) (Nat.lt_of_succ_lt hk)]; rfl
    change hiddenState σ (deltaScale L) α (x i) k n *
        deriv σ ((weightLayer α k₀ *ᵥ (hiddenState σ (deltaScale L) α (x i) k).ofLp) m) *
        backpropSens σ (deltaScale L) α (x i) (y i) (k + 1) m -
      hiddenState σ (deltaScale L) α (x i) (k + 1) n *
        deriv σ ((weightLayer α k₁ *ᵥ (hiddenState σ (deltaScale L) α (x i) (k + 1)).ofLp) m) *
        backpropSens σ (deltaScale L) α (x i) (y i) (k + 1 + 1) m = _
    rw [show k + 1 + 1 = k + 2 by ring,
      backpropSens_succ_eq σ (deltaScale L) α (x i) (y i) hk m, hh1,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, neighbourXi_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsum_eq : ∑ r : Fin d,
          (hiddenState σ (deltaScale L) α (x i) k n *
            deriv σ ((weightLayer α k₀ *ᵥ (hiddenState σ (deltaScale L) α (x i) k).ofLp) m) *
            deriv σ ((weightLayer α k₁ *ᵥ
              (hiddenState σ (deltaScale L) α (x i) (k + 1)).ofLp) r) * α (k₁, r, m)) *
            backpropSens σ (deltaScale L) α (x i) (y i) (k + 2) r =
        hiddenState σ (deltaScale L) α (x i) k n *
          deriv σ ((weightLayer α k₀ *ᵥ (hiddenState σ (deltaScale L) α (x i) k).ofLp) m) *
          ∑ r : Fin d, deriv σ ((weightLayer α k₁ *ᵥ
              (hiddenState σ (deltaScale L) α (x i) (k + 1)).ofLp) r) *
            α (k₁, r, m) * backpropSens σ (deltaScale L) α (x i) (y i) (k + 2) r := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum_eq]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hsample i, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  congr 1; ring

/-- Repaired squared Euclidean norm bound for the remainder vector `neighbourXi`. -/
theorem norm_neighbourXi_sq_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    (α : ParamSpace L d) (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k + 1 < L)
    (m n : Fin d) :
    let k₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k₁ : Fin L := ⟨k + 1, hk⟩
    ‖neighbourXi σ α x hk m n‖ ^ 2 ≤
      2 * (hiddenState σ (deltaScale L) α x k n) ^ 2 * (∑ r : Fin d, (α (k₁, r, m)) ^ 2) +
      2 * (∑ s : Fin d, (α (k₀, n, s)) ^ 2) * ‖hiddenState σ (deltaScale L) α x k‖ ^ 2 := by
  intro k₀ k₁
  let h₀ := hiddenState σ (deltaScale L) α x k
  let h₁ := hiddenState σ (deltaScale L) α x (k + 1)
  let a : Fin d → ℝ := fun r ↦
    h₀ n * deriv σ ((weightLayer α k₀ *ᵥ h₀.ofLp) m) *
      deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) r) * α (k₁, r, m)
  let b : Fin d → ℝ := fun r ↦
    if r = m then sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp)) n *
      deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) m) else 0
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum_a : ∑ r : Fin d, (a r) ^ 2 ≤ (h₀ n) ^ 2 * ∑ r : Fin d, (α (k₁, r, m)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
    have hd0 : (deriv σ ((weightLayer α k₀ *ᵥ h₀.ofLp) m)) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hσ.abs_deriv_le _) 2
    have hd1 : (deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) r)) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hσ.abs_deriv_le _) 2
    rw [show (a r) ^ 2 = ((h₀ n) ^ 2 * (α (k₁, r, m)) ^ 2) *
        ((deriv σ ((weightLayer α k₀ *ᵥ h₀.ofLp) m)) ^ 2 *
          (deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) r)) ^ 2) by dsimp [a]; ring]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul hd0 hd1 (sq_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hsum_b : ∑ r : Fin d, (b r) ^ 2 ≤ (∑ s : Fin d, (α (k₀, n, s)) ^ 2) * ‖h₀‖ ^ 2 := by
    have hb_sum : ∑ r : Fin d, (b r) ^ 2 =
        (sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp)) n *
          deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) m)) ^ 2 := by
      have hsq : ∀ r : Fin d, (b r) ^ 2 =
          if r = m then (sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp)) n *
            deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) m)) ^ 2 else 0 :=
        fun r ↦ by dsimp [b]; split_ifs <;> simp
      simp_rw [hsq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hb_sum, mul_pow]
    have hs_le : (sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp)) n) ^ 2 ≤
        ((weightLayer α k₀ *ᵥ h₀.ofLp) n) ^ 2 := by
      simpa [sigmaCoordwise_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (hσ.abs_le ((weightLayer α k₀ *ᵥ h₀.ofLp) n)) 2
    have hd1 : (deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) m)) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hσ.abs_deriv_le _) 2
    have hcs : ((weightLayer α k₀ *ᵥ h₀.ofLp) n) ^ 2 ≤
        (∑ s : Fin d, (α (k₀, n, s)) ^ 2) * ‖h₀‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [Matrix.mulVec, dotProduct, weightLayer_apply] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s ↦ α (k₀, n, s)) (fun s ↦ h₀ s)
    exact (mul_le_of_le_one_right (sq_nonneg _) hd1).trans (hs_le.trans hcs)
  have hpt : ∑ r : Fin d, (neighbourXi σ α x hk m n r) ^ 2 ≤
      ∑ r : Fin d, (2 * (a r) ^ 2 + 2 * (b r) ^ 2) := Finset.sum_le_sum fun r _ ↦ by
    change (a r - b r) ^ 2 ≤ _; nlinarith [sq_nonneg (a r + b r)]
  refine hpt.trans ?_; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hsum_a zero_le_two)
    (mul_le_mul_of_nonneg_left hsum_b zero_le_two)).trans_eq (by ring)

private lemma frobenius_norm_of_mul {d : ℕ} (a b : Fin d → ℝ) :
    ‖Matrix.of fun m n ↦ a m * b n‖ = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by simp [mul_pow]

private lemma norm_toLp_mul_le_norm_mul {d : ℕ} (a b : Fin d → ℝ) :
    ‖WithLp.toLp 2 (fun m ↦ a m * b m)‖ ≤ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum fun m _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm
  rw [mul_pow]; exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun r _ ↦ sq_nonneg (b r)) (Finset.mem_univ m)) (sq_nonneg _)

private lemma avg_residual_le {N L d : ℕ} (σ : ℝ → ℝ) (x y : Fin N → EuclideanSpace ℝ (Fin d))
    (α : ParamSpace L d) (hN : 0 < N) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ ≤
      Real.sqrt 2 * Real.sqrt (mseLoss σ (deltaScale L) x y α) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have hcs : (∑ i : Fin N, ‖resnetOutput σ (deltaScale L) α (x i) - y i‖) ^ 2 ≤
      (N : ℝ) * ∑ i : Fin N, ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : Fin N ↦ ‖resnetOutput σ (deltaScale L) α (x i) - y i‖)
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (mseLoss_nonneg σ (deltaScale L) x y α), mseLoss_def]
  have hsl : ∀ i : Fin N, ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ ^ 2 =
      2 * sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) := fun i ↦ by
    rw [sampleLoss_def, norm_sub_rev]; ring
  refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq ?_
  simp_rw [hsl, ← Finset.mul_sum]; field_simp [hNpos.ne']

private lemma hidden_backprop_tele_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) {k : ℕ} (hk : k + 1 < L) :
    ‖hiddenState σ (deltaScale L) α x k‖ * ‖backpropSens σ (deltaScale L) α x y (k + 2)‖ ≤
      Real.exp c_α * ‖resnetOutput σ (deltaScale L) α x - y‖ := by
  have hh_pow : ‖hiddenState σ (deltaScale L) α x k‖ ≤ (1 + c_α / L) ^ k := by
    simpa using (norm_hiddenState_le_pow hσ hα x (Nat.lt_of_succ_lt hk).le).trans
      (mul_le_mul_of_nonneg_left hx (pow_nonneg (by positivity) _))
  have hG_pow : ‖backpropSens σ (deltaScale L) α x y (k + 2)‖ ≤
      (1 + c_α / L) ^ (L - (k + 2)) * ‖resnetOutput σ (deltaScale L) α x - y‖ :=
    (norm_backpropSens_le_l2OpNorm σ (deltaScale L) α x y (k + 2)).trans
      (mul_le_mul_of_nonneg_right (l2OpNorm_jacobianMat_le_pow hσ hc hα x (k + 2)) (norm_nonneg _))
  have hpow : (1 + c_α / L) ^ k * (1 + c_α / L) ^ (L - (k + 2)) ≤ Real.exp c_α := by
    rw [← pow_add]; exact pow_one_add_div_le_exp hc (by omega)
  exact ((mul_le_mul hh_pow hG_pow (norm_nonneg _) (pow_nonneg (by positivity) _)).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))

private lemma norm_neighbour_termI_sample_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) {k : ℕ} (hk : k + 1 < L) :
    let k₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin L := ⟨k + 1, hk⟩
    let h₀ := hiddenState σ (deltaScale L) α x k
    let h₁ := hiddenState σ (deltaScale L) α x (k + 1)
    let G₂ := backpropSens σ (deltaScale L) α x y (k + 2)
    ‖Matrix.of fun m n ↦ (deriv σ ((weightLayer α k₀ *ᵥ h₀.ofLp) m) -
          deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) m)) * G₂ m * h₀ n‖ ≤
      Real.exp (2 * c_α) * (‖weightLayer α k₁ - weightLayer α k₀‖ +
        c_α ^ 2 * (L : ℝ)⁻¹ * (Real.sqrt L)⁻¹) * ‖resnetOutput σ (deltaScale L) α x - y‖ := by
  intro k₀ k₁ h₀ h₁ G₂; have hL : 0 < L := by omega
  let dot₀ : Fin d → ℝ := fun m ↦ deriv σ ((weightLayer α k₀ *ᵥ h₀.ofLp) m)
  let dot₁ : Fin d → ℝ := fun m ↦ deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) m)
  rw [show (Matrix.of fun m n ↦ (dot₀ m - dot₁ m) * G₂ m * h₀ n) =
    Matrix.of fun m n ↦ ((dot₀ m - dot₁ m) * G₂ m) * h₀ n from rfl, frobenius_norm_of_mul]
  have hdot_le : ‖WithLp.toLp 2 (fun m ↦ dot₀ m - dot₁ m)‖ ≤
      ‖WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp - weightLayer α k₁ *ᵥ h₁.ofLp)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.real_norm_sq_eq, Pi.sub_apply]
    exact Finset.sum_le_sum fun m _ ↦ by
      simpa [dot₀, dot₁, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (hσ.abs_deriv_sub_le ((weightLayer α k₀ *ᵥ h₀.ofLp) m)
          ((weightLayer α k₁ *ᵥ h₁.ofLp) m)) 2
  have harg_split : WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp - weightLayer α k₁ *ᵥ h₁.ofLp) =
      WithLp.toLp 2 ((weightLayer α k₀ - weightLayer α k₁) *ᵥ h₀.ofLp) -
        WithLp.toLp 2 (weightLayer α k₁ *ᵥ (h₁ - h₀).ofLp) := by
    ext m; simp [Matrix.sub_mulVec, Matrix.mulVec_sub]
  have hw1 : l2OpNorm (weightLayer α k₁) ≤ c_α * (Real.sqrt L)⁻¹ := by
    simpa [deltaScale_of_pos hL] using
      (l2OpNorm_le_frobenius _).trans ((norm_weightLayer_le_weightMaxFrobNorm α k₁).trans hα)
  have hdiff_h : ‖h₁ - h₀‖ ≤ c_α * (L : ℝ)⁻¹ * ‖h₀‖ := by
    let s₀ := sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp))
    have heq : h₁ - h₀ = deltaScale L • s₀ := by
      dsimp [h₁, h₀, s₀]; rw [hiddenState_succ σ (deltaScale L) α x (Nat.lt_of_succ_lt hk)]; abel
    have hs0 : ‖s₀‖ ≤ (c_α * deltaScale L) * ‖h₀‖ :=
      (norm_sigmaCoordwise_le hσ _).trans ((norm_toLp_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_right ((l2OpNorm_le_frobenius _).trans
          ((norm_weightLayer_le_weightMaxFrobNorm α k₀).trans hα)) (norm_nonneg _)))
    rw [heq, norm_smul, Real.norm_of_nonneg (deltaScale_nonneg L)]
    exact (mul_le_mul_of_nonneg_left hs0 (deltaScale_nonneg L)).trans_eq
      (by rw [show deltaScale L * (c_α * deltaScale L * ‖h₀‖) = c_α * deltaScale L ^ 2 * ‖h₀‖
        by ring, deltaScale_sq hL])
  have hp1 : ‖WithLp.toLp 2 ((weightLayer α k₀ - weightLayer α k₁) *ᵥ h₀.ofLp)‖ ≤
      ‖weightLayer α k₁ - weightLayer α k₀‖ * ‖h₀‖ := by
    refine (norm_toLp_mulVec_le _ _).trans ?_; rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (l2OpNorm_le_frobenius _) (norm_nonneg _)
  have hp2 : ‖WithLp.toLp 2 (weightLayer α k₁ *ᵥ (h₁ - h₀).ofLp)‖ ≤
      c_α ^ 2 * (L : ℝ)⁻¹ * (Real.sqrt L)⁻¹ * ‖h₀‖ :=
    (norm_toLp_mulVec_le _ _).trans ((mul_le_mul hw1 hdiff_h (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have harg_le : ‖WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp - weightLayer α k₁ *ᵥ h₁.ofLp)‖ ≤
      (‖weightLayer α k₁ - weightLayer α k₀‖ + c_α ^ 2 * (L : ℝ)⁻¹ * (Real.sqrt L)⁻¹) * ‖h₀‖ := by
    rw [harg_split]; exact (norm_sub_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  have hh_exp : ‖h₀‖ ≤ Real.exp c_α := by
    simpa [h₀] using (norm_hiddenState_le_exp hσ hc hα x k).trans
      (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)
  have hprod_le : ‖h₀‖ * ‖h₀‖ * ‖G₂‖ ≤
      Real.exp (2 * c_α) * ‖resnetOutput σ (deltaScale L) α x - y‖ := by
    have h1 := mul_le_mul hh_exp (hidden_backprop_tele_le (y := y) hσ hc hα hx hk)
      (by positivity) (Real.exp_pos _).le
    rwa [← mul_assoc, ← mul_assoc, ← Real.exp_add, show c_α + c_α = 2 * c_α by ring] at h1
  have hnorm_mul : ‖WithLp.toLp 2 fun m ↦ (dot₀ m - dot₁ m) * G₂ m‖ * ‖h₀‖ ≤
      (‖weightLayer α k₁ - weightLayer α k₀‖ + c_α ^ 2 * (L : ℝ)⁻¹ * (Real.sqrt L)⁻¹) *
        (‖h₀‖ * ‖h₀‖ * ‖G₂‖) :=
    (mul_le_mul_of_nonneg_right ((norm_toLp_mul_le_norm_mul (fun m ↦ dot₀ m - dot₁ m) G₂).trans
      (mul_le_mul_of_nonneg_right (hdot_le.trans harg_le) (norm_nonneg _)))
      (norm_nonneg _)).trans_eq (by ring)
  exact hnorm_mul.trans ((mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring))

private lemma norm_neighbour_termII_sample_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) {k : ℕ} (hk : k + 1 < L) :
    ‖Matrix.of fun m n ↦ @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (backpropSens σ (deltaScale L) α x y (k + 2)) (neighbourXi σ α x hk m n)‖ ≤
      2 * c_α * (Real.sqrt L)⁻¹ * Real.exp c_α * ‖resnetOutput σ (deltaScale L) α x - y‖ := by
  let k₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin L := ⟨k + 1, hk⟩
  have hL : 0 < L := by omega
  let h₀ := hiddenState σ (deltaScale L) α x k; let h₁ := hiddenState σ (deltaScale L) α x (k + 1)
  let G₂ := backpropSens σ (deltaScale L) α x y (k + 2)
  let dot₀ : Fin d → ℝ := fun m ↦ deriv σ ((weightLayer α k₀ *ᵥ h₀.ofLp) m)
  let dot₁ : Fin d → ℝ := fun m ↦ deriv σ ((weightLayer α k₁ *ᵥ h₁.ofLp) m)
  let s₀ := sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α k₀ *ᵥ h₀.ofLp))
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun m ↦ dot₁ m * G₂ m
  let u : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun m ↦ dot₀ m * ((weightLayer α k₁)ᵀ *ᵥ v.ofLp) m
  have hmat_eq : (Matrix.of fun m n ↦ @inner ℝ (EuclideanSpace ℝ (Fin d)) _ G₂
        (neighbourXi σ α x hk m n)) =
      (Matrix.of fun m n ↦ u m * h₀ n) - (Matrix.of fun m n ↦ v m * s₀ n) := by
    ext m n; simp only [Matrix.of_apply, Matrix.sub_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, neighbourXi_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hu_def : u m = dot₀ m * ∑ r : Fin d, α (k₁, r, m) * (dot₁ r * G₂ r) := by
      dsimp [u, v]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weightLayer_apply]
    rw [hu_def, Finset.mul_sum, Finset.sum_mul]; congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp [h₀, h₁, dot₀, dot₁]; ring
    · dsimp [v, s₀, h₀, h₁, dot₀, dot₁]; ring
  have hv_norm : ‖v‖ ≤ ‖G₂‖ :=
    norm_pointwise_mul_le_of_abs_le_one dot₁ (fun m ↦ G₂ m) (fun m ↦ hσ.abs_deriv_le _)
  have hw_le : ∀ j : Fin L, l2OpNorm (weightLayer α j) ≤ c_α * (Real.sqrt L)⁻¹ := fun j ↦ by
    simpa [deltaScale_of_pos hL] using
      (l2OpNorm_le_frobenius _).trans ((norm_weightLayer_le_weightMaxFrobNorm α j).trans hα)
  have hu_norm : ‖u‖ ≤ c_α * (Real.sqrt L)⁻¹ * ‖G₂‖ := by
    refine (norm_pointwise_mul_le_of_abs_le_one dot₀
      (fun m ↦ ((weightLayer α k₁)ᵀ *ᵥ v.ofLp) m) (fun m ↦ hσ.abs_deriv_le _)).trans ?_
    refine ((norm_toLp_mulVec_le _ _).trans ?_).trans
      (mul_le_mul_of_nonneg_left hv_norm (by positivity))
    rw [l2OpNorm_transpose]; exact mul_le_mul_of_nonneg_right (hw_le k₁) (norm_nonneg v)
  have hs0_norm : ‖s₀‖ ≤ c_α * (Real.sqrt L)⁻¹ * ‖h₀‖ :=
    (norm_sigmaCoordwise_le hσ _).trans ((norm_toLp_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_right (hw_le k₀) (norm_nonneg _)))
  rw [hmat_eq]; refine (norm_sub_le _ _).trans ?_
  rw [frobenius_norm_of_mul, frobenius_norm_of_mul]
  have hsum_uv : ‖WithLp.toLp 2 u.ofLp‖ * ‖WithLp.toLp 2 h₀.ofLp‖ +
      ‖WithLp.toLp 2 v.ofLp‖ * ‖WithLp.toLp 2 s₀.ofLp‖ ≤
      2 * c_α * (Real.sqrt L)⁻¹ * (‖h₀‖ * ‖G₂‖) :=
    (add_le_add (mul_le_mul_of_nonneg_right (hu_norm : ‖WithLp.toLp 2 u.ofLp‖ ≤ _) (norm_nonneg _))
      (mul_le_mul (hv_norm : ‖WithLp.toLp 2 v.ofLp‖ ≤ _) (hs0_norm : ‖WithLp.toLp 2 s₀.ofLp‖ ≤ _)
        (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  exact hsum_uv.trans ((mul_le_mul_of_nonneg_left
    (hidden_backprop_tele_le (y := y) hσ hc hα hx hk) (by positivity)).trans_eq (by ring))

/-- Clean dimension-free neighbouring-layer gradient Frobenius norm bound. -/
theorem norm_grad_layer_sub_succ_le {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) {k : ℕ} (hk : k + 1 < L) :
    ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) ⟨k + 1, hk⟩ -
        weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) ⟨k, Nat.lt_of_succ_lt hk⟩‖ ≤
      Real.sqrt 2 * Real.exp (2 * c_α) * (Real.sqrt L)⁻¹ *
        ‖weightLayer α ⟨k + 1, hk⟩ - weightLayer α ⟨k, Nat.lt_of_succ_lt hk⟩‖ *
        Real.sqrt (mseLoss σ (deltaScale L) x y α) +
      Real.sqrt 2 * c_α * Real.exp (2 * c_α) * (c_α * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹) *
        (L : ℝ)⁻¹ * Real.sqrt (mseLoss σ (deltaScale L) x y α) := by
  let k₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin L := ⟨k + 1, hk⟩
  have hL : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL; rw [norm_sub_rev]
  by_cases hN : N = 0
  · subst hN
    have hzero : weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k₀ -
        weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k₁ = 0 := by
      ext m n; simp [weightLayer_apply, gradient_mseLoss_apply σ (deltaScale L) hσ.contDiff x y α]
    rw [hzero, norm_zero]; positivity
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    let tI : Fin N → Matrix (Fin d) (Fin d) ℝ := fun i ↦ Matrix.of fun m n ↦
      (deriv σ ((weightLayer α k₀ *ᵥ (hiddenState σ (deltaScale L) α (x i) k).ofLp) m) -
        deriv σ ((weightLayer α k₁ *ᵥ (hiddenState σ (deltaScale L) α (x i) (k + 1)).ofLp) m)) *
        backpropSens σ (deltaScale L) α (x i) (y i) (k + 2) m *
        hiddenState σ (deltaScale L) α (x i) k n
    let tII : Fin N → Matrix (Fin d) (Fin d) ℝ := fun i ↦ Matrix.of fun m n ↦
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (backpropSens σ (deltaScale L) α (x i) (y i) (k + 2)) (neighbourXi σ α (x i) hk m n)
    let termI : Matrix (Fin d) (Fin d) ℝ := (deltaScale L / (N : ℝ)) • ∑ i : Fin N, tI i
    let termII : Matrix (Fin d) (Fin d) ℝ := (deltaScale L ^ 2 / (N : ℝ)) • ∑ i : Fin N, tII i
    have hsplit : weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k₀ -
        weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k₁ = termI + termII := by
      ext m n; simp only [Matrix.sub_apply, weightLayer_apply, Matrix.add_apply, termI, termII,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, tI, tII, Matrix.of_apply]
      rw [gradient_mseLoss_sub_succ_eq hσ x y α hk m n]
      congr 1; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
    have havg := avg_residual_le σ x y α (Nat.pos_of_ne_zero hN)
    have hsum_res : (deltaScale L / (N : ℝ)) * ∑ i : Fin N, Real.exp (2 * c_α) *
          (‖weightLayer α k₁ - weightLayer α k₀‖ + c_α ^ 2 * (L : ℝ)⁻¹ * (Real.sqrt L)⁻¹) *
          ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ =
        (Real.sqrt L)⁻¹ * Real.exp (2 * c_α) *
          (‖weightLayer α k₁ - weightLayer α k₀‖ + c_α ^ 2 * (L : ℝ)⁻¹ * (Real.sqrt L)⁻¹) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖resnetOutput σ (deltaScale L) α (x i) - y i‖) := by
      rw [← Finset.mul_sum, deltaScale_of_pos hL]; ring
    have htermI : ‖termI‖ ≤ Real.sqrt 2 * Real.exp (2 * c_α) * (Real.sqrt L)⁻¹ *
          ‖weightLayer α k₁ - weightLayer α k₀‖ * Real.sqrt (mseLoss σ (deltaScale L) x y α) +
        Real.sqrt 2 * c_α ^ 2 * Real.exp (2 * c_α) * (L : ℝ)⁻¹ ^ 2 *
          Real.sqrt (mseLoss σ (deltaScale L) x y α) := by
      have hsqL : (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹ = (L : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hLpos.le]
      have hd_nn : 0 ≤ deltaScale L / (N : ℝ) := div_nonneg (deltaScale_nonneg L) hNpos.le
      rw [show termI = (deltaScale L / (N : ℝ)) • ∑ i : Fin N, tI i from rfl, norm_smul,
        Real.norm_of_nonneg hd_nn]
      have hs1 := (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        norm_neighbour_termI_sample_le hσ hc hα (hx i) hk)) hd_nn).trans_eq hsum_res
      refine (hs1.trans (mul_le_mul_of_nonneg_left havg (by positivity))).trans_eq ?_
      rw [show (Real.sqrt L)⁻¹ * Real.exp (2 * c_α) *
            (‖weightLayer α k₁ - weightLayer α k₀‖ + c_α ^ 2 * (L : ℝ)⁻¹ * (Real.sqrt L)⁻¹) *
            (Real.sqrt 2 * Real.sqrt (mseLoss σ (deltaScale L) x y α)) =
          Real.sqrt 2 * Real.exp (2 * c_α) * (Real.sqrt L)⁻¹ *
            ‖weightLayer α k₁ - weightLayer α k₀‖ * Real.sqrt (mseLoss σ (deltaScale L) x y α) +
          Real.sqrt 2 * c_α ^ 2 * Real.exp (2 * c_α) * (L : ℝ)⁻¹ *
            ((Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹) *
            Real.sqrt (mseLoss σ (deltaScale L) x y α) by ring, hsqL]; ring
    have htermII : ‖termII‖ ≤ 2 * Real.sqrt 2 * c_α * Real.exp (2 * c_α) * (Real.sqrt L)⁻¹ *
        (L : ℝ)⁻¹ * Real.sqrt (mseLoss σ (deltaScale L) x y α) := by
      have hexp_le : Real.exp c_α ≤ Real.exp (2 * c_α) := Real.exp_le_exp.mpr (by linarith)
      have hmse : 0 ≤ Real.sqrt (mseLoss σ (deltaScale L) x y α) := Real.sqrt_nonneg _
      have hd2_nn : 0 ≤ deltaScale L ^ 2 / (N : ℝ) := div_nonneg (sq_nonneg _) hNpos.le
      rw [show termII = (deltaScale L ^ 2 / (N : ℝ)) • ∑ i : Fin N, tII i from rfl, norm_smul,
        Real.norm_of_nonneg hd2_nn]
      have hsum_res2 : (deltaScale L ^ 2 / (N : ℝ)) * ∑ i : Fin N, 2 * c_α * (Real.sqrt L)⁻¹ *
            Real.exp c_α * ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ =
          2 * c_α * (Real.sqrt L)⁻¹ * Real.exp c_α * (L : ℝ)⁻¹ *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖resnetOutput σ (deltaScale L) α (x i) - y i‖) := by
        rw [← Finset.mul_sum, deltaScale_sq hL]; ring
      have hs2 := (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        norm_neighbour_termII_sample_le hσ hc hα (hx i) hk)) hd2_nn).trans_eq hsum_res2
      exact (hs2.trans (mul_le_mul_of_nonneg_left havg (by positivity))).trans
        (by rw [show 2 * c_α * (Real.sqrt L)⁻¹ * Real.exp c_α * (L : ℝ)⁻¹ *
            (Real.sqrt 2 * Real.sqrt (mseLoss σ (deltaScale L) x y α)) =
            2 * Real.sqrt 2 * c_α * Real.exp c_α * (Real.sqrt L)⁻¹ * (L : ℝ)⁻¹ *
              Real.sqrt (mseLoss σ (deltaScale L) x y α) by ring]; gcongr)
    exact (hsplit ▸ norm_add_le termI termII).trans ((add_le_add htermI htermII).trans_eq (by ring))

/-- Linearized neighbouring-layer difference recurrence (`√g_k`) under gradient descent. -/
theorem sqrt_layerDiffGNorm_gradStep_le {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α η : ℝ} (hc : 0 ≤ c_α) (hη : 0 ≤ η)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L) (hx : ∀ i, ‖x i‖ ≤ 1)
    {k : ℕ} (hk : k + 1 < L) :
    Real.sqrt (layerDiffGNorm (gradStep σ (deltaScale L) x y η α) k hk) ≤
      Real.sqrt (layerDiffGNorm α k hk) *
        (1 + Real.sqrt 2 * Real.exp (2 * c_α) * η * (Real.sqrt L)⁻¹ *
          Real.sqrt (mseLoss σ (deltaScale L) x y α)) +
      c_α * Real.exp (2 * c_α) * (c_α * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹) * η *
        Real.sqrt (mseLoss σ (deltaScale L) x y α) := by
  let k₀ : Fin L := ⟨k, Nat.lt_of_succ_lt hk⟩; let k₁ : Fin L := ⟨k + 1, hk⟩
  have hL : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hdiff_eq : weightLayer (gradStep σ (deltaScale L) x y η α) k₁ -
        weightLayer (gradStep σ (deltaScale L) x y η α) k₀ =
      (weightLayer α k₁ - weightLayer α k₀) -
        η • (weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k₁ -
          weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k₀) := by
    rw [gradStep_def, weightLayer_sub, weightLayer_sub, weightLayer_smul, weightLayer_smul,
      smul_sub]; abel
  have htri : Real.sqrt (layerDiffGNorm (gradStep σ (deltaScale L) x y η α) k hk) ≤
      Real.sqrt (layerDiffGNorm α k hk) + ((L : ℝ) / Real.sqrt 2) * η *
        ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k₁ -
          weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k₀‖ := by
    rw [sqrt_layerDiffGNorm_eq, sqrt_layerDiffGNorm_eq, hdiff_eq]
    have hnorm := (norm_sub_le (weightLayer α k₁ - weightLayer α k₀)
      (η • (weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k₁ -
        weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k₀))).trans_eq
      (by rw [norm_smul, Real.norm_of_nonneg hη])
    exact (mul_le_mul_of_nonneg_left hnorm (div_nonneg hLpos.le hs2pos.le)).trans_eq (by ring)
  refine (htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (norm_grad_layer_sub_succ_le (y := y) hσ hc hα hx hk)
    (mul_nonneg (div_nonneg hLpos.le hs2pos.le) hη)))).trans_eq ?_
  rw [sqrt_layerDiffGNorm_eq]; field_simp [hLpos.ne', hs2pos.ne']; ring

/-- Repaired quadratic neighbouring-layer difference recurrence (`lemma-g`) with explicit
quadratic residual. -/
theorem layerDiffGNorm_gradStep_le {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α η : ℝ} (hc : 0 ≤ c_α) (hη : 0 ≤ η)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L) (hx : ∀ i, ‖x i‖ ≤ 1)
    {k : ℕ} (hk : k + 1 < L) :
    let m := 1 + Real.sqrt 2 * Real.exp (2 * c_α) * η * (Real.sqrt L)⁻¹ *
      Real.sqrt (mseLoss σ (deltaScale L) x y α)
    let b := c_α * Real.exp (2 * c_α) * (c_α * (L : ℝ)⁻¹ + 2 * (Real.sqrt L)⁻¹) * η *
      Real.sqrt (mseLoss σ (deltaScale L) x y α)
    layerDiffGNorm (gradStep σ (deltaScale L) x y η α) k hk ≤
      layerDiffGNorm α k hk * m ^ 2 + 2 * (Real.sqrt (layerDiffGNorm α k hk) * m) * b +
        b ^ 2 := by
  intro m b
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (sqrt_layerDiffGNorm_gradStep_le (y := y) hσ hc hη hα hx hk) 2
  rw [Real.sq_sqrt (layerDiffGNorm_nonneg _ k hk)] at hsq
  refine hsq.trans_eq ?_
  rw [show (Real.sqrt (layerDiffGNorm α k hk) * m + b) ^ 2 =
    Real.sqrt (layerDiffGNorm α k hk) ^ 2 * m ^ 2 +
      2 * (Real.sqrt (layerDiffGNorm α k hk) * m) * b + b ^ 2 by ring,
    Real.sq_sqrt (layerDiffGNorm_nonneg α k hk)]

/-! ### 4. Discrete Loss Gronwall Bound (`bound-loss-function`) -/

private lemma gradStep_taylor_le_of_segment_hessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {x₀ : E} {η H : ℝ}
    (hhess : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ (∇ f) (x₀ - (s * η) • ∇ f x₀)‖ ≤ H) :
    f (x₀ - η • ∇ f x₀) ≤ f x₀ - η * ‖∇ f x₀‖ ^ 2 + (H / 2) * η ^ 2 * ‖∇ f x₀‖ ^ 2 := by
  let v : E := -(η • ∇ f x₀); let γ : ℝ → E := fun s ↦ x₀ + s • v
  have hγ_eq : ∀ s : ℝ, γ s = x₀ - (s * η) • ∇ f x₀ := fun s ↦ by
    simp [γ, v, smul_neg, smul_smul, sub_eq_add_neg]
  have hf_diff : ∀ z : E, DifferentiableAt ℝ f z := fun z ↦
    (hf.differentiable (by norm_num)).differentiableAt
  have hgrad_cd : ContDiff ℝ 1 (∇ f) := hf.gradient_right (m := 1) le_rfl
  have hgrad_diff : ∀ z : E, DifferentiableAt ℝ (∇ f) z := fun z ↦
    (hgrad_cd.differentiable one_ne_zero).differentiableAt
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ v s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const v).const_add x₀
  have hγ_cont : Continuous (fun s ↦ @inner ℝ E _ (∇ f (γ s)) v) :=
    (hgrad_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hint_fn : IntervalIntegrable (fun s ↦ @inner ℝ E _ (∇ f (γ s)) v)
      MeasureTheory.volume 0 1 := hγ_cont.intervalIntegrable 0 1
  have hftc : f (x₀ + v) - f x₀ = ∫ s in (0 : ℝ)..1, @inner ℝ E _ (∇ f (γ s)) v := by
    have hcomp : ∀ s : ℝ, HasDerivAt (fun u ↦ f (γ u)) (@inner ℝ E _ (∇ f (γ s)) v) s := fun s ↦ by
      have h1 := ((hf_diff (γ s)).hasFDerivAt).comp_hasDerivAt s (hγ_deriv s)
      rwa [← inner_gradient_left] at h1
    simpa [γ] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hcomp s) hint_fn).symm
  have hsub : f (x₀ - η • ∇ f x₀) - f x₀ - @inner ℝ E _ (∇ f x₀) v =
      ∫ s in (0 : ℝ)..1, (@inner ℝ E _ (∇ f (γ s)) v - @inner ℝ E _ (∇ f x₀) v) := by
    rw [show x₀ - η • ∇ f x₀ = x₀ + v by dsimp [v]; abel, hftc,
      intervalIntegral.integral_sub hint_fn (continuous_const.intervalIntegrable 0 1)]; simp
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |@inner ℝ E _ (∇ f (γ s)) v - @inner ℝ E _ (∇ f x₀) v| ≤ H * s * ‖v‖ ^ 2 := fun s hs ↦ by
    rw [← inner_sub_left]
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu ↦ (((hgrad_diff (γ u)).hasFDerivAt).comp_hasDerivAt u
        (hγ_deriv u)).hasDerivWithinAt)
      (fun u hu ↦ ((fderiv ℝ (∇ f) (γ u)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hγ_eq u ▸ hhess u ⟨hu.1, hu.2.le.trans hs.2⟩)
          (norm_nonneg v))) s ⟨hs.1, le_rfl⟩
    simp only [Function.comp_apply, sub_zero] at hmv; rw [show γ 0 = x₀ by simp [γ]] at hmv
    exact ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hmv (norm_nonneg v))).trans_eq (by ring)
  have hint_abs : |f (x₀ - η • ∇ f x₀) - f x₀ - @inner ℝ E _ (∇ f x₀) v| ≤ (H / 2) * ‖v‖ ^ 2 := by
    rw [hsub]
    have hint_poly : IntervalIntegrable (fun s : ℝ ↦ H * s * ‖v‖ ^ 2)
        MeasureTheory.volume 0 1 :=
      ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1
    have hint_lhs : IntervalIntegrable
        (fun s ↦ |@inner ℝ E _ (∇ f (γ s)) v - @inner ℝ E _ (∇ f x₀) v|)
        MeasureTheory.volume 0 1 := (hγ_cont.sub continuous_const).abs.intervalIntegrable 0 1
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_poly hbound).trans_eq ?_)
    have h1 : ∫ s in (0 : ℝ)..1, H * s * ‖v‖ ^ 2 = (H * ‖v‖ ^ 2) * ∫ s in (0 : ℝ)..1, s := by
      have heq : (fun s : ℝ ↦ H * s * ‖v‖ ^ 2) = fun s ↦ (H * ‖v‖ ^ 2) * s := by ext s; ring
      rw [heq, intervalIntegral.integral_const_mul]
    have h2 : ∫ s in (0 : ℝ)..1, s = (1 / 2 : ℝ) := by
      have hid : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := fun s ↦ by
        simpa [pow_two, one_mul, mul_one, add_halves] using
          ((hasDerivAt_id' s).mul (hasDerivAt_id' s)).div_const (2 : ℝ)
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hid s)
        (continuous_id.intervalIntegrable 0 1)
    rw [h1, h2]; ring
  have hinner : @inner ℝ E _ (∇ f x₀) v = -(η * ‖∇ f x₀‖ ^ 2) := by
    simp [v, inner_neg_right, inner_smul_right]
  have hv_sq : ‖v‖ ^ 2 = η ^ 2 * ‖∇ f x₀‖ ^ 2 := by
    simp [v, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hupper := (le_abs_self _).trans hint_abs
  rw [hinner, hv_sq] at hupper; linarith

private lemma exp_le_quad_of_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + (3 / 4 : ℝ) * x ^ 2 := by
  have hb := Real.exp_bound' hx0 hx1 (n := 2) zero_lt_two
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
    Nat.cast_one, div_one, pow_one, Nat.cast_ofNat] at hb; linarith

private lemma quad_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
    Nat.cast_one, div_one, pow_one] at h; norm_num at h; linarith

private lemma exp_neg_le_quad_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hc : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
      Nat.cast_one, div_one, pow_one] at h; norm_num at h; linarith
  have hnn : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have hle : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
    rw [show (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) =
      1 + x ^ 3 / 6 + x ^ 4 / 12 + x ^ 5 / 12 by ring]
    linarith [pow_nonneg hx 3, sq_nonneg (x ^ 2), pow_nonneg hx 5]
  rw [Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    (by simpa [mul_comm] using hle.trans (mul_le_mul_of_nonneg_left hc hnn))

private lemma sqrt_two_le : Real.sqrt 2 ≤ 1415 / 1000 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma inv_sqrt_two_le : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
  rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr zero_lt_two)]
  linarith [Real.le_sqrt_of_sq_le (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 2)]

private lemma mseLoss_le_two_exp {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    mseLoss σ (deltaScale L) x y α ≤ 2 * Real.exp (2 * c_α) := by
  by_cases hN : N = 0
  · subst hN; rw [mseLoss_def]
    simp only [CharP.cast_eq_zero, _root_.inv_zero, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero]
    positivity
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN); rw [mseLoss_def]
    have hitem : ∀ i : Fin N,
        sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) ≤ 2 * Real.exp (2 * c_α) :=
      fun i ↦ by
        rw [sampleLoss_def, resnetOutput_def]
        have hyhat : ‖hiddenState σ (deltaScale L) α (x i) L‖ ≤ Real.exp c_α := by
          simpa using (norm_hiddenState_le_exp hσ hc hα (x i) L).trans
            (mul_le_mul_of_nonneg_right (hx i) (Real.exp_pos _).le)
        have hdiff := pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hy i) hyhat)) 2
        have hexp2 : Real.exp c_α ^ 2 = Real.exp (2 * c_α) := by rw [← Real.exp_nat_mul]; simp
        have h1 : (1 : ℝ) ≤ Real.exp c_α := Real.one_le_exp hc
        nlinarith [sq_nonneg (Real.exp c_α - 1)]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hitem i)
      (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hNpos.ne', one_mul])

private lemma segment_hessian_mul_exp_le_of_ct_small {c : ℝ} (hc0 : 0 < c) (hc12 : c ≤ 1 / 2) :
    let ctilde : ℝ := c * (1 + Real.exp (-1.2 * c))
    (3 * Real.exp (2 * ctilde) + Real.sqrt 2 * Real.exp (4 * ctilde) +
        ((ctilde ^ 2 + ctilde) / Real.sqrt 2) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde)) *
      Real.exp (2 * c) ≤ 5 * Real.exp (8.5 * c) := by
  intro ctilde; have hct0 : 0 ≤ ctilde := by positivity
  have he_neg : Real.exp (-1.2 * c) ≤ 1 - 1.2 * c + 0.72 * c ^ 2 := by
    simpa [show -1.2 * c = -(1.2 * c) by ring, show (1.2 * c) ^ 2 / 2 = 0.72 * c ^ 2 by ring]
      using exp_neg_le_quad_of_nonneg (x := 1.2 * c) (by positivity)
  have hct_poly : ctilde ≤ c * (2 - 1.2 * c + 0.72 * c ^ 2) := by
    dsimp [ctilde]; nlinarith [hc0.le]
  have hct2 : ctilde ≤ 2 * c := by nlinarith [sq_nonneg c, mul_nonneg hc0.le (sub_nonneg.mpr hc12)]
  have hexp_diff : 4 * ctilde + 2 * c - 8.5 * c ≤ 1 / 5 := by
    have h1 : 4 * ctilde + 2 * c - 8.5 * c ≤ 1.5 * c - 3.36 * c ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc12)]
    linarith [sq_nonneg (c - 25 / 112)]
  have ht2 : Real.sqrt 2 * Real.exp (4 * ctilde) * Real.exp (2 * c) ≤
      (7 / 4 : ℝ) * Real.exp (8.5 * c) := by
    have he15 : Real.exp (4 * ctilde + 2 * c - 8.5 * c) ≤ 123 / 100 := by
      linarith [(Real.exp_le_exp.mpr hexp_diff).trans
        (exp_le_quad_of_unit (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num))]
    have hmul : Real.sqrt 2 * Real.exp (4 * ctilde + 2 * c - 8.5 * c) ≤ 7 / 4 := by
      nlinarith [mul_le_mul sqrt_two_le he15 (Real.exp_pos _).le (by norm_num)]
    have heq : Real.sqrt 2 * Real.exp (4 * ctilde) * Real.exp (2 * c) =
        (Real.sqrt 2 * Real.exp (4 * ctilde + 2 * c - 8.5 * c)) * Real.exp (8.5 * c) := by
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
    exact heq ▸ mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  have he2c : Real.exp (2 * c) ≤ 1 + 2 * c + 3 * c ^ 2 := by
    linarith [exp_le_quad_of_unit (x := 2 * c) (by linarith) (by linarith)]
  have ht13_pre : 3 + ((ctilde ^ 2 + ctilde) / Real.sqrt 2) * (1 + Real.exp ctilde) ≤
      (13 / 4 : ℝ) * Real.exp (2.5 * c) := by
    have h4c : ctilde ^ 2 + ctilde ≤ 4 * c := by
      have hsq := pow_le_pow_left₀ hct0 hct2 2; nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr hc12)]
    have hdiv : (ctilde ^ 2 + ctilde) / Real.sqrt 2 ≤ 3 * c := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul h4c inv_sqrt_two_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (by positivity)).trans_eq (by ring)
    have h1ec : 1 + Real.exp ctilde ≤ 2 + 3.5 * c := by
      have hct_le : Real.exp ctilde ≤ Real.exp (2 * c) := Real.exp_le_exp.mpr hct2
      nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr hc12)]
    have hq25 := quad_le_exp_of_nonneg (x := 2.5 * c) (by positivity)
    have hp := mul_le_mul hdiv h1ec (by positivity) (by positivity)
    nlinarith [sq_nonneg c, mul_nonneg hc0.le (sub_nonneg.mpr hc12)]
  have he6c : Real.exp (2 * ctilde) * Real.exp (2 * c) ≤ Real.exp (6 * c) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have ht13 : (3 * Real.exp (2 * ctilde) +
        ((ctilde ^ 2 + ctilde) / Real.sqrt 2) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde)) *
      Real.exp (2 * c) ≤ (13 / 4 : ℝ) * Real.exp (8.5 * c) :=
    ((mul_le_mul ht13_pre he6c (by positivity) (by positivity)).trans_eq' (by ring)).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  linarith [ht13, ht2]

private lemma segment_hessian_mul_exp_le_of_ct_large {L : ℕ} {c ctilde : ℝ} (hc12 : 1 / 2 ≤ c)
    (hL : 5 * c ≤ L) (hct : ctilde ≤ (8 / 5 : ℝ) * c) (hct0 : 0 ≤ ctilde) :
    (3 * Real.exp (2 * ctilde) + Real.sqrt 2 * Real.exp (4 * ctilde) +
        ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde)) *
      Real.exp (2 * c) ≤ 5 * Real.exp (8.5 * c) := by
  have hc0 : 0 < c := by linarith
  set s := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc0; have hs_sq : s ^ 2 = c := Real.sq_sqrt hc0.le
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtL : Real.sqrt 5 * s ≤ Real.sqrt L := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hL
  have ht1 : 3 * Real.exp (2 * ctilde + 2 * c) ≤ (3 / 4 : ℝ) * Real.exp (8.5 * c) := by
    have hlow : (4 : ℝ) ≤ Real.exp (3.3 * c) :=
      (by norm_num : (4 : ℝ) ≤ 1 + (3.3 * (1 / 2 : ℝ)) + (3.3 * (1 / 2 : ℝ)) ^ 2 / 2).trans
        ((quad_le_exp_of_nonneg (x := 3.3 * (1 / 2 : ℝ)) (by norm_num)).trans
          (Real.exp_le_exp.mpr (by linarith)))
    have hexp := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (5.2 * c)).le
    rw [← Real.exp_add, show 5.2 * c + 3.3 * c = 8.5 * c by ring] at hexp
    linarith [Real.exp_le_exp.mpr (by linarith : 2 * ctilde + 2 * c ≤ 5.2 * c)]
  have ht2 : Real.sqrt 2 * Real.exp (4 * ctilde + 2 * c) ≤
      (1415 / 1000 : ℝ) * Real.exp (8.5 * c) :=
    mul_le_mul sqrt_two_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)
  have ht3 : ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) *
      Real.exp (2 * ctilde + 2 * c) ≤ (16 / 10 : ℝ) * Real.exp (8.5 * c) := by
    have h2sqrt5 : 2 / Real.sqrt 5 ≤ (9 / 10 : ℝ) := by
      rw [div_le_iff₀ hs5_pos]; refine (sq_le_sq₀ (by norm_num) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h1exp : 1 + Real.exp ctilde ≤ 2 * Real.exp ctilde := by linarith [Real.one_le_exp hct0]
    have hct_poly : ctilde ^ 2 + ctilde ≤ (64 / 25 : ℝ) * c ^ 2 + (8 / 5 : ℝ) * c := by
      have hsq := pow_le_pow_left₀ hct0 hct 2; linarith
    have hdiv : (ctilde ^ 2 + ctilde) / Real.sqrt L ≤
        ((64 / 25 : ℝ) * c ^ 2 + (8 / 5 : ℝ) * c) / (Real.sqrt 5 * s) :=
      (div_le_div_of_nonneg_right hct_poly (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hs5_pos hs_pos) hsqrtL)
    have hsc : ((64 / 25 : ℝ) * c ^ 2 + (8 / 5 : ℝ) * c) / (Real.sqrt 5 * s) =
        ((64 / 25 : ℝ) * s ^ 3 + (8 / 5 : ℝ) * s) / Real.sqrt 5 := by
      rw [← hs_sq]; field_simp [hs_pos.ne', hs5_pos.ne']
    have hexp_17 : 1 + 1.7 * s ^ 2 + (1.7 * s ^ 2) ^ 2 / 2 ≤ Real.exp (1.7 * c) := by
      rw [hs_sq]; exact quad_le_exp_of_nonneg (x := 1.7 * c) (by positivity)
    have hpoly : (9 / 10 : ℝ) * ((64 / 25 : ℝ) * s ^ 3 + (8 / 5 : ℝ) * s) ≤
        (16 / 10 : ℝ) * (1 + 1.7 * s ^ 2 + (1.7 * s ^ 2) ^ 2 / 2) := by
      nlinarith [sq_nonneg (s ^ 2 - (4 / 5 : ℝ) * s), sq_nonneg (s - (9 / 10 : ℝ))]
    have hmid : (((64 / 25 : ℝ) * c ^ 2 + (8 / 5 : ℝ) * c) / (Real.sqrt 5 * s)) *
        (2 * Real.exp ctilde) * Real.exp (2 * ctilde + 2 * c) =
        (2 / Real.sqrt 5) * ((64 / 25 : ℝ) * s ^ 3 + (8 / 5 : ℝ) * s) *
          Real.exp (3 * ctilde + 2 * c) := by
      rw [hsc, mul_assoc _ _ (Real.exp (2 * ctilde + 2 * c)), mul_assoc (2 : ℝ) (Real.exp ctilde),
        ← Real.exp_add, show ctilde + (2 * ctilde + 2 * c) = 3 * ctilde + 2 * c by ring]; ring
    have h1 : ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) *
        Real.exp (2 * ctilde + 2 * c) ≤
        (9 / 10 : ℝ) * ((64 / 25 : ℝ) * s ^ 3 + (8 / 5 : ℝ) * s) * Real.exp (6.8 * c) := by
      refine (by gcongr : ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) *
        Real.exp (2 * ctilde + 2 * c) ≤
          (((64 / 25 : ℝ) * c ^ 2 + (8 / 5 : ℝ) * c) / (Real.sqrt 5 * s)) *
            (2 * Real.exp ctilde) * Real.exp (2 * ctilde + 2 * c)).trans ?_
      rw [hmid]; exact mul_le_mul (mul_le_mul_of_nonneg_right h2sqrt5 (by positivity))
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    have h2 : (9 / 10 : ℝ) * ((64 / 25 : ℝ) * s ^ 3 + (8 / 5 : ℝ) * s) * Real.exp (6.8 * c) ≤
        (16 / 10 : ℝ) * Real.exp (1.7 * c) * Real.exp (6.8 * c) :=
      mul_le_mul_of_nonneg_right
        (hpoly.trans (mul_le_mul_of_nonneg_left hexp_17 (by norm_num))) (Real.exp_pos _).le
    exact (h1.trans h2).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hdist : (3 * Real.exp (2 * ctilde) + Real.sqrt 2 * Real.exp (4 * ctilde) +
        ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde)) *
      Real.exp (2 * c) = 3 * Real.exp (2 * ctilde + 2 * c) +
      Real.sqrt 2 * Real.exp (4 * ctilde + 2 * c) +
      ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) *
        Real.exp (2 * ctilde + 2 * c) := by
    simp only [add_mul, mul_assoc, ← Real.exp_add, add_assoc]
  rw [hdist]; linarith [ht1, ht2, ht3, Real.exp_pos (8.5 * c)]

private lemma segment_hessian_mul_exp_le_aux {L : ℕ} {c ctilde : ℝ}
    (hc : 0 < c) (hbranch : ctilde ≤ 2 * c)
    (hmain : L ≠ 1 → (3 * Real.exp (2 * ctilde) + Real.sqrt 2 * Real.exp (4 * ctilde) +
        ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde)) *
      Real.exp (2 * c) ≤ 5 * Real.exp (8.5 * c)) :
    (if L = 1 then 3 * Real.exp (2 * ctilde)
     else 3 * Real.exp (2 * ctilde) + Real.sqrt 2 * Real.exp (4 * ctilde) +
       ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde)) *
      Real.exp (2 * c) ≤ 5 * Real.exp (8.5 * c) := by
  split_ifs with hL1
  · have he : 3 * Real.exp (2 * ctilde) * Real.exp (2 * c) ≤ 3 * Real.exp (8.5 * c) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    linarith [Real.exp_pos (8.5 * c)]
  · exact hmain hL1

private lemma segment_hessian_mul_exp_le {L : ℕ} {c : ℝ} (hc : 0 < c) (hL : 5 * c ≤ L) :
    let ctilde : ℝ := c * (1 + Real.exp (-1.2 * c))
    (if L = 1 then 3 * Real.exp (2 * ctilde)
     else 3 * Real.exp (2 * ctilde) + Real.sqrt 2 * Real.exp (4 * ctilde) +
       ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde)) *
      Real.exp (2 * c) ≤ 5 * Real.exp (8.5 * c) := by
  intro ctilde
  have hct0 : 0 ≤ ctilde := by positivity
  have he1 : Real.exp (-1.2 * c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine segment_hessian_mul_exp_le_aux hc (by dsimp [ctilde]; nlinarith) fun hL1 ↦ ?_
  have hL2 : (2 : ℝ) ≤ L := by
    have hLr : (0 : ℝ) < L := by linarith
    have : 0 < L := Nat.cast_pos.mp hLr
    exact_mod_cast (by omega : 2 ≤ L)
  have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt L := Real.sqrt_le_sqrt hL2
  by_cases h12 : c ≤ 1 / 2
  · have hbr : 3 * Real.exp (2 * ctilde) + Real.sqrt 2 * Real.exp (4 * ctilde) +
        ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde) ≤
        3 * Real.exp (2 * ctilde) + Real.sqrt 2 * Real.exp (4 * ctilde) +
        ((ctilde ^ 2 + ctilde) / Real.sqrt 2) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde) := by
      gcongr
    exact (mul_le_mul_of_nonneg_right hbr (Real.exp_pos _).le).trans
      (segment_hessian_mul_exp_le_of_ct_small hc h12)
  · have he12 : Real.exp (-1.2 * c) ≤ 3 / 5 := by
      have hlow : (5 / 3 : ℝ) ≤ Real.exp (1.2 * c) :=
        (by norm_num : (5 / 3 : ℝ) ≤ 1 + (1.2 * (1 / 2 : ℝ)) + (1.2 * (1 / 2 : ℝ)) ^ 2 / 2).trans
          ((quad_le_exp_of_nonneg (x := 1.2 * (1 / 2 : ℝ)) (by norm_num)).trans
            (Real.exp_le_exp.mpr (by linarith)))
      rw [show -1.2 * c = -(1.2 * c) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by nlinarith)
    exact segment_hessian_mul_exp_le_of_ct_large (by linarith) hL
      (by dsimp [ctilde]; nlinarith) hct0

private lemma segment_hessian_mul_exp_le_of_105 {L : ℕ} (hL : 0 < L) {c : ℝ} (hc : 0 < c) :
    let ctilde : ℝ := 1.05 * c
    (if L = 1 then 3 * Real.exp (2 * ctilde)
     else 3 * Real.exp (2 * ctilde) + Real.sqrt 2 * Real.exp (4 * ctilde) +
       ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde)) *
      Real.exp (2 * c) ≤ 5 * Real.exp (8.5 * c) := by
  intro ctilde
  refine segment_hessian_mul_exp_le_aux hc (by dsimp [ctilde]; linarith) fun hL1 ↦ ?_
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hsqrtL : Real.sqrt 2 ≤ Real.sqrt L := Real.sqrt_le_sqrt hL2
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hdiv_s2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff hs2pos.ne', Real.mul_self_sqrt zero_le_two]
  have ht1 : 3 * Real.exp (2 * ctilde + 2 * c) ≤ 3 * Real.exp (8.5 * c) := by
    gcongr; dsimp [ctilde]; linarith
  have ht2 : Real.sqrt 2 * Real.exp (4 * ctilde + 2 * c) ≤
      (1415 / 1000 : ℝ) * Real.exp (8.5 * c) :=
    mul_le_mul sqrt_two_le (Real.exp_le_exp.mpr (by dsimp [ctilde]; linarith))
      (Real.exp_pos _).le (by norm_num)
  have ht3 : ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) *
      Real.exp (2 * ctilde + 2 * c) ≤ (585 / 1000 : ℝ) * Real.exp (8.5 * c) := by
    have h1exp : 1 + Real.exp ctilde ≤ 2 * Real.exp ctilde := by
      linarith [Real.one_le_exp (by positivity : 0 ≤ ctilde)]
    have hpoly : (1415 / 1000 : ℝ) * ((1.05 * c) ^ 2 + 1.05 * c) ≤
        (585 / 1000 : ℝ) * (1 + 3.35 * c + (3.35 * c) ^ 2 / 2) := by
      nlinarith [sq_nonneg c, hc.le]
    have hexp335 := quad_le_exp_of_nonneg (x := 3.35 * c) (by positivity)
    have hexp : Real.exp ctilde * Real.exp (2 * ctilde + 2 * c) = Real.exp (5.15 * c) := by
      rw [← Real.exp_add]; congr 1; dsimp [ctilde]; ring
    have h1 : ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) *
        Real.exp (2 * ctilde + 2 * c) ≤
        Real.sqrt 2 * ((1.05 * c) ^ 2 + 1.05 * c) * Real.exp (5.15 * c) := by
      refine (by gcongr : ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) *
        Real.exp (2 * ctilde + 2 * c) ≤ ((ctilde ^ 2 + ctilde) / Real.sqrt 2) *
          (2 * Real.exp ctilde) * Real.exp (2 * ctilde + 2 * c)).trans_eq ?_
      rw [mul_assoc _ (2 * Real.exp ctilde), show (2 * Real.exp ctilde) *
        Real.exp (2 * ctilde + 2 * c) = 2 * Real.exp (5.15 * c) by rw [mul_assoc, hexp]]
      rw [show ((ctilde ^ 2 + ctilde) / Real.sqrt 2) * (2 * Real.exp (5.15 * c)) =
        (2 / Real.sqrt 2) * ((1.05 * c) ^ 2 + 1.05 * c) * Real.exp (5.15 * c) by
        dsimp [ctilde]; ring, hdiv_s2]
    have h2 : Real.sqrt 2 * ((1.05 * c) ^ 2 + 1.05 * c) * Real.exp (5.15 * c) ≤
        (585 / 1000 : ℝ) * Real.exp (3.35 * c) * Real.exp (5.15 * c) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sqrt_two_le (by positivity)).trans
        (hpoly.trans (mul_le_mul_of_nonneg_left hexp335 (by norm_num)))) (Real.exp_pos _).le
    exact (h1.trans h2).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hdist : (3 * Real.exp (2 * ctilde) + Real.sqrt 2 * Real.exp (4 * ctilde) +
        ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) * Real.exp (2 * ctilde)) *
      Real.exp (2 * c) = 3 * Real.exp (2 * ctilde + 2 * c) +
      Real.sqrt 2 * Real.exp (4 * ctilde + 2 * c) +
      ((ctilde ^ 2 + ctilde) / Real.sqrt L) * (1 + Real.exp ctilde) *
        Real.exp (2 * ctilde + 2 * c) := by
    simp only [add_mul, mul_assoc, ← Real.exp_add, add_assoc]
  rw [hdist]; linarith [ht1, ht2, ht3]

private lemma gronwall_loss_from_one_step {N L d : ℕ} {σ : ℝ → ℝ}
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (α₀ : ParamSpace L d)
    {c_under c_bar : ℕ → ℝ} {T : ℕ}
    (hstep : ∀ t < T,
      mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ (t + 1)) ≤
        Real.exp (-(1 / 2 : ℝ) * (c_under t * η t)) *
          mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) +
        (L : ℝ)⁻¹ * (c_bar t * η t))
    (hc_under_nn : ∀ t < T, 0 ≤ c_under t) (hc_bar_nn : ∀ t < T, 0 ≤ c_bar t)
    (hη_nn : ∀ t < T, 0 ≤ η t) :
    ∀ t ≤ T,
      mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤
        Real.exp (-(1 / 2 : ℝ) * ∑ t' ∈ Finset.range t, c_under t' * η t') *
          mseLoss σ (deltaScale L) x y α₀ +
        (L : ℝ)⁻¹ * ∑ t' ∈ Finset.range t, c_bar t' * η t' := by
  let u : ℕ → ℝ := fun t ↦ if t < T then Real.exp (-(1 / 2 : ℝ) * (c_under t * η t)) else 1
  let v : ℕ → ℝ := fun t ↦ if t < T then (L : ℝ)⁻¹ * (c_bar t * η t) else 0
  let e : ℕ → ℝ := fun t ↦
    if t ≤ T then mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) else 0
  have hu_pos : ∀ t, 0 < u t := fun t ↦ by dsimp [u]; split_ifs <;> positivity
  have he_step : ∀ t, e (t + 1) ≤ u t * e t + v t := fun t ↦ by
    by_cases ht : t < T
    · have ht1 : t + 1 ≤ T := ht
      simp only [e, ht1, ht.le, ↓reduceIte, u, v, ht]; exact hstep t ht
    · have ht1 : ¬ t + 1 ≤ T := by omega
      simp only [e, ht1, ↓reduceIte, u, v, ht]; split_ifs <;> simp [mseLoss_nonneg]
  intro t ht
  have hgron := gronwall_linear hu_pos he_step t
  have hprod : ∏ i ∈ Finset.range t, u i =
      Real.exp (-(1 / 2 : ℝ) * ∑ t' ∈ Finset.range t, c_under t' * η t') := by
    have heq : ∏ i ∈ Finset.range t, u i =
        ∏ i ∈ Finset.range t, Real.exp (-(1 / 2 : ℝ) * (c_under i * η i)) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [u, (Finset.mem_range.mp hi).trans_le ht]
    rw [heq, ← Real.exp_sum, ← Finset.mul_sum]
  have hsum_v : ∑ i ∈ Finset.range t, (∏ j ∈ Finset.Ico (i + 1) t, u j) * v i ≤
      (L : ℝ)⁻¹ * ∑ t' ∈ Finset.range t, c_bar t' * η t' := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiT : i < T := (Finset.mem_range.mp hi).trans_le ht
    have hprod_le : ∏ j ∈ Finset.Ico (i + 1) t, u j ≤ 1 := by
      refine Finset.prod_le_one₀ (fun j _ ↦ (hu_pos j).le) fun j _ ↦ ?_
      dsimp [u]; split_ifs with hjT
      · exact Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (hc_under_nn j hjT) (hη_nn j hjT)])
      · exact le_rfl
    have hvi : 0 ≤ v i := by
      dsimp [v]; simp only [hiT, ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
        (mul_nonneg (hc_bar_nn i hiT) (hη_nn i hiT))
    exact (mul_le_mul_of_nonneg_right hprod_le hvi).trans_eq (by simp [v, hiT])
  simpa [e, ht, hprod] using hgron.trans (add_le_add le_rfl hsum_v)

private lemma mseLoss_gradStep_le_of_hessian_eq {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α c_under c_bar η : ℝ} (hc_under : 0 < c_under) (hη0 : 0 ≤ η)
    (hη_d : η ≤ (1 / 10 : ℝ) * c_under * (d : ℝ)⁻¹ * Real.exp (-8.5 * c_α))
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} {α : ParamSpace L d}
    (hgrad_lb : c_under * mseLoss σ (deltaScale L) x y α - c_bar * (L : ℝ)⁻¹ ≤
      ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2)
    (hgrad_ub : ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2 ≤
      2 * Real.exp (2 * c_α) * mseLoss σ (deltaScale L) x y α)
    (hhess_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (∇ (mseLoss σ (deltaScale L) x y))
          (α - (s * η) • ∇ (mseLoss σ (deltaScale L) x y) α)‖ ≤
        5 * (d : ℝ) * Real.exp (8.5 * c_α) * Real.exp (-2 * c_α)) :
    mseLoss σ (deltaScale L) x y (gradStep σ (deltaScale L) x y η α) ≤
      Real.exp (-(1 / 2 : ℝ) * (c_under * η)) * mseLoss σ (deltaScale L) x y α +
        (L : ℝ)⁻¹ * (c_bar * η) := by
  by_cases hd : d = 0
  · subst hd
    have hzero : ∇ (mseLoss σ (deltaScale L) x y) α = 0 := by ext p; exact Fin.elim0 p.2.1
    have hη_zero : η = 0 := le_antisymm (by simpa using hη_d) hη0
    rw [gradStep_def, hzero, smul_zero, sub_zero, hη_zero]; simp
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hJ := contDiff_mseLoss (L := L) hσ.contDiff (deltaScale L) x y
    have htay := gradStep_taylor_le_of_segment_hessian hJ hhess_seg
    rw [← gradStep_def] at htay
    have hm : 0 ≤ mseLoss σ (deltaScale L) x y α := mseLoss_nonneg _ _ _ _ _
    have hquad : (5 * (d : ℝ) * Real.exp (8.5 * c_α) * Real.exp (-2 * c_α) / 2) * η ^ 2 *
          ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2 ≤
          5 * (d : ℝ) * Real.exp (8.5 * c_α) * η ^ 2 * mseLoss σ (deltaScale L) x y α := by
      have he : Real.exp (-2 * c_α) * Real.exp (2 * c_α) = 1 := by rw [← Real.exp_add]; simp
      refine (mul_le_mul_of_nonneg_left hgrad_ub (by positivity)).trans_eq ?_
      rw [show (5 * (d : ℝ) * Real.exp (8.5 * c_α) * Real.exp (-2 * c_α) / 2) * η ^ 2 *
          (2 * Real.exp (2 * c_α) * mseLoss σ (deltaScale L) x y α) =
        5 * (d : ℝ) * Real.exp (8.5 * c_α) * (Real.exp (-2 * c_α) * Real.exp (2 * c_α)) *
          η ^ 2 * mseLoss σ (deltaScale L) x y α by ring, he, mul_one]
    have hlin_term : -η * ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2 ≤
        -(c_under * η) * mseLoss σ (deltaScale L) x y α + (L : ℝ)⁻¹ * (c_bar * η) := by
      linarith [mul_le_mul_of_nonneg_left hgrad_lb hη0]
    have hlr_cond : 5 * (d : ℝ) * Real.exp (8.5 * c_α) * η ^ 2 ≤ (1 / 2 : ℝ) * (c_under * η) := by
      have he : Real.exp (-8.5 * c_α) * Real.exp (8.5 * c_α) = 1 := by rw [← Real.exp_add]; simp
      have hmul_e : η * Real.exp (8.5 * c_α) ≤ (1 / 10 : ℝ) * c_under * (d : ℝ)⁻¹ :=
        (mul_le_mul_of_nonneg_right hη_d (Real.exp_pos (8.5 * c_α)).le).trans_eq
          (by rw [mul_assoc _ (Real.exp (-8.5 * c_α)), he, mul_one])
      have hd_mul : 5 * (d : ℝ) * (η * Real.exp (8.5 * c_α)) ≤ (1 / 2 : ℝ) * c_under :=
        (mul_le_mul_of_nonneg_left hmul_e (by positivity)).trans_eq
          (by field_simp [hdpos.ne']; ring)
      linarith [mul_le_mul_of_nonneg_right hd_mul hη0]
    have hexp_bd : 1 - (1 / 2 : ℝ) * (c_under * η) ≤ Real.exp (-(1 / 2 : ℝ) * (c_under * η)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / 2 : ℝ) * (c_under * η))
    have hmid : mseLoss σ (deltaScale L) x y (gradStep σ (deltaScale L) x y η α) ≤
        (1 - (1 / 2 : ℝ) * (c_under * η)) * mseLoss σ (deltaScale L) x y α +
          (L : ℝ)⁻¹ * (c_bar * η) := by
      linarith [htay, hquad, hlin_term, mul_le_mul_of_nonneg_right hlr_cond hm]
    exact hmid.trans (by gcongr)

private lemma weightMaxFrobNorm_grad_le {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L) (k : Fin L) :
    ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ≤
      2 * Real.exp (2 * c_α) * deltaScale L := by
  have hL : 0 < L := Nat.pos_of_ne_zero (Fin.pos k).ne'
  have hsq : ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ^ 2 ≤
      (2 * Real.exp (2 * c_α) * deltaScale L) ^ 2 :=
    ((norm_grad_layer_mseLoss_sq_le_two_exp hσ hc hα hx k).trans
      (mul_le_mul_of_nonneg_left (mseLoss_le_two_exp hσ hc hα hx hy) (by positivity))).trans_eq
      (by rw [mul_pow, mul_pow, deltaScale_sq hL]; ring)
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (deltaScale_nonneg L))).mp hsq

private lemma fderiv_mseLoss_dim_zero {N L : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin 0)) (z : ParamSpace L 0) :
    fderiv ℝ (∇ (mseLoss σ δ x y)) z = 0 := by ext v p; exact Fin.elim0 p.2.1

private lemma mseLoss_gdTrajectory_le_of_ctilde {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    (hL : 0 < L) {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hy : ∀ i, ‖y i‖ ≤ 1) {η : ℕ → ℝ} (α₀ : ParamSpace L d)
    {c_α c_under c_bar ctilde : ℕ → ℝ} {T : ℕ}
    (hc_α : ∀ t < T, 0 < c_α t) (hc_under : ∀ t < T, 0 < c_under t)
    (hc_bar : ∀ t < T, 0 ≤ c_bar t) (hct_pos : ∀ t < T, 0 < ctilde t)
    (hα_bd : ∀ t < T,
      weightMaxFrobNorm (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤ c_α t * deltaScale L)
    (hgrad_lb : ∀ t < T,
      c_under t * mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) -
          c_bar t * (L : ℝ)⁻¹ ≤
        ‖∇ (mseLoss σ (deltaScale L) x y) (gdTrajectory σ (deltaScale L) x y η α₀ t)‖ ^ 2)
    (hη_nn : ∀ t < T, 0 ≤ η t)
    (hstep_ctilde : ∀ t < T, ∀ k : Fin L,
      η t * ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y)
        (gdTrajectory σ (deltaScale L) x y η α₀ t)) k‖ ≤ (ctilde t - c_α t) * deltaScale L)
    (hM_ctilde : ∀ t < T,
      (if L = 1 then 3 * Real.exp (2 * ctilde t)
       else 3 * Real.exp (2 * ctilde t) + Real.sqrt 2 * Real.exp (4 * ctilde t) +
         ((ctilde t ^ 2 + ctilde t) / Real.sqrt L) * (1 + Real.exp (ctilde t)) *
           Real.exp (2 * ctilde t)) * Real.exp (2 * c_α t) ≤ 5 * Real.exp (8.5 * c_α t))
    (hη_d : ∀ t < T, η t ≤ (1 / 10 : ℝ) * c_under t * (d : ℝ)⁻¹ * Real.exp (-8.5 * c_α t)) :
    ∀ t ≤ T,
      mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤
        Real.exp (-(1 / 2 : ℝ) * ∑ t' ∈ Finset.range t, c_under t' * η t') *
          mseLoss σ (deltaScale L) x y α₀ +
        (L : ℝ)⁻¹ * ∑ t' ∈ Finset.range t, c_bar t' * η t' := by
  refine gronwall_loss_from_one_step x y η α₀ (fun t ht ↦ ?_)
    (fun t ht ↦ (hc_under t ht).le) hc_bar hη_nn
  let α := gdTrajectory σ (deltaScale L) x y η α₀ t
  have hgrad_ub : ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2 ≤
      2 * Real.exp (2 * c_α t) * mseLoss σ (deltaScale L) x y α :=
    norm_grad_mseLoss_sq_le_two_exp hσ (hc_α t ht).le (hα_bd t ht) hx
  have hhess_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (∇ (mseLoss σ (deltaScale L) x y))
          (α - (s * η t) • ∇ (mseLoss σ (deltaScale L) x y) α)‖ ≤
        5 * (d : ℝ) * Real.exp (8.5 * c_α t) * Real.exp (-2 * c_α t) := fun s hs ↦ by
    by_cases hd : d = 0
    · subst hd; rw [fderiv_mseLoss_dim_zero, norm_zero]; positivity
    · have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd)
      have hseg_norm : weightMaxFrobNorm (α - (s * η t) • ∇ (mseLoss σ (deltaScale L) x y) α) ≤
          ctilde t * deltaScale L := by
        refine weightMaxFrobNorm_le_of_forall (mul_nonneg (hct_pos t ht).le (deltaScale_nonneg L))
          fun k ↦ ?_
        rw [weightLayer_sub, weightLayer_smul]
        have hstep_le : |s * η t| * ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ≤
            (ctilde t - c_α t) * deltaScale L := by
          rw [abs_of_nonneg (mul_nonneg hs.1 (hη_nn t ht)), mul_assoc]
          exact (mul_le_mul hs.2 (hstep_ctilde t ht k)
            (mul_nonneg (hη_nn t ht) (norm_nonneg _)) zero_le_one).trans_eq (one_mul _)
        exact ((norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])).trans
          ((add_le_add ((norm_weightLayer_le_weightMaxFrobNorm α k).trans (hα_bd t ht))
            hstep_le).trans_eq (by ring))
      have he1 : Real.exp (2 * c_α t) * Real.exp (-2 * c_α t) = 1 := by rw [← Real.exp_add]; simp
      have hM_le := (mul_le_mul_of_nonneg_right (hM_ctilde t ht)
        (Real.exp_pos (-2 * c_α t)).le).trans_eq'
        (by rw [mul_assoc _ (Real.exp (2 * c_α t)), he1, mul_one])
      exact ((hessian_mseLoss_opNorm_le_general hσ (hct_pos t ht) hL hseg_norm hx hy).trans
        hM_le).trans (by rw [show 5 * Real.exp (8.5 * c_α t) * Real.exp (-2 * c_α t) =
          5 * 1 * Real.exp (8.5 * c_α t) * Real.exp (-2 * c_α t) by ring]; gcongr)
  rw [gdTrajectory_succ]
  exact mseLoss_gradStep_le_of_hessian_eq hσ (hc_under t ht)
    (hη_nn t ht) (hη_d t ht) (hgrad_lb t ht) hgrad_ub hhess_seg

/-- Discrete loss Grönwall bound (`bound-loss-function`, with unit-norm data). -/
theorem mseLoss_gdTrajectory_le {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    {η : ℕ → ℝ} (α₀ : ParamSpace L d) {c_α c_under c_bar : ℕ → ℝ} {T : ℕ}
    (hc_α : ∀ t < T, 0 < c_α t) (hc_under : ∀ t < T, 0 < c_under t)
    (hc_bar : ∀ t < T, 0 ≤ c_bar t) (hL5 : ∀ t < T, 5 * c_α t ≤ L)
    (hα_bd : ∀ t < T,
      weightMaxFrobNorm (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤ c_α t * deltaScale L)
    (hgrad_lb : ∀ t < T,
      c_under t * mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) -
          c_bar t * (L : ℝ)⁻¹ ≤
        ‖∇ (mseLoss σ (deltaScale L) x y) (gdTrajectory σ (deltaScale L) x y η α₀ t)‖ ^ 2)
    (hη_nn : ∀ t < T, 0 ≤ η t)
    (hη_c : ∀ t < T, η t ≤ (1 / 2 : ℝ) * c_α t * Real.exp (-3.2 * c_α t))
    (hη_d : ∀ t < T, η t ≤ (1 / 10 : ℝ) * c_under t * (d : ℝ)⁻¹ * Real.exp (-8.5 * c_α t)) :
    ∀ t ≤ T,
      mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤
        Real.exp (-(1 / 2 : ℝ) * ∑ t' ∈ Finset.range t, c_under t' * η t') *
          mseLoss σ (deltaScale L) x y α₀ +
        (L : ℝ)⁻¹ * ∑ t' ∈ Finset.range t, c_bar t' * η t' := by
  by_cases hT : T = 0
  · subst hT; intro t ht; have ht0 : t = 0 := by omega
    subst ht0; simp [gdTrajectory_zero]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have hLr : (0 : ℝ) < L := by linarith [hc_α 0 hTpos, hL5 0 hTpos]
    refine mseLoss_gdTrajectory_le_of_ctilde hσ (Nat.cast_pos.mp hLr) hx hy α₀ hc_α hc_under hc_bar
      (fun t ht ↦ by have := hc_α t ht; positivity) hα_bd hgrad_lb hη_nn
      (fun t ht k ↦ ?_) (fun t ht ↦ segment_hessian_mul_exp_le (hc_α t ht) (hL5 t ht)) hη_d
    have hgrad := weightMaxFrobNorm_grad_le hσ (hc_α t ht).le hx hy (hα_bd t ht) k
    have he : Real.exp (-3.2 * c_α t) * Real.exp (2 * c_α t) = Real.exp (-1.2 * c_α t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show c_α t * (1 + Real.exp (-1.2 * c_α t)) - c_α t =
      c_α t * Real.exp (-1.2 * c_α t) by ring]
    exact (mul_le_mul (hη_c t ht) hgrad (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (hc_α t ht).le) (Real.exp_pos _).le)).trans_eq
      (by rw [← he]; ring)

/-- Segment-bound companion to `mseLoss_gdTrajectory_le`, replacing the explicit step-size bound
`η t ≤ (1 / 2) * c_α t * exp (-3.2 * c_α t)` with a direct `1/20`-segment displacement bound. -/
theorem mseLoss_gdTrajectory_le_of_segment_bound {N L d : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothActivation σ) (hL : 0 < L)
    {x y : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    {η : ℕ → ℝ} (α₀ : ParamSpace L d) {c_α c_under c_bar : ℕ → ℝ} {T : ℕ}
    (hc_α : ∀ t < T, 0 < c_α t) (hc_under : ∀ t < T, 0 < c_under t)
    (hc_bar : ∀ t < T, 0 ≤ c_bar t)
    (hα_bd : ∀ t < T,
      weightMaxFrobNorm (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤ c_α t * deltaScale L)
    (hgrad_lb : ∀ t < T,
      c_under t * mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) -
          c_bar t * (L : ℝ)⁻¹ ≤
        ‖∇ (mseLoss σ (deltaScale L) x y) (gdTrajectory σ (deltaScale L) x y η α₀ t)‖ ^ 2)
    (hη_nn : ∀ t < T, 0 ≤ η t)
    (hstep_bd : ∀ t < T, ∀ k : Fin L,
      η t * ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y)
        (gdTrajectory σ (deltaScale L) x y η α₀ t)) k‖ ≤ (1 / 20 : ℝ) * c_α t * deltaScale L)
    (hη_d : ∀ t < T, η t ≤ (1 / 10 : ℝ) * c_under t * (d : ℝ)⁻¹ * Real.exp (-8.5 * c_α t)) :
    ∀ t ≤ T,
      mseLoss σ (deltaScale L) x y (gdTrajectory σ (deltaScale L) x y η α₀ t) ≤
        Real.exp (-(1 / 2 : ℝ) * ∑ t' ∈ Finset.range t, c_under t' * η t') *
          mseLoss σ (deltaScale L) x y α₀ +
        (L : ℝ)⁻¹ * ∑ t' ∈ Finset.range t, c_bar t' * η t' :=
  mseLoss_gdTrajectory_le_of_ctilde hσ hL hx hy α₀ hc_α hc_under hc_bar
    (fun t ht ↦ by have := hc_α t ht; positivity) hα_bd hgrad_lb hη_nn
    (fun t ht k ↦ by
      rw [show 1.05 * c_α t - c_α t = (1 / 20 : ℝ) * c_α t by ring]; exact hstep_bd t ht k)
    (fun t ht ↦ segment_hessian_mul_exp_le_of_105 hL (hc_α t ht)) hη_d

end Papers.arxiv_2204_07261
