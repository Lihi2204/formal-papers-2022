module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Tarek Ahmed Ali,
   "Sampled-Data Observer Design for Linear Kuramoto-Sivashinsky Systems with Non-Local Output",
   arXiv:2212.01752, https://arxiv.org/abs/2212.01752. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2212_01752.SpectralSetup

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Maximum Allowable Sampling Period and Closed-Form Observer Example

This module formalizes in Lean with standard axioms the small-gain sampling-period condition,
closed-form Maximum Allowable Sampling Period (MASP) characterization, decay-rate perturbation
existence, observer-gain non-vanishing under exponential closed-loop decay, and the complete
analytical and numerical verification of the benchmark observer design for `arXiv:2212.01752v1`.

## Main declarations

* `Papers.«arxiv-2212.01752».maspGainZ`, `Papers.«arxiv-2212.01752».maspIntegralFactor`,
  `Papers.«arxiv-2212.01752».maspConditionLHS`, `Papers.«arxiv-2212.01752».maspIntegralFactor_eq`,
  `Papers.«arxiv-2212.01752».continuous_maspIntegralFactor_left`: small-gain coupling constant $Z$,
  inter-sample exponential integral factor, closed-form evaluation across $r = 0$, $r > 0$, and
  $r < 0$, and continuity in the predictor tuning parameter $r$.
* `Papers.«arxiv-2212.01752».maspThreshold`, `Papers.«arxiv-2212.01752».maspThreshold_pos`,
  `Papers.«arxiv-2212.01752».masp_lt_iff_lt_maspThreshold`,
  `Papers.«arxiv-2212.01752».setOf_masp_eq_Ioo`,
  `Papers.«arxiv-2212.01752».setOf_masp_eq_Ioi_of_zero`,
  `Papers.«arxiv-2212.01752».exists_decay_rate_of_masp`,
  `Papers.«arxiv-2212.01752».gain_ne_zero_of_exp_decay`: closed-form MASP interval $(0, T_{\max})$,
  degenerate $(0, +\infty)$ interval when $Z = 0$, small-gain decay-rate perturbation existence, and
  observer-gain non-vanishing under exponential closed-loop stability.
* `Papers.«arxiv-2212.01752».l2_opNorm_le_frobenius`: general Euclidean operator-norm bound by the
  Frobenius norm on real matrices.
* `Papers.«arxiv-2212.01752».example1Kernel`, `Papers.«arxiv-2212.01752».example1Q`,
  `Papers.«arxiv-2212.01752».example1Gain`, `Papers.«arxiv-2212.01752».example1R`,
  `Papers.«arxiv-2212.01752».example1Beta`, `Papers.«arxiv-2212.01752».example1ClosedLoopExp`,
  `Papers.«arxiv-2212.01752».example1MASP`,
  `Papers.«arxiv-2212.01752».outputCoeff_example1Kernel_zero`,
  `Papers.«arxiv-2212.01752».outputCoeff_example1Kernel_one`,
  `Papers.«arxiv-2212.01752».satisfiesAssumptionB_example1`,
  `Papers.«arxiv-2212.01752».norm_output_shifted_example1`,
  `Papers.«arxiv-2212.01752».norm_example1Gain`,
  `Papers.«arxiv-2212.01752».example1_closedLoop_apply`,
  `Papers.«arxiv-2212.01752».exp_example1_closedLoop`,
  `Papers.«arxiv-2212.01752».norm_exp_example1_closedLoop_le`,
  `Papers.«arxiv-2212.01752».satisfiesAssumptionA_example1`,
  `Papers.«arxiv-2212.01752».maspGainZ_example1_pos`,
  `Papers.«arxiv-2212.01752».maspThreshold_example1_eq`,
  `Papers.«arxiv-2212.01752».example1MASP_zero_pos`,
  `Papers.«arxiv-2212.01752».example1MASP_zero_lt_neg_one_fifth`,
  `Papers.«arxiv-2212.01752».example1MASP_neg_one_fifth_bounds`: complete analytical and numerical
  verification of the benchmark $N = 1$ observer with non-local output kernel $c(x) = x$.

## Source correspondence

In `arxiv_version.tex` (`arXiv:2212.01752v1`):
* Section 3, Theorem 1 equations (20) and (21)/(New 20) (lines 351–364): `maspGainZ`,
  `maspIntegralFactor`, `maspConditionLHS`, `gain_ne_zero_of_exp_decay`.
* Section 3, Remarks (a) and (d) on Theorem 1 (lines 399–418): `maspIntegralFactor_eq`,
  `maspThreshold`, `maspThreshold_pos`, `masp_lt_iff_lt_maspThreshold`, `setOf_masp_eq_Ioo`,
  `setOf_masp_eq_Ioi_of_zero`.
* Section 5, Proof of Theorem 1 equation (30) (lines 573–600): `continuous_maspIntegralFactor_left`,
  `exists_decay_rate_of_masp`.
* Section 3, Example 1 and Figure 1 (lines 422–454): `example1Kernel`, `example1Q`, `example1Gain`,
  `example1R`, `example1Beta`, `example1ClosedLoopExp`, `example1MASP`, and all associated
  exact identities, Hurwitz/exponential-decay estimates, and tuning-enlargement bounds at
  $r = -1/5$.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01752

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.L2Operator Real Topology

/-! ### 1. MASP Small-Gain Condition, Closed-Form Interval, and Perturbation Lemma -/

/-- Small-gain coupling constant `Z = R ‖L‖ ‖C_N (A_N + r I)‖` in the maximum allowable sampling
period condition. -/
def maspGainZ (R q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) : ℝ :=
  R * ‖L‖ * ‖ksOutputMatrix c N * (ksModeMatrix q N + r • 1)‖

/-- Definitional unfolding of `maspGainZ`. -/
theorem maspGainZ_def (R q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (r : ℝ) :
    maspGainZ R q c N L r =
      R * ‖L‖ * ‖ksOutputMatrix c N * (ksModeMatrix q N + r • 1)‖ := by rfl

/-- For `0 ≤ R`, the coupling constant `maspGainZ R q c N L r` is nonnegative. -/
theorem maspGainZ_nonneg {R : ℝ} (hR : 0 ≤ R) (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) :
    0 ≤ maspGainZ R q c N L r := by
  rw [maspGainZ_def]
  positivity

/-- Inter-sample exponential integral factor `exp(max(0, -r) T) ∫_0^T exp(r s) ds`. -/
def maspIntegralFactor (r T : ℝ) : ℝ :=
  Real.exp (max 0 (-r) * T) * ∫ s in (0 : ℝ)..T, Real.exp (r * s)

/-- Definitional unfolding of `maspIntegralFactor`. -/
theorem maspIntegralFactor_def (r T : ℝ) :
    maspIntegralFactor r T =
      Real.exp (max 0 (-r) * T) * ∫ s in (0 : ℝ)..T, Real.exp (r * s) := by rfl

/-- At sampling horizon `T = 0`, `maspIntegralFactor r 0` vanishes. -/
@[simp, grind =]
theorem maspIntegralFactor_zero_right (r : ℝ) : maspIntegralFactor r 0 = 0 := by
  simp [maspIntegralFactor_def]

/-- Left-hand side `Z * maspIntegralFactor r T` of the maximum allowable sampling period small-gain
inequality. -/
def maspConditionLHS (R q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (r T : ℝ) : ℝ :=
  maspGainZ R q c N L r * maspIntegralFactor r T

/-- Definitional unfolding of `maspConditionLHS`. -/
theorem maspConditionLHS_def (R q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r T : ℝ) :
    maspConditionLHS R q c N L r T = maspGainZ R q c N L r * maspIntegralFactor r T := by rfl

private lemma integral_exp_mul_eq {r : ℝ} (hr : r ≠ 0) (T : ℝ) :
    (∫ s in (0 : ℝ)..T, Real.exp (r * s)) = (Real.exp (r * T) - 1) / r := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ Real.exp (r * u) / r) (Real.exp (r * s)) s := fun s _ ↦ by
    refine (((hasDerivAt_id s).const_mul r).exp.div_const r).congr_deriv ?_
    simp [hr]
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (r * s)) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sub_div]

/-- Closed-form evaluation of `maspIntegralFactor r T` for all `r, T : ℝ`:
`T` when `r = 0`, and `(exp(|r| T) - 1) / |r|` when `r ≠ 0`. -/
theorem maspIntegralFactor_eq (r : ℝ) {T : ℝ} :
    maspIntegralFactor r T = if r = 0 then T else (Real.exp (|r| * T) - 1) / |r| := by
  rw [maspIntegralFactor_def]
  split_ifs with hr
  · subst hr
    simp
  · rw [integral_exp_mul_eq hr]
    rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · have hmax : max 0 (-r) = -r := max_eq_right (by linarith)
      have habs : |r| = -r := abs_of_neg hneg
      rw [hmax, habs]
      have hexp : Real.exp (-r * T) * Real.exp (r * T) = 1 := by
        rw [← Real.exp_add]
        simp
      calc Real.exp (-r * T) * ((Real.exp (r * T) - 1) / r)
          = (Real.exp (-r * T) * Real.exp (r * T) - Real.exp (-r * T)) / r := by ring
        _ = (1 - Real.exp (-r * T)) / r := by rw [hexp]
        _ = (Real.exp (-r * T) - 1) / -r := by
            field_simp [hr]
            ring
    · exact absurd rfl hr
    · have hmax : max 0 (-r) = 0 := max_eq_left (by linarith)
      have habs : |r| = r := abs_of_pos hpos
      rw [hmax, habs]
      simp

/-- For `0 ≤ T`, the integral factor `maspIntegralFactor r T` is nonnegative. -/
theorem maspIntegralFactor_nonneg (r : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ maspIntegralFactor r T := by
  rw [maspIntegralFactor_eq]
  split_ifs with hr
  · exact hT
  · have hr_pos : 0 < |r| := abs_pos.mpr hr
    have hexp : 1 ≤ Real.exp (|r| * T) := Real.one_le_exp (mul_nonneg hr_pos.le hT)
    exact div_nonneg (sub_nonneg.mpr hexp) hr_pos.le

/-- For `0 < T`, the integral factor `maspIntegralFactor r T` is strictly positive. -/
theorem maspIntegralFactor_pos (r : ℝ) {T : ℝ} (hT : 0 < T) :
    0 < maspIntegralFactor r T := by
  rw [maspIntegralFactor_eq]
  split_ifs with hr
  · exact hT
  · have hr_pos : 0 < |r| := abs_pos.mpr hr
    have hexp : 1 < Real.exp (|r| * T) := Real.one_lt_exp_iff.mpr (mul_pos hr_pos hT)
    exact div_pos (sub_pos.mpr hexp) hr_pos

/-- Continuity of `r ↦ maspIntegralFactor r T` for every fixed `T : ℝ`. -/
theorem continuous_maspIntegralFactor_left (T : ℝ) :
    Continuous fun r : ℝ ↦ maspIntegralFactor r T := by
  let g : ℝ → ℝ := fun u ↦ if u = 0 then T else (Real.exp (u * T) - 1) / u
  have hcomp : (fun r : ℝ ↦ maspIntegralFactor r T) = g ∘ abs := by
    ext r
    simp only [Function.comp_apply, g, maspIntegralFactor_eq, abs_eq_zero]
  rw [hcomp]
  refine Continuous.comp (continuous_iff_continuousAt.mpr fun u ↦ ?_) continuous_abs
  by_cases hu : u = 0
  · subst hu
    have hd : HasDerivAt (fun v : ℝ ↦ Real.exp (v * T)) T 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const T).exp
    have hsl0 := hd.tendsto_slope_zero
    simp only [zero_mul, Real.exp_zero, smul_eq_mul] at hsl0
    have hsl : Tendsto (fun v : ℝ ↦ (Real.exp (v * T) - 1) / v) (𝓝[≠] 0) (𝓝 T) :=
      hsl0.congr fun v ↦ by rw [zero_add, div_eq_inv_mul]
    rw [ContinuousAt, show g 0 = T by simp [g], tendsto_iff_forall_eventually_mem]
    intro s hs
    have hmem : {v : ℝ | v ≠ 0 → (Real.exp (v * T) - 1) / v ∈ s} ∈ 𝓝 (0 : ℝ) :=
      mem_nhdsWithin_iff_eventually.mp (hsl hs)
    filter_upwards [hmem] with v hv
    by_cases hv0 : v = 0
    · subst hv0; simpa [g] using mem_of_mem_nhds hs
    · simpa [g, hv0] using hv hv0
  · have hcont : ContinuousAt (fun v : ℝ ↦ (Real.exp (v * T) - 1) / v) u :=
      ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
        continuous_const).continuousAt.div continuousAt_id hu
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hu] with v hv
    simp [g, hv]

/-- Closed-form maximum allowable sampling period threshold `T_max(ω, Z, r)`, equal to `ω / Z`
when `r = 0` and `log(ω |r| / Z + 1) / |r|` when `r ≠ 0`. -/
def maspThreshold (ω Z r : ℝ) : ℝ :=
  if r = 0 then ω / Z else Real.log (ω * |r| / Z + 1) / |r|

/-- Definitional unfolding of `maspThreshold`. -/
theorem maspThreshold_def (ω Z r : ℝ) :
    maspThreshold ω Z r = if r = 0 then ω / Z else Real.log (ω * |r| / Z + 1) / |r| := by rfl

/-- At `r = 0`, `maspThreshold ω Z 0` reduces to `ω / Z`. -/
@[simp, grind =]
theorem maspThreshold_zero_right (ω Z : ℝ) : maspThreshold ω Z 0 = ω / Z := by
  simp [maspThreshold_def]

/-- Whenever `0 < ω` and `0 < Z`, the threshold `maspThreshold ω Z r` is strictly positive. -/
theorem maspThreshold_pos {ω Z : ℝ} (hω : 0 < ω) (hZ : 0 < Z) (r : ℝ) :
    0 < maspThreshold ω Z r := by
  rw [maspThreshold_def]
  split_ifs with hr
  · exact div_pos hω hZ
  · have hr_pos : 0 < |r| := abs_pos.mpr hr
    have harg : 1 < ω * |r| / Z + 1 := by linarith [div_pos (mul_pos hω hr_pos) hZ]
    exact div_pos (Real.log_pos harg) hr_pos

/-- Exact equivalence between the small-gain sampling inequality `Z * maspIntegralFactor r T < ω`
and `T < maspThreshold ω Z r` whenever `0 < ω` and `0 < Z`. -/
theorem masp_lt_iff_lt_maspThreshold {ω Z r T : ℝ} (hω : 0 < ω) (hZ : 0 < Z) :
    Z * maspIntegralFactor r T < ω ↔ T < maspThreshold ω Z r := by
  rw [maspIntegralFactor_eq, maspThreshold_def]
  split_ifs with hr
  · rw [mul_comm, lt_div_iff₀ hZ]
  · have hr_pos : 0 < |r| := abs_pos.mpr hr
    have harg_pos : 0 < ω * |r| / Z + 1 := by positivity
    calc Z * ((Real.exp (|r| * T) - 1) / |r|) < ω
        ↔ (Real.exp (|r| * T) - 1) / |r| < ω / Z := by
            rw [mul_comm, lt_div_iff₀ hZ]
      _ ↔ Real.exp (|r| * T) - 1 < ω * |r| / Z := by
            rw [div_lt_iff₀ hr_pos, div_mul_eq_mul_div]
      _ ↔ Real.exp (|r| * T) < ω * |r| / Z + 1 := sub_lt_iff_lt_add
      _ ↔ |r| * T < Real.log (ω * |r| / Z + 1) := (Real.lt_log_iff_exp_lt harg_pos).symm
      _ ↔ T < Real.log (ω * |r| / Z + 1) / |r| := by
            rw [mul_comm, lt_div_iff₀ hr_pos]

/-- For `0 < ω` and `0 < Z`, the set of positive sampling periods satisfying
`Z * maspIntegralFactor r T < ω` is the open interval `Ioo 0 (maspThreshold ω Z r)`. -/
theorem setOf_masp_eq_Ioo {ω Z : ℝ} (hω : 0 < ω) (hZ : 0 < Z) (r : ℝ) :
    {T : ℝ | 0 < T ∧ Z * maspIntegralFactor r T < ω} = Ioo 0 (maspThreshold ω Z r) := by
  ext T
  simp only [Set.mem_ofPred_eq, mem_Ioo, masp_lt_iff_lt_maspThreshold hω hZ]

/-- When `0 < ω` and `Z = 0`, the set of positive sampling periods satisfying the small-gain
condition is the unbounded open half-line `Ioi 0`. -/
theorem setOf_masp_eq_Ioi_of_zero {ω : ℝ} (hω : 0 < ω) (r : ℝ) :
    {T : ℝ | 0 < T ∧ (0 : ℝ) * maspIntegralFactor r T < ω} = Ioi 0 := by
  ext T
  simp [hω]

/-- Small-gain decay-rate perturbation lemma: if `0 < ω`, `Z * maspIntegralFactor r T < ω`, and
`q < (N + 1)² π²`, there exists a perturbed decay rate `σ` satisfying `0 < σ`, `σ < ω`,
`σ ≤ -ksEigenvalue q (N + 1)`, and `σ + Z * maspIntegralFactor (r - σ) T < ω`. -/
theorem exists_decay_rate_of_masp {ω Z r T q : ℝ} {N : ℕ} (hω : 0 < ω)
    (hmasp : Z * maspIntegralFactor r T < ω) (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) :
    ∃ σ : ℝ, 0 < σ ∧ σ < ω ∧ σ ≤ -ksEigenvalue q (N + 1) ∧
      σ + Z * maspIntegralFactor (r - σ) T < ω := by
  let h : ℝ → ℝ := fun σ ↦ σ + Z * maspIntegralFactor (r - σ) T
  have hcont : Continuous h :=
    continuous_id.add (continuous_const.mul
      ((continuous_maspIntegralFactor_left T).comp (continuous_const.sub continuous_id)))
  have h0 : h 0 < ω := by simpa [h] using hmasp
  have hopen : IsOpen {σ : ℝ | h σ < ω} := isOpen_lt hcont continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hμ : 0 < -ksEigenvalue q (N + 1) :=
    neg_pos.mpr (ksEigenvalue_le_of_gt_q hq le_rfl).2
  let σ : ℝ := min (min (ω / 2) (-ksEigenvalue q (N + 1))) (δ / 2)
  have hσ_pos : 0 < σ := lt_min (lt_min (half_pos hω) hμ) (half_pos hδ)
  have hσ_lt_ω : σ < ω :=
    (le_trans (min_le_left _ _) (min_le_left _ _)).trans_lt (half_lt_self hω)
  have hσ_le_μ : σ ≤ -ksEigenvalue q (N + 1) :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hσ_lt_δ : σ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hσ_mem : σ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ_pos]
    exact hσ_lt_δ
  exact ⟨σ, hσ_pos, hσ_lt_ω, hσ_le_μ, hball hσ_mem⟩

/-- Observer-gain non-vanishing under exponential closed-loop decay: if `0 < ω` and
`‖exp(t • (A_N + L * C_N))‖ ≤ R * exp(-ω * t)` for all `t ≥ 0`, then `L ≠ 0` and `0 < ‖L‖`. -/
theorem gain_ne_zero_of_exp_decay {R ω q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} (hω : 0 < ω)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • (ksModeMatrix q N + L * ksOutputMatrix c N))‖ ≤
        R * Real.exp (-ω * t)) :
    L ≠ 0 ∧ 0 < ‖L‖ := by
  have hL : L ≠ 0 := by
    intro h0
    let M : ℝ := max R 1
    have hM1 : 1 ≤ M := le_max_right R 1
    have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have hlog_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM1
    let t : ℝ := (Real.log M + 1) / ω
    have ht : 0 ≤ t := div_nonneg (by linarith) hω.le
    have hbound := hdecay t ht
    rw [h0, Matrix.zero_mul, add_zero] at hbound
    have hentry : ‖(NormedSpace.exp (t • ksModeMatrix q N)) 0 0‖ ≤ R * Real.exp (-ω * t) :=
      (Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (t • ksModeMatrix q N)) 0 0).trans hbound
    have hdiag : t • ksModeMatrix q N =
        Matrix.diagonal (fun i : Fin (N + 1) ↦ t * ksEigenvalue q i) := by
      ext i j
      simp only [Matrix.smul_apply, ksModeMatrix_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    have heval : (NormedSpace.exp (t • ksModeMatrix q N)) 0 0 = 1 := by
      rw [hdiag, Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Pi.coe_exp, Fin.val_zero,
        ksEigenvalue_zero, mul_zero, ← Real.exp_eq_exp_ℝ, Real.exp_zero]
    rw [heval, norm_one] at hentry
    have hexp_eq : -ω * t = -Real.log M - 1 := by
      dsimp [t]
      field_simp [hω.ne']
      ring
    have hupper : R * Real.exp (-ω * t) ≤ Real.exp (-1) := by
      calc R * Real.exp (-ω * t)
          ≤ M * Real.exp (-ω * t) :=
            mul_le_mul_of_nonneg_right (le_max_left R 1) (Real.exp_pos _).le
        _ = M * (Real.exp (-Real.log M) * Real.exp (-1)) := by
            rw [hexp_eq, sub_eq_add_neg, Real.exp_add]
        _ = M * (M⁻¹ * Real.exp (-1)) := by
            rw [Real.exp_neg, Real.exp_log hM0]
        _ = Real.exp (-1) := by field_simp [hM0.ne']
    have hlt1 : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  exact ⟨hL, norm_pos_iff.mpr hL⟩

/-! ### 2. Frobenius Bound for the Euclidean Matrix Operator Norm -/

/-- The Euclidean operator norm of any real matrix `A ∈ ℝ^{m × n}` is bounded above by its
Frobenius norm `√(∑_i ∑_j A_{i, j}²)`. -/
theorem l2_opNorm_le_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  set y : EuclideanSpace ℝ m :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x
  have hy_apply : ∀ i : m, y.ofLp i = ∑ j : n, A i j * x.ofLp j := fun i ↦ by
    change (A *ᵥ x.ofLp) i = ∑ j : n, A i j * x.ofLp j
    rfl
  set S : ℝ := ∑ i : m, ∑ j : n, (A i j) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖y‖ ^ 2 ≤ S * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hy_apply i]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : n ↦ A i j)
      (fun j : n ↦ x.ofLp j)
    refine hcs.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hsqrt := Real.sqrt_le_sqrt hsq
  have h1 : Real.sqrt (‖y‖ ^ 2) = ‖y‖ := Real.sqrt_sq (norm_nonneg y)
  have h2 : Real.sqrt (S * ‖x‖ ^ 2) = Real.sqrt S * ‖x‖ := by
    rw [Real.sqrt_mul hS_nonneg, Real.sqrt_sq (norm_nonneg x)]
  linarith

/-! ### 3. Analytical and Numerical Benchmark Observer (`N = 1`, `c(x) = x`) -/

private lemma memLp_id_unitOpen :
    MemLp (fun x : ℝ ↦ x) 2 (volume.restrict (unitOpen : Set ℝ)) :=
  (continuous_id.continuousOn : ContinuousOn (fun x : ℝ ↦ x) (Icc 0 1)
    ).memLp_restrict_of_subset_isCompact isCompact_Icc
    (by rw [coe_unitOpen]; exact measurableSet_Ioo)
    (by rw [coe_unitOpen]; exact Ioo_subset_Icc_self) 2

/-- Non-local linear spatial sensing kernel `c(x) = x` in `L²((0, 1))`. -/
def example1Kernel : L2Unit :=
  memLp_id_unitOpen.toLp (fun x : ℝ ↦ x)

/-- Almost-everywhere evaluation of `example1Kernel` on `(0, 1)` is `x ↦ x`. -/
theorem coeFn_example1Kernel :
    (example1Kernel : ℝ → ℝ) =ᵐ[volume.restrict (unitOpen : Set ℝ)] fun x : ℝ ↦ x :=
  memLp_id_unitOpen.coeFn_toLp

/-- Benchmark anti-diffusion parameter `q = π² + 1 / π²`. -/
def example1Q : ℝ := Real.pi ^ 2 + 1 / Real.pi ^ 2

/-- Definitional unfolding of `example1Q`. -/
theorem example1Q_def : example1Q = Real.pi ^ 2 + 1 / Real.pi ^ 2 := by rfl

/-- Benchmark two-mode observer gain column `L = [4, 3 π² / √2]ᵀ`. -/
def example1Gain : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ Fin.cases 4 (fun _ ↦ 3 * Real.pi ^ 2 / Real.sqrt 2) i

/-- Definitional unfolding of `example1Gain`. -/
theorem example1Gain_def :
    example1Gain =
      Matrix.of fun i _ ↦ Fin.cases 4 (fun _ ↦ 3 * Real.pi ^ 2 / Real.sqrt 2) i := by rfl

/-- Zeroth-mode entry of `example1Gain`. -/
@[simp, grind =]
theorem example1Gain_zero : example1Gain 0 0 = 4 := by rfl

/-- First-mode entry of `example1Gain`. -/
@[simp, grind =]
theorem example1Gain_one : example1Gain 1 0 = 3 * Real.pi ^ 2 / Real.sqrt 2 := by rfl

/-- Benchmark closed-loop exponential overshoot factor `R = √(25 + 128 / π⁴ + 9 π⁴ / 8)`. -/
def example1R : ℝ := Real.sqrt (25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8)

/-- Definitional unfolding of `example1R`. -/
theorem example1R_def :
    example1R = Real.sqrt (25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8) := by rfl

/-- Benchmark product gain constant
`β = √((16 + 9 π⁴ / 2) * (25 + 128 / π⁴ + 9 π⁴ / 8))`. -/
def example1Beta : ℝ :=
  Real.sqrt ((16 + 9 * Real.pi ^ 4 / 2) * (25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8))

/-- Definitional unfolding of `example1Beta`. -/
theorem example1Beta_def :
    example1Beta =
      Real.sqrt ((16 + 9 * Real.pi ^ 4 / 2) *
        (25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8)) := by rfl

/-- Explicit `2 × 2` closed-loop matrix exponential for the benchmark `N = 1` observer. -/
def example1ClosedLoopExp (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (-t) • Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (4 - 3 * Real.exp (-t))
        (fun _ ↦ (8 * Real.sqrt 2 / Real.pi ^ 2) * (Real.exp (-t) - 1)) j)
      (fun _ ↦ Fin.cases ((3 * Real.pi ^ 2 / (2 * Real.sqrt 2)) * (1 - Real.exp (-t)))
        (fun _ ↦ 4 * Real.exp (-t) - 3) j) i

/-- Definitional unfolding of `example1ClosedLoopExp`. -/
theorem example1ClosedLoopExp_def (t : ℝ) :
    example1ClosedLoopExp t =
      Real.exp (-t) • Matrix.of fun i j ↦
        Fin.cases
          (Fin.cases (4 - 3 * Real.exp (-t))
            (fun _ ↦ (8 * Real.sqrt 2 / Real.pi ^ 2) * (Real.exp (-t) - 1)) j)
          (fun _ ↦ Fin.cases ((3 * Real.pi ^ 2 / (2 * Real.sqrt 2)) * (1 - Real.exp (-t)))
            (fun _ ↦ 4 * Real.exp (-t) - 3) j) i := by rfl

/-- Entrywise evaluation of `example1ClosedLoopExp t`. -/
@[simp, grind =]
theorem example1ClosedLoopExp_apply (t : ℝ) (i j : Fin 2) :
    example1ClosedLoopExp t i j =
      Real.exp (-t) *
        Fin.cases
          (Fin.cases (4 - 3 * Real.exp (-t))
            (fun _ ↦ (8 * Real.sqrt 2 / Real.pi ^ 2) * (Real.exp (-t) - 1)) j)
          (fun _ ↦ Fin.cases ((3 * Real.pi ^ 2 / (2 * Real.sqrt 2)) * (1 - Real.exp (-t)))
            (fun _ ↦ 4 * Real.exp (-t) - 3) j) i := by rfl

/-- Closed-form MASP function `T_max(r)` for the benchmark `N = 1` observer. -/
def example1MASP (r : ℝ) : ℝ :=
  if r = 0 then Real.pi ^ 2 / (2 * Real.sqrt 2 * example1Beta)
  else Real.log (|r| / (example1Beta *
    Real.sqrt (r ^ 2 / 4 + (8 / Real.pi ^ 4) * (r + 1) ^ 2)) + 1) / |r|

/-- Definitional unfolding of `example1MASP`. -/
theorem example1MASP_def (r : ℝ) :
    example1MASP r =
      if r = 0 then Real.pi ^ 2 / (2 * Real.sqrt 2 * example1Beta)
      else Real.log (|r| / (example1Beta *
        Real.sqrt (r ^ 2 / 4 + (8 / Real.pi ^ 4) * (r + 1) ^ 2)) + 1) / |r| := by rfl

/-- Evaluation of `example1MASP` at `r = 0`: `π² / (2 √2 β)`. -/
@[simp, grind =]
theorem example1MASP_zero : example1MASP 0 = Real.pi ^ 2 / (2 * Real.sqrt 2 * example1Beta) := by
  simp [example1MASP_def]

private lemma outputCoeff_example1Kernel_eq_integral (n : ℕ) :
    outputCoeff example1Kernel n = ∫ x in (0 : ℝ)..1, cosineModeFun n x * x := by
  rw [outputCoeff_eq_inner_left, inner_cosineBasis_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← coe_unitOpen]
  exact integral_congr_ae
    (coeFn_example1Kernel.mono fun x hx ↦ congrArg (cosineModeFun n x * ·) hx)

/-- Zeroth Fourier cosine output coefficient of `example1Kernel`: `c_0 = 1 / 2`. -/
@[grind =]
theorem outputCoeff_example1Kernel_zero : outputCoeff example1Kernel 0 = 1 / 2 := by
  rw [outputCoeff_example1Kernel_eq_integral]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (cosineModeFun 0 x * x) x := fun x _ ↦ by
    rw [cosineModeFun_zero, one_mul]
    refine (((hasDerivAt_id x).pow 2).div_const 2).congr_deriv ?_
    simp only [id_eq]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ cosineModeFun 0 x * x) volume 0 1 := by
    simp only [cosineModeFun_zero, one_mul]
    exact continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- First Fourier cosine output coefficient of `example1Kernel`: `c_1 = -(2 √2) / π²`. -/
@[grind =]
theorem outputCoeff_example1Kernel_one :
    outputCoeff example1Kernel 1 = -(2 * Real.sqrt 2) / Real.pi ^ 2 := by
  rw [outputCoeff_example1Kernel_eq_integral]
  let F : ℝ → ℝ := fun x ↦
    Real.sqrt 2 * (x * Real.sin (Real.pi * x) / Real.pi +
      Real.cos (Real.pi * x) / Real.pi ^ 2)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (cosineModeFun 1 x * x) x := fun x _ ↦ by
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
        (Real.cos (Real.pi * x) * Real.pi) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul Real.pi).sin
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y))
        (-Real.sin (Real.pi * x) * Real.pi) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul Real.pi).cos
    have h1 := ((hasDerivAt_id x).mul hsin).div_const Real.pi
    have h2 := hcos.div_const (Real.pi ^ 2)
    refine ((h1.add h2).const_mul (Real.sqrt 2)).congr_deriv ?_
    rw [cosineModeFun_succ 0 x]
    simp only [Nat.zero_add, Nat.cast_one, one_mul, id_eq]
    field_simp [hpi]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ cosineModeFun 1 x * x) volume 0 1 := by
    have hc : Continuous fun x : ℝ ↦ cosineModeFun 1 x * x := by
      simp only [cosineModeFun_succ 0, Nat.zero_add, Nat.cast_one, one_mul]
      fun_prop
    exact hc.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
  field_simp [hpi]
  ring

/-- First spatial Kuramoto–Sivashinsky eigenvalue for `example1Q`: `μ_1 = 1`. -/
@[simp, grind =]
theorem ksEigenvalue_example1Q_one : ksEigenvalue example1Q 1 = 1 := by
  rw [ksEigenvalue_eq, example1Q_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  simp only [Nat.cast_one, one_pow, one_mul]
  field_simp [hpi]
  ring

/-- The benchmark parameters `(example1Q, example1Kernel, 1)` satisfy `SatisfiesAssumptionB`. -/
theorem satisfiesAssumptionB_example1 : SatisfiesAssumptionB example1Q example1Kernel 1 := by
  rw [satisfiesAssumptionB_iff, example1Q_def]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi_sq : 9 < Real.pi ^ 2 := by nlinarith
  refine ⟨Nat.zero_lt_one, ?_, ?_, ?_⟩
  · have hinv : 1 / Real.pi ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  · intro n m hnm
    fin_cases n <;> fin_cases m
    · exact absurd rfl hnm
    · simp
    · simp
    · exact absurd rfl hnm
  · intro n
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity
    fin_cases n
    · change outputCoeff example1Kernel 0 ≠ 0
      rw [outputCoeff_example1Kernel_zero]
      norm_num
    · change outputCoeff example1Kernel 1 ≠ 0
      rw [outputCoeff_example1Kernel_one]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hsqrt2)) hpi2

/-- Exact Euclidean operator norm of `C_1 (A_1 + r I)` for the benchmark `N = 1` observer:
`√(r² / 4 + (8 / π⁴) (r + 1)²)`. -/
theorem norm_output_shifted_example1 (r : ℝ) :
    ‖ksOutputMatrix example1Kernel 1 * (ksModeMatrix example1Q 1 + r • 1)‖ =
      Real.sqrt (r ^ 2 / 4 + (8 / Real.pi ^ 4) * (r + 1) ^ 2) := by
  let M : Matrix (Fin 1) (Fin 2) ℝ :=
    ksOutputMatrix example1Kernel 1 * (ksModeMatrix example1Q 1 + r • 1)
  change ‖M‖ = _
  rw [l2_opNorm_row_fin_one, Fin.sum_univ_two]
  have h0 : M 0 0 = r / 2 := by
    change ∑ j : Fin 2, ksOutputMatrix example1Kernel 1 0 j *
      (ksModeMatrix example1Q 1 + r • 1) j 0 = r / 2
    rw [Fin.sum_univ_two]
    simp only [ksOutputMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      ksModeMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul]
    rw [show ((0 : Fin 2) : ℕ) = 0 from rfl, outputCoeff_example1Kernel_zero, ksEigenvalue_zero]
    ring
  have h1 : M 0 1 = (-(2 * Real.sqrt 2) / Real.pi ^ 2) * (1 + r) := by
    change ∑ j : Fin 2, ksOutputMatrix example1Kernel 1 0 j *
      (ksModeMatrix example1Q 1 + r • 1) j 1 = (-(2 * Real.sqrt 2) / Real.pi ^ 2) * (1 + r)
    rw [Fin.sum_univ_two]
    simp only [ksOutputMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      ksModeMatrix_apply, Fin.isValue, ↓reduceIte, zero_ne_one, smul_eq_mul]
    rw [show ((1 : Fin 2) : ℕ) = 1 from rfl, outputCoeff_example1Kernel_one,
      ksEigenvalue_example1Q_one]
    ring
  rw [h0, h1]
  congr 1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  rw [hsq2]
  ring

/-- Exact Euclidean operator norm of `example1Gain`: `‖L‖ = √(16 + 9 π⁴ / 2)`. -/
theorem norm_example1Gain : ‖example1Gain‖ = Real.sqrt (16 + 9 * Real.pi ^ 4 / 2) := by
  rw [l2_opNorm_col_fin_one, Fin.sum_univ_two, example1Gain_zero, example1Gain_one]
  congr 1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [h2ne]
  rw [hsq2]
  ring

/-- Entrywise evaluation of the benchmark `2 × 2` closed-loop matrix `A_1 + L C_1`. -/
theorem example1_closedLoop_apply (i j : Fin 2) :
    (ksModeMatrix example1Q 1 + example1Gain * ksOutputMatrix example1Kernel 1) i j =
      Fin.cases
        (Fin.cases 2 (fun _ ↦ -(8 * Real.sqrt 2) / Real.pi ^ 2) j)
        (fun _ ↦ Fin.cases (3 * Real.pi ^ 2 / (2 * Real.sqrt 2)) (fun _ ↦ -5) j) i := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, ksModeMatrix_apply,
    ksOutputMatrix_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, example1Gain_zero, Fin.cases_zero]
    rw [ksEigenvalue_zero, outputCoeff_example1Kernel_zero]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, ↓reduceIte, example1Gain_zero,
      Fin.cases_zero]
    rw [outputCoeff_example1Kernel_one, ← Fin.succ_zero_eq_one, Fin.cases_succ]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, one_ne_zero, ↓reduceIte, example1Gain_one,
      Fin.cases_zero]
    rw [outputCoeff_example1Kernel_zero, ← Fin.succ_zero_eq_one, Fin.cases_succ]
    ring
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, example1Gain_one]
    rw [ksEigenvalue_example1Q_one, outputCoeff_example1Kernel_one, ← Fin.succ_zero_eq_one,
      Fin.cases_succ, Fin.cases_succ]
    field_simp [hpi, hsqrt2]
    ring

private def example1Mode1Proj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases 4 (fun _ ↦ -(8 * Real.sqrt 2) / Real.pi ^ 2) j)
      (fun _ ↦ Fin.cases (3 * Real.pi ^ 2 / (2 * Real.sqrt 2)) (fun _ ↦ -3) j) i

private def example1Mode2Proj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (-3) (fun _ ↦ 8 * Real.sqrt 2 / Real.pi ^ 2) j)
      (fun _ ↦ Fin.cases (-(3 * Real.pi ^ 2) / (2 * Real.sqrt 2)) (fun _ ↦ 4) j) i

private lemma example1ClosedLoopExp_eq_modes (t : ℝ) :
    example1ClosedLoopExp t =
      Real.exp (-t) • example1Mode1Proj + Real.exp (-2 * t) • example1Mode2Proj := by
  have hexp2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example1ClosedLoopExp_def, example1Mode1Proj, example1Mode2Proj,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, ← Fin.succ_zero_eq_one, Fin.cases_zero, Fin.cases_succ, hexp2] <;>
    ring

/-- Exact closed-form matrix exponential identity `exp(t • (A_1 + L C_1)) = example1ClosedLoopExp t`
for all `t : ℝ`. -/
theorem exp_example1_closedLoop (t : ℝ) :
    NormedSpace.exp
        (t • (ksModeMatrix example1Q 1 + example1Gain * ksOutputMatrix example1Kernel 1)) =
      example1ClosedLoopExp t := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    ksModeMatrix example1Q 1 + example1Gain * ksOutputMatrix example1Kernel 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hMP1 : M * example1Mode1Proj = -example1Mode1Proj := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [M, example1_closedLoop_apply, example1Mode1Proj, Matrix.neg_apply,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ← Fin.succ_zero_eq_one,
        Fin.cases_zero, Fin.cases_succ] <;>
      field_simp [hpi, hsqrt2] <;>
      ring
  have hMP2 : M * example1Mode2Proj = (-2 : ℝ) • example1Mode2Proj := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [M, example1_closedLoop_apply, example1Mode2Proj, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        ← Fin.succ_zero_eq_one, Fin.cases_zero, Fin.cases_succ] <;>
      field_simp [hpi, hsqrt2] <;>
      ring
  have hE0 : example1ClosedLoopExp 0 = 1 := by
    rw [example1ClosedLoopExp_eq_modes, neg_zero, mul_zero, Real.exp_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [example1Mode1Proj, example1Mode2Proj, Matrix.add_apply, one_smul,
        Matrix.of_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one,
        one_ne_zero, ↓reduceIte] <;>
      simp only [← Fin.succ_zero_eq_one, Fin.cases_zero, Fin.cases_succ] <;>
      ring
  have hderivE : ∀ s : ℝ,
      HasDerivAt example1ClosedLoopExp (M * example1ClosedLoopExp s) s := fun s ↦ by
    have hfun : example1ClosedLoopExp = fun u : ℝ ↦
        Real.exp (-u) • example1Mode1Proj + Real.exp (-2 * u) • example1Mode2Proj :=
      funext example1ClosedLoopExp_eq_modes
    rw [hfun]
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2)).exp
    refine ((hd1.smul_const example1Mode1Proj).add
      (hd2.smul_const example1Mode2Proj)).congr_deriv ?_
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hMP1, hMP2, smul_neg, neg_smul,
      smul_smul]
    ring_nf
  let D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    NormedSpace.exp (s • (-M)) * example1ClosedLoopExp s
  have hderivD : ∀ s : ℝ, HasDerivAt D 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-M)))
        (NormedSpace.exp (s • (-M)) * (-M)) s := by
      let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const (-M) s
    refine (hexp.mul (hderivE s)).congr_deriv ?_
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hD_const : D t = D 0 := by
    refine is_const_of_fderiv_eq_zero (fun s ↦ (hderivD s).differentiableAt) (fun s ↦ ?_) t 0
    rw [(hderivD s).hasFDerivAt.fderiv]
    ext1
    simp
  have hD0 : D 0 = 1 := by simp [D, hE0]
  have hDt : NormedSpace.exp (t • (-M)) * example1ClosedLoopExp t = 1 := hD_const.trans hD0
  have hexp_inv : NormedSpace.exp (t • M) * NormedSpace.exp (t • (-M)) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • M) (t • (-M))
      (((Commute.refl M).neg_right.smul_left t).smul_right t), smul_neg, add_neg_cancel,
      NormedSpace.exp_zero]
  calc NormedSpace.exp (t • M)
      = NormedSpace.exp (t • M) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (t • M) *
          (NormedSpace.exp (t • (-M)) * example1ClosedLoopExp t) := by rw [hDt]
    _ = (NormedSpace.exp (t • M) * NormedSpace.exp (t • (-M))) *
          example1ClosedLoopExp t := (Matrix.mul_assoc ..).symm
    _ = example1ClosedLoopExp t := by rw [hexp_inv, one_mul]

/-- Exponential Euclidean operator-norm bound
`‖exp(t • (A_1 + L C_1))‖ ≤ example1R * exp(-t)` for all `t ≥ 0`. -/
theorem norm_exp_example1_closedLoop_le {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp
        (t • (ksModeMatrix example1Q 1 + example1Gain * ksOutputMatrix example1Kernel 1))‖ ≤
      example1R * Real.exp (-1 * t) := by
  rw [exp_example1_closedLoop, example1ClosedLoopExp_def, neg_one_mul, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos (-t)).le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-t)).le
  refine (l2_opNorm_le_frobenius _).trans ?_
  rw [example1R_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Fin.isValue, ← Fin.succ_zero_eq_one, Fin.cases_zero, Fin.cases_succ]
  set u : ℝ := Real.exp (-t)
  have hu0 : 0 ≤ u := (Real.exp_pos (-t)).le
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdiag : (4 - 3 * u) ^ 2 + (4 * u - 3) ^ 2 ≤ 25 := by nlinarith
  have h1mu_sq : (1 - u) ^ 2 ≤ 1 := by nlinarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hoff1 : ((8 * Real.sqrt 2 / Real.pi ^ 2) * (u - 1)) ^ 2 ≤ 128 / Real.pi ^ 4 := by
    have heq : ((8 * Real.sqrt 2 / Real.pi ^ 2) * (u - 1)) ^ 2 =
        (128 / Real.pi ^ 4) * (1 - u) ^ 2 := by
      field_simp [hpi]
      rw [hsq2]
      ring
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) h1mu_sq
  have hoff2 : ((3 * Real.pi ^ 2 / (2 * Real.sqrt 2)) * (1 - u)) ^ 2 ≤
      9 * Real.pi ^ 4 / 8 := by
    have heq : ((3 * Real.pi ^ 2 / (2 * Real.sqrt 2)) * (1 - u)) ^ 2 =
        (9 * Real.pi ^ 4 / 8) * (1 - u) ^ 2 := by
      field_simp [hsqrt2]
      rw [hsq2]
      ring
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) h1mu_sq
  linarith

/-- The benchmark tuple `(example1Q, example1Kernel, 1, example1Gain)` satisfies
`SatisfiesAssumptionA`. -/
theorem satisfiesAssumptionA_example1 :
    SatisfiesAssumptionA example1Q example1Kernel 1 example1Gain := by
  have hB := (satisfiesAssumptionB_iff.mp satisfiesAssumptionB_example1)
  rw [satisfiesAssumptionA_iff]
  refine ⟨hB.1, hB.2.1, (Matrix.isHurwitzStable_fin_two_iff _).mpr ?_⟩
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_fin_two, example1_closedLoop_apply, example1_closedLoop_apply]
    simp only [Fin.isValue, ← Fin.succ_zero_eq_one, Fin.cases_zero, Fin.cases_succ]
    norm_num
  · rw [Matrix.det_fin_two, example1_closedLoop_apply, example1_closedLoop_apply,
      example1_closedLoop_apply, example1_closedLoop_apply]
    simp only [Fin.isValue, ← Fin.succ_zero_eq_one, Fin.cases_zero, Fin.cases_succ]
    have hprod : (-(8 * Real.sqrt 2) / Real.pi ^ 2) *
        (3 * Real.pi ^ 2 / (2 * Real.sqrt 2)) = -12 := by
      field_simp [hpi, hsqrt2]
      ring
    linarith

/-- Exact product formula for `maspGainZ` on the benchmark `N = 1` observer. -/
theorem maspGainZ_example1_eq (r : ℝ) :
    maspGainZ example1R example1Q example1Kernel 1 example1Gain r =
      example1Beta * Real.sqrt (r ^ 2 / 4 + (8 / Real.pi ^ 4) * (r + 1) ^ 2) := by
  rw [maspGainZ_def, norm_example1Gain, norm_output_shifted_example1, example1R_def,
    example1Beta_def,
    mul_comm (Real.sqrt (25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8))
      (Real.sqrt (16 + 9 * Real.pi ^ 4 / 2)),
    ← Real.sqrt_mul (by positivity)]

/-- For every tuning parameter `r : ℝ`, the benchmark small-gain constant `Z(r)` is strictly
positive. -/
theorem maspGainZ_example1_pos (r : ℝ) :
    0 < maspGainZ example1R example1Q example1Kernel 1 example1Gain r := by
  rw [maspGainZ_example1_eq, example1Beta_def]
  refine mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr ?_)
  by_cases hr : r = 0
  · subst hr; positivity
  · have hr2 : 0 < r ^ 2 / 4 := div_pos (sq_pos_of_ne_zero hr) (by norm_num)
    have h2 : 0 ≤ (8 / Real.pi ^ 4) * (r + 1) ^ 2 := by positivity
    linarith

/-- Exact agreement between `maspThreshold 1 Z(r) r` and `example1MASP r` for all `r : ℝ`. -/
theorem maspThreshold_example1_eq (r : ℝ) :
    maspThreshold 1 (maspGainZ example1R example1Q example1Kernel 1 example1Gain r) r =
      example1MASP r := by
  rw [maspThreshold_def, maspGainZ_example1_eq, example1MASP_def]
  split_ifs with hr
  · subst hr
    have hsqrt : Real.sqrt ((0 : ℝ) ^ 2 / 4 + (8 / Real.pi ^ 4) * (0 + 1) ^ 2) =
        2 * Real.sqrt 2 / Real.pi ^ 2 := by
      have heq : (0 : ℝ) ^ 2 / 4 + (8 / Real.pi ^ 4) * (0 + 1) ^ 2 =
          (2 * Real.sqrt 2 / Real.pi ^ 2) ^ 2 := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        field_simp [hpi]
        rw [hsq2]
        ring
      rw [heq, Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hbeta : example1Beta ≠ 0 := by
      rw [example1Beta_def]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpi, hsqrt2, hbeta]
  · simp

private lemma pi_pow_four_bounds :
    (9739 : ℝ) / 100 < Real.pi ^ 4 ∧ Real.pi ^ 4 < (9742 : ℝ) / 100 := by
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpos : 0 < Real.pi := Real.pi_pos
  have hsq_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hsq_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- Strict positivity of the untuned benchmark MASP `example1MASP 0 > 0`. -/
theorem example1MASP_zero_pos : 0 < example1MASP 0 := by
  rw [← maspThreshold_example1_eq 0]
  exact maspThreshold_pos zero_lt_one (maspGainZ_example1_pos 0) 0

/-- Tight certified numerical enclosure `0.016 < example1MASP (-1 / 5) < 0.0161` at the
near-optimal predictor parameter `r = -1 / 5`. -/
theorem example1MASP_neg_one_fifth_bounds :
    (16 : ℝ) / 1000 < example1MASP (-1 / 5) ∧ example1MASP (-1 / 5) < (161 : ℝ) / 10000 := by
  obtain ⟨hp_lo, hp_hi⟩ := pi_pow_four_bounds
  have hp_pos : 0 < Real.pi ^ 4 := by positivity
  set s : ℝ := Real.sqrt ((-1 / 5 : ℝ) ^ 2 / 4 + (8 / Real.pi ^ 4) * (-1 / 5 + 1) ^ 2)
  have hs_sq : s ^ 2 = (1 : ℝ) / 100 + (128 / 25) / Real.pi ^ 4 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hbs_pos : 0 < example1Beta * s := by
    rw [example1Beta_def]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  have hbs_sq : (example1Beta * s) ^ 2 =
      (16 + 9 * Real.pi ^ 4 / 2) * (25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8) *
        ((1 : ℝ) / 100 + (128 / 25) / Real.pi ^ 4) := by
    rw [mul_pow, example1Beta_def, Real.sq_sqrt (by positivity), hs_sq]
  have hf1_lo : (16 + 9 * ((9739 : ℝ) / 100) / 2) < 16 + 9 * Real.pi ^ 4 / 2 := by linarith
  have hf1_hi : 16 + 9 * Real.pi ^ 4 / 2 < 16 + 9 * ((9742 : ℝ) / 100) / 2 := by linarith
  have hinv_lo : 1 / ((9742 : ℝ) / 100) < 1 / Real.pi ^ 4 :=
    one_div_lt_one_div_of_lt hp_pos hp_hi
  have hinv_hi : 1 / Real.pi ^ 4 < 1 / ((9739 : ℝ) / 100) :=
    one_div_lt_one_div_of_lt (by norm_num) hp_lo
  have hf2_lo : 25 + 128 * (1 / ((9742 : ℝ) / 100)) + 9 * ((9739 : ℝ) / 100) / 8 <
      25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8 := by
    rw [div_eq_mul_one_div 128 (Real.pi ^ 4)]
    linarith
  have hf2_hi : 25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8 <
      25 + 128 * (1 / ((9739 : ℝ) / 100)) + 9 * ((9742 : ℝ) / 100) / 8 := by
    rw [div_eq_mul_one_div 128 (Real.pi ^ 4)]
    linarith
  have hf3_lo : (1 : ℝ) / 100 + (128 / 25) * (1 / ((9742 : ℝ) / 100)) <
      (1 : ℝ) / 100 + (128 / 25) / Real.pi ^ 4 := by
    rw [div_eq_mul_one_div (128 / 25) (Real.pi ^ 4)]
    linarith
  have hf3_hi : (1 : ℝ) / 100 + (128 / 25) / Real.pi ^ 4 <
      (1 : ℝ) / 100 + (128 / 25) * (1 / ((9739 : ℝ) / 100)) := by
    rw [div_eq_mul_one_div (128 / 25) (Real.pi ^ 4)]
    linarith
  have hbs_sq_lo : ((10000 : ℝ) / 161) ^ 2 < (example1Beta * s) ^ 2 := by
    have hprod1 : (16 + 9 * ((9739 : ℝ) / 100) / 2) *
        (25 + 128 * (1 / ((9742 : ℝ) / 100)) + 9 * ((9739 : ℝ) / 100) / 8) <
        (16 + 9 * Real.pi ^ 4 / 2) * (25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8) :=
      mul_lt_mul'' hf1_lo hf2_lo (by norm_num) (by norm_num)
    have hprod2 := mul_lt_mul'' hprod1 hf3_lo (by norm_num) (by norm_num)
    rw [hbs_sq]
    linarith
  have hbs_sq_hi : (example1Beta * s) ^ 2 < ((623 : ℝ) / 10) ^ 2 := by
    have hprod1 : (16 + 9 * Real.pi ^ 4 / 2) *
        (25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8) <
        (16 + 9 * ((9742 : ℝ) / 100) / 2) *
          (25 + 128 * (1 / ((9739 : ℝ) / 100)) + 9 * ((9742 : ℝ) / 100) / 8) :=
      mul_lt_mul'' hf1_hi hf2_hi (by positivity) (by positivity)
    have hprod2 := mul_lt_mul'' hprod1 hf3_hi (by positivity) (by positivity)
    rw [hbs_sq]
    linarith
  have hbs_lo : (10000 : ℝ) / 161 < example1Beta * s := by nlinarith
  have hbs_hi : example1Beta * s < (623 : ℝ) / 10 := by nlinarith
  let x : ℝ := (1 / 5 : ℝ) / (example1Beta * s)
  have hx_pos : 0 < x := div_pos (by norm_num) hbs_pos
  have hmasp_eq : example1MASP (-1 / 5) = 5 * Real.log (x + 1) := by
    rw [example1MASP_def, ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
    have habs : |(-1 / 5 : ℝ)| = 1 / 5 := by norm_num
    rw [habs]
    dsimp [x, s]
    ring
  rw [hmasp_eq]
  refine ⟨?_, ?_⟩
  · have hx_lo : (2 : ℝ) / 623 < x := by
      dsimp [x]
      rw [div_lt_div_iff₀ (by norm_num) hbs_pos]
      linarith
    have hfrac : (16 : ℝ) / 5000 < x / (x + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hlog_ge : x / (x + 1) ≤ Real.log (x + 1) := by
      have hexp := Real.add_one_le_exp (-(x / (x + 1)))
      have h1 : -(x / (x + 1)) + 1 = (x + 1)⁻¹ := by
        field_simp [show x + 1 ≠ 0 by linarith]
        ring
      rw [h1, Real.exp_neg] at hexp
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact (inv_le_inv₀ (by linarith) (Real.exp_pos _)).mp hexp
    linarith
  · have hx_hi : x < (161 : ℝ) / 50000 := by
      dsimp [x]
      rw [div_lt_div_iff₀ hbs_pos (by norm_num)]
      linarith
    have hlog_lt : Real.log (x + 1) < x :=
      (Real.log_lt_iff_lt_exp (by linarith)).mpr (Real.add_one_lt_exp hx_pos.ne')
    linarith

/-- Tuning the predictor parameter from `r = 0` to `r = -1 / 5` strictly enlarges the benchmark
MASP: `example1MASP 0 < example1MASP (-1 / 5)`. -/
theorem example1MASP_zero_lt_neg_one_fifth :
    example1MASP 0 < example1MASP (-1 / 5) := by
  obtain ⟨hp_lo, hp_hi⟩ := pi_pow_four_bounds
  have hbeta_sq : (240 : ℝ) ^ 2 < example1Beta ^ 2 := by
    rw [example1Beta_def, Real.sq_sqrt (by positivity)]
    have hf1 : (16 + 9 * ((9739 : ℝ) / 100) / 2) < 16 + 9 * Real.pi ^ 4 / 2 := by linarith
    have hf2 : (25 + 9 * ((9739 : ℝ) / 100) / 8) <
        25 + 128 / Real.pi ^ 4 + 9 * Real.pi ^ 4 / 8 := by
      have hpos : 0 < 128 / Real.pi ^ 4 := by positivity
      linarith
    have hprod := mul_lt_mul'' hf1 hf2 (by norm_num) (by norm_num)
    linarith
  have hbeta_pos : 0 < example1Beta := by
    rw [example1Beta_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hbeta_lo : 240 < example1Beta := by nlinarith
  have hmasp0_lt : example1MASP 0 < (16 : ℝ) / 1000 := by
    rw [example1MASP_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hpi_hi : Real.pi ^ 2 < 10 := by
      have hlt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
      have hpos : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hsqrt2_lo : (14 : ℝ) / 10 < Real.sqrt 2 := by
      rw [lt_iff_not_ge]
      intro hle
      have hsq : Real.sqrt 2 ^ 2 ≤ ((14 : ℝ) / 10) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg 2) hle 2
      rw [Real.sq_sqrt zero_le_two] at hsq
      norm_num at hsq
    have hden : (672 : ℝ) < 2 * Real.sqrt 2 * example1Beta := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact hmasp0_lt.trans example1MASP_neg_one_fifth_bounds.1

end Papers.arxiv_2212_01752

end
