module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashuai Cao, Tiejun Lv, Wei Ni,
   "Two-Timescale Optimization for Intelligent Reflecting Surface-Assisted MIMO Transmission in
   Fast-Changing Channels", arXiv:2206.07276 (v1), https://arxiv.org/abs/2206.07276. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Lower Bound for Average Achievable Rate and Trace-of-Inverse-Covariance Reduction

Convexity of `x ↦ log(1 + x⁻¹)`, harmonic-mean and expectation Jensen lower bounds on the
average achievable rate (AAR), equivalence between Problems (P4) and (P5), the trace-eigenvalue
operator norm inequality for positive semidefinite matrices, and reduction to the
trace-of-inverse-covariance minimization (TicMin) problem (P6).

## Main declarations

- `convexOn_log_one_add_inv`, `convexOn_logb_two_one_add_inv`: convexity of `x ↦ log(1 + x⁻¹)`
  and `x ↦ log₂(1 + x⁻¹)` on `(0, ∞)`.
- `deterministicSumRate_ge_harmonicLowerBound`, `deterministicSumRate_ge_harmonicLowerBound_logb`:
  per-slot harmonic-mean lower bound on the multi-stream sum rate (`TWC_final.tex` Eq. 24,
  first inequality).
- `expectedSumRate_ge_jensenLowerBound`, `expectedSumRate_ge_jensenLowerBound_log`: expectation
  Jensen lower bound on the average achievable rate in base-2 (`Real.logb 2`) and natural
  logarithms (`TWC_final.tex` Eq. 24, second inequality).
- `problemP4_iff_problemP5`, `problemP4_iff_problemP5_mul_streams`, `problemP4_iff_problemP5_log`,
  `problemP4_iff_problemP5_mul_streams_log`: equivalence between maximizing the AAR lower bound
  in Problem (P4) and minimizing `trace(Λ⁻¹ 𝔼[Φ⁻¹])` in Problem (P5) (`TWC_final.tex` Problems
  (P4)–(P5)).
- `opNorm_eq_maxEigenvalue`, `re_trace_mul_le_opNorm_mul_re_trace`,
  `re_trace_mul_le_re_trace_mul_re_trace`, `opNorm_lt_trace_counterexample`: spectral upper bound
  `Re(trace(A B)) ≤ ‖B‖₂ Re(trace(A)) = λ_max(B) Re(trace(A)) ≤ Re(trace(A)) Re(trace(B))` for
  positive semidefinite matrices and rank-one tightness witness (`TWC_final.tex` Lemma 1, Eq. 34,
  and Appendix A).
- `ticMinUpperBound_le`: upper bound on `Re(trace(Λ⁻¹ W⁻¹)) / (N_r - M)` reducing Problem (P5)
  to the TicMin objective of Problem (P6) (`TWC_final.tex` Eq. 35).

## Source correspondence

Anchored to `TWC_final.tex` (`arXiv:2206.07276v1`):
- Section III-C (Eq. 24, Problems (P4)–(P5)): `convexOn_log_one_add_inv`,
  `convexOn_logb_two_one_add_inv`, `deterministicSumRate_ge_harmonicLowerBound`,
  `deterministicSumRate_ge_harmonicLowerBound_logb`, `expectedSumRate_ge_jensenLowerBound`,
  `expectedSumRate_ge_jensenLowerBound_log`, `problemP4_iff_problemP5`,
  `problemP4_iff_problemP5_mul_streams`, `problemP4_iff_problemP5_log`,
  `problemP4_iff_problemP5_mul_streams_log`.
- Section III-C Lemma 1 (Eq. 34) and Appendix A:
  `opNorm_eq_maxEigenvalue`, `re_trace_mul_le_opNorm_mul_re_trace`,
  `re_trace_mul_le_re_trace_mul_re_trace`, `opNorm_lt_trace_counterexample`.
- Section III-C (Eq. 35): `ticMinUpperBound_le`.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory
open scoped BigOperators ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_07276

/-! ### Section 1: Convexity of `x ↦ log(1 + x⁻¹)` on `(0, ∞)` -/

section LogOneAddInvConvexity

private lemma hasDerivAt_log_one_add_inv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t⁻¹)) (-(x ^ 2 + x)⁻¹) x := by
  have h1 : 0 < 1 + x⁻¹ := by positivity
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 + t⁻¹) (-(x ^ 2)⁻¹) x :=
    (hasDerivAt_inv hx.ne').const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t⁻¹)) (-(x ^ 2)⁻¹ / (1 + x⁻¹)) x :=
    hinv.log h1.ne'
  have heq : -(x ^ 2)⁻¹ / (1 + x⁻¹) = -(x ^ 2 + x)⁻¹ := by
    have hx2 : x ^ 2 + x ≠ 0 := by positivity
    field_simp [hx.ne', hx2]
  rwa [heq] at hlog

private lemma hasDerivAt_neg_inv_sq_add_self {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + t)⁻¹) ((2 * x + 1) / (x ^ 2 + x) ^ 2) x := by
  have hpos : 0 < x ^ 2 + x := by positivity
  have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t) (2 * x + 1) x := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
      ((hasDerivAt_pow 2 x).fun_add (hasDerivAt_id x))
  have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + t)⁻¹) (-(2 * x + 1) / (x ^ 2 + x) ^ 2) x := by
    simpa only [neg_div] using hpoly.fun_inv hpos.ne'
  simpa only [neg_div, neg_neg] using hinv.fun_neg

/-- The function `x ↦ Real.log (1 + x⁻¹)` is convex on `(0, ∞)`, since its second derivative is
`(2x + 1) / (x² + x)² > 0` for `x > 0`. -/
theorem convexOn_log_one_add_inv :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ Real.log (1 + x⁻¹)) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x⁻¹)
  let f' : ℝ → ℝ := fun x ↦ -(x ^ 2 + x)⁻¹
  have hf'_eq : Set.EqOn (deriv f) f' (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_log_one_add_inv hx).deriv
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_log_one_add_inv hx).differentiableAt.differentiableWithinAt
  have hf'_diff : DifferentiableOn ℝ f' (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_neg_inv_sq_add_self hx).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hf_diff.continuousOn ?_ ?_ ?_
  · rwa [interior_Ioi]
  · rw [interior_Ioi]
    exact hf'_diff.congr hf'_eq
  · intro x hx
    rw [interior_Ioi, Set.mem_Ioi] at hx
    have h_ev : deriv f =ᶠ[nhds x] f' :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hf'_eq hy
    have hd2 : deriv^[2] f x = (2 * x + 1) / (x ^ 2 + x) ^ 2 := by
      change deriv (deriv f) x = _
      rw [h_ev.deriv_eq, (hasDerivAt_neg_inv_sq_add_self hx).deriv]
    rw [hd2]
    positivity

/-- The base-2 logarithm `x ↦ Real.logb 2 (1 + x⁻¹)` is convex on `(0, ∞)`. -/
theorem convexOn_logb_two_one_add_inv :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ Real.logb 2 (1 + x⁻¹)) := by
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  have heq : (fun x : ℝ ↦ Real.logb 2 (1 + x⁻¹)) =
      (Real.log 2)⁻¹ • (fun x : ℝ ↦ Real.log (1 + x⁻¹)) := by
    funext x
    simp [Real.logb, div_eq_inv_mul]
  rw [heq]
  exact convexOn_log_one_add_inv.smul hlog2

end LogOneAddInvConvexity

/-! ### Section 2: Harmonic-Mean and Expectation Jensen Lower Bounds (Eq. 24, Problems P4–P5) -/

section SumRateLowerBounds

private lemma convexOn_log_one_add_mul_inv {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ Real.log (1 + c * x⁻¹)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcx : c⁻¹ * x ∈ Set.Ioi 0 := mul_pos (inv_pos.mpr hc) hx
  have hcy : c⁻¹ * y ∈ Set.Ioi 0 := mul_pos (inv_pos.mpr hc) hy
  have hconv := convexOn_log_one_add_inv.2 hcx hcy ha hb hab
  have hlin : a • (c⁻¹ * x) + b • (c⁻¹ * y) = c⁻¹ * (a • x + b • y) := by
    simp only [smul_eq_mul]
    ring
  rw [hlin] at hconv
  have hsimp (z : ℝ) : Real.log (1 + (c⁻¹ * z)⁻¹) = Real.log (1 + c * z⁻¹) := by
    rw [mul_inv, inv_inv]
  simpa only [hsimp] using hconv

/-- Deterministic per-slot sum-rate harmonic-mean lower bound (`TWC_final.tex` Eq. 24, first
inequality):
`M * log(1 + M / (σ_n² ∑_m P_m⁻¹ f_m)) ≤ ∑_m log(1 + P_m / (σ_n² f_m))`. -/
theorem deterministicSumRate_ge_harmonicLowerBound {M : ℕ} (hM : 1 ≤ M)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) {P f : Fin M → ℝ}
    (hP : ∀ m, 0 < P m) (hf : ∀ m, 0 < f m) :
    (M : ℝ) * Real.log (1 + (M : ℝ) / (sigmaSq * ∑ m : Fin M, (P m)⁻¹ * f m)) ≤
      ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f m)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : Fin M → ℝ := fun m ↦ sigmaSq * (P m)⁻¹ * f m
  let w : Fin M → ℝ := fun _ ↦ (M : ℝ)⁻¹
  have hw_nonneg : ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ w m := fun _ _ ↦
    inv_nonneg.mpr hM_pos.le
  have hw_sum : ∑ m ∈ (Finset.univ : Finset (Fin M)), w m = 1 := by
    simp [w, mul_inv_cancel₀ hM_pos.ne']
  have hx_mem : ∀ m ∈ (Finset.univ : Finset (Fin M)), x m ∈ Set.Ioi 0 := fun m _ ↦ by
    rw [Set.mem_Ioi]
    dsimp [x]
    positivity [hsigma, hP m, hf m]
  have hjensen := convexOn_log_one_add_inv.map_sum_le hw_nonneg hw_sum hx_mem
  simp only [smul_eq_mul, w, x] at hjensen
  have hfactor : ∑ i : Fin M, sigmaSq * (P i)⁻¹ * f i =
      sigmaSq * ∑ i : Fin M, (P i)⁻¹ * f i := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hsum_x : (∑ m : Fin M, (M : ℝ)⁻¹ * (sigmaSq * (P m)⁻¹ * f m))⁻¹ =
      (M : ℝ) / (sigmaSq * ∑ m : Fin M, (P m)⁻¹ * f m) := by
    rw [← Finset.mul_sum, hfactor, mul_inv, inv_inv, div_eq_inv_mul]
    ring
  have hterm (m : Fin M) : (sigmaSq * (P m)⁻¹ * f m)⁻¹ = P m / (sigmaSq * f m) := by
    field_simp [hsigma.ne', (hP m).ne', (hf m).ne']
  have hcancel (m : Fin M) :
      (M : ℝ) * ((M : ℝ)⁻¹ * Real.log (1 + P m / (sigmaSq * f m))) =
        Real.log (1 + P m / (sigmaSq * f m)) := by
    rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
  calc
    (M : ℝ) * Real.log (1 + (M : ℝ) / (sigmaSq * ∑ m : Fin M, (P m)⁻¹ * f m))
      = (M : ℝ) * Real.log (1 + (∑ m : Fin M, (M : ℝ)⁻¹ * (sigmaSq * (P m)⁻¹ * f m))⁻¹) := by
          rw [hsum_x]
    _ ≤ (M : ℝ) * ∑ m : Fin M, (M : ℝ)⁻¹ * Real.log (1 + (sigmaSq * (P m)⁻¹ * f m)⁻¹) :=
          mul_le_mul_of_nonneg_left hjensen hM_pos.le
    _ = ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f m)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hterm, hcancel]

/-- Base-2 logarithm counterpart of `deterministicSumRate_ge_harmonicLowerBound`
(`TWC_final.tex` Eq. 24, first inequality). -/
theorem deterministicSumRate_ge_harmonicLowerBound_logb {M : ℕ} (hM : 1 ≤ M)
    {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) {P f : Fin M → ℝ}
    (hP : ∀ m, 0 < P m) (hf : ∀ m, 0 < f m) :
    (M : ℝ) * Real.logb 2 (1 + (M : ℝ) / (sigmaSq * ∑ m : Fin M, (P m)⁻¹ * f m)) ≤
      ∑ m : Fin M, Real.logb 2 (1 + P m / (sigmaSq * f m)) := by
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  have hbase := deterministicSumRate_ge_harmonicLowerBound hM hsigma hP hf
  calc
    (M : ℝ) * Real.logb 2 (1 + (M : ℝ) / (sigmaSq * ∑ m : Fin M, (P m)⁻¹ * f m))
      = (Real.log 2)⁻¹ * ((M : ℝ) *
          Real.log (1 + (M : ℝ) / (sigmaSq * ∑ m : Fin M, (P m)⁻¹ * f m))) := by
        simp only [Real.logb, div_eq_inv_mul]
        ring
    _ ≤ (Real.log 2)⁻¹ * ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f m)) :=
        mul_le_mul_of_nonneg_left hbase hlog2
    _ = ∑ m : Fin M, Real.logb 2 (1 + P m / (sigmaSq * f m)) := by
        simp only [Real.logb, div_eq_inv_mul, Finset.mul_sum]

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ :=
      integrable_finset_sum_real s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma jensen_log_one_add_mul_inv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    {δ : Ω → ℝ} (hδ_pos : ∀ᵐ ω ∂μ, δ ω ∈ Set.Ioi 0) (hδ_int : Integrable δ μ)
    (hgδ_int : Integrable (fun ω ↦ Real.log (1 + c * (δ ω)⁻¹)) μ) :
    Real.log (1 + c * (∫ ω, δ ω ∂μ)⁻¹) ≤ ∫ ω, Real.log (1 + c * (δ ω)⁻¹) ∂μ := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + c * x⁻¹)
  have hg_conv : ConvexOn ℝ (Set.Ioi 0) g := convexOn_log_one_add_mul_inv hc
  have hm_pos : 0 < ∫ ω, δ ω ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae (hδ_pos.mono fun _ h ↦ h.le) hδ_int).mpr
      (by
        have hsupp : Function.support δ =ᵐ[μ] Set.univ := by
          filter_upwards [hδ_pos] with ω hω
          simp [Function.mem_support, hω.ne']
        rw [measure_congr hsupp]
        simp)
  let m : ℝ := ∫ ω, δ ω ∂μ
  have hm_mem : m ∈ Set.Ioi 0 := hm_pos
  have hg_diff : DifferentiableAt ℝ g m := by
    have h1 : 1 + c * m⁻¹ ≠ 0 := by positivity
    exact ((differentiableAt_id (𝕜 := ℝ) (x := m)).inv hm_pos.ne' |>.const_mul c
      |>.const_add 1).log h1
  have htan : ∀ x ∈ Set.Ioi 0, g m + deriv g m * (x - m) ≤ g x := by
    intro x hx
    rcases lt_trichotomy m x with hmx | rfl | hxm
    · have hsl := hg_conv.le_slope_of_hasDerivAt hm_mem hx hmx hg_diff.hasDerivAt
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hmx)] at hsl
      linarith
    · simp
    · have hsl := hg_conv.slope_le_of_hasDerivAt hx hm_mem hxm hg_diff.hasDerivAt
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxm)] at hsl
      linarith
  have hsub_int : Integrable (fun ω ↦ δ ω - m) μ := hδ_int.sub (integrable_const m)
  have hlin_int : Integrable (fun ω ↦ g m + deriv g m * (δ ω - m)) μ :=
    (integrable_const (g m)).add (hsub_int.const_mul (deriv g m))
  have hlin_eq : ∫ ω, (g m + deriv g m * (δ ω - m)) ∂μ = g m := by
    rw [integral_add (integrable_const (g m)) (hsub_int.const_mul (deriv g m)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hsub : ∫ ω, (δ ω - m) ∂μ = 0 := by
      rw [integral_sub hδ_int (integrable_const m)]
      simp [integral_const, probReal_univ, m]
    rw [hsub, mul_zero, add_zero]
  change g m ≤ ∫ ω, g (δ ω) ∂μ
  rw [← hlin_eq]
  exact integral_mono_ae hlin_int hgδ_int (hδ_pos.mono fun ω hω ↦ htan (δ ω) hω)

/-- Expectation Jensen lower bound on the average achievable rate in natural logarithms
(`TWC_final.tex` Eq. 24, second inequality, natural-log scaling):
`M * log(1 + (M / σ_n²) / Re(trace(Λ⁻¹ 𝔼[Φ⁻¹]))) ≤ 𝔼[∑_m log(1 + P_m / (σ_n² f_m))]`. -/
theorem expectedSumRate_ge_jensenLowerBound_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 1 ≤ M) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq)
    {P : Fin M → ℝ} (hP : ∀ m, 0 < P m)
    {f : Ω → Fin M → ℝ} (hf_int : ∀ m, Integrable (fun ω ↦ f ω m) μ)
    (hf_pos : ∀ᵐ ω ∂μ, ∀ m, 0 < f ω m)
    (hsum_int : Integrable (fun ω ↦ ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f ω m))) μ)
    {E_inv : Matrix (Fin M) (Fin M) ℂ}
    (hE_diag : ∀ m, E_inv m m = ((∫ ω, f ω m ∂μ : ℝ) : ℂ)) :
    (M : ℝ) * Real.log (1 + ((M : ℝ) / sigmaSq) /
        (Matrix.diagonal (fun m : Fin M ↦ ((P m)⁻¹ : ℂ)) * E_inv).trace.re) ≤
      ∫ ω, ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f ω m)) ∂μ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hM_ne : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let δ : Ω → ℝ := fun ω ↦ sigmaSq * ∑ m : Fin M, (P m)⁻¹ * f ω m
  have hδ_int : Integrable δ μ :=
    (integrable_finset_sum_real Finset.univ fun m _ ↦
      (hf_int m).const_mul (P m)⁻¹).const_mul sigmaSq
  have hδ_pos : ∀ᵐ ω ∂μ, δ ω ∈ Set.Ioi 0 := by
    refine hf_pos.mono fun ω hω ↦ ?_
    change 0 < sigmaSq * ∑ m : Fin M, (P m)⁻¹ * f ω m
    refine mul_pos hsigma (Finset.sum_pos (fun m _ ↦ ?_) Finset.univ_nonempty)
    exact mul_pos (inv_pos.mpr (hP m)) (hω m)
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + (M : ℝ) * x⁻¹)
  have hg_aesm : AEStronglyMeasurable (fun ω ↦ g (δ ω)) μ := by
    have hmeas : Measurable g :=
      Real.measurable_log.comp (measurable_const.add (measurable_id.inv.const_mul (M : ℝ)))
    exact hmeas.comp_aemeasurable hδ_int.aemeasurable |>.aestronglyMeasurable
  have hg_bound : ∀ᵐ ω ∂μ,
      ‖g (δ ω)‖ ≤ ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f ω m)) := by
    refine hf_pos.mono fun ω hω ↦ ?_
    have hδω : 0 < δ ω :=
      mul_pos hsigma (Finset.sum_pos (fun m _ ↦ mul_pos (inv_pos.mpr (hP m)) (hω m))
        Finset.univ_nonempty)
    have hg_nonneg : 0 ≤ g (δ ω) := by
      apply Real.log_nonneg
      have : 0 ≤ (M : ℝ) * (δ ω)⁻¹ := by positivity
      linarith
    rw [Real.norm_of_nonneg hg_nonneg]
    have hdet := deterministicSumRate_ge_harmonicLowerBound hM hsigma hP hω
    have h1 : g (δ ω) ≤ (M : ℝ) * g (δ ω) := le_mul_of_one_le_left hg_nonneg hM_ge_one
    have hg_eq : g (δ ω) = Real.log (1 + (M : ℝ) / (sigmaSq * ∑ m : Fin M, (P m)⁻¹ * f ω m)) := by
      simp [g, δ, div_eq_mul_inv]
    rw [hg_eq] at h1
    exact h1.trans hdet
  have hgδ_int : Integrable (fun ω ↦ g (δ ω)) μ :=
    hsum_int.mono' hg_aesm hg_bound
  have hjensen : g (∫ ω, δ ω ∂μ) ≤ ∫ ω, g (δ ω) ∂μ :=
    jensen_log_one_add_mul_inv hM_pos hδ_pos hδ_int hgδ_int
  have hmono : ∫ ω, (M : ℝ) * g (δ ω) ∂μ ≤
      ∫ ω, ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f ω m)) ∂μ := by
    refine integral_mono_ae (hgδ_int.const_mul (M : ℝ)) hsum_int ?_
    refine hf_pos.mono fun ω hω ↦ ?_
    have hdet := deterministicSumRate_ge_harmonicLowerBound hM hsigma hP hω
    simpa [g, δ, div_eq_mul_inv] using hdet
  have h_int_δ : ∫ ω, δ ω ∂μ = sigmaSq * ∑ m : Fin M, (P m)⁻¹ * ∫ ω, f ω m ∂μ := by
    simp only [δ, integral_const_mul]
    congr 1
    rw [integral_finset_sum_real Finset.univ fun m _ ↦ (hf_int m).const_mul (P m)⁻¹]
    simp only [integral_const_mul]
  have htrace : (Matrix.diagonal (fun m : Fin M ↦ ((P m)⁻¹ : ℂ)) * E_inv).trace.re =
      ∑ m : Fin M, (P m)⁻¹ * ∫ ω, f ω m ∂μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hE_diag,
      Complex.re_sum, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  calc
    (M : ℝ) * Real.log (1 + ((M : ℝ) / sigmaSq) /
        (Matrix.diagonal (fun m : Fin M ↦ ((P m)⁻¹ : ℂ)) * E_inv).trace.re)
      = (M : ℝ) * g (∫ ω, δ ω ∂μ) := by
        rw [h_int_δ, htrace]
        dsimp [g]
        congr 2
        rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring
    _ ≤ (M : ℝ) * ∫ ω, g (δ ω) ∂μ :=
        mul_le_mul_of_nonneg_left hjensen hM_pos.le
    _ = ∫ ω, (M : ℝ) * g (δ ω) ∂μ :=
        (integral_const_mul (M : ℝ) (fun ω ↦ g (δ ω))).symm
    _ ≤ ∫ ω, ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f ω m)) ∂μ :=
        hmono

/-- Expectation Jensen lower bound on the average achievable rate (`TWC_final.tex` Eq. 24,
second inequality):
`M * log₂(1 + (M / σ_n²) / Re(trace(Λ⁻¹ 𝔼[Φ⁻¹]))) ≤ 𝔼[∑_m log₂(1 + P_m / (σ_n² f_m))]`. -/
theorem expectedSumRate_ge_jensenLowerBound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 1 ≤ M) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq)
    {P : Fin M → ℝ} (hP : ∀ m, 0 < P m)
    {f : Ω → Fin M → ℝ} (hf_int : ∀ m, Integrable (fun ω ↦ f ω m) μ)
    (hf_pos : ∀ᵐ ω ∂μ, ∀ m, 0 < f ω m)
    (hsum_int : Integrable (fun ω ↦ ∑ m : Fin M, Real.logb 2 (1 + P m / (sigmaSq * f ω m))) μ)
    {E_inv : Matrix (Fin M) (Fin M) ℂ}
    (hE_diag : ∀ m, E_inv m m = ((∫ ω, f ω m ∂μ : ℝ) : ℂ)) :
    (M : ℝ) * Real.logb 2 (1 + ((M : ℝ) / sigmaSq) /
        (Matrix.diagonal (fun m : Fin M ↦ ((P m)⁻¹ : ℂ)) * E_inv).trace.re) ≤
      ∫ ω, ∑ m : Fin M, Real.logb 2 (1 + P m / (sigmaSq * f ω m)) ∂μ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_inv_nn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog2_pos.le
  have hfun_eq : (fun ω ↦ ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f ω m))) =
      fun ω ↦ Real.log 2 * ∑ m : Fin M, Real.logb 2 (1 + P m / (sigmaSq * f ω m)) := by
    funext ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Real.logb]
    rw [mul_div_cancel₀ _ hlog2_pos.ne']
  have hsum_int_log :
      Integrable (fun ω ↦ ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f ω m))) μ := by
    rw [hfun_eq]
    exact hsum_int.const_mul (Real.log 2)
  have hbase :=
    expectedSumRate_ge_jensenLowerBound_log hM hsigma hP hf_int hf_pos hsum_int_log hE_diag
  have hsum_logb : (fun ω ↦ ∑ m : Fin M, Real.logb 2 (1 + P m / (sigmaSq * f ω m))) =
      fun ω ↦ (Real.log 2)⁻¹ * ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f ω m)) := by
    funext ω
    simp only [Real.logb, div_eq_inv_mul, Finset.mul_sum]
  calc
    (M : ℝ) * Real.logb 2 (1 + ((M : ℝ) / sigmaSq) /
        (Matrix.diagonal (fun m : Fin M ↦ ((P m)⁻¹ : ℂ)) * E_inv).trace.re)
      = (Real.log 2)⁻¹ * ((M : ℝ) * Real.log (1 + ((M : ℝ) / sigmaSq) /
          (Matrix.diagonal (fun m : Fin M ↦ ((P m)⁻¹ : ℂ)) * E_inv).trace.re)) := by
        simp only [Real.logb, div_eq_inv_mul]
        ring
    _ ≤ (Real.log 2)⁻¹ * ∫ ω, ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f ω m)) ∂μ :=
        mul_le_mul_of_nonneg_left hbase hlog2_inv_nn
    _ = ∫ ω, (Real.log 2)⁻¹ * ∑ m : Fin M, Real.log (1 + P m / (sigmaSq * f ω m)) ∂μ :=
        (integral_const_mul (Real.log 2)⁻¹ _).symm
    _ = ∫ ω, ∑ m : Fin M, Real.logb 2 (1 + P m / (sigmaSq * f ω m)) ∂μ := by
        rw [← hsum_logb]

/-- Natural-log monotone equivalence between the AAR lower bound objective in Problem (P4) and
the trace-of-inverse-covariance minimization objective in Problem (P5) (`TWC_final.tex` Problems
(P4)–(P5)): for `0 < Mtilde`, `0 < z₁`, `0 < z₂`,
`Mtilde * log(1 + Mtilde / z₂) ≤ Mtilde * log(1 + Mtilde / z₁) ↔ z₁ ≤ z₂`. -/
theorem problemP4_iff_problemP5_log {Mtilde z₁ z₂ : ℝ}
    (hMtilde : 0 < Mtilde) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    Mtilde * Real.log (1 + Mtilde / z₂) ≤ Mtilde * Real.log (1 + Mtilde / z₁) ↔ z₁ ≤ z₂ := by
  have h1 : 0 < 1 + Mtilde / z₂ := by positivity
  have h2 : 0 < 1 + Mtilde / z₁ := by positivity
  rw [mul_le_mul_iff_right₀ hMtilde, Real.log_le_log_iff h1 h2, add_le_add_iff_left,
    div_le_div_iff₀ hz₂ hz₁, mul_le_mul_iff_right₀ hMtilde]

/-- Monotone equivalence between the base-2 AAR lower bound objective in Problem (P4) and the
trace-of-inverse-covariance minimization objective in Problem (P5) (`TWC_final.tex` Problems
(P4)–(P5)): for `0 < Mtilde`, `0 < z₁`, `0 < z₂`,
`Mtilde * log₂(1 + Mtilde / z₂) ≤ Mtilde * log₂(1 + Mtilde / z₁) ↔ z₁ ≤ z₂`. -/
theorem problemP4_iff_problemP5 {Mtilde z₁ z₂ : ℝ}
    (hMtilde : 0 < Mtilde) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    Mtilde * Real.logb 2 (1 + Mtilde / z₂) ≤ Mtilde * Real.logb 2 (1 + Mtilde / z₁) ↔
      z₁ ≤ z₂ := by
  have hlog2_inv : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos one_lt_two)
  have hrew : ∀ z : ℝ,
      Mtilde * Real.logb 2 (1 + Mtilde / z) =
        (Real.log 2)⁻¹ * (Mtilde * Real.log (1 + Mtilde / z)) := fun z ↦ by
    simp only [Real.logb, div_eq_inv_mul]
    ring
  rw [hrew z₂, hrew z₁, mul_le_mul_iff_right₀ hlog2_inv]
  exact problemP4_iff_problemP5_log hMtilde hz₁ hz₂

/-- Natural-log stream-scaled monotone equivalence between Problem (P4) and Problem (P5)
(`TWC_final.tex` Eq. (24), Problems (P4)–(P5)): for `1 ≤ M`, `0 < Mtilde`, `0 < z₁`, `0 < z₂`,
`(M : ℝ) * log(1 + Mtilde / z₂) ≤ (M : ℝ) * log(1 + Mtilde / z₁) ↔ z₁ ≤ z₂`. -/
theorem problemP4_iff_problemP5_mul_streams_log {M : ℕ} (hM : 1 ≤ M) {Mtilde z₁ z₂ : ℝ}
    (hMtilde : 0 < Mtilde) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    (M : ℝ) * Real.log (1 + Mtilde / z₂) ≤ (M : ℝ) * Real.log (1 + Mtilde / z₁) ↔ z₁ ≤ z₂ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < 1 + Mtilde / z₂ := by positivity
  have h2 : 0 < 1 + Mtilde / z₁ := by positivity
  rw [mul_le_mul_iff_right₀ hM_pos, Real.log_le_log_iff h1 h2, add_le_add_iff_left,
    div_le_div_iff₀ hz₂ hz₁, mul_le_mul_iff_right₀ hMtilde]

/-- Stream-scaled monotone equivalence between Problem (P4) and Problem (P5) in base-2 logarithms
(`TWC_final.tex` Eq. (24), Problems (P4)–(P5)): for `1 ≤ M`, `0 < Mtilde`, `0 < z₁`, `0 < z₂`,
`(M : ℝ) * log₂(1 + Mtilde / z₂) ≤ (M : ℝ) * log₂(1 + Mtilde / z₁) ↔ z₁ ≤ z₂`. -/
theorem problemP4_iff_problemP5_mul_streams {M : ℕ} (hM : 1 ≤ M) {Mtilde z₁ z₂ : ℝ}
    (hMtilde : 0 < Mtilde) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    (M : ℝ) * Real.logb 2 (1 + Mtilde / z₂) ≤ (M : ℝ) * Real.logb 2 (1 + Mtilde / z₁) ↔
      z₁ ≤ z₂ := by
  have hlog2_inv : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos one_lt_two)
  have hrew : ∀ z : ℝ,
      (M : ℝ) * Real.logb 2 (1 + Mtilde / z) =
        (Real.log 2)⁻¹ * ((M : ℝ) * Real.log (1 + Mtilde / z)) := fun z ↦ by
    simp only [Real.logb, div_eq_inv_mul]
    ring
  rw [hrew z₂, hrew z₁, mul_le_mul_iff_right₀ hlog2_inv]
  exact problemP4_iff_problemP5_mul_streams_log hM hMtilde hz₁ hz₂

end SumRateLowerBounds

/-! ### Section 3: Trace-Eigenvalue-Operator-Norm Inequality (Lemma 1, Eq. 34, Appendix A) -/

section TraceSpectralBound

/-- On a nonempty finite index type, the Euclidean operator norm `‖B‖₂` of a positive
semidefinite matrix `B` equals its largest real eigenvalue `λ_max(B)` (`TWC_final.tex` Lemma 1,
Eq. 34). -/
theorem opNorm_eq_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℂ} (hB : B.PosSemidef) :
    ‖B‖ = hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  hB.l2_opNorm_eq_eigenvalues₀_zero

/-- First inequality of Lemma 1 (`TWC_final.tex` Lemma 1, Eq. 34, Appendix A):
for positive semidefinite complex matrices `A, B`,
`Re(trace(A * B)) ≤ ‖B‖₂ * Re(trace(A))`. -/
theorem re_trace_mul_le_opNorm_mul_re_trace {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.re ≤ ‖B‖ * A.trace.re := by
  let U : Matrix n n ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  let D : Matrix n n ℂ := Matrix.diagonal fun i : n ↦ (hB.isHermitian.eigenvalues i : ℂ)
  have hspec : B = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hB.isHermitian.spectral_theorem
  have hcyc : (A * B).trace = ((star U * A * U) * D).trace := by
    calc
      (A * B).trace = ((A * U) * (D * star U)).trace := by
        rw [hspec]
        simp only [Matrix.mul_assoc]
      _ = ((D * star U) * (A * U)).trace := Matrix.trace_mul_comm _ _
      _ = (D * (star U * A * U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((star U * A * U) * D).trace := Matrix.trace_mul_comm _ _
  have htrace_A : (star U * A * U).trace = A.trace := by
    calc
      (star U * A * U).trace = (star U * (A * U)).trace := by rw [Matrix.mul_assoc]
      _ = ((A * U) * star U).trace := Matrix.trace_mul_comm _ _
      _ = (A * (U * star U)).trace := by rw [Matrix.mul_assoc]
      _ = A.trace := by
        have hU : U * star U = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
        rw [hU, Matrix.mul_one]
  have hdiag_nonneg (i : n) : 0 ≤ ((star U * A * U) i i).re := by
    let v : n → ℂ := ⇑(hB.isHermitian.eigenvectorBasis i)
    have hquad : (star U * A * U) i i = star v ⬝ᵥ (A *ᵥ v) := by
      simp only [Matrix.mul_apply, Matrix.star_apply, dotProduct, mulVec, Pi.star_apply,
        IsHermitian.eigenvectorUnitary_apply, U, v]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hquad]
    exact hA.re_dotProduct_nonneg v
  have heig_le (i : n) : hB.isHermitian.eigenvalues i ≤ ‖B‖ := by
    rw [opNorm_eq_maxEigenvalue hB, IsHermitian.eigenvalues]
    exact hB.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  have hsum_re : (A * B).trace.re =
      ∑ i : n, ((star U * A * U) i i).re * hB.isHermitian.eigenvalues i := by
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, D,
      Complex.re_sum, mul_comm ((star U * A * U) _ _), Complex.re_ofReal_mul, mul_comm]
  calc
    (A * B).trace.re
      = ∑ i : n, ((star U * A * U) i i).re * hB.isHermitian.eigenvalues i := hsum_re
    _ ≤ ∑ i : n, ((star U * A * U) i i).re * ‖B‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (heig_le i) (hdiag_nonneg i)
    _ = ‖B‖ * (star U * A * U).trace.re := by
        rw [← Finset.sum_mul, mul_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    _ = ‖B‖ * A.trace.re := by rw [htrace_A]

/-- Second inequality of Lemma 1 (`TWC_final.tex` Lemma 1, Eq. 34): for positive semidefinite
complex matrices `A, B`, `‖B‖₂ * Re(trace(A)) ≤ Re(trace(A)) * Re(trace(B))`. -/
theorem re_trace_mul_le_re_trace_mul_re_trace {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖B‖ * A.trace.re ≤ A.trace.re * B.trace.re := by
  have hAtr : 0 ≤ A.trace.re := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hBtr : B.trace.re = ∑ i : n, hB.isHermitian.eigenvalues i := by
    rw [hB.isHermitian.trace_eq_sum_eigenvalues]
    simp
  have hnorm_le : ‖B‖ ≤ B.trace.re := by
    rw [opNorm_eq_maxEigenvalue hB, hBtr]
    have he0 : hB.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) =
        hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      simp [IsHermitian.eigenvalues, e]
    rw [← he0]
    exact Finset.single_le_sum (fun i _ ↦ hB.eigenvalues_nonneg i) (Finset.mem_univ _)
  rw [mul_comm ‖B‖]
  exact mul_le_mul_of_nonneg_left hnorm_le hAtr

/-- Counterexample showing that the strict prose inequality `‖B‖₂ < Re(trace(B))` in
`TWC_final.tex` Lemma 1 (`TWC_final.tex:646`) fails for rank-one positive semidefinite matrices,
confirming the non-strict `≤` in `TWC_final.tex` Eq. (34). -/
theorem opNorm_lt_trace_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
    B.PosSemidef ∧ B ≠ 0 ∧ ‖B‖ = B.trace.re ∧ ¬ (‖B‖ < B.trace.re) := by
  intro B
  have hB : B.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i
    · norm_num
    · exact le_rfl
  have hBne : B ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [B] at h00
  have hBtr : B.trace.re = 1 := by
    simp [B, Matrix.trace, Fin.sum_univ_two]
  have hBB : (B * B).trace.re = 1 := by
    have hsq : B * B = B := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B]
    rw [hsq, hBtr]
  have hge : 1 ≤ ‖B‖ := by
    have hle := re_trace_mul_le_opNorm_mul_re_trace hB hB
    rw [hBB, hBtr, mul_one] at hle
    exact hle
  have hle : ‖B‖ ≤ 1 := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := Matrix.PosDef.one.posSemidef
    have h1tr : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2 := by
      simp [Matrix.trace]
    have hmul := re_trace_mul_le_re_trace_mul_re_trace h1 hB
    rw [h1tr, hBtr, mul_one] at hmul
    linarith
  have heq : ‖B‖ = B.trace.re := by
    rw [hBtr]
    exact le_antisymm hle hge
  exact ⟨hB, hBne, heq, by rw [heq]; exact lt_irrefl _⟩

end TraceSpectralBound

/-! ### Section 4: Reduction to Trace-of-Inverse-Covariance Minimization (Eq. 35) -/

section TicMinReduction

/-- Upper bound reducing the inverse-Wishart objective of Problem (P5) to the TicMin objective
of Problem (P6) (`TWC_final.tex` Eq. 35):
`Re(trace(Λ⁻¹ W⁻¹)) / (N_r - M) ≤ (N_r * ‖Λ⁻¹‖₂ / (N_r - M)) * Re(trace((N_r⁻¹ • W⁻¹)))`. -/
theorem ticMinUpperBound_le {M N_r : ℕ} (hMN : M < N_r) (hM : 0 < M)
    {P : Fin M → ℝ} (hP : ∀ m, 0 < P m)
    {W_inv : Matrix (Fin M) (Fin M) ℂ} (hW : W_inv.PosDef) :
    let LambdaInv : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.diagonal fun m : Fin M ↦ ((P m)⁻¹ : ℂ)
    let W_scaled_inv : Matrix (Fin M) (Fin M) ℂ := ((N_r : ℂ)⁻¹) • W_inv
    (LambdaInv * W_inv).trace.re / ((N_r : ℝ) - (M : ℝ)) ≤
      ((N_r : ℝ) * ‖LambdaInv‖ / ((N_r : ℝ) - (M : ℝ))) * W_scaled_inv.trace.re := by
  intro LambdaInv W_scaled_inv
  have hM_ne : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hNr_pos : (0 : ℝ) < (N_r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < (N_r : ℝ) - (M : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hMN)
  have hLambda_psd : LambdaInv.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun m ↦ ?_
    rw [Pi.zero_apply, ← Complex.ofReal_inv, Complex.nonneg_iff]
    exact ⟨inv_nonneg.mpr (hP m).le, rfl⟩
  have htr_comm : (LambdaInv * W_inv).trace.re = (W_inv * LambdaInv).trace.re := by
    rw [Matrix.trace_mul_comm]
  have htr_le := re_trace_mul_le_opNorm_mul_re_trace hW.posSemidef hLambda_psd
  rw [← htr_comm] at htr_le
  have hdiv : (LambdaInv * W_inv).trace.re / ((N_r : ℝ) - (M : ℝ)) ≤
      (‖LambdaInv‖ * W_inv.trace.re) / ((N_r : ℝ) - (M : ℝ)) :=
    div_le_div_of_nonneg_right htr_le hsub_pos.le
  have hscaled : W_scaled_inv.trace.re = (N_r : ℝ)⁻¹ * W_inv.trace.re := by
    simp only [W_scaled_inv, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  calc
    (LambdaInv * W_inv).trace.re / ((N_r : ℝ) - (M : ℝ))
      ≤ (‖LambdaInv‖ * W_inv.trace.re) / ((N_r : ℝ) - (M : ℝ)) := hdiv
    _ = ((N_r : ℝ) * ‖LambdaInv‖ / ((N_r : ℝ) - (M : ℝ))) * W_scaled_inv.trace.re := by
        rw [hscaled]
        field_simp [hNr_pos.ne', hsub_pos.ne']

end TicMinReduction

end Papers.arxiv_2206_07276
