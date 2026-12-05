/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Marten van Dijk, "Gradient
   Descent-Type Methods: Background and Simple Unified Convergence Analysis", arXiv:2212.09413,
   https://arxiv.org/abs/2212.09413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09413.Defs
public import Papers.arxiv_2212_09413.MinibatchCondExp
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Algorithm 1 Loop Indexing and Variance-Reduced Gradient Estimators (Sections 3.1 and 3.2)

Formalization of Algorithm 1 loop indexing and unbiased/variance-reduced stochastic gradient
estimators (SVRG, SARAH, and Hybrid SARAH-SGD) from Tran-Dinh and van Dijk,
*Gradient Descent-Type Methods -- Background and Simple Unified Convergence Analysis*
(`arXiv:2212.09413`), building on `MinibatchCondExp`.

## Main declarations

- **Algorithm 1 indexing & Erratum 4**: `doubleToSingleIndex_lt`, `doubleToSingleIndex_step_succ`,
  `doubleToSingleIndex_stage_succ`, `doubleToSingleIndex_stage_boundary`, `doubleToSingleEquiv`,
  `val_doubleToSingleEquiv`, `doubleToSingleEquiv_symm_apply`, `doubleToSingleIndex_bijective`,
  `sum_const_stage_eq_doubleToSingleIndex`, `doubleToSingleIndex_minus_one_erratum`,
  `gdIter_id_neg_eq_sgdIter`, `alg1DoubleLoop`, `alg1DoubleLoop_zero_zero`,
  `alg1DoubleLoop_succ_zero`, `alg1DoubleLoop_step_succ`, `alg1_doubleLoop_eq_singleLoop`.
- **SVRG, SARAH, and Hybrid estimators & Errata 5–6**: `svrgEst_unbiased`,
  `svrgEst_condExp_unbiased`, `svrgEst_variance_nonconvex_le`,
  `svrgEst_condExp_variance_nonconvex_le`, `svrg_wStar_variance_counterexample`,
  `svrgEst_variance_convex_le`, `svrg_convex_avgSmooth_variance_counterexample`, `sarahEst_bias`,
  `sarahEst_is_biased`, `sarahEst_condExp_bias`, `sarahEst_variance_eq`,
  `sarahEst_variance_recursion`, `sarahEst_condExp_variance_recursion`,
  `sarahEst_total_variance_recursion`, `hybridEst_bias`, `hybridEst_pi_bias`,
  `hybridEst_is_biased`, `hybridEst_cond_variance_le`, `hybridEst_pi_variance_le`,
  `hybridEst_total_variance_le`, `hybridEst_simple_u_variance`,
  `hybridEst_simple_u_cond_variance_le`, `hybridEst_hat_sigma_mismatch`,
  `hybridEst_hat_sigma_counterexample`.

## Source correspondence

Corresponds to Sections 3.1 and 3.2 of `main.tex`
(`arXiv:2212.09413`):
- Section 3.1 (`\ref{alg:A1}`, lines 720–745): double-to-single loop indexing and
  `\eqref{eq:sgd_update}` as `\eqref{eq:gd_main_iter}` (`gdIter_id_neg_eq_sgdIter`).
- Section 3.2(b) (`\eqref{eq:svrg_estimator}`, `\eqref{eq:sarah_estimator}`,
  `\eqref{eq:hybrid_estimator}`, lines 766–810): SVRG, SARAH, and Hybrid bias/variance bounds.

## Formalization Notes

- **Erratum 4 (Section 3.1, line 743)**: For fixed `T_s = T > 0`, line 743 prints
  `k := (s - 1)T + t` while line 724 indexes `s = 0, …, S - 1`; at `s = 0` and `t < T` this
  is negative, whereas line 742's `∑_{i=0}^{s-1} T_i + t` equals `s * T + t`
  (`doubleToSingleIndex_minus_one_erratum`, `sum_const_stage_eq_doubleToSingleIndex`).
- **Erratum 5 (Section 3.2(b), line 780)**: The claimed nonconvex SVRG variance bound
  `σ_t^2 := L^2 ‖w^t - wStar‖^2` is refuted (`svrg_wStar_variance_counterexample`); the true
  bound is `L^2 / b * ‖w^t - wSnap‖^2 ≤ L^2 * ‖w^t - wSnap‖^2` (`svrgEst_variance_nonconvex_le`).
- **Erratum 6 (Section 3.2(b), line 809)**: Line 809 prints `σHat_t = σ^2 / b_t` instead of
  `σHat_t^2 = σ^2 / b_t`, which mismatches (`hybridEst_hat_sigma_mismatch`) and falsifies
  lines 798 and 805 (`hybridEst_hat_sigma_counterexample`).
- **Erratum 8 (Section 3.2(b), line 780)**: The claimed convex SVRG variance bound
  `4 * L * (F w^t - F wStar + F wSnap - F wStar)` is false under convexity of `F` and
  `L`-average smoothness alone, even with convex smooth components
  (`svrg_convex_avgSmooth_variance_counterexample`); it holds under component-wise convexity and
  component-wise `L`-smoothness (`svrgEst_variance_convex_le`).
-/

public section

noncomputable section

open BigOperators Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2212_09413

/-! ### 1. Algorithm 1 double-loop to single-loop indexing (Section 3.1) -/

section LoopIndexing

/-- When `s < S` and `t < T`, `doubleToSingleIndex T s t` lies strictly below `S * T`. -/
theorem doubleToSingleIndex_lt {S T s t : ℕ} (hs : s < S) (ht : t < T) :
    doubleToSingleIndex T s t < S * T := by
  rw [doubleToSingleIndex_def]
  have h1 : (s + 1) * T ≤ S * T := Nat.mul_le_mul_right T hs
  nlinarith

/-- Incrementing the inner iteration counter `t` increments `doubleToSingleIndex T s t` by `1`. -/
@[simp]
theorem doubleToSingleIndex_step_succ (T s t : ℕ) :
    doubleToSingleIndex T s (t + 1) = doubleToSingleIndex T s t + 1 := by
  rw [doubleToSingleIndex_def, doubleToSingleIndex_def]
  omega

/-- Completing a stage of length `T` advances `doubleToSingleIndex` to the start of stage
`s + 1`. -/
theorem doubleToSingleIndex_stage_succ (T s : ℕ) :
    doubleToSingleIndex T (s + 1) 0 = doubleToSingleIndex T s T := by
  rw [doubleToSingleIndex_def, doubleToSingleIndex_def]
  ring

/-- Boundary transition at the end of an inner loop (`t + 1 = T`). -/
theorem doubleToSingleIndex_stage_boundary {T s t : ℕ} (ht : t + 1 = T) :
    doubleToSingleIndex T s t + 1 = doubleToSingleIndex T (s + 1) 0 := by
  rw [← doubleToSingleIndex_step_succ, ht, doubleToSingleIndex_stage_succ]

/-- Explicit equivalence between double-loop pairs `Fin S × Fin T` and single-loop indices
`Fin (S * T)` for `T > 0`. -/
def doubleToSingleEquiv (S T : ℕ) (hT : 0 < T) : Fin S × Fin T ≃ Fin (S * T) where
  toFun p := ⟨doubleToSingleIndex T p.1.val p.2.val, doubleToSingleIndex_lt p.1.isLt p.2.isLt⟩
  invFun k :=
    (⟨k.val / T, Nat.div_lt_of_lt_mul (mul_comm S T ▸ k.isLt)⟩, ⟨k.val % T, Nat.mod_lt k.val hT⟩)
  left_inv p := by
    ext
    · simp only [doubleToSingleIndex_def]
      rw [Nat.mul_comm p.1.val T, Nat.mul_add_div hT, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · simp only [doubleToSingleIndex_def, Nat.mul_add_mod', Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    ext
    simp only [doubleToSingleIndex_def]
    rw [Nat.mul_comm (k.val / T) T, Nat.div_add_mod]

/-- Evaluation of `doubleToSingleEquiv` at `(s, t)` has underlying natural number
`doubleToSingleIndex T s.val t.val`. -/
@[simp]
theorem val_doubleToSingleEquiv (S T : ℕ) (hT : 0 < T) (p : Fin S × Fin T) :
    (doubleToSingleEquiv S T hT p : ℕ) = doubleToSingleIndex T p.1.val p.2.val := by
  rfl

/-- Inverse of `doubleToSingleEquiv` recovers `(k / T, k % T)`. -/
@[simp]
theorem doubleToSingleEquiv_symm_apply (S T : ℕ) (hT : 0 < T) (k : Fin (S * T)) :
    (doubleToSingleEquiv S T hT).symm k =
      (⟨k.val / T, Nat.div_lt_of_lt_mul (mul_comm S T ▸ k.isLt)⟩,
       ⟨k.val % T, Nat.mod_lt k.val hT⟩) := by
  rfl

/-- The double-to-single index map `(s, t) ↦ doubleToSingleIndex T s t` is a bijection from
`Fin S × Fin T` onto `Fin (S * T)` whenever `T > 0`. -/
theorem doubleToSingleIndex_bijective (S T : ℕ) (hT : 0 < T) :
    Function.Bijective
      (fun p : Fin S × Fin T ↦
        (⟨doubleToSingleIndex T p.1.val p.2.val,
          doubleToSingleIndex_lt p.1.isLt p.2.isLt⟩ : Fin (S * T))) :=
  (doubleToSingleEquiv S T hT).bijective

/-- For constant stage lengths `T_i = T`, the line-742 cumulative counter
`∑_{i=0}^{s-1} T + t` equals `doubleToSingleIndex T s t = s * T + t`. -/
theorem sum_const_stage_eq_doubleToSingleIndex (T s t : ℕ) :
    (∑ _i ∈ Finset.range s, T) + t = doubleToSingleIndex T s t := by
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, doubleToSingleIndex_def]

/-- Erratum 4 (Section 3.1, line 743): with `0`-indexed stages `s = 0, …, S - 1` (line 724) and
fixed stage length `T > 0`, the printed expression `(s - 1) * T + t` is strictly negative at
`s = 0` for `t < T` and strictly smaller than the true cumulative counter
`doubleToSingleIndex T s t = ∑_{i=0}^{s-1} T + t` for all `s`. -/
theorem doubleToSingleIndex_minus_one_erratum {T s t : ℕ} (hT : 0 < T) (ht : t < T) :
    ((0 : ℤ) - 1) * (T : ℤ) + (t : ℤ) < 0 ∧
      ((s : ℤ) - 1) * (T : ℤ) + (t : ℤ) < (doubleToSingleIndex T s t : ℤ) := by
  rw [doubleToSingleIndex_def]; push_cast; constructor <;> linarith

section Alg1Iterates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The unconstrained SGD update `sgdIter` (`\eqref{eq:sgd_update}`) is a special case of the
general scheme `gdIter` (`\eqref{eq:gd_main_iter}`) with `P = id` and `d t _ = -v t`. -/
theorem gdIter_id_neg_eq_sgdIter (v : ℕ → E) (η : ℕ → ℝ) (w0 : E) (t : ℕ) :
    gdIter id η (fun k _ ↦ -v k) w0 t = sgdIter v η w0 t := by
  induction t with
  | zero => simp
  | succ k ih => simp only [gdIter_succ, sgdIter_succ, id_eq, smul_neg, sub_eq_add_neg, ih]

private def alg1Stage (P : E → E) (ηFlat : ℕ → ℝ) (dFlat : ℕ → E → E) (T s : ℕ) (init : E) :
    ℕ → E
  | 0 => init
  | t + 1 =>
    let prev := alg1Stage P ηFlat dFlat T s init t
    P (prev + ηFlat (doubleToSingleIndex T s t) • dFlat (doubleToSingleIndex T s t) prev)

/-- Double-loop Algorithm 1 iterate sequence `w^{s,t}` with constant stage length `T`, starting
from `w^{0,0} = w0` and initializing each new stage `w^{s+1,0}` from `w^{s,T}`. -/
def alg1DoubleLoop (P : E → E) (ηFlat : ℕ → ℝ) (dFlat : ℕ → E → E) (T : ℕ) (w0 : E) :
    ℕ → ℕ → E
  | 0 => alg1Stage P ηFlat dFlat T 0 w0
  | s + 1 => alg1Stage P ηFlat dFlat T (s + 1) (alg1DoubleLoop P ηFlat dFlat T w0 s T)

/-- Initial iterate `w^{0,0}` of `alg1DoubleLoop`. -/
@[simp]
theorem alg1DoubleLoop_zero_zero (P : E → E) (ηFlat : ℕ → ℝ) (dFlat : ℕ → E → E) (T : ℕ)
    (w0 : E) : alg1DoubleLoop P ηFlat dFlat T w0 0 0 = w0 := by
  rfl

/-- Stage boundary `w^{s+1,0} = w^{s,T}` of `alg1DoubleLoop`. -/
@[simp]
theorem alg1DoubleLoop_succ_zero (P : E → E) (ηFlat : ℕ → ℝ) (dFlat : ℕ → E → E) (T : ℕ)
    (w0 : E) (s : ℕ) :
    alg1DoubleLoop P ηFlat dFlat T w0 (s + 1) 0 = alg1DoubleLoop P ηFlat dFlat T w0 s T := by
  rfl

/-- Inner step `w^{s,t+1}` of `alg1DoubleLoop`. -/
@[simp]
theorem alg1DoubleLoop_step_succ (P : E → E) (ηFlat : ℕ → ℝ) (dFlat : ℕ → E → E) (T : ℕ)
    (w0 : E) (s t : ℕ) :
    alg1DoubleLoop P ηFlat dFlat T w0 s (t + 1) =
      P (alg1DoubleLoop P ηFlat dFlat T w0 s t +
        ηFlat (doubleToSingleIndex T s t) •
          dFlat (doubleToSingleIndex T s t) (alg1DoubleLoop P ηFlat dFlat T w0 s t)) := by
  cases s <;> rfl

/-- Double-loop Algorithm 1 trajectory with constant stage length `T` agrees with the single-loop
`gdIter` at `doubleToSingleIndex T s t` for all `t ≤ T`. -/
theorem alg1_doubleLoop_eq_singleLoop (P : E → E) (ηFlat : ℕ → ℝ) (dFlat : ℕ → E → E)
    (T : ℕ) (w0 : E) (s t : ℕ) (ht : t ≤ T) :
    alg1DoubleLoop P ηFlat dFlat T w0 s t =
      gdIter P ηFlat dFlat w0 (doubleToSingleIndex T s t) := by
  induction s generalizing t with
  | zero =>
    induction t with
    | zero => simp [doubleToSingleIndex_def]
    | succ t iht =>
      rw [alg1DoubleLoop_step_succ, iht (by omega), doubleToSingleIndex_step_succ, gdIter_succ]
  | succ s ihs =>
    induction t with
    | zero => rw [alg1DoubleLoop_succ_zero, ihs T le_rfl, doubleToSingleIndex_stage_succ]
    | succ t iht =>
      rw [alg1DoubleLoop_step_succ, iht (by omega), doubleToSingleIndex_step_succ, gdIter_succ]

end Alg1Iterates

end LoopIndexing

/-! ### 2. SVRG estimator (Section 3.2(b), lines 771–780) -/

section SVRG

private lemma integrable_minibatchGrad_pi {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {b : ℕ} (G : E → Ξ → E) (w : E) (hG : Integrable (fun ξ ↦ G w ξ) ν) :
    Integrable (fun S : Fin b → Ξ ↦ minibatchGrad G S w)
      (Measure.pi (fun _ : Fin b ↦ ν)) := by
  simp_rw [minibatchGrad_def]
  exact (integrable_finsetSum _ fun _ _ ↦ integrable_comp_eval (μ := fun _ : Fin b ↦ ν) hG).smul _

private lemma memLp_minibatchGrad_pi {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Measure Ξ) [IsProbabilityMeasure ν] {b : ℕ} (G : E → Ξ → E) (w : E)
    (hG : MemLp (fun ξ ↦ G w ξ) 2 ν) :
    MemLp (fun S : Fin b → Ξ ↦ minibatchGrad G S w) 2 (Measure.pi (fun _ : Fin b ↦ ν)) := by
  have hfun : (fun S : Fin b → Ξ ↦ minibatchGrad G S w) =
      (b : ℝ)⁻¹ • ∑ i : Fin b, ((fun ξ ↦ G w ξ) ∘ Function.eval i) := by
    ext S; simp [minibatchGrad_def, Finset.sum_apply]
  rw [hfun]
  exact (memLp_finsetSum' _ fun i _ ↦
    hG.comp_measurePreserving (measurePreserving_eval (fun _ : Fin b ↦ ν) i)).const_smul _

private lemma minibatch_diff_eq {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → Ω → E) {b : ℕ} (S : Fin b → Ω) (w wPrev : E) :
    minibatchGrad G S w - minibatchGrad G S wPrev =
      (b : ℝ)⁻¹ • ∑ i : Fin b, (G w (S i) - G wPrev (S i)) := by
  simp only [minibatchGrad_def, Finset.sum_sub_distrib, smul_sub]

private lemma minibatch_diff_pi_var_le {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b)
    (G : E → Ξ → E) (gradF : E → E) {L : ℝ} (hL : IsAvgSmoothStoch ν G L) (w wPrev : E)
    (hGw : MemLp (fun ξ ↦ G w ξ) 2 ν) (hGwp : MemLp (fun ξ ↦ G wPrev ξ) 2 ν)
    (hm_w : ∫ ξ, G w ξ ∂ν = gradF w) (hm_wp : ∫ ξ, G wPrev ξ ∂ν = gradF wPrev) :
    ∫ S : Fin b → Ξ,
        ‖minibatchGrad G S w - minibatchGrad G S wPrev - (gradF w - gradF wPrev)‖ ^ 2
        ∂Measure.pi (fun _ : Fin b ↦ ν) ≤ L ^ 2 * ‖w - wPrev‖ ^ 2 / b := by
  let D : Ξ → E := fun ξ ↦ G w ξ - G wPrev ξ
  have hD_L2 : MemLp D 2 ν := hGw.sub hGwp
  have hD_mean : ∫ ξ, D ξ ∂ν = gradF w - gradF wPrev := by
    rw [integral_sub (hGw.integrable one_le_two) (hGwp.integrable one_le_two), hm_w, hm_wp]
  have hD_var : ∫ ξ, ‖D ξ - (gradF w - gradF wPrev)‖ ^ 2 ∂ν ≤ L ^ 2 * ‖w - wPrev‖ ^ 2 := by
    rw [integral_norm_sub_mean_sq hD_L2 hD_mean]
    linarith [(isAvgSmoothStoch_iff.1 hL).2 w wPrev, sq_nonneg ‖gradF w - gradF wPrev‖]
  simpa only [D, ← minibatch_diff_eq] using minibatch_pi_variance_le ν hb D hD_L2 hD_mean hD_var

private lemma minibatch_diff_condExp_eq {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E)
    (gradF : E → E) {w wPrev : Ω → E} (hw : Measurable[m] w) (hwp : Measurable[m] wPrev)
    {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2))
    (hmb_int : Integrable
      (fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω)) μ)
    (hG_int : ∀ x : E, Integrable (fun ξ ↦ G x ξ) ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x) :
    μ[fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω) | m] =ᵐ[μ]
      fun ω ↦ gradF (w ω) - gradF (wPrev ω) := by
  have hf_sm : StronglyMeasurable (fun p : (E × E) × Ξ ↦ G p.1.1 p.2 - G p.1.2 p.2) :=
    (hG_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
      (hG_sm.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hce := minibatch_condExp_eq_of_indep hm hb (hw.prodMk hwp) hS hind hS_law
    (f := fun p : E × E ↦ fun ξ ↦ G p.1 ξ - G p.2 ξ) hf_sm
    (by simpa only [← minibatch_diff_eq] using hmb_int)
    (fun p ↦ (hG_int p.1).sub (hG_int p.2))
  filter_upwards [hce] with ω hω
  simp only [minibatch_diff_eq]
  rw [hω, integral_sub (hG_int (w ω)) (hG_int (wPrev ω)), hgrad_eq (w ω), hgrad_eq (wPrev ω)]

private lemma minibatch_diff_condExp_var_le {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E)
    (gradF : E → E) {L : ℝ} (hL : IsAvgSmoothStoch ν G L) {w wPrev : Ω → E}
    (hw : Measurable[m] w) (hwp : Measurable[m] wPrev) {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2))
    (hgrad_sm : StronglyMeasurable gradF) (hG_L2 : ∀ x : E, MemLp (fun ξ ↦ G x ξ) 2 ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x)
    (hmb_sq : Integrable (fun ω ↦
      ‖minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω) -
        (gradF (w ω) - gradF (wPrev ω))‖ ^ 2) μ) :
    μ[fun ω ↦ ‖minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω) -
        (gradF (w ω) - gradF (wPrev ω))‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ L ^ 2 * ‖w ω - wPrev ω‖ ^ 2 / b := by
  have hf_sm : StronglyMeasurable (fun p : (E × E) × Ξ ↦ G p.1.1 p.2 - G p.1.2 p.2) :=
    (hG_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
      (hG_sm.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hm_sm : StronglyMeasurable (fun p : E × E ↦ gradF p.1 - gradF p.2) :=
    (hgrad_sm.comp_measurable measurable_fst).sub (hgrad_sm.comp_measurable measurable_snd)
  have hm_eq : ∀ p : E × E, ∫ ξ, (G p.1 ξ - G p.2 ξ) ∂ν = gradF p.1 - gradF p.2 := fun p ↦ by
    rw [integral_sub ((hG_L2 p.1).integrable one_le_two) ((hG_L2 p.2).integrable one_le_two),
      hgrad_eq p.1, hgrad_eq p.2]
  have hV : ∀ p : E × E,
      ∫ ξ, ‖(G p.1 ξ - G p.2 ξ) - (gradF p.1 - gradF p.2)‖ ^ 2 ∂ν ≤
        L ^ 2 * ‖p.1 - p.2‖ ^ 2 := fun p ↦ by
    have hvar : ∫ ξ, ‖(G p.1 ξ - G p.2 ξ) - (gradF p.1 - gradF p.2)‖ ^ 2 ∂ν =
        ∫ ξ, ‖G p.1 ξ - G p.2 ξ‖ ^ 2 ∂ν - ‖gradF p.1 - gradF p.2‖ ^ 2 :=
      integral_norm_sub_mean_sq (v := fun ξ ↦ G p.1 ξ - G p.2 ξ)
        ((hG_L2 p.1).sub (hG_L2 p.2)) (hm_eq p)
    have hsm := (isAvgSmoothStoch_iff.1 hL).2 p.1 p.2
    linarith [sq_nonneg ‖gradF p.1 - gradF p.2‖]
  have hce := minibatch_condExp_var_le_of_indep hm hb (hw.prodMk hwp) hS hind hS_law hf_sm
    hm_sm hm_eq (fun p ↦ (hG_L2 p.1).sub (hG_L2 p.2))
    (by simpa only [← minibatch_diff_eq] using hmb_sq) hV
  simpa only [← minibatch_diff_eq] using hce

private lemma two_point_isProb :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : Fin 2) + Measure.dirac 1)) := by
  refine ⟨?_⟩
  rw [smul_apply, add_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma two_point_integral (φ : Fin 2 → ℝ) :
    ∫ ξ, φ ξ ∂((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : Fin 2) + Measure.dirac 1)) =
      (2⁻¹ : ℝ) * (φ 0 + φ 1) := by
  rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp

/-- Unbiasedness of the SVRG estimator (`\eqref{eq:svrg_estimator}`, line 778): for an i.i.d.
mini-batch `S` of size `b ≥ 1`, `𝔼[svrgEst G S (gradF wSnap) w wSnap] = gradF w`. -/
theorem svrgEst_unbiased {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ) [IsProbabilityMeasure ν] {b : ℕ}
    (hb : 0 < b) (G : E → Ξ → E) (gradF : E → E) (w wSnap : E)
    (hGw : Integrable (fun ξ ↦ G w ξ) ν) (hGs : Integrable (fun ξ ↦ G wSnap ξ) ν)
    (hm_w : ∫ ξ, G w ξ ∂ν = gradF w) (hm_s : ∫ ξ, G wSnap ξ ∂ν = gradF wSnap) :
    ∫ S : Fin b → Ξ, svrgEst G S (gradF wSnap) w wSnap ∂Measure.pi (fun _ : Fin b ↦ ν) =
      gradF w := by
  have hw_int := integrable_minibatchGrad_pi ν (b := b) G w hGw
  have hs_int := integrable_minibatchGrad_pi ν (b := b) G wSnap hGs
  have hsub_int : Integrable (fun S : Fin b → Ξ ↦ minibatchGrad G S w - minibatchGrad G S wSnap)
      (Measure.pi (fun _ : Fin b ↦ ν)) := hw_int.sub hs_int
  simp_rw [svrgEst_def]
  rw [integral_add (f := fun _ ↦ gradF wSnap) (integrable_const _) hsub_int, integral_const,
    probReal_univ, one_smul, integral_sub hw_int hs_int, minibatchGrad_pi_integral_eq ν hb G w hGw,
    minibatchGrad_pi_integral_eq ν hb G wSnap hGs, hm_w, hm_s]
  abel

/-- Conditional unbiasedness of the SVRG estimator given `m ≤ mΩ` when `w` and `wSnap` are
`m`-measurable and `S` is an independent i.i.d. mini-batch. -/
theorem svrgEst_condExp_unbiased {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E)
    (gradF : E → E) {w wSnap : Ω → E} (hw : Measurable[m] w) (hws : Measurable[m] wSnap)
    {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2))
    (hgrad_sm : StronglyMeasurable gradF) (hgrad_snap_int : Integrable (fun ω ↦ gradF (wSnap ω)) μ)
    (hmb_int : Integrable
      (fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wSnap ω)) μ)
    (hG_int : ∀ x : E, Integrable (fun ξ ↦ G x ξ) ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x) :
    μ[fun ω ↦ svrgEst G (S ω) (gradF (wSnap ω)) (w ω) (wSnap ω) | m] =ᵐ[μ]
      fun ω ↦ gradF (w ω) := by
  simp_rw [svrgEst_def]
  have hsnap : μ[fun ω ↦ gradF (wSnap ω) | m] = fun ω ↦ gradF (wSnap ω) :=
    condExp_of_stronglyMeasurable hm (hgrad_sm.comp_measurable hws) hgrad_snap_int
  have hdiff := minibatch_diff_condExp_eq hm hb G gradF hw hws hS hind hS_law hG_sm hmb_int
    hG_int hgrad_eq
  filter_upwards [condExp_add hgrad_snap_int hmb_int m, hdiff] with ω ha hd
  change μ[fun ω ↦ gradF (wSnap ω) +
      (minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wSnap ω)) | m] ω =
    μ[fun ω ↦ gradF (wSnap ω) | m] ω +
      μ[fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wSnap ω) | m] ω at ha
  rw [ha, hsnap, hd]; abel

/-- Repaired nonconvex SVRG variance bound (Erratum 5, Section 3.2(b), line 780): under
`L`-average smoothness, `𝔼[‖svrgEst G S (gradF wSnap) w wSnap - gradF w‖^2]` is bounded by
`L^2 / b * ‖w - wSnap‖^2 ≤ L^2 * ‖w - wSnap‖^2`. -/
theorem svrgEst_variance_nonconvex_le {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b)
    (G : E → Ξ → E) (gradF : E → E) {L : ℝ} (hL : IsAvgSmoothStoch ν G L) (w wSnap : E)
    (hGw : MemLp (fun ξ ↦ G w ξ) 2 ν) (hGs : MemLp (fun ξ ↦ G wSnap ξ) 2 ν)
    (hm_w : ∫ ξ, G w ξ ∂ν = gradF w) (hm_s : ∫ ξ, G wSnap ξ ∂ν = gradF wSnap) :
    ∫ S : Fin b → Ξ, ‖svrgEst G S (gradF wSnap) w wSnap - gradF w‖ ^ 2
        ∂Measure.pi (fun _ : Fin b ↦ ν) ≤ L ^ 2 / b * ‖w - wSnap‖ ^ 2 ∧
      L ^ 2 / b * ‖w - wSnap‖ ^ 2 ≤ L ^ 2 * ‖w - wSnap‖ ^ 2 := by
  have hrewrite : ∀ S : Fin b → Ξ,
      svrgEst G S (gradF wSnap) w wSnap - gradF w =
        minibatchGrad G S w - minibatchGrad G S wSnap - (gradF w - gradF wSnap) := fun S ↦ by
    rw [svrgEst_def]; abel
  simp_rw [hrewrite]
  have hpi := minibatch_diff_pi_var_le ν hb G gradF hL w wSnap hGw hGs hm_w hm_s
  refine ⟨?_, mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg L) (Nat.one_le_cast.2 hb))
    (sq_nonneg _)⟩
  simpa only [mul_div_right_comm] using hpi

/-- Conditional nonconvex SVRG variance bound given `m ≤ mΩ`. -/
theorem svrgEst_condExp_variance_nonconvex_le {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E)
    (gradF : E → E) {L : ℝ} (hL : IsAvgSmoothStoch ν G L) {w wSnap : Ω → E}
    (hw : Measurable[m] w) (hws : Measurable[m] wSnap) {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2))
    (hgrad_sm : StronglyMeasurable gradF) (hG_L2 : ∀ x : E, MemLp (fun ξ ↦ G x ξ) 2 ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x)
    (hmb_sq : Integrable (fun ω ↦
      ‖minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wSnap ω) -
        (gradF (w ω) - gradF (wSnap ω))‖ ^ 2) μ) :
    μ[fun ω ↦ ‖svrgEst G (S ω) (gradF (wSnap ω)) (w ω) (wSnap ω) - gradF (w ω)‖ ^ 2 | m]
      ≤ᵐ[μ] fun ω ↦ L ^ 2 / b * ‖w ω - wSnap ω‖ ^ 2 := by
  have hrewrite : ∀ ω, svrgEst G (S ω) (gradF (wSnap ω)) (w ω) (wSnap ω) - gradF (w ω) =
      minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wSnap ω) -
        (gradF (w ω) - gradF (wSnap ω)) := fun ω ↦ by rw [svrgEst_def]; abel
  simp_rw [hrewrite]
  filter_upwards [minibatch_diff_condExp_var_le hm hb G gradF hL hw hws hS hind hS_law
    hG_sm hgrad_sm hG_L2 hgrad_eq hmb_sq] with ω hω
  linarith [show L ^ 2 * ‖w ω - wSnap ω‖ ^ 2 / (b : ℝ) =
      L ^ 2 / b * ‖w ω - wSnap ω‖ ^ 2 by ring]

/-- Erratum 5 (Section 3.2(b), line 780): the printed nonconvex SVRG variance bound
`σ_t^2 := L^2 ‖w^t - wStar‖^2` is false even for a `1/2`-strongly convex 2-component finite sum
with `L`-smooth convex components (`f 0 w = w^2`, `f 1 w = 0`, `L = 2`, `wStar = 0`, `w = 0`,
`wSnap = 1`, `b = 1`), where the SVRG variance equals `1 > 0 = L^2 ‖w - wStar‖^2`. -/
theorem svrg_wStar_variance_counterexample :
    let ν : Measure (Fin 2) := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
    let f : Fin 2 → ℝ → ℝ := fun ξ w ↦ if ξ = 0 then w ^ 2 else 0
    let G : ℝ → Fin 2 → ℝ := fun w ξ ↦ if ξ = 0 then 2 * w else 0
    let F : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    let gradF : ℝ → ℝ := fun w ↦ w
    IsProbabilityMeasure ν ∧ IsAvgSmoothStoch ν G 2 ∧
      (∀ ξ : Fin 2, ConvexOn ℝ univ (f ξ)) ∧
      (∀ ξ : Fin 2, TauCeti.HasLipschitzGrad 2 (f ξ) (fun w ↦ G w ξ)) ∧
      (∀ w : ℝ, ∫ ξ, f ξ w ∂ν = F w) ∧ (∀ w : ℝ, ∫ ξ, G w ξ ∂ν = gradF w) ∧
      IsMinOn F univ (0 : ℝ) ∧ gradF 0 = 0 ∧
      (2 : ℝ) ^ 2 * ‖(0 : ℝ) - 0‖ ^ 2 <
        ∫ S : Fin 1 → Fin 2, ‖svrgEst G S (gradF 1) 0 1 - gradF 0‖ ^ 2
          ∂Measure.pi (fun _ : Fin 1 ↦ ν) := by
  intro ν f G F gradF
  have hprob : IsProbabilityMeasure ν := two_point_isProb
  refine ⟨hprob, ?_, ?_, ?_, fun w ↦ ?_, fun w ↦ ?_, fun w _ ↦ ?_, rfl, ?_⟩
  · rw [isAvgSmoothStoch_iff]
    refine ⟨by norm_num, fun w w' ↦ ?_⟩
    rw [two_point_integral]
    simp only [G]
    norm_num
    nlinarith [sq_nonneg (w - w')]
  · intro ξ; fin_cases ξ
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp [f]
      obtain rfl : b = 1 - a := by linarith
      nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]
    · convert convexOn_const (0 : ℝ) convex_univ using 2; simp [f]
  · intro ξ; rw [TauCeti.hasLipschitzGrad_iff]; fin_cases ξ
    · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · refine (((hasDerivAt_pow 2 x).hasFDerivAt).congr_fderiv ?_).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp [f])
        ext; simp [G]
      · simp only [G, Real.norm_eq_abs]; norm_num
        rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ by simp [G]⟩
      refine ((hasFDerivAt_const (0 : ℝ) x).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [f])
      ext; simp [G]
  · rw [two_point_integral]; simp [f, F]
  · rw [two_point_integral]; simp [G, gradF]
  · simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Set.mem_ofPred_eq]
    positivity
  · have hconst : ∀ S : Fin 1 → Fin 2, ‖svrgEst G S (gradF 1) 0 1 - gradF 0‖ ^ 2 = 1 :=
        fun S ↦ by
      rw [svrgEst_def, minibatchGrad_finOne]
      match h0 : S 0 with
      | 0 => simp [h0, G, gradF]; norm_num
      | 1 => simp [h0, G, gradF]
    simp_rw [hconst]
    have : IsProbabilityMeasure ν := hprob
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num

/-- Repaired convex SVRG variance bound (Erratum 8, Section 3.2(b), line 780): when each
component `f ξ` is convex and `L`-smooth (`svrg_convex_avgSmooth_variance_counterexample` shows
convexity of `F` and `L`-average smoothness alone do not suffice) with `∫ ξ, G wStar ξ ∂ν = 0`,
`𝔼[‖svrgEst G S (gradF wSnap) w wSnap - gradF w‖^2] ≤
(4 * L / b) * (F w - F wStar + F wSnap - F wStar)`. -/
theorem svrgEst_variance_convex_le {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b)
    (f : Ξ → E → ℝ) (G : E → Ξ → E) (F : E → ℝ) (gradF : E → E) {L : ℝ} (w wSnap wStar : E)
    (hconv : ∀ ξ : Ξ, ConvexOn ℝ univ (f ξ))
    (hsmooth : ∀ ξ : Ξ, TauCeti.HasLipschitzGrad L (f ξ) (fun x ↦ G x ξ))
    (hf_int : ∀ x ∈ ({w, wSnap, wStar} : Set E), Integrable (fun ξ ↦ f ξ x) ν)
    (hF_eq : ∀ x ∈ ({w, wSnap, wStar} : Set E), F x = ∫ ξ, f ξ x ∂ν)
    (hG_L2 : ∀ x ∈ ({w, wSnap, wStar} : Set E), MemLp (fun ξ ↦ G x ξ) 2 ν)
    (hgrad_eq : ∀ x ∈ ({w, wSnap} : Set E), ∫ ξ, G x ξ ∂ν = gradF x)
    (hgrad_star : ∫ ξ, G wStar ξ ∂ν = 0) :
    ∫ S : Fin b → Ξ, ‖svrgEst G S (gradF wSnap) w wSnap - gradF w‖ ^ 2
        ∂Measure.pi (fun _ : Fin b ↦ ν) ≤ 4 * L / b * (F w - F wStar + (F wSnap - F wStar)) ∧
      4 * L / b * (F w - F wStar + (F wSnap - F wStar)) ≤
        4 * L * (F w - F wStar + (F wSnap - F wStar)) := by
  have hL : 0 ≤ L := by
    have hne : Nonempty Ξ := by
      by_contra h
      have : IsEmpty Ξ := not_nonempty_iff.1 h
      have h1 : ν Set.univ = 1 := measure_univ
      rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
      exact zero_ne_one h1
    exact (hsmooth (Classical.arbitrary Ξ)).nonneg
  have hstar3 : wStar ∈ ({w, wSnap, wStar} : Set E) := by simp
  have hpt_bound : ∀ x ∈ ({w, wSnap} : Set E),
      ∫ ξ, ‖G x ξ - G wStar ξ‖ ^ 2 ∂ν ≤ 2 * L * (F x - F wStar) := fun x hx ↦ by
    have hx3 : x ∈ ({w, wSnap, wStar} : Set E) := by rcases hx with rfl | rfl <;> simp
    have hpt : ∀ ξ : Ξ,
        ‖G x ξ - G wStar ξ‖ ^ 2 ≤ 2 * L * (f ξ x - f ξ wStar - ⟪G wStar ξ, x - wStar⟫_ℝ) :=
      fun ξ ↦ by
        rcases hL.eq_or_lt with rfl | hLpos
        · have h0 := (hsmooth ξ).lipschitz x wStar
          simp only [zero_mul, norm_le_zero_iff] at h0; simp [h0]
        · have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hLpos (hconv ξ)
            (hsmooth ξ).hasFDerivAt (hsmooth ξ).apply_le_add_inner_add_div_norm_sq wStar x
          have hmul := mul_le_mul_of_nonneg_left hbreg (by positivity : 0 ≤ 2 * L)
          have h2L : 2 * L * (1 / (2 * L) * ‖G x ξ - G wStar ξ‖ ^ 2) = ‖G x ξ - G wStar ξ‖ ^ 2 := by
            field_simp [hLpos.ne']
          linarith
    have hin_int : Integrable (fun ξ ↦ ⟪G wStar ξ, x - wStar⟫_ℝ) ν := by
      have heq : (fun ξ ↦ ⟪G wStar ξ, x - wStar⟫_ℝ) = fun ξ ↦ ⟪x - wStar, G wStar ξ⟫_ℝ :=
        funext fun ξ ↦ real_inner_comm _ _
      rw [heq]
      exact ((hG_L2 wStar hstar3).integrable one_le_two).const_inner (𝕜 := ℝ) (x - wStar)
    have hdiff_G : Integrable (fun ξ ↦ ‖G x ξ - G wStar ξ‖ ^ 2) ν :=
      integrable_norm_sq_of_memLp (v := fun ξ ↦ G x ξ - G wStar ξ)
        ((hG_L2 x hx3).sub (hG_L2 wStar hstar3))
    have hsub_f : Integrable (fun ξ ↦ f ξ x - f ξ wStar) ν :=
      (hf_int x hx3).sub (hf_int wStar hstar3)
    have hsub_tot : Integrable (fun ξ ↦ (f ξ x - f ξ wStar) - ⟪G wStar ξ, x - wStar⟫_ℝ) ν :=
      hsub_f.sub hin_int
    have hint_le := integral_mono hdiff_G (hsub_tot.const_mul (2 * L)) hpt
    have hin_zero : ∫ ξ, ⟪G wStar ξ, x - wStar⟫_ℝ ∂ν = 0 := by
      have heq : (fun ξ ↦ ⟪G wStar ξ, x - wStar⟫_ℝ) = fun ξ ↦ ⟪x - wStar, G wStar ξ⟫_ℝ :=
        funext fun ξ ↦ real_inner_comm _ _
      rw [heq, integral_inner ((hG_L2 wStar hstar3).integrable one_le_two), hgrad_star,
        inner_zero_right]
    rw [integral_const_mul, integral_sub hsub_f hin_int,
      integral_sub (hf_int x hx3) (hf_int wStar hstar3), ← hF_eq x hx3, ← hF_eq wStar hstar3,
      hin_zero, sub_zero] at hint_le
    exact hint_le
  have hw_b := hpt_bound w (by simp)
  have hs_b := hpt_bound wSnap (by simp)
  have hw3 : w ∈ ({w, wSnap, wStar} : Set E) := by simp
  have hs3 : wSnap ∈ ({w, wSnap, wStar} : Set E) := by simp
  have hdiff_sq : ∫ ξ, ‖G w ξ - G wSnap ξ‖ ^ 2 ∂ν ≤
      4 * L * (F w - F wStar + (F wSnap - F wStar)) := by
    have h1 : Integrable (fun ξ ↦ ‖G w ξ - G wStar ξ‖ ^ 2) ν :=
      integrable_norm_sq_of_memLp (v := fun ξ ↦ G w ξ - G wStar ξ)
        ((hG_L2 w hw3).sub (hG_L2 wStar hstar3))
    have h2 : Integrable (fun ξ ↦ ‖G wSnap ξ - G wStar ξ‖ ^ 2) ν :=
      integrable_norm_sq_of_memLp (v := fun ξ ↦ G wSnap ξ - G wStar ξ)
        ((hG_L2 wSnap hs3).sub (hG_L2 wStar hstar3))
    have h12 : Integrable (fun ξ ↦ ‖G w ξ - G wSnap ξ‖ ^ 2) ν :=
      integrable_norm_sq_of_memLp (v := fun ξ ↦ G w ξ - G wSnap ξ)
        ((hG_L2 w hw3).sub (hG_L2 wSnap hs3))
    have hrhs : Integrable
        (fun ξ ↦ 2 * ‖G w ξ - G wStar ξ‖ ^ 2 + 2 * ‖G wSnap ξ - G wStar ξ‖ ^ 2) ν :=
      (h1.const_mul 2).add (h2.const_mul 2)
    have hint := integral_mono h12 hrhs fun ξ ↦ by
      rw [show G w ξ - G wSnap ξ = (G w ξ - G wStar ξ) - (G wSnap ξ - G wStar ξ) by abel]
      exact norm_sub_sq_le_two_mul _ _
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul,
      integral_const_mul] at hint
    linarith
  let D : Ξ → E := fun ξ ↦ G w ξ - G wSnap ξ
  have hD_L2 : MemLp D 2 ν := (hG_L2 w hw3).sub (hG_L2 wSnap hs3)
  have hD_mean : ∫ ξ, D ξ ∂ν = gradF w - gradF wSnap := by
    rw [integral_sub ((hG_L2 w hw3).integrable one_le_two)
        ((hG_L2 wSnap hs3).integrable one_le_two), hgrad_eq w (by simp), hgrad_eq wSnap (by simp)]
  have hD_var : ∫ ξ, ‖D ξ - (gradF w - gradF wSnap)‖ ^ 2 ∂ν ≤
      4 * L * (F w - F wStar + (F wSnap - F wStar)) := by
    rw [integral_norm_sub_mean_sq hD_L2 hD_mean]; linarith [sq_nonneg ‖gradF w - gradF wSnap‖]
  have hrewrite : ∀ S : Fin b → Ξ,
      svrgEst G S (gradF wSnap) w wSnap - gradF w =
        (b : ℝ)⁻¹ • ∑ i : Fin b, D (S i) - (gradF w - gradF wSnap) := fun S ↦ by
    rw [svrgEst_def, minibatch_diff_eq]; abel
  simp_rw [hrewrite]
  have hpi := minibatch_pi_variance_le ν hb D hD_L2 hD_mean hD_var
  have hnonneg : 0 ≤ 4 * L * (F w - F wStar + (F wSnap - F wStar)) :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans hdiff_sq
  refine ⟨by simpa only [mul_div_right_comm] using hpi, ?_⟩
  simpa only [mul_div_right_comm] using div_le_self hnonneg (Nat.one_le_cast.2 hb)

private lemma uniform_fin9_isProb :
    IsProbabilityMeasure ((9⁻¹ : ℝ≥0∞) • (Measure.count : Measure (Fin 9))) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.count_univ, smul_eq_mul]
  simp [ENNReal.inv_mul_cancel]

private lemma uniform_fin9_integral (φ : Fin 9 → ℝ) :
    ∫ ξ, φ ξ ∂((9⁻¹ : ℝ≥0∞) • (Measure.count : Measure (Fin 9))) =
      (9⁻¹ : ℝ) * ∑ ξ : Fin 9, φ ξ := by
  rw [integral_smul_measure, integral_count]
  simp

/-- Erratum 8 (Section 3.2(b), line 780): the claimed convex SVRG variance bound
`4 * L * (F w^t - F wStar + (F wSnap - F wStar))` fails under convexity of `F` and
`L`-average smoothness alone, even when every component `f ξ` is convex and differentiable and `F`
is convex and `L`-smooth: taking uniform measure on `Fin 9`, `f 0 w = (9/2) w^2`, `f i w = 0` for
`i ≠ 0`, `L = 3`, `w = 1`, `wSnap = 0`, `wStar = 0`, and `b = 1` gives SVRG variance `8 > 6`. -/
theorem svrg_convex_avgSmooth_variance_counterexample :
    let ν : Measure (Fin 9) := (9⁻¹ : ℝ≥0∞) • Measure.count
    let f : Fin 9 → ℝ → ℝ := fun ξ w ↦ if ξ = 0 then (9 / 2 : ℝ) * w ^ 2 else 0
    let G : ℝ → Fin 9 → ℝ := fun w ξ ↦ if ξ = 0 then 9 * w else 0
    let F : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    let gradF : ℝ → ℝ := fun w ↦ w
    IsProbabilityMeasure ν ∧ ConvexOn ℝ univ F ∧ IsAvgSmoothStoch ν G 3 ∧
      TauCeti.HasLipschitzGrad 3 F gradF ∧ (∀ ξ : Fin 9, ConvexOn ℝ univ (f ξ)) ∧
      (∀ ξ : Fin 9, ∀ x : ℝ, HasFDerivAt (f ξ) (innerSL ℝ (G x ξ)) x) ∧
      (∀ w : ℝ, ∫ ξ, f ξ w ∂ν = F w) ∧ (∀ w : ℝ, ∫ ξ, G w ξ ∂ν = gradF w) ∧
      IsMinOn F univ (0 : ℝ) ∧ gradF 0 = 0 ∧
      4 * (3 : ℝ) / (1 : ℕ) * (F 1 - F 0 + (F 0 - F 0)) <
        ∫ S : Fin 1 → Fin 9, ‖svrgEst G S (gradF 0) 1 0 - gradF 1‖ ^ 2
          ∂Measure.pi (fun _ : Fin 1 ↦ ν) := by
  intro ν f G F gradF
  have hprob : IsProbabilityMeasure ν := uniform_fin9_isProb
  refine ⟨hprob, ?_, ?_, ?_, ?_, ?_, fun w ↦ ?_, fun w ↦ ?_, fun w _ ↦ ?_, rfl, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [F, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]
  · rw [isAvgSmoothStoch_iff]
    refine ⟨by norm_num, fun w w' ↦ ?_⟩
    rw [uniform_fin9_integral]
    have hsum : ∑ ξ : Fin 9, ‖G w ξ - G w' ξ‖ ^ 2 = (9 * (w - w')) ^ 2 := by
      have heq : (fun ξ : Fin 9 ↦ ‖G w ξ - G w' ξ‖ ^ 2) =
          fun ξ ↦ if ξ = 0 then (9 * (w - w')) ^ 2 else 0 := by
        ext ξ; by_cases hξ : ξ = 0 <;> simp [G, hξ, Real.norm_eq_abs, sq_abs]; ring
      rw [heq]
      simp
    rw [hsum, Real.norm_eq_abs, sq_abs]
    linarith
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · refine (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).hasFDerivAt.congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [F])
      ext; simp [gradF]
    · simp only [gradF, Real.norm_eq_abs]
      linarith [abs_nonneg (x - y)]
  · intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [f, ↓reduceIte, smul_eq_mul]
      obtain rfl : b = 1 - a := by linarith
      nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]
    · convert convexOn_const (0 : ℝ) convex_univ using 2
      simp [f, hξ]
  · intro ξ x
    by_cases hξ : ξ = 0
    · subst hξ
      refine (((hasDerivAt_pow 2 x).const_mul (9 / 2 : ℝ)).hasFDerivAt.congr_fderiv
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [f])
      ext; simp [G]; ring
    · refine ((hasFDerivAt_const (0 : ℝ) x).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [f, hξ])
      ext; simp [G, hξ]
  · rw [uniform_fin9_integral]
    have heq : (fun ξ : Fin 9 ↦ f ξ w) = fun ξ ↦ if ξ = 0 then (9 / 2 : ℝ) * w ^ 2 else 0 := rfl
    rw [heq]
    simp [F]
    ring
  · rw [uniform_fin9_integral]
    have heq : (fun ξ : Fin 9 ↦ G w ξ) = fun ξ ↦ if ξ = 0 then 9 * w else 0 := rfl
    rw [heq]
    simp [gradF]
  · simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Set.mem_ofPred_eq]
    positivity
  · let φ : Fin 9 → ℝ := fun ξ ↦ ‖gradF 0 + (G 1 ξ - G 0 ξ) - gradF 1‖ ^ 2
    have hrew : (fun S : Fin 1 → Fin 9 ↦ ‖svrgEst G S (gradF 0) 1 0 - gradF 1‖ ^ 2) =
        fun S ↦ φ (S 0) := by
      ext S
      simp [φ, svrgEst_def, minibatchGrad_finOne]
    have : IsProbabilityMeasure ν := hprob
    have hmeas : AEStronglyMeasurable φ ν := Measurable.of_discrete.aestronglyMeasurable
    rw [hrew, integral_comp_eval (μ := fun _ : Fin 1 ↦ ν) (i := 0) (f := φ) hmeas,
      uniform_fin9_integral]
    have hsum : ∑ ξ : Fin 9, φ ξ = 72 := by
      rw [← Finset.add_sum_erase Finset.univ φ (Finset.mem_univ (0 : Fin 9))]
      have h0 : φ 0 = 64 := by simp [φ, gradF, G]; norm_num
      have hrest : ∑ ξ ∈ Finset.univ.erase (0 : Fin 9), φ ξ = 8 := by
        have h1 : ∀ ξ ∈ Finset.univ.erase (0 : Fin 9), φ ξ = 1 := fun ξ hξ ↦ by
          have hne : ξ ≠ 0 := (Finset.mem_erase.1 hξ).1
          simp [φ, gradF, G, hne]
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 9)), Finset.card_fin]
        norm_num
      linarith
    rw [hsum]
    simp only [F]
    norm_num

end SVRG

/-! ### 3. SARAH estimator (Section 3.2(b), lines 782–793) -/

section SARAH

/-- Bias identity of the SARAH estimator (`\eqref{eq:sarah_estimator}`, line 790):
`𝔼_S[sarahEst G S vPrev w wPrev] = gradF w + (vPrev - gradF wPrev)`. -/
theorem sarahEst_bias {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ) [IsProbabilityMeasure ν] {b : ℕ}
    (hb : 0 < b) (G : E → Ξ → E) (gradF : E → E) (vPrev w wPrev : E)
    (hGw : Integrable (fun ξ ↦ G w ξ) ν) (hGwp : Integrable (fun ξ ↦ G wPrev ξ) ν)
    (hm_w : ∫ ξ, G w ξ ∂ν = gradF w) (hm_wp : ∫ ξ, G wPrev ξ ∂ν = gradF wPrev) :
    ∫ S : Fin b → Ξ, sarahEst G S vPrev w wPrev ∂Measure.pi (fun _ : Fin b ↦ ν) =
      gradF w + (vPrev - gradF wPrev) := by
  have hw_int := integrable_minibatchGrad_pi ν (b := b) G w hGw
  have hwp_int := integrable_minibatchGrad_pi ν (b := b) G wPrev hGwp
  have hsub_int : Integrable (fun S : Fin b → Ξ ↦ minibatchGrad G S w - minibatchGrad G S wPrev)
      (Measure.pi (fun _ : Fin b ↦ ν)) := hw_int.sub hwp_int
  simp_rw [sarahEst_def]
  rw [integral_add (f := fun _ ↦ vPrev) (integrable_const _) hsub_int, integral_const,
    probReal_univ, one_smul, integral_sub hw_int hwp_int,
    minibatchGrad_pi_integral_eq ν hb G w hGw, minibatchGrad_pi_integral_eq ν hb G wPrev hGwp,
    hm_w, hm_wp]
  abel

/-- SARAH is a biased estimator whenever `vPrev ≠ gradF wPrev` (line 787). -/
theorem sarahEst_is_biased {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ) [IsProbabilityMeasure ν] {b : ℕ}
    (hb : 0 < b) (G : E → Ξ → E) (gradF : E → E) {vPrev : E} (w wPrev : E)
    (hGw : Integrable (fun ξ ↦ G w ξ) ν) (hGwp : Integrable (fun ξ ↦ G wPrev ξ) ν)
    (hm_w : ∫ ξ, G w ξ ∂ν = gradF w) (hm_wp : ∫ ξ, G wPrev ξ ∂ν = gradF wPrev)
    (hv : vPrev ≠ gradF wPrev) :
    ∫ S : Fin b → Ξ, sarahEst G S vPrev w wPrev ∂Measure.pi (fun _ : Fin b ↦ ν) ≠ gradF w := by
  rw [sarahEst_bias ν hb G gradF vPrev w wPrev hGw hGwp hm_w hm_wp]
  exact fun heq ↦ hv (sub_eq_zero.1 (add_eq_left.1 heq))

/-- Conditional bias identity of the SARAH estimator given `m ≤ mΩ`. -/
theorem sarahEst_condExp_bias {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E)
    (gradF : E → E) {vPrev w wPrev : Ω → E} (hv_sm : StronglyMeasurable[m] vPrev)
    (hw : Measurable[m] w) (hwp : Measurable[m] wPrev) {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2)) (hv_int : Integrable vPrev μ)
    (hmb_int : Integrable
      (fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω)) μ)
    (hG_int : ∀ x : E, Integrable (fun ξ ↦ G x ξ) ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x) :
    μ[fun ω ↦ sarahEst G (S ω) (vPrev ω) (w ω) (wPrev ω) | m] =ᵐ[μ]
      fun ω ↦ gradF (w ω) + (vPrev ω - gradF (wPrev ω)) := by
  simp_rw [sarahEst_def]
  have hv_ce : μ[vPrev | m] = vPrev := condExp_of_stronglyMeasurable hm hv_sm hv_int
  have hdiff := minibatch_diff_condExp_eq hm hb G gradF hw hwp hS hind hS_law hG_sm hmb_int
    hG_int hgrad_eq
  filter_upwards [condExp_add hv_int hmb_int m, hdiff] with ω ha hd
  change μ[fun ω ↦ vPrev ω + (minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω)) | m]
      ω = μ[vPrev | m] ω +
    μ[fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω) | m] ω at ha
  rw [ha, hv_ce, hd]; abel

/-- Exact second-moment identity for the SARAH estimator on `Measure.pi`:
`𝔼_S[‖v_t - gradF w‖^2] = ‖vPrev - gradF wPrev‖^2 + 𝔼_S[‖Δ_S‖^2]`. -/
theorem sarahEst_variance_eq {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b)
    (G : E → Ξ → E) (gradF : E → E) (vPrev w wPrev : E)
    (hGw : MemLp (fun ξ ↦ G w ξ) 2 ν) (hGwp : MemLp (fun ξ ↦ G wPrev ξ) 2 ν)
    (hm_w : ∫ ξ, G w ξ ∂ν = gradF w) (hm_wp : ∫ ξ, G wPrev ξ ∂ν = gradF wPrev) :
    ∫ S : Fin b → Ξ, ‖sarahEst G S vPrev w wPrev - gradF w‖ ^ 2
        ∂Measure.pi (fun _ : Fin b ↦ ν) =
      ‖vPrev - gradF wPrev‖ ^ 2 +
        ∫ S : Fin b → Ξ,
          ‖minibatchGrad G S w - minibatchGrad G S wPrev - (gradF w - gradF wPrev)‖ ^ 2
            ∂Measure.pi (fun _ : Fin b ↦ ν) := by
  let μb : Measure (Fin b → Ξ) := Measure.pi (fun _ : Fin b ↦ ν)
  have hGw_pi := memLp_minibatchGrad_pi ν (b := b) G w hGw
  have hGwp_pi := memLp_minibatchGrad_pi ν (b := b) G wPrev hGwp
  have hv_L2 : MemLp (fun S : Fin b → Ξ ↦ sarahEst G S vPrev w wPrev - gradF w) 2 μb := by
    simp_rw [sarahEst_def]
    exact ((memLp_const vPrev).add (hGw_pi.sub hGwp_pi)).sub (memLp_const (gradF w))
  have hm_eq : ∫ S : Fin b → Ξ, (sarahEst G S vPrev w wPrev - gradF w) ∂μb =
      vPrev - gradF wPrev := by
    have hs_int : Integrable (fun S : Fin b → Ξ ↦ sarahEst G S vPrev w wPrev) μb := by
      simp_rw [sarahEst_def]
      exact (integrable_const _).add
        ((hGw_pi.integrable one_le_two).sub (hGwp_pi.integrable one_le_two))
    rw [integral_sub hs_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sarahEst_bias ν hb G gradF vPrev w wPrev (hGw.integrable one_le_two)
        (hGwp.integrable one_le_two) hm_w hm_wp]
    abel
  have hid := integral_norm_sub_mean_sq hv_L2 hm_eq
  have hsub : ∀ S : Fin b → Ξ, sarahEst G S vPrev w wPrev - gradF w - (vPrev - gradF wPrev) =
      minibatchGrad G S w - minibatchGrad G S wPrev - (gradF w - gradF wPrev) := fun S ↦ by
    rw [sarahEst_def]; abel
  simp_rw [hsub] at hid
  linarith

/-- Variance recursion for the SARAH estimator on `Measure.pi` (line 792):
`𝔼_S[‖sarahEst G S vPrev w wPrev - gradF w‖^2] ≤
‖vPrev - gradF wPrev‖^2 + L^2 / b * ‖w - wPrev‖^2`. -/
theorem sarahEst_variance_recursion {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b)
    (G : E → Ξ → E) (gradF : E → E) {L : ℝ} (hL : IsAvgSmoothStoch ν G L) (vPrev w wPrev : E)
    (hGw : MemLp (fun ξ ↦ G w ξ) 2 ν) (hGwp : MemLp (fun ξ ↦ G wPrev ξ) 2 ν)
    (hm_w : ∫ ξ, G w ξ ∂ν = gradF w) (hm_wp : ∫ ξ, G wPrev ξ ∂ν = gradF wPrev) :
    ∫ S : Fin b → Ξ, ‖sarahEst G S vPrev w wPrev - gradF w‖ ^ 2
        ∂Measure.pi (fun _ : Fin b ↦ ν) ≤
      ‖vPrev - gradF wPrev‖ ^ 2 + L ^ 2 / b * ‖w - wPrev‖ ^ 2 := by
  rw [sarahEst_variance_eq ν hb G gradF vPrev w wPrev hGw hGwp hm_w hm_wp]
  have hpi := minibatch_diff_pi_var_le ν hb G gradF hL w wPrev hGw hGwp hm_w hm_wp
  linarith [show L ^ 2 * ‖w - wPrev‖ ^ 2 / (b : ℝ) = L ^ 2 / b * ‖w - wPrev‖ ^ 2 by ring]

/-- Conditional variance recursion for the SARAH estimator given `m ≤ mΩ` (line 792). -/
theorem sarahEst_condExp_variance_recursion {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E)
    (gradF : E → E) {L : ℝ} (hL : IsAvgSmoothStoch ν G L) {vPrev w wPrev : Ω → E}
    (hv_sm : StronglyMeasurable[m] vPrev) (hw : Measurable[m] w) (hwp : Measurable[m] wPrev)
    {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2))
    (hgrad_sm : StronglyMeasurable gradF) (hG_L2 : ∀ x : E, MemLp (fun ξ ↦ G x ξ) 2 ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x) (hv_L2 : MemLp vPrev 2 μ)
    (hgrad_w_L2 : MemLp (fun ω ↦ gradF (w ω)) 2 μ)
    (hgrad_wp_L2 : MemLp (fun ω ↦ gradF (wPrev ω)) 2 μ)
    (hmb_L2 : MemLp
      (fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω)) 2 μ) :
    μ[fun ω ↦ ‖sarahEst G (S ω) (vPrev ω) (w ω) (wPrev ω) - gradF (w ω)‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ ‖vPrev ω - gradF (wPrev ω)‖ ^ 2 + L ^ 2 / b * ‖w ω - wPrev ω‖ ^ 2 := by
  let ePrev : Ω → E := fun ω ↦ vPrev ω - gradF (wPrev ω)
  let ΔS : Ω → E := fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω) -
    (gradF (w ω) - gradF (wPrev ω))
  have hΔ_L2 : MemLp ΔS 2 μ := hmb_L2.sub (hgrad_w_L2.sub hgrad_wp_L2)
  have hsplit : ∀ ω, sarahEst G (S ω) (vPrev ω) (w ω) (wPrev ω) - gradF (w ω) =
      ePrev ω + ΔS ω := fun ω ↦ by rw [sarahEst_def]; dsimp only [ePrev, ΔS]; abel
  have hΔ_ce : μ[ΔS | m] =ᵐ[μ] 0 := condExp_sub_self_ae_zero hm (hmb_L2.integrable one_le_two)
    ((hgrad_sm.comp_measurable hw).sub (hgrad_sm.comp_measurable hwp))
    ((hgrad_w_L2.sub hgrad_wp_L2).integrable one_le_two)
    (minibatch_diff_condExp_eq hm hb G gradF hw hwp hS hind hS_law hG_sm
      (hmb_L2.integrable one_le_two) (fun x ↦ (hG_L2 x).integrable one_le_two) hgrad_eq)
  have hid := condExp_norm_add_sq_of_condExp_zero hm (e := ePrev)
    (hv_sm.sub (hgrad_sm.comp_measurable hwp)) (hv_L2.sub hgrad_wp_L2) hΔ_L2 hΔ_ce
  have hvar_Δ := minibatch_diff_condExp_var_le hm hb G gradF hL hw hwp hS hind hS_law hG_sm
    hgrad_sm hG_L2 hgrad_eq (integrable_norm_sq_of_memLp hΔ_L2)
  simp_rw [hsplit]
  filter_upwards [hid, hvar_Δ] with ω hω hvω
  rw [hω]
  linarith [show L ^ 2 * ‖w ω - wPrev ω‖ ^ 2 / (b : ℝ) = L ^ 2 / b * ‖w ω - wPrev ω‖ ^ 2 by ring]

/-- Total-expectation SARAH variance recursion obtained by integrating
`sarahEst_condExp_variance_recursion`. -/
theorem sarahEst_total_variance_recursion {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E)
    (gradF : E → E) {L : ℝ} (hL : IsAvgSmoothStoch ν G L) {vPrev w wPrev : Ω → E}
    (hv_sm : StronglyMeasurable[m] vPrev) (hw : Measurable[m] w) (hwp : Measurable[m] wPrev)
    {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2))
    (hgrad_sm : StronglyMeasurable gradF) (hG_L2 : ∀ x : E, MemLp (fun ξ ↦ G x ξ) 2 ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x) (hv_L2 : MemLp vPrev 2 μ)
    (hgrad_w_L2 : MemLp (fun ω ↦ gradF (w ω)) 2 μ)
    (hgrad_wp_L2 : MemLp (fun ω ↦ gradF (wPrev ω)) 2 μ)
    (hmb_L2 : MemLp
      (fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω)) 2 μ)
    (hw_diff_sq : Integrable (fun ω ↦ ‖w ω - wPrev ω‖ ^ 2) μ) :
    ∫ ω, ‖sarahEst G (S ω) (vPrev ω) (w ω) (wPrev ω) - gradF (w ω)‖ ^ 2 ∂μ ≤
      ∫ ω, ‖vPrev ω - gradF (wPrev ω)‖ ^ 2 ∂μ + (L ^ 2 / b) * ∫ ω, ‖w ω - wPrev ω‖ ^ 2 ∂μ := by
  have hcond := sarahEst_condExp_variance_recursion hm hb G gradF hL hv_sm hw hwp hS hind
    hS_law hG_sm hgrad_sm hG_L2 hgrad_eq hv_L2 hgrad_w_L2 hgrad_wp_L2 hmb_L2
  have hp1 : Integrable (fun ω ↦ ‖vPrev ω - gradF (wPrev ω)‖ ^ 2) μ :=
    integrable_norm_sq_of_memLp (v := fun ω ↦ vPrev ω - gradF (wPrev ω))
      (hv_L2.sub hgrad_wp_L2)
  have hp2 : Integrable (fun ω ↦ L ^ 2 / b * ‖w ω - wPrev ω‖ ^ 2) μ :=
    hw_diff_sq.const_mul _
  have hrhs : Integrable (fun ω ↦ ‖vPrev ω - gradF (wPrev ω)‖ ^ 2 +
      L ^ 2 / b * ‖w ω - wPrev ω‖ ^ 2) μ := hp1.add hp2
  have hint := integral_mono_ae integrable_condExp hrhs hcond
  rw [integral_condExp hm, integral_add hp1 hp2, integral_const_mul] at hint
  exact hint

end SARAH

/-! ### 4. Hybrid variance-reduced estimator (Section 3.2(b), lines 794–809) -/

section Hybrid

/-- Conditional bias formula of the hybrid estimator (`\eqref{eq:hybrid_estimator}`, line 799):
`μ[hybridEst G S β u vPrev w wPrev | m] =ᵐ[μ]
gradF w + (1 - β) • (vPrev - gradF wPrev) + β • (μ[u | m] - gradF w)`. -/
theorem hybridEst_bias {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E) (gradF : E → E) (β : ℝ)
    {u vPrev w wPrev : Ω → E} (hv_sm : StronglyMeasurable[m] vPrev) (hw : Measurable[m] w)
    (hwp : Measurable[m] wPrev) {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2)) (hv_int : Integrable vPrev μ)
    (hu_int : Integrable u μ)
    (hmb_int : Integrable
      (fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω)) μ)
    (hG_int : ∀ x : E, Integrable (fun ξ ↦ G x ξ) ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x) :
    μ[fun ω ↦ hybridEst G (S ω) β (u ω) (vPrev ω) (w ω) (wPrev ω) | m] =ᵐ[μ]
      fun ω ↦ gradF (w ω) + (1 - β) • (vPrev ω - gradF (wPrev ω)) +
        β • (μ[u | m] ω - gradF (w ω)) := by
  have hs_int : Integrable (fun ω ↦ sarahEst G (S ω) (vPrev ω) (w ω) (wPrev ω)) μ := by
    simp_rw [sarahEst_def]; exact hv_int.add hmb_int
  have hs_ce := sarahEst_condExp_bias hm hb G gradF hv_sm hw hwp hS hind hS_law hG_sm hv_int
    hmb_int hG_int hgrad_eq
  simp_rw [hybridEst_def]
  filter_upwards [condExp_add (hs_int.smul (1 - β)) (hu_int.smul β) m,
    condExp_smul (1 - β) (fun ω ↦ sarahEst G (S ω) (vPrev ω) (w ω) (wPrev ω)) m,
    condExp_smul β u m, hs_ce] with ω ha h1 h2 hsc
  change μ[fun ω ↦ (1 - β) • sarahEst G (S ω) (vPrev ω) (w ω) (wPrev ω) + β • u ω | m] ω =
    μ[(1 - β) • (fun ω ↦ sarahEst G (S ω) (vPrev ω) (w ω) (wPrev ω)) | m] ω +
      μ[β • u | m] ω at ha
  rw [ha, h1, h2]; simp only [Pi.smul_apply, hsc]; module

/-- Unconditional `Measure.pi` expectation of the hybrid estimator for fixed `(vPrev, w, wPrev)`. -/
theorem hybridEst_pi_bias {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ) [IsProbabilityMeasure ν] {b : ℕ}
    (hb : 0 < b) (G : E → Ξ → E) (gradF : E → E) (β : ℝ) (u : (Fin b → Ξ) → E)
    (vPrev w wPrev : E)
    (hu_int : Integrable u (Measure.pi (fun _ : Fin b ↦ ν)))
    (hGw : Integrable (fun ξ ↦ G w ξ) ν) (hGwp : Integrable (fun ξ ↦ G wPrev ξ) ν)
    (hm_w : ∫ ξ, G w ξ ∂ν = gradF w) (hm_wp : ∫ ξ, G wPrev ξ ∂ν = gradF wPrev) :
    ∫ S : Fin b → Ξ, hybridEst G S β (u S) vPrev w wPrev ∂Measure.pi (fun _ : Fin b ↦ ν) =
      gradF w + (1 - β) • (vPrev - gradF wPrev) +
        β • (∫ S : Fin b → Ξ, u S ∂Measure.pi (fun _ : Fin b ↦ ν) - gradF w) := by
  have hs_int : Integrable
      (fun S : Fin b → Ξ ↦ sarahEst G S vPrev w wPrev) (Measure.pi (fun _ : Fin b ↦ ν)) := by
    simp_rw [sarahEst_def]
    exact (integrable_const _).add
      ((integrable_minibatchGrad_pi ν G w hGw).sub (integrable_minibatchGrad_pi ν G wPrev hGwp))
  simp_rw [hybridEst_def]
  rw [integral_add (f := fun S ↦ (1 - β) • sarahEst G S vPrev w wPrev)
      (g := fun S ↦ β • u S) (hs_int.smul (1 - β)) (hu_int.smul β),
    integral_smul, integral_smul, sarahEst_bias ν hb G gradF vPrev w wPrev hGw hGwp hm_w hm_wp]
  module

/-- The hybrid estimator is biased whenever `u` is unbiased, `β ≠ 1`, and `vPrev ≠ gradF wPrev`
(line 799). -/
theorem hybridEst_is_biased {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ) [IsProbabilityMeasure ν] {b : ℕ}
    (hb : 0 < b) (G : E → Ξ → E) (gradF : E → E) {β : ℝ} (u : (Fin b → Ξ) → E)
    {vPrev : E} (w wPrev : E)
    (hu_int : Integrable u (Measure.pi (fun _ : Fin b ↦ ν)))
    (hu_mean : ∫ S : Fin b → Ξ, u S ∂Measure.pi (fun _ : Fin b ↦ ν) = gradF w)
    (hGw : Integrable (fun ξ ↦ G w ξ) ν) (hGwp : Integrable (fun ξ ↦ G wPrev ξ) ν)
    (hm_w : ∫ ξ, G w ξ ∂ν = gradF w) (hm_wp : ∫ ξ, G wPrev ξ ∂ν = gradF wPrev)
    (hβ : β ≠ 1) (hv : vPrev ≠ gradF wPrev) :
    ∫ S : Fin b → Ξ, hybridEst G S β (u S) vPrev w wPrev ∂Measure.pi (fun _ : Fin b ↦ ν) ≠
      gradF w := by
  rw [hybridEst_pi_bias ν hb G gradF β u vPrev w wPrev hu_int hGw hGwp hm_w hm_wp,
    hu_mean, sub_self, smul_zero, add_zero]
  intro heq
  rcases smul_eq_zero.1 (add_eq_left.1 heq) with h1 | h2
  · exact hβ (sub_eq_zero.1 h1).symm
  · exact hv (sub_eq_zero.1 h2)

/-- Conditional variance bound for the hybrid estimator given `m ≤ mΩ` (line 805):
does not assume independence between `u` and `S` (allowing `u = minibatchGrad G S w` as in
line 808). -/
theorem hybridEst_cond_variance_le {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E)
    (gradF : E → E) {L σHat : ℝ} (β : ℝ) (hL : IsAvgSmoothStoch ν G L)
    {u vPrev w wPrev : Ω → E} (hv_sm : StronglyMeasurable[m] vPrev) (hw : Measurable[m] w)
    (hwp : Measurable[m] wPrev) {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2))
    (hgrad_sm : StronglyMeasurable gradF) (hG_L2 : ∀ x : E, MemLp (fun ξ ↦ G x ξ) 2 ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x) (hv_L2 : MemLp vPrev 2 μ)
    (hu_L2 : MemLp u 2 μ) (hgrad_w_L2 : MemLp (fun ω ↦ gradF (w ω)) 2 μ)
    (hgrad_wp_L2 : MemLp (fun ω ↦ gradF (wPrev ω)) 2 μ)
    (hmb_L2 : MemLp
      (fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω)) 2 μ)
    (hu_unbiased : μ[u | m] =ᵐ[μ] fun ω ↦ gradF (w ω))
    (hu_var : μ[fun ω ↦ ‖u ω - gradF (w ω)‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σHat ^ 2) :
    μ[fun ω ↦ ‖hybridEst G (S ω) β (u ω) (vPrev ω) (w ω) (wPrev ω) - gradF (w ω)‖ ^ 2 | m]
      ≤ᵐ[μ] fun ω ↦
        (1 - β) ^ 2 * ‖vPrev ω - gradF (wPrev ω)‖ ^ 2 +
          2 * (1 - β) ^ 2 * L ^ 2 / b * ‖w ω - wPrev ω‖ ^ 2 + 2 * β ^ 2 * σHat ^ 2 := by
  let ePrev : Ω → E := fun ω ↦ (1 - β) • (vPrev ω - gradF (wPrev ω))
  let ΔS : Ω → E := fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω) -
    (gradF (w ω) - gradF (wPrev ω))
  let δu : Ω → E := fun ω ↦ u ω - gradF (w ω)
  let R : Ω → E := fun ω ↦ (1 - β) • ΔS ω + β • δu ω
  have hΔ_L2 : MemLp ΔS 2 μ := hmb_L2.sub (hgrad_w_L2.sub hgrad_wp_L2)
  have hδ_L2 : MemLp δu 2 μ := hu_L2.sub hgrad_w_L2
  have hR_L2 : MemLp R 2 μ := (hΔ_L2.const_smul (1 - β)).add (hδ_L2.const_smul β)
  have hsplit : ∀ ω, hybridEst G (S ω) β (u ω) (vPrev ω) (w ω) (wPrev ω) - gradF (w ω) =
      ePrev ω + R ω := fun ω ↦ by
    rw [hybridEst_def, sarahEst_def]; dsimp only [ePrev, R, ΔS, δu]; module
  have hΔ_ce : μ[ΔS | m] =ᵐ[μ] 0 := condExp_sub_self_ae_zero hm (hmb_L2.integrable one_le_two)
    ((hgrad_sm.comp_measurable hw).sub (hgrad_sm.comp_measurable hwp))
    ((hgrad_w_L2.sub hgrad_wp_L2).integrable one_le_two)
    (minibatch_diff_condExp_eq hm hb G gradF hw hwp hS hind hS_law hG_sm
      (hmb_L2.integrable one_le_two) (fun x ↦ (hG_L2 x).integrable one_le_two) hgrad_eq)
  have hδ_ce : μ[δu | m] =ᵐ[μ] 0 := condExp_sub_self_ae_zero hm (hu_L2.integrable one_le_two)
    (hgrad_sm.comp_measurable hw) (hgrad_w_L2.integrable one_le_two) hu_unbiased
  have hR_ce : μ[R | m] =ᵐ[μ] 0 := by
    have hadd := condExp_add ((hΔ_L2.const_smul (1 - β)).integrable one_le_two)
      ((hδ_L2.const_smul β).integrable one_le_two) m
    filter_upwards [hadd, condExp_smul (1 - β) ΔS m, condExp_smul β δu m, hΔ_ce, hδ_ce] with
        ω ha h1 h2 h01 h02
    change μ[R | m] ω = μ[(1 - β) • ΔS | m] ω + μ[β • δu | m] ω at ha
    rw [ha, h1, h2, Pi.smul_apply, Pi.smul_apply, h01, h02, Pi.zero_apply, smul_zero, smul_zero,
      add_zero]
  have hid := condExp_norm_add_sq_of_condExp_zero hm (e := ePrev)
    ((hv_sm.sub (hgrad_sm.comp_measurable hwp)).const_smul _)
    ((hv_L2.sub hgrad_wp_L2).const_smul (1 - β)) hR_L2 hR_ce
  have hΔ2 := integrable_norm_sq_of_memLp hΔ_L2
  have hδ2 := integrable_norm_sq_of_memLp hδ_L2
  have hΔ_s : Integrable (fun ω ↦ 2 * (1 - β) ^ 2 * ‖ΔS ω‖ ^ 2) μ :=
    hΔ2.const_mul (2 * (1 - β) ^ 2)
  have hδ_s : Integrable (fun ω ↦ 2 * β ^ 2 * ‖δu ω‖ ^ 2) μ := hδ2.const_mul (2 * β ^ 2)
  have hsum_s : Integrable
      (fun ω ↦ 2 * (1 - β) ^ 2 * ‖ΔS ω‖ ^ 2 + 2 * β ^ 2 * ‖δu ω‖ ^ 2) μ := hΔ_s.add hδ_s
  have hR_mono := condExp_mono (integrable_norm_sq_of_memLp hR_L2) hsum_s
    (ae_of_all μ fun ω ↦ norm_smul_add_smul_sq_le (1 - β) β (ΔS ω) (δu ω)) (m := m)
  have hvar_Δ := minibatch_diff_condExp_var_le hm hb G gradF hL hw hwp hS hind hS_law hG_sm
    hgrad_sm hG_L2 hgrad_eq hΔ2
  simp_rw [hsplit]
  filter_upwards [hid, hR_mono, condExp_add hΔ_s hδ_s m,
      condExp_smul (2 * (1 - β) ^ 2) (fun ω ↦ ‖ΔS ω‖ ^ 2) m,
      condExp_smul (2 * β ^ 2) (fun ω ↦ ‖δu ω‖ ^ 2) m, hvar_Δ, hu_var] with
      ω hω hm_ω ha_ω h1_ω h2_ω hΔ_ω hu_ω
  change μ[fun ω' ↦ ‖R ω'‖ ^ 2 | m] ω ≤
    μ[fun ω' ↦ 2 * (1 - β) ^ 2 * ‖ΔS ω'‖ ^ 2 + 2 * β ^ 2 * ‖δu ω'‖ ^ 2 | m] ω at hm_ω
  change μ[fun ω' ↦ 2 * (1 - β) ^ 2 * ‖ΔS ω'‖ ^ 2 + 2 * β ^ 2 * ‖δu ω'‖ ^ 2 | m] ω =
    μ[(2 * (1 - β) ^ 2) • (fun ω' ↦ ‖ΔS ω'‖ ^ 2) | m] ω +
      μ[(2 * β ^ 2) • (fun ω' ↦ ‖δu ω'‖ ^ 2) | m] ω at ha_ω
  rw [ha_ω, h1_ω, h2_ω, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hm_ω
  have he_norm : ‖ePrev ω‖ ^ 2 = (1 - β) ^ 2 * ‖vPrev ω - gradF (wPrev ω)‖ ^ 2 := by
    simp only [ePrev, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hm1 := mul_le_mul_of_nonneg_left hΔ_ω (by positivity : 0 ≤ 2 * (1 - β) ^ 2)
  have hm2 := mul_le_mul_of_nonneg_left hu_ω (by positivity : 0 ≤ 2 * β ^ 2)
  rw [hω, he_norm]
  linarith [show 2 * (1 - β) ^ 2 * (L ^ 2 * ‖w ω - wPrev ω‖ ^ 2 / (b : ℝ)) =
      2 * (1 - β) ^ 2 * L ^ 2 / b * ‖w ω - wPrev ω‖ ^ 2 by ring]

/-- Unconditional `Measure.pi` variance bound for the hybrid estimator at fixed
`(vPrev, w, wPrev)`. -/
theorem hybridEst_pi_variance_le {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b)
    (G : E → Ξ → E) (gradF : E → E) {L σHat : ℝ} (β : ℝ) (hL : IsAvgSmoothStoch ν G L)
    (u : (Fin b → Ξ) → E) (vPrev w wPrev : E) (hGw : MemLp (fun ξ ↦ G w ξ) 2 ν)
    (hGwp : MemLp (fun ξ ↦ G wPrev ξ) 2 ν) (hm_w : ∫ ξ, G w ξ ∂ν = gradF w)
    (hm_wp : ∫ ξ, G wPrev ξ ∂ν = gradF wPrev)
    (hu_L2 : MemLp u 2 (Measure.pi (fun _ : Fin b ↦ ν)))
    (hu_mean : ∫ S : Fin b → Ξ, u S ∂Measure.pi (fun _ : Fin b ↦ ν) = gradF w)
    (hu_var : ∫ S : Fin b → Ξ, ‖u S - gradF w‖ ^ 2 ∂Measure.pi (fun _ : Fin b ↦ ν) ≤ σHat ^ 2) :
    ∫ S : Fin b → Ξ, ‖hybridEst G S β (u S) vPrev w wPrev - gradF w‖ ^ 2
        ∂Measure.pi (fun _ : Fin b ↦ ν) ≤
      (1 - β) ^ 2 * ‖vPrev - gradF wPrev‖ ^ 2 +
        2 * (1 - β) ^ 2 * L ^ 2 / b * ‖w - wPrev‖ ^ 2 + 2 * β ^ 2 * σHat ^ 2 := by
  let μb : Measure (Fin b → Ξ) := Measure.pi (fun _ : Fin b ↦ ν)
  have hGw_pi := memLp_minibatchGrad_pi ν (b := b) G w hGw
  have hGwp_pi := memLp_minibatchGrad_pi ν (b := b) G wPrev hGwp
  let ePrev : E := (1 - β) • (vPrev - gradF wPrev)
  let ΔS : (Fin b → Ξ) → E := fun S ↦
    minibatchGrad G S w - minibatchGrad G S wPrev - (gradF w - gradF wPrev)
  let δu : (Fin b → Ξ) → E := fun S ↦ u S - gradF w
  have hΔ_L2 : MemLp ΔS 2 μb := (hGw_pi.sub hGwp_pi).sub (memLp_const _)
  have hδ_L2 : MemLp δu 2 μb := hu_L2.sub (memLp_const _)
  have hv_L2 : MemLp (fun S : Fin b → Ξ ↦ hybridEst G S β (u S) vPrev w wPrev - gradF w) 2 μb := by
    simp_rw [hybridEst_def, sarahEst_def]
    exact (((memLp_const vPrev).add (hGw_pi.sub hGwp_pi)).const_smul _).add
      (hu_L2.const_smul _) |>.sub (memLp_const _)
  have hm_eq : ∫ S : Fin b → Ξ, (hybridEst G S β (u S) vPrev w wPrev - gradF w) ∂μb = ePrev := by
    have h1 : Integrable (fun S : Fin b → Ξ ↦ hybridEst G S β (u S) vPrev w wPrev) μb := by
      simp_rw [hybridEst_def, sarahEst_def]
      exact (((integrable_const _).add
        ((hGw_pi.integrable one_le_two).sub (hGwp_pi.integrable one_le_two))).smul _).add
        ((hu_L2.integrable one_le_two).smul _)
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
      hybridEst_pi_bias ν hb G gradF β u vPrev w wPrev
        (hu_L2.integrable one_le_two) (hGw.integrable one_le_two) (hGwp.integrable one_le_two)
        hm_w hm_wp, hu_mean, sub_self, smul_zero, add_zero]
    dsimp only [ePrev]; abel
  have hid := integral_norm_sub_mean_sq hv_L2 hm_eq
  have hsub : ∀ S : Fin b → Ξ,
      hybridEst G S β (u S) vPrev w wPrev - gradF w - ePrev = (1 - β) • ΔS S + β • δu S :=
    fun S ↦ by rw [hybridEst_def, sarahEst_def]; dsimp only [ePrev, ΔS, δu]; module
  simp_rw [hsub] at hid
  have hΔ_var := minibatch_diff_pi_var_le ν hb G gradF hL w wPrev hGw hGwp hm_w hm_wp
  have hΔ2 : Integrable (fun S : Fin b → Ξ ↦ 2 * (1 - β) ^ 2 * ‖ΔS S‖ ^ 2) μb :=
    (integrable_norm_sq_of_memLp hΔ_L2).const_mul _
  have hδ2 : Integrable (fun S : Fin b → Ξ ↦ 2 * β ^ 2 * ‖δu S‖ ^ 2) μb :=
    (integrable_norm_sq_of_memLp hδ_L2).const_mul _
  have hsum : Integrable
      (fun S : Fin b → Ξ ↦ 2 * (1 - β) ^ 2 * ‖ΔS S‖ ^ 2 + 2 * β ^ 2 * ‖δu S‖ ^ 2) μb :=
    hΔ2.add hδ2
  have hR_int := integral_mono
    (integrable_norm_sq_of_memLp (v := fun S ↦ (1 - β) • ΔS S + β • δu S)
      ((hΔ_L2.const_smul _).add (hδ_L2.const_smul _)))
    hsum fun S ↦ norm_smul_add_smul_sq_le (1 - β) β (ΔS S) (δu S)
  rw [integral_add hΔ2 hδ2, integral_const_mul, integral_const_mul] at hR_int
  have he_norm : ‖ePrev‖ ^ 2 = (1 - β) ^ 2 * ‖vPrev - gradF wPrev‖ ^ 2 := by
    simp only [ePrev, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hm1 := mul_le_mul_of_nonneg_left hΔ_var (by positivity : 0 ≤ 2 * (1 - β) ^ 2)
  have hm2 := mul_le_mul_of_nonneg_left hu_var (by positivity : 0 ≤ 2 * β ^ 2)
  linarith [show 2 * (1 - β) ^ 2 * (L ^ 2 * ‖w - wPrev‖ ^ 2 / (b : ℝ)) =
      2 * (1 - β) ^ 2 * L ^ 2 / b * ‖w - wPrev‖ ^ 2 by ring]

/-- Total-expectation hybrid variance recursion obtained by integrating
`hybridEst_cond_variance_le` (line 805). -/
theorem hybridEst_total_variance_le {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E)
    (gradF : E → E) {L σHat σPrevSq : ℝ} (β : ℝ) (hL : IsAvgSmoothStoch ν G L)
    {u vPrev w wPrev : Ω → E} (hv_sm : StronglyMeasurable[m] vPrev) (hw : Measurable[m] w)
    (hwp : Measurable[m] wPrev) {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2))
    (hgrad_sm : StronglyMeasurable gradF) (hG_L2 : ∀ x : E, MemLp (fun ξ ↦ G x ξ) 2 ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x) (hv_L2 : MemLp vPrev 2 μ)
    (hu_L2 : MemLp u 2 μ) (hgrad_w_L2 : MemLp (fun ω ↦ gradF (w ω)) 2 μ)
    (hgrad_wp_L2 : MemLp (fun ω ↦ gradF (wPrev ω)) 2 μ)
    (hmb_L2 : MemLp
      (fun ω ↦ minibatchGrad G (S ω) (w ω) - minibatchGrad G (S ω) (wPrev ω)) 2 μ)
    (hu_unbiased : μ[u | m] =ᵐ[μ] fun ω ↦ gradF (w ω))
    (hu_var : μ[fun ω ↦ ‖u ω - gradF (w ω)‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σHat ^ 2)
    (hprev_var : ∫ ω, ‖vPrev ω - gradF (wPrev ω)‖ ^ 2 ∂μ ≤ σPrevSq)
    (hw_diff_sq : Integrable (fun ω ↦ ‖w ω - wPrev ω‖ ^ 2) μ) :
    ∫ ω, ‖hybridEst G (S ω) β (u ω) (vPrev ω) (w ω) (wPrev ω) - gradF (w ω)‖ ^ 2 ∂μ ≤
      (1 - β) ^ 2 * σPrevSq + 2 * (1 - β) ^ 2 * L ^ 2 / b * ∫ ω, ‖w ω - wPrev ω‖ ^ 2 ∂μ +
        2 * β ^ 2 * σHat ^ 2 := by
  have hcond := hybridEst_cond_variance_le hm hb G gradF β hL hv_sm hw hwp hS hind hS_law
    hG_sm hgrad_sm hG_L2 hgrad_eq hv_L2 hu_L2 hgrad_w_L2 hgrad_wp_L2 hmb_L2 hu_unbiased hu_var
  have hp1 : Integrable (fun ω ↦ (1 - β) ^ 2 * ‖vPrev ω - gradF (wPrev ω)‖ ^ 2) μ :=
    (integrable_norm_sq_of_memLp (v := fun ω ↦ vPrev ω - gradF (wPrev ω))
      (hv_L2.sub hgrad_wp_L2)).const_mul ((1 - β) ^ 2)
  have hp2 : Integrable (fun ω ↦ 2 * (1 - β) ^ 2 * L ^ 2 / b * ‖w ω - wPrev ω‖ ^ 2) μ :=
    hw_diff_sq.const_mul (2 * (1 - β) ^ 2 * L ^ 2 / b)
  have hp12 : Integrable (fun ω ↦ (1 - β) ^ 2 * ‖vPrev ω - gradF (wPrev ω)‖ ^ 2 +
      2 * (1 - β) ^ 2 * L ^ 2 / b * ‖w ω - wPrev ω‖ ^ 2) μ := hp1.add hp2
  have hrhs : Integrable (fun ω ↦ ((1 - β) ^ 2 * ‖vPrev ω - gradF (wPrev ω)‖ ^ 2 +
      2 * (1 - β) ^ 2 * L ^ 2 / b * ‖w ω - wPrev ω‖ ^ 2) + 2 * β ^ 2 * σHat ^ 2) μ :=
    hp12.add (integrable_const _)
  have hint := integral_mono_ae integrable_condExp hrhs hcond
  rw [integral_condExp hm, integral_add hp12 (integrable_const _), integral_add hp1 hp2,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hint
  have hm1 := mul_le_mul_of_nonneg_left hprev_var (sq_nonneg (1 - β))
  linarith

/-- Variance of the simple mini-batch choice `u = minibatchGrad G S w` (lines 808–809):
`𝔼[‖minibatchGrad G S w - gradF w‖^2] ≤ σ^2 / b`, so `σHat^2 = σ^2 / b` (not `σHat = σ^2 / b`). -/
theorem hybridEst_simple_u_variance {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b)
    (G : E → Ξ → E) (gradF : E → E) {σ : ℝ} (w : E)
    (hG : MemLp (fun ξ ↦ G w ξ) 2 ν) (hm_w : ∫ ξ, G w ξ ∂ν = gradF w)
    (hvar : ∫ ξ, ‖G w ξ - gradF w‖ ^ 2 ∂ν ≤ σ ^ 2) :
    ∫ S : Fin b → Ξ, ‖minibatchGrad G S w - gradF w‖ ^ 2 ∂Measure.pi (fun _ : Fin b ↦ ν) ≤
      σ ^ 2 / b :=
  minibatchGrad_pi_variance_le ν hb G w (gradF w) hG hm_w hvar

/-- Conditional variance bound for the simple mini-batch choice `u = minibatchGrad G S w`
(lines 808–809): `μ[‖minibatchGrad G (S ·) (w ·) - gradF (w ·)‖^2 | m] ≤ᵐ[μ] σ^2 / b`. -/
theorem hybridEst_simple_u_cond_variance_le {Ω Ξ E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [MeasurableSpace Ξ] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E)
    (gradF : E → E) {σ : ℝ} {w : Ω → E} (hw : Measurable[m] w) {S : Ω → Fin b → Ξ}
    (hS : Measurable S) (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    (hG_sm : StronglyMeasurable (fun p : E × Ξ ↦ G p.1 p.2))
    (hgrad_sm : StronglyMeasurable gradF) (hG_L2 : ∀ x : E, MemLp (fun ξ ↦ G x ξ) 2 ν)
    (hgrad_eq : ∀ x : E, ∫ ξ, G x ξ ∂ν = gradF x)
    (hvar : ∀ x : E, ∫ ξ, ‖G x ξ - gradF x‖ ^ 2 ∂ν ≤ σ ^ 2)
    (hu_sq : Integrable (fun ω ↦ ‖minibatchGrad G (S ω) (w ω) - gradF (w ω)‖ ^ 2) μ) :
    μ[fun ω ↦ ‖minibatchGrad G (S ω) (w ω) - gradF (w ω)‖ ^ 2 | m] ≤ᵐ[μ]
      fun _ ↦ σ ^ 2 / b := by
  simp_rw [minibatchGrad_def]
  exact minibatch_condExp_var_le_of_indep hm hb hw hS hind hS_law hG_sm hgrad_sm hgrad_eq
    hG_L2 (by simpa only [minibatchGrad_def] using hu_sq) hvar

/-- Erratum 6 (Section 3.2(b), line 809): printing `σHat = σ^2 / b` instead of `σHat^2 = σ^2 / b`
causes `σHat^2 ≠ σ^2 / b` whenever `σ = 2` and `b = 1` (`16 ≠ 4`). -/
theorem hybridEst_hat_sigma_mismatch :
    let σ : ℝ := 2; let b : ℕ := 1; let σHat : ℝ := σ ^ 2 / b
    σHat ^ 2 ≠ σ ^ 2 / b := by
  norm_num

/-- Erratum 6 counterexample (Section 3.2(b), lines 798, 805, 809): taking `σ = 1/2`, `b = 1`,
`σHat = σ^2 / b = 1/4`, and `u S = minibatchGrad G S w` for Rademacher gradients `±(1/2)` makes
the variance of `u` equal `1/4 > 1/16 = σHat^2` (refuting line 798), and at `β = 1` makes the
hybrid estimator variance equal `1/4 > 1/8 = 2 * β^2 * σHat^2` (refuting line 805). -/
theorem hybridEst_hat_sigma_counterexample :
    let ν : Measure (Fin 2) := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
    let G : ℝ → Fin 2 → ℝ := fun _ ξ ↦ if ξ = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let gradF : ℝ → ℝ := fun _ ↦ 0
    let σ : ℝ := 1 / 2
    let σHat : ℝ := σ ^ 2 / (1 : ℕ)
    let u : (Fin 1 → Fin 2) → ℝ := fun S ↦ minibatchGrad G S 0
    IsProbabilityMeasure ν ∧ (∀ w : ℝ, ∫ ξ, G w ξ ∂ν = gradF w) ∧
      (∀ w : ℝ, ∫ ξ, ‖G w ξ - gradF w‖ ^ 2 ∂ν ≤ σ ^ 2) ∧
      σHat ^ 2 < ∫ S : Fin 1 → Fin 2, ‖u S - gradF 0‖ ^ 2 ∂Measure.pi (fun _ : Fin 1 ↦ ν) ∧
      ∀ vPrev wPrev : ℝ,
        (1 - 1 : ℝ) ^ 2 * ‖vPrev - gradF wPrev‖ ^ 2 +
          2 * (1 - 1 : ℝ) ^ 2 * (0 : ℝ) ^ 2 / (1 : ℕ) * ‖(0 : ℝ) - wPrev‖ ^ 2 +
          2 * (1 : ℝ) ^ 2 * σHat ^ 2 <
        ∫ S : Fin 1 → Fin 2, ‖hybridEst G S 1 (u S) vPrev 0 wPrev - gradF 0‖ ^ 2
          ∂Measure.pi (fun _ : Fin 1 ↦ ν) := by
  intro ν G gradF σ σHat u
  have hprob : IsProbabilityMeasure ν := two_point_isProb
  have hu_const : ∀ S : Fin 1 → Fin 2, ‖u S - gradF 0‖ ^ 2 = 1 / 4 := fun S ↦ by
    simp only [u, minibatchGrad_finOne, gradF]
    rcases S 0 with ⟨k, hk⟩
    interval_cases k <;> simp [G] <;> norm_num
  have : IsProbabilityMeasure ν := hprob
  have hu_int : ∫ S : Fin 1 → Fin 2, ‖u S - gradF 0‖ ^ 2 ∂Measure.pi (fun _ : Fin 1 ↦ ν) =
      1 / 4 := by
    simp_rw [hu_const]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hprob, fun w ↦ ?_, fun w ↦ ?_, ?_, fun vPrev wPrev ↦ ?_⟩
  · rw [two_point_integral]; simp [G, gradF]
  · rw [two_point_integral]; simp [G, gradF, σ]; norm_num
  · rw [hu_int]; norm_num [σHat, σ]
  · simp_rw [hybridEst_one]; rw [hu_int]; norm_num [σHat, σ]

end Hybrid

end Papers.arxiv_2212_09413

end
