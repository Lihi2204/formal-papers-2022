module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Betsakos, Alexander Yu. Solynin,
   "Temperature on rods with Robin boundary conditions", arXiv:2211.15991,
   https://arxiv.org/abs/2211.15991. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15991.RobinProblem

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Approximation by Step Functions, Continuity, and Convergence for the Robin Problem

Formalizes stability and convergence of Robin solutions under a.e. convergence of heat sources,
repaired $L^1$ and uniform-solution approximation by equal-partition cell averages, compactness of
the step-source parameter space, and joint continuity and extremum attainment of Robin solutions
over step-source parameters for Dimitrios Betsakos and Alexander Yu. Solynin,
*Temperature on rods with Robin boundary conditions* (`arXiv:2211.15991`).

## Main declarations

* **Stability and convergence (`lemma4_tendsto_robinSol`)**:
  `Papers.arxiv_2211_15991.abs_robinSol_sub_le`,
  `Papers.arxiv_2211_15991.isHeatSource_of_tendsto_ae`,
  `Papers.arxiv_2211_15991.tendsto_integral_abs_sub_of_isHeatSource`,
  `Papers.arxiv_2211_15991.tendstoUniformlyOn_robinSol_of_tendsto_integral_abs_sub`,
  `Papers.arxiv_2211_15991.tendsto_rodOsc_of_tendstoUniformlyOn`,
  `Papers.arxiv_2211_15991.lemma4_tendsto_robinSol`.
* **Equal partition intervals and repaired step approximation (`lemma5_repaired`)**:
  `Papers.arxiv_2211_15991.equalPartInterval`,
  `Papers.arxiv_2211_15991.equalPartInterval_def`,
  `Papers.arxiv_2211_15991.equalPartInterval_subset_Icc`,
  `Papers.arxiv_2211_15991.volume_real_equalPartInterval`,
  `Papers.arxiv_2211_15991.stepApproxCoeff`, `Papers.arxiv_2211_15991.stepApproxCoeff_def`,
  `Papers.arxiv_2211_15991.stepApproxFn`, `Papers.arxiv_2211_15991.stepApproxFn_def`,
  `Papers.arxiv_2211_15991.measurable_stepApproxFn`,
  `Papers.arxiv_2211_15991.intervalIntegrable_stepApproxFn`,
  `Papers.arxiv_2211_15991.stepApproxCoeff_mem_Icc`,
  `Papers.arxiv_2211_15991.isHeatSource_stepApproxFn`,
  `Papers.arxiv_2211_15991.tendsto_integral_abs_sub_stepApproxFn`,
  `Papers.arxiv_2211_15991.tendstoUniformlyOn_robinSol_stepApproxFn`,
  `Papers.arxiv_2211_15991.exists_seq_tendsto_ae_stepApproxFn`,
  `Papers.arxiv_2211_15991.lemma5_repaired`.
* **Compact step parameter set and joint continuity (`lemma6_continuousOn`)**:
  `Papers.arxiv_2211_15991.tPrev`, `Papers.arxiv_2211_15991.tPrev_def`,
  `Papers.arxiv_2211_15991.tPrev_zero`, `Papers.arxiv_2211_15991.tPrev_succ`,
  `Papers.arxiv_2211_15991.StepParamSet`, `Papers.arxiv_2211_15991.stepParamSet_def`,
  `Papers.arxiv_2211_15991.mem_stepParamSet`, `Papers.arxiv_2211_15991.stepSource`,
  `Papers.arxiv_2211_15991.stepSource_def`, `Papers.arxiv_2211_15991.stepSource_apply`,
  `Papers.arxiv_2211_15991.isCompact_stepParamSet`,
  `Papers.arxiv_2211_15991.stepSource_mem_isHeatSource`,
  `Papers.arxiv_2211_15991.lemma6_continuousOn`,
  `Papers.arxiv_2211_15991.lemma6_exists_isMinOn_isMaxOn`,
  `Papers.arxiv_2211_15991.stepApprox_mem_stepParamSet`.

## Source correspondence

Covers `BetsakosSolynin2022-11-20.tex` Section 5
(`lines 965–1117`) and equations `(5.1)`–`(5.2)`:
- Lemma 4 (, `lines 973–1016`) and equations `(5.1)`–`(5.2)`:
  `Papers.arxiv_2211_15991.abs_robinSol_sub_le`,
  `Papers.arxiv_2211_15991.lemma4_tendsto_robinSol`.
- Equal partition intervals `I_{n,k}` (`lines 1020–1024`):
  `Papers.arxiv_2211_15991.equalPartInterval`,
  `Papers.arxiv_2211_15991.equalPartInterval_subset_Icc`,
  `Papers.arxiv_2211_15991.volume_real_equalPartInterval`.
- Repaired step-function approximation (`lines 1031–1069`):
  `Papers.arxiv_2211_15991.stepApproxCoeff`, `Papers.arxiv_2211_15991.stepApproxFn`,
  `Papers.arxiv_2211_15991.lemma5_repaired`.
- Compact parameter set `K_n` and step sources (`lines 1073–1093`):
  `Papers.arxiv_2211_15991.StepParamSet`, `Papers.arxiv_2211_15991.stepSource`,
  `Papers.arxiv_2211_15991.isCompact_stepParamSet`,
  `Papers.arxiv_2211_15991.stepSource_mem_isHeatSource`.
- Continuity and attainment of extrema on `E₁ × E₂` (`lines 1101–1116`):
  `Papers.arxiv_2211_15991.lemma6_continuousOn`,
  `Papers.arxiv_2211_15991.lemma6_exists_isMinOn_isMaxOn`.

## Formalization Notes

In `BetsakosSolynin2022-11-20.tex` (`lines 1031–1069`), the proof of the step-approximation lemma
fixes a single continuous `g` depending on `ε`, sets `c_{n,k} = \min_{I_{n,k}} g`, and claims
`f_n ≤ f_{n+1}`, `f_n → f` a.e., and `‖f_n‖_{L¹} → 2πs`. That argument is flawed because `f_n`
converges to `g` rather than `f`, non-dyadic uniform partitions `I_{n,k}` do not refine `I_{n+1,j}`
so monotonicity can fail, and the integral constraint is not preserved. Here `lemma5_repaired`
replaces `c_{n,k}` by the cell average `⨍ y in I_{n,k}, f y`, yielding `stepApproxFn f n ∈
\mathcal{F}(m, M, s)` for all `n ≥ 1`, `L¹` convergence to `f`, uniform convergence of
`robinSol α (stepApproxFn f n)`, and an a.e.-convergent subsequence. (A standalone disproof of the
unrepaired proof claims lives in a separate errata module.)
-/

@[expose] public section

namespace Papers.arxiv_2211_15991

open Set MeasureTheory Filter
open scoped Topology

private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private lemma volume_Icc_pi_ne_top :
    volume (Set.Icc (-Real.pi) Real.pi) ≠ ⊤ := by
  simp [Real.volume_Icc]

private lemma integrableOn_Icc_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_le_pi).mp hf

private lemma intervalIntegrable_of_integrableOn_Icc {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume) :
    IntervalIntegrable f volume (-Real.pi) Real.pi :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_le_pi).mpr hf

/-! ### Stability and convergence of Robin solutions -/

private noncomputable def greenMax (α : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ robinGreen α p.1 p.2) ''
    (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))

/-- Uniform `L¹`-to-`L∞` stability bound for `robinSol α` on `[-π, π]`. -/
theorem abs_robinSol_sub_le {α : ℝ} (hα : 0 < α) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi)
    {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    |robinSol α f x - robinSol α g x| ≤
      sSup ((fun p : ℝ × ℝ ↦ robinGreen α p.1 p.2) ''
        (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)) *
      ∫ y in Set.Icc (-Real.pi) Real.pi, |f y - g y| := by
  rw [← robinSol_sub α hf hg x, robinSol_eq_setIntegral_Icc]
  have hGfg_int : IntegrableOn (fun y ↦ ‖robinGreen α x y * (f - g) y‖)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_Icc_of_intervalIntegrable
      (intervalIntegrable_robinGreen_mul α (hf.sub hg) x)).norm
  have hfg_int : IntegrableOn (fun y ↦ greenMax α * |f y - g y|)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    ((integrableOn_Icc_of_intervalIntegrable (hf.sub hg)).norm).const_mul (greenMax α)
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ y in Set.Icc (-Real.pi) Real.pi, robinGreen α x y * (f - g) y‖
      ≤ ∫ y in Set.Icc (-Real.pi) Real.pi, ‖robinGreen α x y * (f - g) y‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Icc (-Real.pi) Real.pi, greenMax α * |f y - g y| := by
        refine MeasureTheory.integral_mono_ae hGfg_int hfg_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        have hpos : 0 < robinGreen α x y := robinGreen_pos hα hx hy
        have hle : robinGreen α x y ≤ greenMax α :=
          le_csSup (bddAbove_robinGreen_Icc α) ⟨(x, y), ⟨hx, hy⟩, rfl⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos, Pi.sub_apply]
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = greenMax α * ∫ y in Set.Icc (-Real.pi) Real.pi, |f y - g y| :=
        MeasureTheory.integral_const_mul _ _

/-- Closure of the heat-source class `IsHeatSource m M s` under a.e. pointwise convergence on
`[-π, π]`. -/
theorem isHeatSource_of_tendsto_ae {m M s : ℝ} {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_n : ∀ n, IsHeatSource m M s (f_n n))
    (hf_ae : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (𝓝 (f x))) :
    IsHeatSource m M s f := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have hfn_meas : ∀ n, AEStronglyMeasurable (f_n n) μ := fun n ↦
    (integrableOn_Icc_of_intervalIntegrable (hf_n n).intervalIntegrable).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop hfn_meas hf_ae
  have hbounds : ∀ᵐ x ∂μ, m ≤ f x ∧ f x ≤ M := by
    have hall : ∀ᵐ x ∂μ, ∀ n, m ≤ f_n n x ∧ f_n n x ≤ M :=
      ae_all_iff.mpr fun n ↦ (hf_n n).ae_bounds
    filter_upwards [hall, hf_ae] with x hbx htx
    exact ⟨ge_of_tendsto htx (Eventually.of_forall fun n ↦ (hbx n).1),
      le_of_tendsto htx (Eventually.of_forall fun n ↦ (hbx n).2)⟩
  have hbound_const : Integrable (fun _ : ℝ ↦ max |m| |M|) μ :=
    integrableOn_const (hs := volume_Icc_pi_ne_top)
  have hlim_abs : Filter.Tendsto (fun n ↦ ∫ x in Set.Icc (-Real.pi) Real.pi, |f_n n x|)
      Filter.atTop (𝓝 (∫ x in Set.Icc (-Real.pi) Real.pi, |f x|)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ max |m| |M|)
      (fun n ↦ continuous_abs.comp_aestronglyMeasurable (hfn_meas n)) hbound_const ?_ ?_
    · intro n
      filter_upwards [(hf_n n).ae_bounds] with x hx
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      exact ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
        by linarith [le_abs_self M, le_max_right |m| |M|]⟩
    · filter_upwards [hf_ae] with x hx
      exact (continuous_abs.tendsto (f x)).comp hx
  have hconst_lim : Filter.Tendsto (fun n ↦ ∫ x in Set.Icc (-Real.pi) Real.pi, |f_n n x|)
      Filter.atTop (𝓝 (2 * Real.pi * s)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ((hf_n n).integral_abs_eq).symm)
  have hint_abs : ∫ x in Set.Icc (-Real.pi) Real.pi, |f x| = 2 * Real.pi * s :=
    tendsto_nhds_unique hlim_abs hconst_lim
  exact isHeatSource_of_ae_bounds hf_meas hbounds hint_abs

/-- Almost-everywhere convergence of bounded admissible heat sources implies `L¹` convergence on
`[-π, π]`. -/
theorem tendsto_integral_abs_sub_of_isHeatSource {m M s : ℝ} {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_n : ∀ n, IsHeatSource m M s (f_n n))
    (hf_ae : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (𝓝 (f x))) :
    Filter.Tendsto (fun n ↦ ∫ y in Set.Icc (-Real.pi) Real.pi, |f_n n y - f y|)
      Filter.atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have hf : IsHeatSource m M s f := isHeatSource_of_tendsto_ae hf_n hf_ae
  have hfn_meas : ∀ n, AEStronglyMeasurable (f_n n) μ := fun n ↦
    (integrableOn_Icc_of_intervalIntegrable (hf_n n).intervalIntegrable).aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable f μ :=
    (integrableOn_Icc_of_intervalIntegrable hf.intervalIntegrable).aestronglyMeasurable
  have hbound_const : Integrable (fun _ : ℝ ↦ 2 * max |m| |M|) μ :=
    integrableOn_const (hs := volume_Icc_pi_ne_top)
  have hlim : Filter.Tendsto (fun n ↦ ∫ y in Set.Icc (-Real.pi) Real.pi, |f_n n y - f y|)
      Filter.atTop (𝓝 (∫ _ in Set.Icc (-Real.pi) Real.pi, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * max |m| |M|)
      (fun n ↦ continuous_abs.comp_aestronglyMeasurable ((hfn_meas n).sub hf_meas))
      hbound_const ?_ ?_
    · intro n
      filter_upwards [(hf_n n).ae_bounds, hf.ae_bounds] with y hny hy
      rw [Real.norm_eq_abs, abs_abs]
      have h1 : |f_n n y| ≤ max |m| |M| := abs_le.mpr
        ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
         by linarith [le_abs_self M, le_max_right |m| |M|]⟩
      have h2 : |f y| ≤ max |m| |M| := abs_le.mpr
        ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
         by linarith [le_abs_self M, le_max_right |m| |M|]⟩
      exact (abs_sub _ _).trans (by linarith)
    · filter_upwards [hf_ae] with y hy
      simpa [Function.comp_def, sub_self, abs_zero] using
        (continuous_abs.tendsto (f y - f y)).comp (hy.sub tendsto_const_nhds)
  simpa using hlim

/-- `L¹` convergence of heat sources on `[-π, π]` implies uniform convergence of their Robin
solutions on `[-π, π]`. -/
theorem tendstoUniformlyOn_robinSol_of_tendsto_integral_abs_sub {α : ℝ} (hα : 0 < α)
    {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_n : ∀ᶠ n in Filter.atTop, IntervalIntegrable (f_n n) volume (-Real.pi) Real.pi)
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hl1 : Filter.Tendsto (fun n ↦ ∫ y in Set.Icc (-Real.pi) Real.pi, |f_n n y - f y|)
      Filter.atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n ↦ robinSol α (f_n n)) (robinSol α f)
      Filter.atTop (Set.Icc (-Real.pi) Real.pi) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Filter.Tendsto
      (fun n ↦ greenMax α * ∫ y in Set.Icc (-Real.pi) Real.pi, |f_n n y - f y|)
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hl1.const_mul (greenMax α)
  filter_upwards [hf_n, hlim.eventually (gt_mem_nhds hε)] with n hfn hlt x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_robinSol_sub_le hα hfn hf hx).trans_lt hlt

/-- Uniform convergence of continuous functions on `[-π, π]` implies convergence of their
oscillations. -/
theorem tendsto_rodOsc_of_tendstoUniformlyOn {u_n : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu_n : ∀ᶠ n in Filter.atTop, ContinuousOn (u_n n) (Set.Icc (-Real.pi) Real.pi))
    (hu : ContinuousOn u (Set.Icc (-Real.pi) Real.pi))
    (hunif : TendstoUniformlyOn u_n u Filter.atTop (Set.Icc (-Real.pi) Real.pi)) :
    Filter.Tendsto (fun n ↦ rodOsc (u_n n)) Filter.atTop (𝓝 (rodOsc u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 3) (by positivity)
  rw [Filter.eventually_atTop] at hu_n hev
  obtain ⟨N₁, hN₁⟩ := hu_n
  obtain ⟨N₂, hN₂⟩ := hev
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hcn := hN₁ n (le_trans (le_max_left _ _) hn)
  have hbn : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, |u_n n x - u x| ≤ ε / 3 := fun x hx ↦ by
    have hd := hN₂ n (le_trans (le_max_right _ _) hn) x hx
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact hd.le
  rw [Real.dist_eq]
  exact (abs_rodOsc_sub_le hcn hu hbn).trans_lt (by linarith)

/-- Convergence theorem for Robin solutions of bounded heat sources: a.e. convergence on `[-π, π]`
yields admissibility of the limit, `L¹` convergence, uniform convergence of solutions, and
convergence of oscillations (both along the full sequence and along a subsequence). -/
theorem lemma4_tendsto_robinSol {α m M s : ℝ} (hα : 0 < α)
    {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_n : ∀ n, IsHeatSource m M s (f_n n))
    (hf_ae : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      Filter.Tendsto (fun n ↦ f_n n x) Filter.atTop (𝓝 (f x))) :
    IntervalIntegrable f volume (-Real.pi) Real.pi ∧
    (∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), m ≤ f x ∧ f x ≤ M) ∧
    IsHeatSource m M s f ∧
    Filter.Tendsto (fun n ↦ ∫ y in Set.Icc (-Real.pi) Real.pi, |f_n n y - f y|)
      Filter.atTop (𝓝 0) ∧
    (∀ n, ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
      |robinSol α (f_n n) x - robinSol α f x| ≤
        sSup ((fun p : ℝ × ℝ ↦ robinGreen α p.1 p.2) ''
          (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)) *
        ∫ y in Set.Icc (-Real.pi) Real.pi, |f_n n y - f y|) ∧
    TendstoUniformlyOn (fun n ↦ robinSol α (f_n n)) (robinSol α f)
      Filter.atTop (Set.Icc (-Real.pi) Real.pi) ∧
    Filter.Tendsto (fun n ↦ rodOsc (robinSol α (f_n n))) Filter.atTop (𝓝 (rodOsc (robinSol α f))) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun k ↦ rodOsc (robinSol α (f_n (φ k))))
        Filter.atTop (𝓝 (rodOsc (robinSol α f))) := by
  have hf : IsHeatSource m M s f := isHeatSource_of_tendsto_ae hf_n hf_ae
  have hl1 : Filter.Tendsto (fun n ↦ ∫ y in Set.Icc (-Real.pi) Real.pi, |f_n n y - f y|)
      Filter.atTop (𝓝 0) := tendsto_integral_abs_sub_of_isHeatSource hf_n hf_ae
  have hunif : TendstoUniformlyOn (fun n ↦ robinSol α (f_n n)) (robinSol α f)
      Filter.atTop (Set.Icc (-Real.pi) Real.pi) :=
    tendstoUniformlyOn_robinSol_of_tendsto_integral_abs_sub hα
      (Eventually.of_forall fun n ↦ (hf_n n).intervalIntegrable) hf.intervalIntegrable hl1
  have hosc : Filter.Tendsto (fun n ↦ rodOsc (robinSol α (f_n n)))
      Filter.atTop (𝓝 (rodOsc (robinSol α f))) :=
    tendsto_rodOsc_of_tendstoUniformlyOn
      (Eventually.of_forall fun n ↦ continuousOn_robinSol hα (hf_n n).intervalIntegrable)
      (continuousOn_robinSol hα hf.intervalIntegrable) hunif
  exact ⟨hf.intervalIntegrable, hf.ae_bounds, hf, hl1,
    fun n x hx ↦ abs_robinSol_sub_le hα (hf_n n).intervalIntegrable hf.intervalIntegrable hx,
    hunif, hosc, ⟨id, strictMono_id, hosc⟩⟩

/-! ### Equal partition intervals and repaired step-function approximation -/

/-- The `k`-th closed interval `I_{n,k}` in the uniform partition of `[-π, π]` into `n` parts. -/
noncomputable def equalPartInterval (n : ℕ) (k : Fin n) : Set ℝ :=
  Set.Icc (-Real.pi + 2 * Real.pi * (k : ℝ) / n)
    (-Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n)

/-- Definitional unfolding of `equalPartInterval`. -/
theorem equalPartInterval_def (n : ℕ) (k : Fin n) :
    equalPartInterval n k =
      Set.Icc (-Real.pi + 2 * Real.pi * (k : ℝ) / n)
        (-Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n) := rfl

private lemma equalPartInterval_left_le_right (n : ℕ) (k : Fin n) :
    -Real.pi + 2 * Real.pi * (k : ℝ) / n ≤ -Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr k.pos
  have hk : (k : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  gcongr

/-- Every equal-partition subinterval `I_{n,k}` is contained in `[-π, π]`. -/
theorem equalPartInterval_subset_Icc (n : ℕ) (k : Fin n) :
    equalPartInterval n k ⊆ Set.Icc (-Real.pi) Real.pi := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr k.pos
  have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  rw [equalPartInterval_def]
  refine Set.Icc_subset_Icc ?_ ?_
  · have hnn : 0 ≤ 2 * Real.pi * (k : ℝ) / n := by positivity
    linarith
  · calc
      -Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n
        ≤ -Real.pi + 2 * Real.pi * n / n := by gcongr
      _ = Real.pi := by field_simp [hn.ne']; ring

/-- Real Lebesgue measure of `equalPartInterval n k` equals `2π / n`. -/
theorem volume_real_equalPartInterval (n : ℕ) (k : Fin n) :
    volume.real (equalPartInterval n k) = 2 * Real.pi / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr k.pos
  rw [equalPartInterval_def, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr (equalPartInterval_left_le_right n k))]
  field_simp [hn.ne']
  ring

private lemma volume_equalPartInterval_ne_top (n : ℕ) (k : Fin n) :
    volume (equalPartInterval n k) ≠ ⊤ := by
  rw [equalPartInterval_def]
  simp [Real.volume_Icc]

private lemma integrableOn_equalPartInterval {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) (n : ℕ) (k : Fin n) :
    IntegrableOn f (equalPartInterval n k) volume :=
  (integrableOn_Icc_of_intervalIntegrable hf).mono_set (equalPartInterval_subset_Icc n k)

private lemma iUnion_equalPartInterval {n : ℕ} (hn : 1 ≤ n) :
    ⋃ k : Fin n, equalPartInterval n k = Set.Icc (-Real.pi) Real.pi := by
  refine Set.Subset.antisymm (Set.iUnion_subset (equalPartInterval_subset_Icc n)) ?_
  intro x hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hx.2 with rfl | hxlt
  · refine Set.mem_iUnion.mpr ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_⟩
    rw [equalPartInterval_def]
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      exact_mod_cast this
    constructor
    · have hle : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      calc
        -Real.pi + 2 * Real.pi * ((n - 1 : ℕ) : ℝ) / n
          ≤ -Real.pi + 2 * Real.pi * n / n := by gcongr
        _ = Real.pi := by field_simp [hn_pos.ne']; ring
    · rw [hcast]
      field_simp [hn_pos.ne']
      linarith
  · let t : ℝ := n * (x + Real.pi) / (2 * Real.pi)
    have ht0 : 0 ≤ t := by
      dsimp only [t]
      have : 0 ≤ x + Real.pi := by linarith [hx.1]
      positivity
    have ht_lt : t < n := by
      dsimp only [t]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hxlt]
    let k : ℕ := ⌊t⌋₊
    have hk_lt : k < n := Nat.floor_lt ht0 |>.mpr ht_lt
    refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
    rw [equalPartInterval_def]
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
    have hlt_k : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    constructor
    · have h1 : 2 * Real.pi * (k : ℝ) / n ≤ x + Real.pi := by
        rw [div_le_iff₀ hn_pos]
        have h2 := (le_div_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)).mp hk_le
        linarith
      linarith
    · have h1 : x + Real.pi ≤ 2 * Real.pi * ((k : ℝ) + 1) / n := by
        rw [le_div_iff₀ hn_pos]
        have h2 := (div_lt_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)).mp hlt_k
        linarith
      linarith

private lemma sum_integral_equalPartInterval {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-Real.pi) Real.pi) :
    (∑ k : Fin n, ∫ y in equalPartInterval n k, h y) =
      ∫ y in Set.Icc (-Real.pi) Real.pi, h y := by
  let pt : ℕ → ℝ := fun j ↦ -Real.pi + 2 * Real.pi * (j : ℝ) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt0 : pt 0 = -Real.pi := by simp [pt]
  have hptn : pt n = Real.pi := by
    dsimp only [pt]
    field_simp [hn_pos.ne']
    ring
  have hpt_mem : ∀ j ≤ n, pt j ∈ Set.Icc (-Real.pi) Real.pi := by
    intro j hj
    have hjr : (j : ℝ) ≤ n := by exact_mod_cast hj
    refine ⟨?_, ?_⟩
    · dsimp only [pt]
      have : 0 ≤ 2 * Real.pi * (j : ℝ) / n := by positivity
      linarith
    · dsimp only [pt]
      calc
        -Real.pi + 2 * Real.pi * (j : ℝ) / n ≤ -Real.pi + 2 * Real.pi * n / n := by gcongr
        _ = Real.pi := by field_simp [hn_pos.ne']; ring
  have hint_pt : ∀ k < n, IntervalIntegrable h volume (pt k) (pt (k + 1)) := by
    intro k hk
    refine hh.mono_set ?_
    have hle : pt k ≤ pt (k + 1) := by
      simpa [pt] using equalPartInterval_left_le_right n ⟨k, hk⟩
    rw [uIcc_of_le hle, uIcc_of_le neg_pi_le_pi]
    exact Set.Icc_subset_Icc (hpt_mem k hk.le).1 (hpt_mem (k + 1) hk).2
  have hsum : ∑ k ∈ Finset.range n, ∫ y in (pt k)..(pt (k + 1)), h y =
      ∫ y in (pt 0)..(pt n), h y :=
    intervalIntegral.sum_integral_adjacent_intervals hint_pt
  rw [hpt0, hptn, intervalIntegral.integral_of_le neg_pi_le_pi,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hsum
  have hcongr : ∑ k : Fin n, ∫ y in equalPartInterval n k, h y =
      ∑ k ∈ Finset.range n, ∫ y in (pt k)..(pt (k + 1)), h y := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ y in (pt k)..(pt (k + 1)), h y)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [equalPartInterval_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (equalPartInterval_left_le_right n k)]
    dsimp only [pt]
    push_cast
    rfl
  exact hcongr.trans hsum

/-- Cell-average coefficient `c_{n,k} = ⨍ y in I_{n,k}, f y` for the equal-partition step
approximation. -/
noncomputable def stepApproxCoeff (f : ℝ → ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  ⨍ y in equalPartInterval n k, f y

/-- Definitional unfolding of `stepApproxCoeff`. -/
theorem stepApproxCoeff_def (f : ℝ → ℝ) (n : ℕ) (k : Fin n) :
    stepApproxCoeff f n k = ⨍ y in equalPartInterval n k, f y := rfl

/-- Step-function approximant `f_n = ∑ k, c_{n,k} χ_{I_{n,k}}` built from cell averages. -/
noncomputable def stepApproxFn (f : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  fun x ↦ ∑ k : Fin n, (equalPartInterval n k).indicator (fun _ ↦ stepApproxCoeff f n k) x

/-- Definitional unfolding of `stepApproxFn`. -/
theorem stepApproxFn_def (f : ℝ → ℝ) (n : ℕ) :
    stepApproxFn f n =
      fun x ↦ ∑ k : Fin n,
        (equalPartInterval n k).indicator (fun _ ↦ stepApproxCoeff f n k) x := rfl

private lemma stepApproxFn_ae_eq_on_equalPartInterval (f : ℝ → ℝ) (n : ℕ) (k : Fin n) :
    stepApproxFn f n =ᵐ[volume.restrict (equalPartInterval n k)]
      fun _ ↦ stepApproxCoeff f n k := by
  let a : ℝ := -Real.pi + 2 * Real.pi * (k : ℝ) / n
  let b : ℝ := -Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n
  have hS_null : volume ({a, b} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  have hae : ∀ᵐ x ∂volume.restrict (equalPartInterval n k), x ∈ Set.Ioo a b := by
    rw [equalPartInterval_def, ae_restrict_iff' measurableSet_Icc]
    have hnot : ∀ᵐ x ∂volume, x ∉ ({a, b} : Set ℝ) := compl_mem_ae_iff.mpr hS_null
    filter_upwards [hnot] with x hnx hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnx
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hnx.1), lt_of_le_of_ne hx.2 hnx.2⟩
  filter_upwards [hae] with x hx
  rw [stepApproxFn_def]
  dsimp only
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr k.pos
  rw [Finset.sum_eq_single k]
  · rw [Set.indicator_of_mem (by rw [equalPartInterval_def]; exact Ioo_subset_Icc_self hx)]
  · intro j _ hjk
    rw [Set.indicator_of_notMem]
    rw [equalPartInterval_def, Set.mem_Icc, not_and_or]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · right
      have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      have hpt : -Real.pi + 2 * Real.pi * ((j : ℝ) + 1) / n ≤ a := by dsimp [a]; gcongr
      linarith [hx.1]
    · left
      have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      have hpt : b ≤ -Real.pi + 2 * Real.pi * (j : ℝ) / n := by dsimp [b]; gcongr
      linarith [hx.2]
  · intro hk_mem
    exact False.elim (hk_mem (Finset.mem_univ k))

/-- Measurability of `stepApproxFn f n`. -/
theorem measurable_stepApproxFn (f : ℝ → ℝ) (n : ℕ) : Measurable (stepApproxFn f n) := by
  rw [stepApproxFn_def]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact measurable_const.indicator (by rw [equalPartInterval_def]; exact measurableSet_Icc)

/-- `stepApproxFn f n` is interval integrable on `[-π, π]`. -/
theorem intervalIntegrable_stepApproxFn (f : ℝ → ℝ) (n : ℕ) :
    IntervalIntegrable (stepApproxFn f n) volume (-Real.pi) Real.pi := by
  refine intervalIntegrable_of_integrableOn_Icc ?_
  rw [stepApproxFn_def]
  refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
  rw [equalPartInterval_def]
  exact (integrableOn_const (hs := volume_Icc_pi_ne_top)).indicator measurableSet_Icc

/-- Each cell average `stepApproxCoeff f n k` lies in `[m, M]` whenever `f ∈ IsHeatSource m M s`.
-/
theorem stepApproxCoeff_mem_Icc {m M s : ℝ} {f : ℝ → ℝ} (hf : IsHeatSource m M s f)
    (n : ℕ) (k : Fin n) :
    m ≤ stepApproxCoeff f n k ∧ stepApproxCoeff f n k ≤ M := by
  have hf_k : IntegrableOn f (equalPartInterval n k) volume :=
    integrableOn_equalPartInterval hf.intervalIntegrable n k
  have hc_int : IntegrableOn (fun _ : ℝ ↦ m) (equalPartInterval n k) volume :=
    integrableOn_const (hs := volume_equalPartInterval_ne_top n k)
  have hC_int : IntegrableOn (fun _ : ℝ ↦ M) (equalPartInterval n k) volume :=
    integrableOn_const (hs := volume_equalPartInterval_ne_top n k)
  have hvol_pos : 0 < volume.real (equalPartInterval n k) := by
    rw [volume_real_equalPartInterval]
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr k.pos
    positivity
  have hbounds_k : ∀ᵐ y ∂volume.restrict (equalPartInterval n k), m ≤ f y ∧ f y ≤ M :=
    ae_restrict_of_ae_restrict_of_subset (equalPartInterval_subset_Icc n k) hf.ae_bounds
  have hlo : ∫ _ in equalPartInterval n k, m ≤ ∫ y in equalPartInterval n k, f y :=
    MeasureTheory.integral_mono_ae hc_int hf_k (hbounds_k.mono fun _ h ↦ h.1)
  have hhi : ∫ y in equalPartInterval n k, f y ≤ ∫ _ in equalPartInterval n k, M :=
    MeasureTheory.integral_mono_ae hf_k hC_int (hbounds_k.mono fun _ h ↦ h.2)
  rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hlo hhi
  rw [stepApproxCoeff_def, MeasureTheory.setAverage_eq, smul_eq_mul]
  constructor
  · calc
      m = (volume.real (equalPartInterval n k))⁻¹ * (volume.real (equalPartInterval n k) * m) := by
          field_simp [hvol_pos.ne']
      _ ≤ (volume.real (equalPartInterval n k))⁻¹ * ∫ y in equalPartInterval n k, f y :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hvol_pos.le)
  · calc
      (volume.real (equalPartInterval n k))⁻¹ * ∫ y in equalPartInterval n k, f y
        ≤ (volume.real (equalPartInterval n k))⁻¹ * (volume.real (equalPartInterval n k) * M) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hvol_pos.le)
      _ = M := by field_simp [hvol_pos.ne']

/-- For every `n ≥ 1` and `0 ≤ m`, the cell-average step function `stepApproxFn f n` belongs to
`IsHeatSource m M s`. -/
theorem isHeatSource_stepApproxFn {m M s : ℝ} (hm : 0 ≤ m) {f : ℝ → ℝ}
    (hf : IsHeatSource m M s f) {n : ℕ} (hn : 1 ≤ n) :
    IsHeatSource m M s (stepApproxFn f n) := by
  have hbounds_k : ∀ k : Fin n,
      ∀ᵐ x ∂volume.restrict (equalPartInterval n k),
        m ≤ stepApproxFn f n x ∧ stepApproxFn f n x ≤ M := fun k ↦ by
    filter_upwards [stepApproxFn_ae_eq_on_equalPartInterval f n k] with x hx
    rw [hx]
    exact stepApproxCoeff_mem_Icc hf n k
  have hbounds : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      m ≤ stepApproxFn f n x ∧ stepApproxFn f n x ≤ M := by
    rw [← iUnion_equalPartInterval hn, MeasureTheory.ae_restrict_iUnion_iff]
    exact hbounds_k
  have hint_eq : ∫ x in Set.Icc (-Real.pi) Real.pi, stepApproxFn f n x = 2 * Real.pi * s := by
    rw [← sum_integral_equalPartInterval hn (intervalIntegrable_stepApproxFn f n)]
    calc
      ∑ k : Fin n, ∫ x in equalPartInterval n k, stepApproxFn f n x
        = ∑ k : Fin n, ∫ _ in equalPartInterval n k, stepApproxCoeff f n k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact MeasureTheory.integral_congr_ae (stepApproxFn_ae_eq_on_equalPartInterval f n k)
      _ = ∑ k : Fin n, volume.real (equalPartInterval n k) * stepApproxCoeff f n k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ = ∑ k : Fin n, ∫ y in equalPartInterval n k, f y := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [stepApproxCoeff_def, ← smul_eq_mul,
            MeasureTheory.measure_smul_setAverage f (volume_equalPartInterval_ne_top n k)]
      _ = ∫ y in Set.Icc (-Real.pi) Real.pi, f y :=
          sum_integral_equalPartInterval hn hf.intervalIntegrable
      _ = 2 * Real.pi * s := hf.integral_eq hm
  exact isHeatSource_of_ae_bounds_of_nonneg hm
    (measurable_stepApproxFn f n).aestronglyMeasurable hbounds hint_eq

private lemma stepApproxFn_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hg : IntervalIntegrable g volume (-Real.pi) Real.pi) (n : ℕ) (x : ℝ) :
    stepApproxFn (f - g) n x = stepApproxFn f n x - stepApproxFn g n x := by
  simp only [stepApproxFn_def, stepApproxCoeff_def]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : ⨍ y in equalPartInterval n k, (f - g) y =
      (⨍ y in equalPartInterval n k, f y) - (⨍ y in equalPartInterval n k, g y) := by
    simp only [MeasureTheory.setAverage_eq, smul_eq_mul, Pi.sub_apply]
    rw [MeasureTheory.integral_sub (integrableOn_equalPartInterval hf n k)
      (integrableOn_equalPartInterval hg n k)]
    ring
  by_cases hx : x ∈ equalPartInterval n k
  · simp only [Set.indicator_of_mem hx, ← hcoeff]
  · simp [hx]

private lemma integral_abs_stepApproxFn_le {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-Real.pi) Real.pi) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, |stepApproxFn h n x| ≤
      ∫ x in Set.Icc (-Real.pi) Real.pi, |h x| := by
  have hint_abs_step : IntervalIntegrable (fun x ↦ |stepApproxFn h n x|)
      volume (-Real.pi) Real.pi :=
    intervalIntegrable_of_integrableOn_Icc
      (integrableOn_Icc_of_intervalIntegrable (intervalIntegrable_stepApproxFn h n)).norm
  have hint_abs_h : IntervalIntegrable (fun x ↦ |h x|) volume (-Real.pi) Real.pi :=
    intervalIntegrable_of_integrableOn_Icc (integrableOn_Icc_of_intervalIntegrable hh).norm
  rw [← sum_integral_equalPartInterval hn hint_abs_step,
    ← sum_integral_equalPartInterval hn hint_abs_h]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcongr : ∫ x in equalPartInterval n k, |stepApproxFn h n x| =
      ∫ _ in equalPartInterval n k, |stepApproxCoeff h n k| := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [stepApproxFn_ae_eq_on_equalPartInterval h n k] with x hx
    rw [hx]
  have hvol_pos : 0 < volume.real (equalPartInterval n k) := by
    rw [volume_real_equalPartInterval]
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, stepApproxCoeff_def,
    MeasureTheory.setAverage_eq, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hvol_pos.le), ← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul]
  simpa only [Real.norm_eq_abs] using
    MeasureTheory.norm_integral_le_integral_norm (fun y ↦ h y)
      (μ := volume.restrict (equalPartInterval n k))

private lemma integral_abs_stepApproxFn_sub_continuous_le {g : ℝ → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∫ x in Set.Icc (-Real.pi) Real.pi, |stepApproxFn g n x - g x| ≤ ε := by
  let ε' : ℝ := ε / (2 * Real.pi)
  have hε' : 0 < ε' := by positivity
  have huc : UniformContinuousOn g (Set.Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * Real.pi / δ)
  let N := max N0 1
  have hN_ge : 1 ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge
  refine ⟨N, hN_ge, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN_ge.trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hmesh : 2 * Real.pi / n < δ := by
    have h1 : 2 * Real.pi / δ < N := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1)
    have h1' : 2 * Real.pi < N * δ := (div_lt_iff₀ hδ).mp h1
    have h2 : 2 * Real.pi / N < δ := (div_lt_iff₀ hN_pos).mpr (by linarith)
    have hle : 2 * Real.pi / n ≤ 2 * Real.pi / N := by gcongr
    exact lt_of_le_of_lt hle h2
  have hg_ii : IntervalIntegrable g volume (-Real.pi) Real.pi := hg.intervalIntegrable _ _
  have hdiff_ii : IntervalIntegrable (fun x ↦ |stepApproxFn g n x - g x|)
      volume (-Real.pi) Real.pi :=
    intervalIntegrable_of_integrableOn_Icc
      ((integrableOn_Icc_of_intervalIntegrable (intervalIntegrable_stepApproxFn g n)).sub
        (integrableOn_Icc_of_intervalIntegrable hg_ii)).norm
  rw [← sum_integral_equalPartInterval hn1 hdiff_ii]
  have hterm : ∀ k : Fin n,
      ∫ x in equalPartInterval n k, |stepApproxFn g n x - g x| ≤
        volume.real (equalPartInterval n k) * ε' := by
    intro k
    have hcongr : ∫ x in equalPartInterval n k, |stepApproxFn g n x - g x| =
        ∫ x in equalPartInterval n k, |stepApproxCoeff g n k - g x| := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [stepApproxFn_ae_eq_on_equalPartInterval g n k] with x hx
      rw [hx]
    rw [hcongr]
    have hintL : IntegrableOn (fun x ↦ |stepApproxCoeff g n k - g x|)
        (equalPartInterval n k) volume :=
      ((integrableOn_const (hs := volume_equalPartInterval_ne_top n k)).sub
        (integrableOn_equalPartInterval hg_ii n k)).norm
    have hintR : IntegrableOn (fun _ : ℝ ↦ ε') (equalPartInterval n k) volume :=
      integrableOn_const (hs := volume_equalPartInterval_ne_top n k)
    calc
      ∫ x in equalPartInterval n k, |stepApproxCoeff g n k - g x|
        ≤ ∫ _ in equalPartInterval n k, ε' := by
          refine MeasureTheory.integral_mono_ae hintL hintR ?_
          rw [equalPartInterval_def]
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          rw [← equalPartInterval_def] at hx
          have hx_Icc : x ∈ Set.Icc (-Real.pi) Real.pi := equalPartInterval_subset_Icc n k hx
          have hsub_le : ∀ y ∈ equalPartInterval n k, |g y - g x| ≤ ε' := fun y hy ↦ by
            have hdist : dist y x < δ := by
              rw [Real.dist_eq]
              rw [equalPartInterval_def] at hx hy
              have hlen : -Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n -
                  (-Real.pi + 2 * Real.pi * (k : ℝ) / n) = 2 * Real.pi / n := by
                field_simp [hn_pos.ne']; ring
              have habs : |y - x| ≤ 2 * Real.pi / n := by
                rw [abs_le]
                exact ⟨by linarith [hy.1, hx.2, hlen], by linarith [hy.2, hx.1, hlen]⟩
              exact lt_of_le_of_lt habs hmesh
            exact (hucδ y (equalPartInterval_subset_Icc n k hy) x
              (equalPartInterval_subset_Icc n k hx) hdist).le
          have hvol_pos : 0 < volume.real (equalPartInterval n k) := by
            rw [volume_real_equalPartInterval]; positivity
          have havg_eq : ⨍ y in equalPartInterval n k, (g y - g x) =
              stepApproxCoeff g n k - g x := by
            rw [stepApproxCoeff_def, MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq,
              smul_eq_mul, smul_eq_mul,
              MeasureTheory.integral_sub (integrableOn_equalPartInterval hg_ii n k)
                (integrableOn_const (hs := volume_equalPartInterval_ne_top n k)),
              MeasureTheory.setIntegral_const, smul_eq_mul]
            field_simp [hvol_pos.ne']
          rw [← havg_eq, MeasureTheory.setAverage_eq, smul_eq_mul, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
          have hgy : IntegrableOn (fun y ↦ g y - g x) (equalPartInterval n k) volume :=
            (integrableOn_equalPartInterval hg_ii n k).sub
              (integrableOn_const (hs := volume_equalPartInterval_ne_top n k))
          calc
            (volume.real (equalPartInterval n k))⁻¹ *
                |∫ y in equalPartInterval n k, (g y - g x)|
              ≤ (volume.real (equalPartInterval n k))⁻¹ *
                  ∫ y in equalPartInterval n k, |g y - g x| := by
                refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
                simpa only [Real.norm_eq_abs] using
                  MeasureTheory.norm_integral_le_integral_norm (fun y ↦ g y - g x)
                    (μ := volume.restrict (equalPartInterval n k))
            _ ≤ (volume.real (equalPartInterval n k))⁻¹ * ∫ _ in equalPartInterval n k, ε' := by
                refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
                exact MeasureTheory.integral_mono_ae hgy.norm hintR
                  ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ hsub_le y hy)
            _ = ε' := by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hvol_pos.ne', one_mul]
      _ = volume.real (equalPartInterval n k) * ε' := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  calc
    ∑ k : Fin n, ∫ x in equalPartInterval n k, |stepApproxFn g n x - g x|
      ≤ ∑ k : Fin n, volume.real (equalPartInterval n k) * ε' :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∑ k : Fin n, (2 * Real.pi / n) * ε' :=
        Finset.sum_congr rfl fun k _ ↦ by rw [volume_real_equalPartInterval]
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [ε']
        field_simp [hn_pos.ne', Real.pi_pos.ne']

/-- `L¹` convergence of the cell-average step approximation `stepApproxFn f n` to `f` on
`[-π, π]`. -/
theorem tendsto_integral_abs_sub_stepApproxFn {m M s : ℝ} {f : ℝ → ℝ}
    (hf : IsHeatSource m M s f) :
    Filter.Tendsto (fun n ↦ ∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn f n y - f y|)
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let F : ℝ → ℝ := (Set.Icc (-Real.pi) Real.pi).indicator f
  have hF_int : Integrable F volume :=
    (integrableOn_Icc_of_intervalIntegrable hf.intervalIntegrable).integrable_indicator
      measurableSet_Icc
  obtain ⟨g, _, hgF, hg_cont, hg_int⟩ :=
    hF_int.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by positivity)
  have hg_ii : IntervalIntegrable g volume (-Real.pi) Real.pi :=
    intervalIntegrable_of_integrableOn_Icc hg_int.integrableOn
  have hfg_l1 : ∫ y in Set.Icc (-Real.pi) Real.pi, |f y - g y| ≤ ε / 4 := by
    have heq : ∫ y in Set.Icc (-Real.pi) Real.pi, |f y - g y| =
        ∫ y in Set.Icc (-Real.pi) Real.pi, ‖F y - g y‖ := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      simp [F, hy, Real.norm_eq_abs]
    rw [heq]
    exact (MeasureTheory.setIntegral_le_integral (hF_int.sub hg_int).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans hgF
  obtain ⟨N, hN1, hNg⟩ := integral_abs_stepApproxFn_sub_continuous_le hg_cont
    (show 0 < ε / 4 by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN1.trans hn
  have hfn_i := integrableOn_Icc_of_intervalIntegrable (intervalIntegrable_stepApproxFn f n)
  have hgn_i := integrableOn_Icc_of_intervalIntegrable (intervalIntegrable_stepApproxFn g n)
  have hf_i := integrableOn_Icc_of_intervalIntegrable hf.intervalIntegrable
  have hg_i := integrableOn_Icc_of_intervalIntegrable hg_ii
  have hint1 : IntegrableOn (fun y ↦ |stepApproxFn (f - g) n y|)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_Icc_of_intervalIntegrable (intervalIntegrable_stepApproxFn (f - g) n)).norm
  have hint2 : IntegrableOn (fun y ↦ |stepApproxFn g n y - g y|)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    (hgn_i.sub hg_i).norm
  have hint3 : IntegrableOn (fun y ↦ |f y - g y|) (Set.Icc (-Real.pi) Real.pi) volume :=
    (hf_i.sub hg_i).norm
  have h1 : ∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn f n y - f y| ≤
      ∫ y in Set.Icc (-Real.pi) Real.pi,
        (|stepApproxFn (f - g) n y| + |stepApproxFn g n y - g y| + |f y - g y|) := by
    refine MeasureTheory.integral_mono_ae (hfn_i.sub hf_i).norm ((hint1.add hint2).add hint3) ?_
    filter_upwards with y
    calc
      |stepApproxFn f n y - f y|
        = |(stepApproxFn f n y - stepApproxFn g n y) +
            (stepApproxFn g n y - g y) + (g y - f y)| := by ring_nf
      _ ≤ |(stepApproxFn f n y - stepApproxFn g n y) + (stepApproxFn g n y - g y)| +
            |g y - f y| := abs_add_le _ _
      _ ≤ |stepApproxFn f n y - stepApproxFn g n y| + |stepApproxFn g n y - g y| +
            |g y - f y| := by gcongr; exact abs_add_le _ _
      _ = |stepApproxFn (f - g) n y| + |stepApproxFn g n y - g y| + |f y - g y| := by
          rw [stepApproxFn_sub hf.intervalIntegrable hg_ii n y, abs_sub_comm (f y) (g y)]
  have h2 : ∫ y in Set.Icc (-Real.pi) Real.pi,
        (|stepApproxFn (f - g) n y| + |stepApproxFn g n y - g y| + |f y - g y|) =
      (∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn (f - g) n y|) +
      (∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn g n y - g y|) +
      (∫ y in Set.Icc (-Real.pi) Real.pi, |f y - g y|) := by
    have ha : ∫ y in Set.Icc (-Real.pi) Real.pi,
          (|stepApproxFn (f - g) n y| + |stepApproxFn g n y - g y| + |f y - g y|) =
        (∫ y in Set.Icc (-Real.pi) Real.pi,
          (|stepApproxFn (f - g) n y| + |stepApproxFn g n y - g y|)) +
        ∫ y in Set.Icc (-Real.pi) Real.pi, |f y - g y| :=
      MeasureTheory.integral_add (hint1.add hint2) hint3
    have hb : ∫ y in Set.Icc (-Real.pi) Real.pi,
          (|stepApproxFn (f - g) n y| + |stepApproxFn g n y - g y|) =
        (∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn (f - g) n y|) +
        ∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn g n y - g y| :=
      MeasureTheory.integral_add hint1 hint2
    rw [ha, hb]
  have h3 : ∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn (f - g) n y| ≤
      ∫ y in Set.Icc (-Real.pi) Real.pi, |f y - g y| :=
    integral_abs_stepApproxFn_le (hf.intervalIntegrable.sub hg_ii) hn1
  have h4 : ∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn g n y - g y| ≤ ε / 4 := hNg n hn
  have hnn : 0 ≤ ∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn f n y - f y| :=
    MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Uniform convergence of `robinSol α (stepApproxFn f n)` to `robinSol α f` on `[-π, π]`. -/
theorem tendstoUniformlyOn_robinSol_stepApproxFn {α m M s : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : IsHeatSource m M s f) :
    TendstoUniformlyOn (fun n ↦ robinSol α (stepApproxFn f n)) (robinSol α f)
      Filter.atTop (Set.Icc (-Real.pi) Real.pi) :=
  tendstoUniformlyOn_robinSol_of_tendsto_integral_abs_sub hα
    (Eventually.of_forall fun n ↦ intervalIntegrable_stepApproxFn f n)
    hf.intervalIntegrable (tendsto_integral_abs_sub_stepApproxFn hf)

/-- Existence of a subsequence of `stepApproxFn f` converging almost everywhere to `f` on
`[-π, π]`. -/
theorem exists_seq_tendsto_ae_stepApproxFn {m M s : ℝ} {f : ℝ → ℝ}
    (hf : IsHeatSource m M s f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        Filter.Tendsto (fun k ↦ stepApproxFn f (φ k) x) Filter.atTop (𝓝 (f x)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have hl1 : Filter.Tendsto (fun n ↦ ∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn f n y - f y|)
      Filter.atTop (𝓝 0) := tendsto_integral_abs_sub_stepApproxFn hf
  have heLp : Filter.Tendsto (fun n ↦ eLpNorm (stepApproxFn f n - f) 1 μ)
      Filter.atTop (𝓝 0) := by
    have hcongr : (fun n ↦ eLpNorm (stepApproxFn f n - f) 1 μ) =
        fun n ↦ ENNReal.ofReal (∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn f n y - f y|) := by
      ext n
      have hint : Integrable (stepApproxFn f n - f) μ :=
        (integrableOn_Icc_of_intervalIntegrable (intervalIntegrable_stepApproxFn f n)).sub
          (integrableOn_Icc_of_intervalIntegrable hf.intervalIntegrable)
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
        ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hint]
      dsimp only [μ]
      simp only [Real.norm_eq_abs, Pi.sub_apply]
    rw [hcongr]
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl1
  exact (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero
    ENNReal.one_ne_top heLp).exists_seq_tendsto_ae

/-- Repaired step-function approximation theorem: cell-average step functions lie in
`IsHeatSource m M s`, approximate `f` in `L¹` (hence along a subsequence a.e.), and yield uniform
convergence of Robin solutions on `[-π, π]`. -/
theorem lemma5_repaired {α m M s : ℝ} (hα : 0 < α) (hm : 0 ≤ m) {f : ℝ → ℝ}
    (hf : IsHeatSource m M s f) :
    (∀ n ≥ 1, ∀ k : Fin n, m ≤ stepApproxCoeff f n k ∧ stepApproxCoeff f n k ≤ M) ∧
    (∀ n ≥ 1, IsHeatSource m M s (stepApproxFn f n)) ∧
    Filter.Tendsto (fun n ↦ ∫ y in Set.Icc (-Real.pi) Real.pi, |stepApproxFn f n y - f y|)
      Filter.atTop (𝓝 0) ∧
    TendstoUniformlyOn (fun n ↦ robinSol α (stepApproxFn f n)) (robinSol α f)
      Filter.atTop (Set.Icc (-Real.pi) Real.pi) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
        Filter.Tendsto (fun k ↦ stepApproxFn f (φ k) x) Filter.atTop (𝓝 (f x)) :=
  ⟨fun n _ k ↦ stepApproxCoeff_mem_Icc hf n k,
   fun n hn ↦ isHeatSource_stepApproxFn hm hf (n := n) hn,
   tendsto_integral_abs_sub_stepApproxFn hf,
   tendstoUniformlyOn_robinSol_stepApproxFn hα hf,
   exists_seq_tendsto_ae_stepApproxFn hf⟩

/-! ### Compact step parameter set and joint continuity -/

/-- Left endpoint `t_{k-1}` of the `k`-th subinterval, with `t_{-1} = -π`. -/
noncomputable def tPrev {n : ℕ} (t : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k.1 = 0 then -Real.pi else t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩

/-- Definitional unfolding of `tPrev`. -/
theorem tPrev_def {n : ℕ} (t : Fin n → ℝ) (k : Fin n) :
    tPrev t k =
      if k.1 = 0 then -Real.pi else t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ :=
  rfl

/-- Left endpoint of the zeroth subinterval equals `-π`. -/
@[simp]
theorem tPrev_zero {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) :
    tPrev t ⟨0, hn⟩ = -Real.pi := by
  simp [tPrev_def]

/-- Left endpoint of subinterval `k + 1` equals the right endpoint `t k` of subinterval `k`. -/
@[simp]
theorem tPrev_succ {n : ℕ} (t : Fin n → ℝ) (k : ℕ) (hk : k + 1 < n) :
    tPrev t ⟨k + 1, hk⟩ = t ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [tPrev_def]

/-- Compact parameter set `K_n(m, M, s) ⊆ ℝ^n × ℝ^n` of partition endpoints `t` and step heights
`c`. -/
def StepParamSet (n : ℕ) (m M s : ℝ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | (∀ k : Fin n, tPrev p.1 k ≤ p.1 k) ∧
    (∀ hn : 0 < n, p.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = Real.pi) ∧
    (∀ k : Fin n, 0 ≤ p.2 k ∧ p.2 k ≤ M - m) ∧
    ∑ k : Fin n, p.2 k * (p.1 k - tPrev p.1 k) = 2 * Real.pi * (s - m)}

/-- Definitional unfolding of `StepParamSet`. -/
theorem stepParamSet_def (n : ℕ) (m M s : ℝ) :
    StepParamSet n m M s =
      {p | (∀ k : Fin n, tPrev p.1 k ≤ p.1 k) ∧
        (∀ hn : 0 < n, p.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = Real.pi) ∧
        (∀ k : Fin n, 0 ≤ p.2 k ∧ p.2 k ≤ M - m) ∧
        ∑ k : Fin n, p.2 k * (p.1 k - tPrev p.1 k) = 2 * Real.pi * (s - m)} := rfl

/-- Membership characterization for `StepParamSet n m M s`. -/
@[simp]
theorem mem_stepParamSet {n : ℕ} {m M s : ℝ} {p : (Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ StepParamSet n m M s ↔
      (∀ k : Fin n, tPrev p.1 k ≤ p.1 k) ∧
      (∀ hn : 0 < n, p.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = Real.pi) ∧
      (∀ k : Fin n, 0 ≤ p.2 k ∧ p.2 k ≤ M - m) ∧
      ∑ k : Fin n, p.2 k * (p.1 k - tPrev p.1 k) = 2 * Real.pi * (s - m) := Iff.rfl

/-- Piecewise-constant heat source `f_{t,c}(x) = m + ∑ k, c_k χ_{[t_{k-1}, t_k]}(x)`. -/
noncomputable def stepSource (m : ℝ) {n : ℕ} (t c : Fin n → ℝ) : ℝ → ℝ :=
  fun x ↦ m + ∑ k : Fin n, c k * (Set.Icc (tPrev t k) (t k)).indicator 1 x

/-- Definitional unfolding of `stepSource`. -/
theorem stepSource_def (m : ℝ) {n : ℕ} (t c : Fin n → ℝ) :
    stepSource m t c =
      fun x ↦ m + ∑ k : Fin n, c k * (Set.Icc (tPrev t k) (t k)).indicator 1 x := rfl

/-- Pointwise evaluation of `stepSource m t c`. -/
@[simp]
theorem stepSource_apply (m : ℝ) {n : ℕ} (t c : Fin n → ℝ) (x : ℝ) :
    stepSource m t c x = m + ∑ k : Fin n, c k * (Set.Icc (tPrev t k) (t k)).indicator 1 x := rfl

private lemma continuous_tPrev {n : ℕ} (k : Fin n) :
    Continuous (fun t : Fin n → ℝ ↦ tPrev t k) := by
  by_cases hk : k.1 = 0
  · simp only [tPrev_def, hk]
    exact continuous_const
  · simp only [tPrev_def, hk]
    exact continuous_apply _

private lemma monotone_of_stepParam {n : ℕ} {t : Fin n → ℝ}
    (ht : ∀ k : Fin n, tPrev t k ≤ t k) : Monotone t := by
  intro i j hij
  have hind : ∀ b : ℕ, ∀ hb : b < n, ∀ a ≤ b, ∀ ha : a < n, t ⟨a, ha⟩ ≤ t ⟨b, hb⟩ := by
    intro b
    induction b with
    | zero =>
      intro hb a hab ha
      obtain rfl : a = 0 := Nat.le_zero.mp hab
      exact le_rfl
    | succ b ih =>
      intro hb a hab ha
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hle : a ≤ b := Nat.le_of_lt_succ hlt
        have hb' : b < n := Nat.lt_of_succ_lt hb
        calc
          t ⟨a, ha⟩ ≤ t ⟨b, hb'⟩ := ih hb' a hle ha
          _ = tPrev t ⟨b + 1, hb⟩ := (tPrev_succ t b hb).symm
          _ ≤ t ⟨b + 1, hb⟩ := ht ⟨b + 1, hb⟩
  exact hind j.1 j.2 i.1 hij i.2

private lemma stepParam_mem_Icc {n : ℕ} {m M s : ℝ} {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ StepParamSet n m M s) (k : Fin n) :
    p.1 k ∈ Set.Icc (-Real.pi) Real.pi := by
  rw [mem_stepParamSet] at hp
  rcases hp with ⟨ht, hpi, _, _⟩
  have hn : 0 < n := k.pos
  have hmono : Monotone p.1 := monotone_of_stepParam ht
  have hlo : -Real.pi ≤ p.1 ⟨0, hn⟩ := by
    have h0 := ht ⟨0, hn⟩
    rwa [tPrev_zero hn] at h0
  have hhi : p.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = Real.pi := hpi hn
  exact ⟨hlo.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le k.1))),
    (hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt))).trans hhi.le⟩

private lemma tPrev_mem_Icc {n : ℕ} {m M s : ℝ} {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ StepParamSet n m M s) (k : Fin n) :
    tPrev p.1 k ∈ Set.Icc (-Real.pi) Real.pi := by
  by_cases hk : k.1 = 0
  · simp only [tPrev_def, hk]
    exact ⟨le_rfl, neg_pi_le_pi⟩
  · simp only [tPrev_def, hk]
    exact stepParam_mem_Icc hp _

/-- Compactness of the step-source parameter set `StepParamSet n m M s`. -/
theorem isCompact_stepParamSet (n : ℕ) (m M s : ℝ) :
    IsCompact (StepParamSet n m M s) := by
  let B : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 (M - m))
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hsub : StepParamSet n m M s ⊆ B := by
    intro p hp
    refine ⟨fun k _ ↦ stepParam_mem_Icc hp k, fun k _ ↦ ?_⟩
    exact ((mem_stepParamSet.mp hp).2.2.1 k)
  have hclosed : IsClosed (StepParamSet n m M s) := by
    have h1 : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ k : Fin n, tPrev p.1 k ≤ p.1 k} := by
      have heq : {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ k : Fin n, tPrev p.1 k ≤ p.1 k} =
          ⋂ k : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) | tPrev p.1 k ≤ p.1 k} := by
        ext p; simp
      rw [heq]
      exact isClosed_iInter fun k ↦
        isClosed_le ((continuous_tPrev k).comp continuous_fst)
          ((continuous_apply k).comp continuous_fst)
    have h2 : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) |
        ∀ hn : 0 < n, p.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = Real.pi} := by
      by_cases hn : 0 < n
      · have heq : {p : (Fin n → ℝ) × (Fin n → ℝ) |
            ∀ hn' : 0 < n, p.1 ⟨n - 1, Nat.sub_lt hn' Nat.one_pos⟩ = Real.pi} =
            {p : (Fin n → ℝ) × (Fin n → ℝ) |
              p.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = Real.pi} := by
          ext p; simp [hn]
        rw [heq]
        exact isClosed_eq ((continuous_apply _).comp continuous_fst) continuous_const
      · have heq : {p : (Fin n → ℝ) × (Fin n → ℝ) |
            ∀ hn' : 0 < n, p.1 ⟨n - 1, Nat.sub_lt hn' Nat.one_pos⟩ = Real.pi} = Set.univ := by
          ext p; simp [hn]
        rw [heq]
        exact isClosed_univ
    have h3 : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) |
        ∀ k : Fin n, 0 ≤ p.2 k ∧ p.2 k ≤ M - m} := by
      have heq : {p : (Fin n → ℝ) × (Fin n → ℝ) |
          ∀ k : Fin n, 0 ≤ p.2 k ∧ p.2 k ≤ M - m} =
          ⋂ k : Fin n, ({p : (Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ p.2 k} ∩
            {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 k ≤ M - m}) := by
        ext p; simp
      rw [heq]
      exact isClosed_iInter fun k ↦
        (isClosed_le continuous_const ((continuous_apply k).comp continuous_snd)).inter
          (isClosed_le ((continuous_apply k).comp continuous_snd) continuous_const)
    have h4 : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) |
        ∑ k : Fin n, p.2 k * (p.1 k - tPrev p.1 k) = 2 * Real.pi * (s - m)} := by
      refine isClosed_eq ?_ continuous_const
      refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
      exact ((continuous_apply k).comp continuous_snd).mul
        (((continuous_apply k).comp continuous_fst).sub ((continuous_tPrev k).comp continuous_fst))
    have heq' : StepParamSet n m M s =
        {p | ∀ k : Fin n, tPrev p.1 k ≤ p.1 k} ∩
        ({p | ∀ hn : 0 < n, p.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = Real.pi} ∩
          ({p | ∀ k : Fin n, 0 ≤ p.2 k ∧ p.2 k ≤ M - m} ∩
            {p | ∑ k : Fin n, p.2 k * (p.1 k - tPrev p.1 k) = 2 * Real.pi * (s - m)})) := by
      ext p; simp [StepParamSet]
    rw [heq']
    exact h1.inter (h2.inter (h3.inter h4))
  exact hB.of_isClosed_subset hclosed hsub

/-- Every step source parameterized by `StepParamSet n m M s` (`n ≥ 1`, `0 ≤ m`) lies in
`IsHeatSource m M s`. -/
theorem stepSource_mem_isHeatSource {n : ℕ} {m M s : ℝ} {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hn : 0 < n) (hm : 0 ≤ m) (hp : p ∈ StepParamSet n m M s) :
    IsHeatSource m M s (stepSource m p.1 p.2) := by
  rcases mem_stepParamSet.mp hp with ⟨ht, _, hc, hsum⟩
  have hmono : Monotone p.1 := monotone_of_stepParam ht
  have hmeas : Measurable (stepSource m p.1 p.2) := by
    rw [stepSource_def]
    exact measurable_const.add (Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_const.indicator measurableSet_Icc))
  let S : Set ℝ := insert (-Real.pi) (Set.range p.1)
  have hS_null : volume S = 0 := ((Set.finite_range p.1).insert (-Real.pi)).measure_zero volume
  have hae_not : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), x ∉ S := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hnot : ∀ᵐ x ∂volume, x ∉ S := ae_iff.mpr (by simpa using hS_null)
    exact hnot.mono fun x hx _ ↦ hx
  have hmM : m ≤ M := by
    have h0 := hc ⟨0, hn⟩
    linarith
  have hbounds : ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      m ≤ stepSource m p.1 p.2 x ∧ stepSource m p.1 p.2 x ≤ M := by
    filter_upwards [hae_not] with x hx
    have hnot_left : ∀ k : Fin n, x ≠ tPrev p.1 k := by
      intro k heq
      apply hx
      by_cases hk : k.1 = 0
      · simp only [tPrev_def, hk] at heq
        exact heq ▸ Set.mem_insert _ _
      · simp only [tPrev_def, hk] at heq
        exact Set.mem_insert_of_mem _ ⟨_, heq.symm⟩
    have hnot_right : ∀ k : Fin n, x ≠ p.1 k := fun k heq ↦
      hx (Set.mem_insert_of_mem _ ⟨k, heq.symm⟩)
    rw [stepSource_apply]
    by_cases hex : ∃ k : Fin n, x ∈ Set.Icc (tPrev p.1 k) (p.1 k)
    · obtain ⟨k₀, hk₀⟩ := hex
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hk₀, Pi.one_apply, mul_one]
        exact ⟨by linarith [(hc k₀).1], by linarith [(hc k₀).2]⟩
      · intro j _ hjk
        rw [Set.indicator_of_notMem]
        · exact mul_zero _
        · intro hj
          have hk₀_oo : x ∈ Set.Ioo (tPrev p.1 k₀) (p.1 k₀) :=
            ⟨lt_of_le_of_ne hk₀.1 (Ne.symm (hnot_left k₀)), lt_of_le_of_ne hk₀.2 (hnot_right k₀)⟩
          have hj_oo : x ∈ Set.Ioo (tPrev p.1 j) (p.1 j) :=
            ⟨lt_of_le_of_ne hj.1 (Ne.symm (hnot_left j)), lt_of_le_of_ne hj.2 (hnot_right j)⟩
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
          · have hle : p.1 j ≤ tPrev p.1 k₀ := by
              have hne0 : k₀.1 ≠ 0 := by omega
              simp only [tPrev_def, hne0]
              exact hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt))
            linarith [hj_oo.2, hk₀_oo.1]
          · have hle : p.1 k₀ ≤ tPrev p.1 j := by
              have hne0 : j.1 ≠ 0 := by omega
              simp only [tPrev_def, hne0]
              exact hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hgt))
            linarith [hk₀_oo.2, hj_oo.1]
      · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k₀))
    · push Not at hex
      have hzero : ∑ k : Fin n, p.2 k * (Set.Icc (tPrev p.1 k) (p.1 k)).indicator 1 x = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hex k]
      rw [hzero, add_zero]
      exact ⟨le_rfl, hmM⟩
  have hint_eq : ∫ x in Set.Icc (-Real.pi) Real.pi, stepSource m p.1 p.2 x = 2 * Real.pi * s := by
    have hconst_i : IntegrableOn (fun _ : ℝ ↦ m) (Set.Icc (-Real.pi) Real.pi) volume :=
      integrableOn_const (hs := volume_Icc_pi_ne_top)
    have hind_i : ∀ k : Fin n,
        IntegrableOn (fun x ↦ p.2 k * (Set.Icc (tPrev p.1 k) (p.1 k)).indicator 1 x)
          (Set.Icc (-Real.pi) Real.pi) volume := fun k ↦
      Integrable.const_mul
        ((integrableOn_const (hs := volume_Icc_pi_ne_top)).indicator measurableSet_Icc) _
    have hsum_i : IntegrableOn
        (fun x ↦ ∑ k : Fin n, p.2 k * (Set.Icc (tPrev p.1 k) (p.1 k)).indicator 1 x)
        (Set.Icc (-Real.pi) Real.pi) volume :=
      integrable_finsetSum Finset.univ fun k _ ↦ hind_i k
    have hvol_Icc : volume.real (Set.Icc (-Real.pi) Real.pi) = 2 * Real.pi := by
      rw [Real.volume_real_Icc, max_eq_left (by linarith [Real.pi_pos])]
      ring
    rw [stepSource_def, MeasureTheory.integral_add hconst_i hsum_i, MeasureTheory.setIntegral_const,
      smul_eq_mul, hvol_Icc,
      MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hind_i k]
    have hterm : ∀ k : Fin n,
        ∫ x in Set.Icc (-Real.pi) Real.pi,
            p.2 k * (Set.Icc (tPrev p.1 k) (p.1 k)).indicator 1 x =
          p.2 k * (p.1 k - tPrev p.1 k) := fun k ↦ by
      have hsub : Set.Icc (tPrev p.1 k) (p.1 k) ⊆ Set.Icc (-Real.pi) Real.pi :=
        Set.Icc_subset_Icc (tPrev_mem_Icc hp k).1 (stepParam_mem_Icc hp k).2
      rw [MeasureTheory.integral_const_mul]
      change p.2 k * ∫ x in Set.Icc (-Real.pi) Real.pi,
          (Set.Icc (tPrev p.1 k) (p.1 k)).indicator 1 x = _
      rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
      simp only [Pi.one_apply]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (ht k))]
    simp_rw [hterm]
    rw [hsum]
    ring
  exact isHeatSource_of_ae_bounds_of_nonneg hm hmeas.aestronglyMeasurable hbounds hint_eq

private noncomputable def robinIndicatorKernel (α x c d : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * x ^ 2 + ((c + d) / 2) * (1 - ((d - c) / 2) * robinParam α) * x +
    ((d - c) / 2) / robinParam α - (((c + d) / 2) ^ 2 + ((d - c) / 2) ^ 2) / 2 +
    (1 / 2 : ℝ) * (max (c - x) 0) ^ 2 + (1 / 2 : ℝ) * (max (x - d) 0) ^ 2

private lemma robinSol_indicator_Icc_eq_kernel {α c d x : ℝ} (hα : 0 < α)
    (hc : -Real.pi ≤ c) (hcd : c ≤ d) (hd : d ≤ Real.pi) :
    robinSol α ((Set.Icc c d).indicator 1) x = robinIndicatorKernel α x c d := by
  rw [robinSol_indicator_Icc hα hc hcd hd, robinIndicatorKernel]
  split_ifs with h1 h2
  · have hm1 : max (c - x) 0 = c - x := max_eq_left (sub_nonneg.mpr h1)
    have hm2 : max (x - d) 0 = 0 := max_eq_right (sub_nonpos.mpr (h1.trans hcd))
    rw [hm1, hm2, div_eq_mul_inv ((d - c) / 2) (robinParam α)]
    ring
  · have hcx : c ≤ x := le_of_not_ge h1
    have hm1 : max (c - x) 0 = 0 := max_eq_right (sub_nonpos.mpr hcx)
    have hm2 : max (x - d) 0 = 0 := max_eq_right (sub_nonpos.mpr h2)
    rw [hm1, hm2]
    ring
  · have hdx : d ≤ x := le_of_not_ge h2
    have hm1 : max (c - x) 0 = 0 := max_eq_right (sub_nonpos.mpr (hcd.trans hdx))
    have hm2 : max (x - d) 0 = x - d := max_eq_left (sub_nonneg.mpr hdx)
    rw [hm1, hm2, div_eq_mul_inv ((d - c) / 2) (robinParam α)]
    ring

private lemma robinSol_finset_sum {α : ℝ} {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume (-Real.pi) Real.pi) (x : ℝ) :
    robinSol α (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, robinSol α (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (fun _ : ℝ ↦ (0 : ℝ)) = (0 : ℝ) • (fun _ : ℝ ↦ (1 : ℝ)) := by ext; simp
    rw [h0, robinSol_smul, zero_mul]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_i : IntervalIntegrable (g a) volume (-Real.pi) Real.pi :=
      hg a (Finset.mem_insert_self a s)
    have hs_i : IntervalIntegrable (fun y ↦ ∑ i ∈ s, g i y) volume (-Real.pi) Real.pi :=
      intervalIntegrable_of_integrableOn_Icc (integrable_finsetSum s fun i hi ↦
        integrableOn_Icc_of_intervalIntegrable (hg i (Finset.mem_insert_of_mem hi)))
    have hadd : (fun y ↦ g a y + ∑ i ∈ s, g i y) = g a + (fun y ↦ ∑ i ∈ s, g i y) := rfl
    rw [hadd, robinSol_add α ha_i hs_i x,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-- Joint continuity of `(x, (t, c)) ↦ robinSol α (stepSource m t c) x` on
`[-π, π] × StepParamSet n m M s`. -/
theorem lemma6_continuousOn (n : ℕ) (m M s : ℝ) {α : ℝ} (hα : 0 < α) :
    ContinuousOn
      (fun q : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ robinSol α (stepSource m q.2.1 q.2.2) q.1)
      (Set.Icc (-Real.pi) Real.pi ×ˢ StepParamSet n m M s) := by
  let Φ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun q ↦
    m * (-(1 / 2 : ℝ) * q.1 ^ 2 + Real.pi / α + Real.pi ^ 2 / 2) +
      ∑ k : Fin n, q.2.2 k * robinIndicatorKernel α q.1 (tPrev q.2.1 k) (q.2.1 k)
  have hcont : Continuous Φ := by
    refine Continuous.add ?_ (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    · fun_prop
    · refine ((continuous_apply k).comp (continuous_snd.comp continuous_snd)).mul ?_
      have hx : Continuous (fun q : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ q.1) := continuous_fst
      have hc : Continuous (fun q : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ tPrev q.2.1 k) :=
        (continuous_tPrev k).comp (continuous_fst.comp continuous_snd)
      have hd : Continuous (fun q : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ q.2.1 k) :=
        (continuous_apply k).comp (continuous_fst.comp continuous_snd)
      simp only [robinIndicatorKernel]
      fun_prop
  refine hcont.continuousOn.congr fun q hq ↦ ?_
  rcases hq with ⟨hx, hp⟩
  have hm_i : IntervalIntegrable (fun _ : ℝ ↦ m) volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have hind_i : ∀ k : Fin n,
      IntervalIntegrable (fun y ↦ q.2.2 k * (Set.Icc (tPrev q.2.1 k) (q.2.1 k)).indicator 1 y)
        volume (-Real.pi) Real.pi := fun k ↦
    intervalIntegrable_of_integrableOn_Icc
      (Integrable.const_mul
        ((integrableOn_const (hs := volume_Icc_pi_ne_top)).indicator measurableSet_Icc) _)
  have hsum_i : IntervalIntegrable
      (fun y ↦ ∑ k : Fin n, q.2.2 k * (Set.Icc (tPrev q.2.1 k) (q.2.1 k)).indicator 1 y)
      volume (-Real.pi) Real.pi :=
    intervalIntegrable_of_integrableOn_Icc (integrable_finsetSum Finset.univ fun k _ ↦
      integrableOn_Icc_of_intervalIntegrable (hind_i k))
  have h1 : robinSol α (stepSource m q.2.1 q.2.2) q.1 =
      robinSol α (fun _ ↦ m) q.1 +
        robinSol α (fun y ↦ ∑ k : Fin n,
          q.2.2 k * (Set.Icc (tPrev q.2.1 k) (q.2.1 k)).indicator 1 y) q.1 := by
    rw [stepSource_def]
    exact robinSol_add α hm_i hsum_i q.1
  have hm_eq : robinSol α (fun _ ↦ m) q.1 =
      m * (-(1 / 2 : ℝ) * q.1 ^ 2 + Real.pi / α + Real.pi ^ 2 / 2) := by
    have hsm : (fun _ : ℝ ↦ m) = m • (fun _ : ℝ ↦ (1 : ℝ)) := by ext; simp
    rw [hsm, robinSol_smul, robinSol_one hα hx]
  have hsum_eq : robinSol α (fun y ↦ ∑ k : Fin n,
        q.2.2 k * (Set.Icc (tPrev q.2.1 k) (q.2.1 k)).indicator 1 y) q.1 =
      ∑ k : Fin n, q.2.2 k * robinIndicatorKernel α q.1 (tPrev q.2.1 k) (q.2.1 k) := by
    rw [robinSol_finset_sum Finset.univ _ (fun k _ ↦ hind_i k) q.1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsm : (fun y ↦ q.2.2 k * (Set.Icc (tPrev q.2.1 k) (q.2.1 k)).indicator 1 y) =
        q.2.2 k • (Set.Icc (tPrev q.2.1 k) (q.2.1 k)).indicator 1 := by ext; simp
    rw [hsm, robinSol_smul, robinSol_indicator_Icc_eq_kernel hα (tPrev_mem_Icc hp k).1
      ((mem_stepParamSet.mp hp).1 k) (stepParam_mem_Icc hp k).2]
  rw [h1, hm_eq, hsum_eq]

/-- Existence of points attaining the minimum and maximum of `(x, (t, c)) ↦ robinSol α
(stepSource m t c) x` on `E₁ × E₂` for compact nonempty `E₁ ⊆ [-π, π]` and
`E₂ ⊆ StepParamSet n m M s`. -/
theorem lemma6_exists_isMinOn_isMaxOn (n : ℕ) (m M s : ℝ) {α : ℝ} (hα : 0 < α)
    {E₁ : Set ℝ} (hE₁_cpt : IsCompact E₁) (hE₁_sub : E₁ ⊆ Set.Icc (-Real.pi) Real.pi)
    (hE₁_ne : E₁.Nonempty)
    {E₂ : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hE₂_cpt : IsCompact E₂)
    (hE₂_sub : E₂ ⊆ StepParamSet n m M s) (hE₂_ne : E₂.Nonempty) :
    (∃ pmin ∈ E₁ ×ˢ E₂,
      IsMinOn (fun q ↦ robinSol α (stepSource m q.2.1 q.2.2) q.1) (E₁ ×ˢ E₂) pmin) ∧
    (∃ pmax ∈ E₁ ×ˢ E₂,
      IsMaxOn (fun q ↦ robinSol α (stepSource m q.2.1 q.2.2) q.1) (E₁ ×ˢ E₂) pmax) :=
  ⟨(hE₁_cpt.prod hE₂_cpt).exists_isMinOn (hE₁_ne.prod hE₂_ne)
      ((lemma6_continuousOn n m M s hα).mono (Set.prod_mono hE₁_sub hE₂_sub)),
   (hE₁_cpt.prod hE₂_cpt).exists_isMaxOn (hE₁_ne.prod hE₂_ne)
      ((lemma6_continuousOn n m M s hα).mono (Set.prod_mono hE₁_sub hE₂_sub))⟩

/-- Realizing the equal-partition cell-average step approximation as a point of
`StepParamSet n m M s` whose `stepSource` agrees a.e. on `[-π, π]` with `stepApproxFn f n`. -/
theorem stepApprox_mem_stepParamSet {n : ℕ} (hn : 1 ≤ n) {m M s : ℝ} (hm : 0 ≤ m)
    {f : ℝ → ℝ} (hf : IsHeatSource m M s f) :
    let t : Fin n → ℝ := fun k ↦ -Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n
    let c : Fin n → ℝ := fun k ↦ stepApproxCoeff f n k - m
    (t, c) ∈ StepParamSet n m M s ∧
    stepSource m t c =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] stepApproxFn f n := by
  intro t c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htPrev_eq : ∀ k : Fin n, tPrev t k = -Real.pi + 2 * Real.pi * (k : ℝ) / n := by
    intro k
    by_cases hk : k.1 = 0
    · simp [tPrev_def, hk]
    · simp only [tPrev_def, hk, ↓reduceIte, t]
      have hcast : ((k.1 - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        have : k.1 - 1 + 1 = k.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
        exact_mod_cast this
      rw [hcast]
  have hmem : (t, c) ∈ StepParamSet n m M s := by
    rw [mem_stepParamSet]
    refine ⟨fun k ↦ ?_, fun _ ↦ ?_, fun k ↦ ?_, ?_⟩
    · rw [htPrev_eq k]
      simpa [t] using equalPartInterval_left_le_right n k
    · dsimp only [t]
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        have : n - 1 + 1 = n := Nat.sub_add_cancel hn
        exact_mod_cast this
      rw [hcast]
      field_simp [hn_pos.ne']
      ring
    · have hk := stepApproxCoeff_mem_Icc hf n k
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    · have hterm : ∀ k : Fin n, c k * (t k - tPrev t k) =
          (∫ y in equalPartInterval n k, f y) - m * (2 * Real.pi / n) := fun k ↦ by
        rw [htPrev_eq k]
        have hdiff : t k - (-Real.pi + 2 * Real.pi * (k : ℝ) / n) = 2 * Real.pi / n := by
          dsimp only [t]
          field_simp [hn_pos.ne']
          ring
        rw [hdiff, sub_mul]
        congr 1
        rw [← volume_real_equalPartInterval n k, stepApproxCoeff_def, mul_comm, ← smul_eq_mul,
          MeasureTheory.measure_smul_setAverage f (volume_equalPartInterval_ne_top n k)]
      simp_rw [hterm, Finset.sum_sub_distrib,
        sum_integral_equalPartInterval hn hf.intervalIntegrable,
        hf.integral_eq hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
  have hae :
      stepSource m t c =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] stepApproxFn f n := by
    rw [← iUnion_equalPartInterval hn]
    change ∀ᵐ x ∂volume.restrict (⋃ k : Fin n, equalPartInterval n k),
      stepSource m t c x = stepApproxFn f n x
    rw [MeasureTheory.ae_restrict_iUnion_iff]
    intro k
    let a : ℝ := -Real.pi + 2 * Real.pi * (k : ℝ) / n
    let b : ℝ := -Real.pi + 2 * Real.pi * ((k : ℝ) + 1) / n
    have hS_null : volume ({a, b} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    have hae_oo : ∀ᵐ x ∂volume.restrict (equalPartInterval n k), x ∈ Set.Ioo a b := by
      rw [equalPartInterval_def, ae_restrict_iff' measurableSet_Icc]
      have hnot : ∀ᵐ x ∂volume, x ∉ ({a, b} : Set ℝ) := compl_mem_ae_iff.mpr hS_null
      filter_upwards [hnot] with x hnx hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnx
      exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hnx.1), lt_of_le_of_ne hx.2 hnx.2⟩
    filter_upwards [hae_oo, stepApproxFn_ae_eq_on_equalPartInterval f n k] with x hx hfn_eq
    rw [hfn_eq, stepSource_apply, Finset.sum_eq_single k]
    · have hmem_k : x ∈ Set.Icc (tPrev t k) (t k) := by
        rw [htPrev_eq k]
        exact Ioo_subset_Icc_self hx
      rw [Set.indicator_of_mem hmem_k, Pi.one_apply, mul_one]
      dsimp only [c]
      ring
    · intro j _ hjk
      rw [Set.indicator_of_notMem]
      · exact mul_zero _
      · rw [htPrev_eq j, Set.mem_Icc, not_and_or]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · right
          have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          have hpt : t j ≤ a := by dsimp [t, a]; gcongr
          linarith [hx.1]
        · left
          have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          have hpt : b ≤ -Real.pi + 2 * Real.pi * (j : ℝ) / n := by dsimp [b]; gcongr
          linarith [hx.2]
    · intro hk_mem; exact False.elim (hk_mem (Finset.mem_univ k))
  exact ⟨hmem, hae⟩

end Papers.arxiv_2211_15991
