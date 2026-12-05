module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charly Andral, Randal Douc, Hugo Marival,
   Christian P. Robert, "The importance Markov chain", arXiv:2207.08271,
   https://arxiv.org/abs/2207.08271, DOI: https://doi.org/10.1016/j.spa.2024.104316. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08271.CentralLimit.VarianceMinimization
public import Papers.arxiv_2207_08271.GeometricErgodicity

import Mathlib.MeasureTheory.Function.Floor

/-!
# Continuum Intended-Domain Witness and Errata Counterexamples for the Importance Markov Chain

Joint intended-domain non-vacuity witness on `ℝ` and compiling 4-point errata counterexamples on
`Bool` for Charly Andral, Randal Douc, Hugo Marival, and Christian P. Robert,
*The Importance Markov Chain* (`arxiv2_main.tex`):
1. **Joint intended-domain continuum witness on `ℝ`** (`exists_joint_imc_continuous_real`):
   Lebesgue absolutely continuous model on `ℝ` (`π₀ = uniformMeasure 0 1`, `π ≪ volume`,
   `π₀ ≪ volume`, `π ≠ π₀`, continuous `h`, `R₀ = imcOptRepKernel p hp_meas`, active drift inside
   and outside `imcAcceptSet R₀ (3 / 4)`) jointly satisfying invariance, target marginal recovery,
   uniqueness, universal SLLN, CLT with strictly positive variance, variance minimization, and
   geometric ergodicity.
2. **Compiling 4-point errata counterexamples on `Bool`**: refuting the unnormalized SLLN without
   unbiasedness, the uncentered second-moment Poisson condition, unconditional strict variance
   positivity, the swapped optimal remaining-replica formula, and the unnormalized small-set lift.

## Main declarations

* `Papers.«arxiv-2207.08271».exists_joint_imc_continuous_real`.
* `Papers.«arxiv-2207.08271».erratum_slln_without_unbiased_bool`,
  `Papers.«arxiv-2207.08271».erratum_clt_uncentered_moment_bool`,
  `Papers.«arxiv-2207.08271».erratum_clt_strict_pos_var_bool`,
  `Papers.«arxiv-2207.08271».erratum_remRepKernel_imcOptRepKernel_swapped_bool`,
  `Papers.«arxiv-2207.08271».erratum_smallset_unnormalized_bool`.

## Source correspondence

* `arxiv2_main.tex`:
  * `\label{prop:invariance:imc}`, `\label{prop:uniqueness}`, `\label{thm: SLLN of P}`,
    `\label{thm:CLT}`, `\label{lem:var:min:int:RV}`, `\label{thm:ergo}`:
    `exists_joint_imc_continuous_real`.
  * `\label{thm: SLLN of P}` (line 679): `erratum_slln_without_unbiased_bool`.
  * `\label{hyp:CLT}` (line 730): `erratum_clt_uncentered_moment_bool`.
  * `\label{thm:CLT}` (line 744): `erratum_clt_strict_pos_var_bool`.
  * `\label{eq:optimal:tildeR}` (line 811): `erratum_remRepKernel_imcOptRepKernel_swapped_bool`.
  * `\label{lem:smallset}` (lines 838–848): `erratum_smallset_unnormalized_bool`.

## Formalization notes

1. Line 679 (`\label{thm: SLLN of P}`): omits `\label{hyp:unbiased}`, allowing `\bar\pi` to have
   total mass `2 ≠ 1` and refuting Cesàro convergence (`erratum_slln_without_unbiased_bool`).
2. Line 730 (`\label{hyp:CLT}`): states uncentered `∫ n^2 h(x)^2 d\tilde\pi d\tilde R < ∞` while
   centered `∫ n^2 h_0(x)^2 d\tilde\pi d\tilde R = ⊤` (`erratum_clt_uncentered_moment_bool`).
3. Line 744 (`\label{thm:CLT}`): claims `\sigma^2(h) > 0` unconditionally, failing for constant
   `h = 0` (`erratum_clt_strict_pos_var_bool`).
4. Line 811 (`\label{eq:optimal:tildeR}`): swaps the Dirac weights in `R_{\mathrm{opt}}(x, \cdot)`
   when `ϱ(x) ≥ 1` (`erratum_remRepKernel_imcOptRepKernel_swapped_bool`).
5. Lines 838–848 (`\label{lem:smallset}`): leaves `\tilde\nu` unnormalized (`\tilde\nu(X × ℕ) ≠ 1`)
   and no probability measure minorizes `P` at unscaled `ε` (`erratum_smallset_unnormalized_bool`).
-/

public section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

private lemma invariant_and_slln_const {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : (Kernel.const X μ).Invariant μ ∧
      (∀ ν : Measure X, SFinite ν → (Kernel.const X μ).Invariant ν → ∃ c : ℝ≥0∞, ν = c • μ) ∧
      (Kernel.const X μ).HasUniversalSLLN μ := by
  have hinv : (Kernel.const X μ).Invariant μ := by
    ext s hs; rw [Measure.bind_apply hs (Kernel.const X μ).aemeasurable]
    simp only [Kernel.const_apply, lintegral_const, measure_univ, mul_one]
  have huniq : ∀ ν : Measure X, SFinite ν → (Kernel.const X μ).Invariant ν →
      ∃ c : ℝ≥0∞, ν = c • μ := fun ν _ hν ↦ ⟨ν Set.univ, by
    ext s hs; conv_lhs => rw [← hν.def]
    rw [Measure.bind_apply hs (Kernel.const X μ).aemeasurable]
    simp only [Kernel.const_apply, lintegral_const, smul_apply, smul_eq_mul, mul_comm]⟩
  exact ⟨hinv, huniq, hinv.hasUniversalSLLN_iff_hasConstBoundedHarmonic.mpr
    (Kernel.hasConstBoundedHarmonic_iff.mpr fun f hf ↦
      ⟨∫ y, f y ∂μ, fun x ↦ by simpa using (hf.integral_eq x).symm⟩)⟩

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (1 / 2) * f false + (1 / 2) * f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [measureReal_def, uniformBoolMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]; ring

private lemma imcWeight_uniformBoolMeasure_self (b : Bool) :
    imcWeight uniformBoolMeasure uniformBoolMeasure 1 b = 1 := by
  have hpt : uniformBoolMeasure.rnDeriv uniformBoolMeasure b = 1 := by
    by_contra hne
    have h0 := measure_mono_null (singleton_subset_iff.mpr hne)
      (ae_iff.mp uniformBoolMeasure.rnDeriv_self)
    rw [uniformBoolMeasure_singleton] at h0; exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h0
  rw [imcWeight_one, hpt, ENNReal.toReal_one]

/-! ### 1. Joint Intended-Domain Continuum Witness on `ℝ` -/

section ContinuumWitness

private noncomputable def realInstMeasure : Measure ℝ := uniformMeasure 0 1
private instance : IsProbabilityMeasure realInstMeasure := by rw [realInstMeasure]; infer_instance
private noncomputable def realTargetDensity (x : ℝ) : ℝ := if x ≤ 1 / 2 then 1 / 2 else 3 / 2
private lemma measurable_realTargetDensity : Measurable realTargetDensity :=
  measurable_const.ite measurableSet_Iic measurable_const
private lemma realTargetDensity_bounds (x : ℝ) :
    0 < realTargetDensity x ∧ realTargetDensity x ≤ 3 / 2 := by
  dsimp only [realTargetDensity]; split_ifs <;> constructor <;> norm_num
private noncomputable def realTargetMeasure : Measure ℝ :=
  realInstMeasure.withDensity (fun x ↦ ENNReal.ofReal (realTargetDensity x))
private noncomputable def realInstKernel : Kernel ℝ ℝ := Kernel.const ℝ realInstMeasure
private instance : IsMarkovKernel realInstKernel := by rw [realInstKernel]; infer_instance
private noncomputable def realObs (x : ℝ) : ℝ := max 0 (min 1 x)
private noncomputable def realPoissonSol (x : ℝ) : ℝ :=
  imcWeight realTargetMeasure realInstMeasure 1 x * imcCenteredObs realTargetMeasure realObs x
private noncomputable def realLyapunov (x : ℝ) : ℝ := if x ≤ 1 / 2 then 3 else 1

private lemma realInstMeasure_half_splits :
    realInstMeasure (Set.Iic (1 / 2)) = ENNReal.ofReal (1 / 2) ∧
      realInstMeasure (Set.Ioi (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  have h1 : Set.Iic (1 / 2 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 (1 / 2) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨a, b, _⟩ ↦ ⟨b, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a, b.trans (by norm_num)⟩⟩
  have h2 : Set.Ioi (1 / 2 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc (1 / 2) 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun ⟨a, _, c⟩ ↦ ⟨a, c⟩, fun ⟨a, b⟩ ↦ ⟨a, by linarith, b⟩⟩
  exact ⟨by rw [realInstMeasure, uniformMeasure_apply, h1, Real.volume_Ioc]; norm_num,
    by rw [realInstMeasure, uniformMeasure_apply, h2, Real.volume_Ioc]; norm_num⟩

private lemma lintegral_ite_half_realInstMeasure (a b : ℝ≥0∞) :
    ∫⁻ x, (if x ≤ 1 / 2 then a else b) ∂realInstMeasure =
      a * ENNReal.ofReal (1 / 2) + b * ENNReal.ofReal (1 / 2) := by
  have hsplit : (fun x : ℝ ↦ if x ≤ 1 / 2 then a else b) =
      fun x ↦ (Set.Iic (1 / 2)).indicator (fun _ ↦ a) x +
        (Set.Ioi (1 / 2)).indicator (fun _ ↦ b) x := funext fun x ↦ by
    by_cases hx : x ≤ 1 / 2
    · rw [ite_eq_left hx, indicator_of_mem hx, indicator_of_notMem (not_lt.mpr hx), add_zero]
    · rw [ite_eq_right hx, indicator_of_notMem hx, indicator_of_mem (lt_of_not_ge hx), zero_add]
  rw [hsplit, lintegral_add_left (measurable_const.indicator measurableSet_Iic),
    lintegral_indicator measurableSet_Iic, lintegral_indicator measurableSet_Ioi,
    setLIntegral_const, setLIntegral_const, realInstMeasure_half_splits.1,
    realInstMeasure_half_splits.2]

private instance isProbabilityMeasure_realTargetMeasure :
    IsProbabilityMeasure realTargetMeasure := ⟨by
  rw [realTargetMeasure, withDensity_apply _ .univ, Measure.restrict_univ]
  have hfn : (fun x : ℝ ↦ ENNReal.ofReal (realTargetDensity x)) =
      fun x ↦ if x ≤ 1 / 2 then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (3 / 2) :=
    funext fun x ↦ by dsimp only [realTargetDensity]; split_ifs <;> rfl
  rw [hfn, lintegral_ite_half_realInstMeasure, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private lemma realTargetMeasure_ne_realInstMeasure : realTargetMeasure ≠ realInstMeasure := by
  intro heq
  have hval := congrArg (fun μ : Measure ℝ ↦ (μ (Set.Iic (1 / 2))).toReal) heq
  have hc : ∫⁻ x in Set.Iic (1 / 2), ENNReal.ofReal (realTargetDensity x) ∂realInstMeasure =
      ∫⁻ _ in Set.Iic (1 / 2), ENNReal.ofReal (1 / 2) ∂realInstMeasure :=
    setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
      dsimp only [realTargetDensity]; rw [ite_eq_left (mem_Iic.mp hx)]
  have hlhs : realTargetMeasure (Set.Iic (1 / 2)) = ENNReal.ofReal (1 / 4) := by
    rw [realTargetMeasure, withDensity_apply _ measurableSet_Iic, hc, setLIntegral_const,
      realInstMeasure_half_splits.1, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hlhs, realInstMeasure_half_splits.1, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)] at hval
  norm_num at hval

private lemma realAcceptSet_three_fourths :
    imcAcceptSet (imcOptRepKernel realTargetDensity measurable_realTargetDensity) (3 / 4) =
      Set.Ioi (1 / 2) := by
  ext x
  rw [mem_imcAcceptSet_iff, repAcceptProb_imcOptRepKernel measurable_realTargetDensity
    (realTargetDensity_bounds x).1.le]
  dsimp only [realTargetDensity]
  by_cases hx : x ≤ 1 / 2
  · rw [ite_eq_left hx, mem_Ioi]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (not_lt.mpr hx)⟩
  · rw [ite_eq_right hx, mem_Ioi]; exact ⟨fun _ ↦ lt_of_not_ge hx, fun _ ↦ by norm_num⟩

private lemma hasImcSmallSets_and_drift_real :
    let R₀ := imcOptRepKernel realTargetDensity measurable_realTargetDensity
    0 < realInstMeasure (imcAcceptSet R₀ (3 / 4)) ∧
      0 < realInstMeasure (imcAcceptSet R₀ (3 / 4))ᶜ ∧
      HasImcSmallSets realInstKernel R₀ ∧
      HasImcDrift realInstKernel R₀ (3 / 4) (2 / 3) realLyapunov := by
  intro R₀
  have hpos_in : 0 < realInstMeasure (imcAcceptSet R₀ (3 / 4)) := by
    rw [realAcceptSet_three_fourths, realInstMeasure_half_splits.2]; simp
  have hpos_out : 0 < realInstMeasure (imcAcceptSet R₀ (3 / 4))ᶜ := by
    rw [realAcceptSet_three_fourths, compl_Ioi, realInstMeasure_half_splits.1]; simp
  have hR1_pos : ∀ x : ℝ, 0 < R₀ x {1} := fun x ↦ by
    dsimp only [R₀]; rw [imcOptRepKernel_apply, shiftedBernoulliNatMeasure_singleton]
    by_cases hx : x ≤ 1 / 2
    · have hfl_n : ⌊(1 / 2 : ℝ)⌋₊ = 0 := by norm_num
      have hfl_z : ⌊(1 / 2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
      rw [show realTargetDensity x = 1 / 2 from ite_eq_left hx, hfl_n, Int.fract, hfl_z]; simp
    · have hfl_n : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
      have hfl_z : ⌊(3 / 2 : ℝ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
      rw [show realTargetDensity x = 3 / 2 from ite_eq_right hx, hfl_n, Int.fract, hfl_z]; norm_num
  have hsml : HasImcSmallSets realInstKernel R₀ := by
    rw [hasImcSmallSets_iff]; intro η hη
    refine ⟨realInstMeasure, 1, zero_lt_one, isSmallSetDoeblinMinorized_iff.mpr
      ⟨zero_le_one, inferInstance, fun _ _ s _ ↦ by simp [realInstKernel]⟩, ?_⟩
    have hsub : Set.Ioi (1 / 2 : ℝ) ⊆ imcAcceptSet R₀ η ∩ {x : ℝ | 0 < R₀ x {1}} := fun x hx ↦ ⟨by
      rw [mem_imcAcceptSet_iff]; dsimp only [R₀]
      rw [repAcceptProb_imcOptRepKernel measurable_realTargetDensity
        (realTargetDensity_bounds x).1.le,
        show realTargetDensity x = 3 / 2 from ite_eq_right (not_le_of_gt hx),
        min_eq_right (by norm_num)]
      exact hη.2.le, hR1_pos x⟩
    exact (by rw [realInstMeasure_half_splits.2]; simp :
      0 < realInstMeasure (Set.Ioi (1 / 2))).trans_le (measure_mono hsub)
  have hQV : ∀ x : ℝ, ∫⁻ y, ENNReal.ofReal (realLyapunov y) ∂(realInstKernel x) =
      ENNReal.ofReal 2 := fun x ↦ by
    dsimp only [realInstKernel]; rw [Kernel.const_apply]
    have hfn : (fun y : ℝ ↦ ENNReal.ofReal (realLyapunov y)) =
        fun y ↦ if y ≤ 1 / 2 then ENNReal.ofReal 3 else ENNReal.ofReal 1 :=
      funext fun y ↦ by dsimp only [realLyapunov]; split_ifs <;> rfl
    rw [hfn, lintegral_ite_half_realInstMeasure, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hpos_in, hpos_out, hsml, hasImcDrift_iff.mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      measurable_const.ite measurableSet_Iic measurable_const,
      fun x ↦ by dsimp only [realLyapunov]; split_ifs <;> norm_num,
      fun x hx ↦ ?_, 1, fun x hx ↦ ?_, 2, fun x hx ↦ ?_⟩⟩
  · rw [realAcceptSet_three_fourths, mem_Ioi, not_lt] at hx
    rw [hQV x, show realLyapunov x = 3 from ite_eq_left hx]; norm_num
  · rw [realAcceptSet_three_fourths, mem_Ioi] at hx
    rw [show realLyapunov x = 1 from ite_eq_right (not_le_of_gt hx)]
  · rw [realAcceptSet_three_fourths, mem_Ioi] at hx
    rw [hQV x, show realLyapunov x = 1 from ite_eq_right (not_le_of_gt hx)]; norm_num

private lemma pos_integral_of_lower_on_Ioc {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g realInstMeasure) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hlo : ∀ x ∈ Set.Ioc a b, 1 / 64 ≤ g x) : 0 < ∫ x, g x ∂realInstMeasure := by
  let S : Set ℝ := Set.Ioc a b
  have hinter : S ∩ Set.Ioc 0 1 = S :=
    inter_eq_left.mpr fun x hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  have hS_pos : 0 < realInstMeasure.real S := by
    rw [measureReal_def, realInstMeasure, uniformMeasure_apply, hinter, Real.volume_Ioc]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]; exact sub_pos.mpr hab
  have hle : ∀ x : ℝ, S.indicator (fun _ ↦ (1 / 64 : ℝ)) x ≤ g x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hlo x hx
    · rw [indicator_of_notMem hx]; exact hg_nn x
  have hpos_ind : 0 < ∫ x, S.indicator (fun _ ↦ (1 / 64 : ℝ)) x ∂realInstMeasure := by
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]; positivity
  exact hpos_ind.trans_le (integral_mono ((integrable_const _).indicator measurableSet_Ioc)
    hg_int hle)

private lemma continuous_and_poisson_real :
    let R₀ := imcOptRepKernel realTargetDensity measurable_realTargetDensity
    (realTargetDensity =ᵐ[realInstMeasure] imcWeight realTargetMeasure realInstMeasure 1) ∧
      Continuous realObs ∧
      HasImcPoissonHypothesis realInstKernel R₀ realTargetMeasure realInstMeasure
        realObs realPoissonSol ∧
      0 < imcAsympVar realTargetMeasure realInstMeasure R₀ 1 realObs realPoissonSol := by
  intro R₀
  have hp_ae : realTargetDensity =ᵐ[realInstMeasure]
      imcWeight realTargetMeasure realInstMeasure 1 := by
    have hrn := realInstMeasure.rnDeriv_withDensity
      (f := fun x ↦ ENNReal.ofReal (realTargetDensity x))
      (ENNReal.measurable_ofReal.comp measurable_realTargetDensity)
    filter_upwards [hrn] with x hx
    rw [imcWeight_one]
    change realTargetDensity x =
      ((realInstMeasure.withDensity
        (fun x ↦ ENNReal.ofReal (realTargetDensity x))).rnDeriv realInstMeasure x).toReal
    rw [hx, ENNReal.toReal_ofReal (realTargetDensity_bounds x).1.le]
  have hh_cont : Continuous realObs := continuous_const.max (continuous_const.min continuous_id)
  have hh_meas : Measurable realObs := hh_cont.measurable
  have hh_bdd : ∀ x : ℝ, 0 ≤ realObs x ∧ realObs x ≤ 1 := fun x ↦
    ⟨le_max_left 0 (min 1 x), max_le zero_le_one (min_le_left 1 x)⟩
  have hh_int : Integrable realObs realTargetMeasure :=
    (integrable_const (1 : ℝ)).mono' hh_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_bdd x).1]; exact (hh_bdd x).2)
  have hh₀_abs : ∀ x : ℝ, |imcCenteredObs realTargetMeasure realObs x| ≤ 1 := fun x ↦ by
    have hc0 : 0 ≤ ∫ y, realObs y ∂realTargetMeasure := integral_nonneg fun y ↦ (hh_bdd y).1
    have hc1 : ∫ y, realObs y ∂realTargetMeasure ≤ 1 :=
      (integral_mono hh_int (integrable_const 1) fun y ↦ (hh_bdd y).2).trans_eq (by simp)
    rw [imcCenteredObs_apply, abs_le]
    exact ⟨by linarith [(hh_bdd x).1], by linarith [(hh_bdd x).2]⟩
  have hH_meas : Measurable realPoissonSol :=
    (measurable_imcWeight realTargetMeasure realInstMeasure 1).mul
      (measurable_imcCenteredObs realTargetMeasure hh_meas)
  have hH_lp : MemLp realPoissonSol 2 realInstMeasure :=
    (MemLp.of_bound (f := fun x ↦ realTargetDensity x * imcCenteredObs realTargetMeasure realObs x)
      ((measurable_realTargetDensity.mul
        (measurable_imcCenteredObs realTargetMeasure hh_meas)).aestronglyMeasurable) (3 / 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (realTargetDensity_bounds x).1]
        nlinarith [(realTargetDensity_bounds x).2, hh₀_abs x,
          abs_nonneg (imcCenteredObs realTargetMeasure realObs x)])).ae_eq
      (hp_ae.mono fun x hx ↦ by dsimp only [realPoissonSol]; rw [hx])
  have hH_mean0 : ∫ y, realPoissonSol y ∂realInstMeasure = 0 :=
    integral_imcWeight_mul_imcCenteredObs (π := realTargetMeasure)
      (withDensity_absolutelyContinuous realInstMeasure _) 1 hh_int
  have hpoiss_eq : ∀ x : ℝ, realPoissonSol x - ∫ y, realPoissonSol y ∂(realInstKernel x) =
      imcWeight realTargetMeasure realInstMeasure 1 x *
        imcCenteredObs realTargetMeasure realObs x := fun x ↦ by
    dsimp only [realInstKernel]; rw [Kernel.const_apply, hH_mean0, sub_zero]; rfl
  have hmom2 : ∫⁻ q : ℝ × ℕ,
      ENNReal.ofReal ((q.2 : ℝ) ^ 2 * (imcCenteredObs realTargetMeasure realObs q.1) ^ 2)
        ∂(imcInstAugMeasure realInstMeasure R₀) < ⊤ := by
    have hm_int : Measurable fun q : ℝ × ℕ ↦
        ENNReal.ofReal ((q.2 : ℝ) ^ 2 * (imcCenteredObs realTargetMeasure realObs q.1) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_of_countable fun n : ℕ ↦ (n : ℝ)).comp measurable_snd).pow_const 2).mul
          (((measurable_imcCenteredObs realTargetMeasure hh_meas).comp
            measurable_fst).pow_const 2))
    rw [imcInstAugMeasure_def, Measure.lintegral_compProd hm_int]
    have hfl_32 : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    refine (lintegral_mono fun x ↦ ?_).trans_lt (by simp :
      ∫⁻ _ : ℝ, ENNReal.ofReal 4 ∂realInstMeasure < ⊤)
    have hh₀_sq : (imcCenteredObs realTargetMeasure realObs x) ^ 2 ≤ 1 := by
      nlinarith [hh₀_abs x, abs_le.mp (hh₀_abs x)]
    have hfl_le : ⌊realTargetDensity x⌋₊ ≤ 1 :=
      (Nat.floor_mono (realTargetDensity_bounds x).2).trans_eq hfl_32
    have hbd : ∀ m : ℕ, m ≤ 2 → ENNReal.ofReal
        ((m : ℝ) ^ 2 * (imcCenteredObs realTargetMeasure realObs x) ^ 2) ≤ ENNReal.ofReal 4 :=
      fun m hm ↦ ENNReal.ofReal_le_ofReal <| by
        have : (m : ℝ) ≤ 2 := by exact_mod_cast hm
        nlinarith [Nat.cast_nonneg (α := ℝ) m,
          sq_nonneg (imcCenteredObs realTargetMeasure realObs x)]
    dsimp only [R₀]; rw [imcOptRepKernel_apply, lintegral_shiftedBernoulliNatMeasure]
    exact (add_le_add (mul_le_mul_right (hbd _ (hfl_le.trans (by omega))) _)
      (mul_le_mul_right (hbd _ (Nat.add_le_add_right hfl_le 1)) _)).trans_eq <| by
        rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr (Int.fract_lt_one _).le)
          (Int.fract_nonneg _), sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have hpoiss : HasImcPoissonHypothesis realInstKernel R₀ realTargetMeasure realInstMeasure
      realObs realPoissonSol := hasImcPoissonHypothesis_iff.mpr
    ⟨hh_meas, hh_int, hH_meas, hH_lp, fun _ ↦ hH_lp.integrable one_le_two, hpoiss_eq, hmom2⟩
  have hvar_pos : 0 < imcAsympVar realTargetMeasure realInstMeasure R₀ 1 realObs
      realPoissonSol := by
    obtain ⟨hQ_inv, -⟩ := invariant_and_slln_const realInstMeasure
    rw [imcAsympVar_pos_iff hQ_inv R₀ zero_lt_one hH_meas hH_lp (ae_of_all _ hpoiss_eq)]
    refine Or.inr ?_; dsimp only [R₀]; rw [imcRepVarFunctional_imcOptRepKernel, imcFractRepVar_def]
    have hfr : ∀ x : ℝ, Int.fract (realTargetDensity x) *
        (1 - Int.fract (realTargetDensity x)) = 1 / 4 := fun x ↦ by
      dsimp only [realTargetDensity]; split_ifs
      · rw [Int.fract, show ⌊(1 / 2 : ℝ)⌋ = 0 by rw [Int.floor_eq_iff]; norm_num]; norm_num
      · rw [Int.fract, show ⌊(3 / 2 : ℝ)⌋ = 1 by rw [Int.floor_eq_iff]; norm_num]; norm_num
    simp_rw [hfr]
    have hint_sq : Integrable
        (fun x ↦ imcCenteredObs realTargetMeasure realObs x ^ 2 * (1 / 4)) realInstMeasure :=
      (integrable_const (1 : ℝ)).mono' (((measurable_imcCenteredObs realTargetMeasure
        hh_meas).pow_const 2).mul measurable_const).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by norm_num))]
          nlinarith [hh₀_abs x, abs_le.mp (hh₀_abs x)])
    let c : ℝ := ∫ y, realObs y ∂realTargetMeasure
    rcases le_or_gt c (1 / 2) with hc | hc
    · exact pos_integral_of_lower_on_Ioc (fun _ ↦ mul_nonneg (sq_nonneg _) (by norm_num))
        hint_sq (a := 3 / 4) (b := 1) (by norm_num) le_rfl (by norm_num) fun x hx ↦ by
          rw [imcCenteredObs_apply, show realObs x = x by
            dsimp [realObs]; rw [min_eq_right hx.2, max_eq_right (by linarith [hx.1])]]
          have : 1 / 4 ≤ x - c := by linarith [hx.1]
          nlinarith
    · exact pos_integral_of_lower_on_Ioc (fun _ ↦ mul_nonneg (sq_nonneg _) (by norm_num))
        hint_sq (a := 0) (b := 1 / 4) le_rfl (by norm_num) (by norm_num) fun x hx ↦ by
          rw [imcCenteredObs_apply, show realObs x = x by
            dsimp [realObs]; rw [min_eq_right (by linarith [hx.2]), max_eq_right hx.1.le]]
          have : 1 / 4 ≤ c - x := by linarith [hx.2]
          nlinarith
  exact ⟨hp_ae, hh_cont, hpoiss, hvar_pos⟩

private lemma integrable_var_and_ae_memLp_of_poisson {X : Type*} [MeasurableSpace X]
    {Q : Kernel X X} {R' : Kernel X ℕ} {π π₀ : Measure X} [IsProbabilityMeasure π₀]
    {ϱ : X → ℝ} (hunb : IsUnbiasedRepKernel R' ϱ) {h H : X → ℝ}
    (hpoiss : HasImcPoissonHypothesis Q R' π π₀ h H) :
    Integrable (fun x ↦ imcCenteredObs π h x ^ 2 *
        variance (fun n : ℕ ↦ (n : ℝ)) (R' x)) π₀ ∧
      (∀ᵐ x ∂π₀, imcCenteredObs π h x ≠ 0 → MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (R' x)) := by
  obtain ⟨_, hϱ_nn, hR'_lin⟩ := isUnbiasedRepKernel_iff.mp hunb
  have : IsMarkovKernel R' := hunb.isMarkovKernel
  obtain ⟨hh_m, _, _, _, _, _, hfin⟩ := hasImcPoissonHypothesis_iff.mp hpoiss
  have hh₀_m : Measurable (imcCenteredObs π h) := measurable_imcCenteredObs π hh_m
  have hm_n : Measurable fun n : ℕ ↦ (n : ℝ) := measurable_of_countable _
  have hm_f : Measurable fun q : X × ℕ ↦ ((q.2 : ℝ) * imcCenteredObs π h q.1) ^ 2 :=
    ((hm_n.comp measurable_snd).mul (hh₀_m.comp measurable_fst)).pow_const 2
  have hint_sq : Integrable (fun q : X × ℕ ↦ ((q.2 : ℝ) * imcCenteredObs π h q.1) ^ 2)
      (π₀.compProd R') := by
    rw [← imcInstAugMeasure_def]
    exact ⟨hm_f.aestronglyMeasurable, (lintegral_congr fun q ↦ by
      rw [Real.eNorm_of_nonneg (sq_nonneg _), mul_pow]).trans_lt hfin⟩
  obtain ⟨hae_R, hint_dom⟩ := (Measure.integrable_compProd_iff hm_f.aestronglyMeasurable).mp hint_sq
  have hae_lp : ∀ᵐ x ∂π₀, imcCenteredObs π h x ≠ 0 → MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (R' x) :=
    hae_R.mono fun x hx hne ↦ (memLp_two_iff_integrable_sq hm_n.aestronglyMeasurable).mpr <|
      (hx.const_mul (imcCenteredObs π h x ^ 2)⁻¹).congr
        (ae_of_all _ fun n ↦ by dsimp only; field_simp [hne])
  have hmean : ∀ x : X, ∫ n : ℕ, (n : ℝ) ∂(R' x) = ϱ x := fun x ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ Nat.cast_nonneg) hm_n.aestronglyMeasurable,
      show (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)) = fun n : ℕ ↦ (n : ℝ≥0∞) from
        funext ENNReal.ofReal_natCast,
      hR'_lin x, ENNReal.toReal_ofReal (hϱ_nn x)]
  have hm_var : Measurable fun x : X ↦ variance (fun n : ℕ ↦ (n : ℝ)) (R' x) := by
    rw [show (fun x ↦ variance (fun n : ℕ ↦ (n : ℝ)) (R' x)) =
      fun x ↦ (∫⁻ n, ‖(n : ℝ) - ϱ x‖ₑ ^ 2 ∂(R' x)).toReal from
      funext fun x ↦ by rw [variance, evariance, hmean x]]
    exact (((((hm_n.comp measurable_snd).sub
      (hunb.measurable_weight.comp measurable_fst)).eNorm).pow_const
      2).lintegral_kernel_prod_right').ennreal_toReal
  refine ⟨Integrable.mono' hint_dom ((hh₀_m.pow_const 2).mul hm_var).aestronglyMeasurable
    (hae_lp.mono fun x hx_lp ↦ ?_), hae_lp⟩
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (variance_nonneg _ _))]
  by_cases h0 : imcCenteredObs π h x = 0
  · rw [h0, zero_pow two_ne_zero, zero_mul]; exact integral_nonneg fun _ ↦ norm_nonneg _
  · have hveq := variance_eq_sub (hx_lp h0)
    change variance (fun n : ℕ ↦ (n : ℝ)) (R' x) =
      (∫ n, (n : ℝ) ^ 2 ∂(R' x)) - (∫ n, (n : ℝ) ∂(R' x)) ^ 2 at hveq
    have hrhs : (∫ n, ‖((n : ℝ) * imcCenteredObs π h x) ^ 2‖ ∂(R' x)) =
        imcCenteredObs π h x ^ 2 * ∫ n, (n : ℝ) ^ 2 ∂(R' x) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]; ring
    rw [hrhs]; nlinarith [sq_nonneg (∫ n : ℕ, (n : ℝ) ∂(R' x)), sq_nonneg (imcCenteredObs π h x)]

/-- **Joint intended-domain continuum witness on `ℝ`**: there exists a concrete continuous model on
`ℝ` (`π₀ ≪ volume`, `π ≪ volume`, `π ≪ π₀`, `π ≠ π₀`, continuous observable `h`, optimal replica
kernel `R₀ = imcOptRepKernel p hp_meas`, and piecewise-constant Lyapunov function `V` with both
`imcAcceptSet R₀ (3 / 4)` and `(imcAcceptSet R₀ (3 / 4))ᶜ` having positive `π₀`-measure) jointly
satisfying all hypotheses and conclusions of invariance, target marginal recovery, invariant-measure
uniqueness, universal SLLN, central limit theorem with strictly positive asymptotic variance,
asymptotic variance minimization, and geometric total-variation ergodicity. -/
theorem exists_joint_imc_continuous_real :
    ∃ (π π₀ : Measure ℝ) (_ : IsProbabilityMeasure π) (_ : IsProbabilityMeasure π₀)
      (Q : Kernel ℝ ℝ) (_ : IsMarkovKernel Q) (p : ℝ → ℝ) (hp_meas : Measurable p) (h H V : ℝ → ℝ),
      let R₀ : Kernel ℝ ℕ := imcOptRepKernel p hp_meas
      π₀ ≪ volume ∧ π ≪ volume ∧ π ≪ π₀ ∧ π ≠ π₀ ∧ Q.Invariant π₀ ∧
      (∀ μ : Measure ℝ, SFinite μ → Q.Invariant μ → ∃ c : ℝ≥0∞, μ = c • π₀) ∧
      Q.HasUniversalSLLN π₀ ∧ (p =ᵐ[π₀] imcWeight π π₀ 1) ∧
      IsUnbiasedRepKernel R₀ p ∧ HasUniformExpRepMoment R₀ ∧
      0 < π₀ (imcAcceptSet R₀ (3 / 4)) ∧ 0 < π₀ (imcAcceptSet R₀ (3 / 4))ᶜ ∧
      HasImcSmallSets Q R₀ ∧ HasImcDrift Q R₀ (3 / 4) (2 / 3) V ∧
      Continuous h ∧ HasImcPoissonHypothesis Q R₀ π π₀ h H ∧ 0 < imcAsympVar π π₀ R₀ 1 h H ∧
      ∃ (_ : IsMarkovKernel (imcKernel Q R₀)),
        IsProbabilityMeasure (imcInvariantMeasure π₀ R₀ 1) ∧
        (imcKernel Q R₀).Invariant (imcInvariantMeasure π₀ R₀ 1) ∧
        (imcInvariantMeasure π₀ R₀ 1).map Prod.fst = π ∧
        (∀ μ : Measure (ℝ × ℕ), IsProbabilityMeasure μ →
          (imcKernel Q R₀).Invariant μ → μ = imcInvariantMeasure π₀ R₀ 1) ∧
        (imcKernel Q R₀).HasUniversalSLLN (imcInvariantMeasure π₀ R₀ 1) ∧
        (∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
          TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ × ℕ) ↦
              (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (h (ω i).1 - ∫ y, h y ∂π))
            atTop id (fun _ ↦ markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀))
            (gaussianReal 0 (imcAsympVar π π₀ R₀ 1 h H).toNNReal)) ∧
        (∀ R' : Kernel ℝ ℕ, IsUnbiasedRepKernel R' p → HasImcPoissonHypothesis Q R' π π₀ h H →
          imcAsympVar π π₀ R₀ 1 h H ≤ imcAsympVar π π₀ R' 1 h H) ∧
        (∃ δ > (1 : ℝ), ∃ β_r > (1 : ℝ), ∃ ζ > (0 : ℝ),
          ∀ (ξ : Measure (ℝ × ℕ)) [IsProbabilityMeasure ξ],
            ∑' k : ℕ, ENNReal.ofReal (δ ^ (k + 1) *
                tvDist (ξ.bind (imcKernel Q R₀ ^ (k + 1))) (imcInvariantMeasure π₀ R₀ 1)) ≤
              ENNReal.ofReal ζ * ∫⁻ q, ENNReal.ofReal (β_r ^ q.2 * V q.1) ∂ξ) := by
  let R₀ : Kernel ℝ ℕ := imcOptRepKernel realTargetDensity measurable_realTargetDensity
  have hπ₀_vol : realInstMeasure ≪ volume := by
    rw [realInstMeasure, uniformMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  have hπ_π₀ : realTargetMeasure ≪ realInstMeasure := withDensity_absolutelyContinuous _ _
  obtain ⟨hQ_inv, hQ_uniq, hQ_lln⟩ := invariant_and_slln_const realInstMeasure
  obtain ⟨hpos_in, hpos_out, hsml, hdrift⟩ := hasImcSmallSets_and_drift_real
  obtain ⟨hp_ae, hh_cont, hpoiss, hvar_pos⟩ := continuous_and_poisson_real
  have hunb : IsUnbiasedRepKernel R₀ realTargetDensity :=
    isUnbiasedRepKernel_imcOptRepKernel measurable_realTargetDensity
      fun x ↦ (realTargetDensity_bounds x).1.le
  have hmom : HasUniformExpRepMoment R₀ := by
    dsimp only [R₀]; rw [imcOptRepKernel_def]
    exact hasUniformExpRepMoment_shiftedBernoulliNatKernel measurable_realTargetDensity
      fun x ↦ (realTargetDensity_bounds x).2
  obtain ⟨_, _, _, _, hgeom⟩ := existsUnique_invariant_tsum_tvDist_imcKernel
    hπ_π₀ hQ_inv zero_lt_one hp_ae hunb hmom hsml hdrift
  refine ⟨realTargetMeasure, realInstMeasure, inferInstance, inferInstance, realInstKernel,
    inferInstance, realTargetDensity, measurable_realTargetDensity, realObs, realPoissonSol,
    realLyapunov, hπ₀_vol, hπ_π₀.trans hπ₀_vol, hπ_π₀, realTargetMeasure_ne_realInstMeasure,
    hQ_inv, hQ_uniq, hQ_lln, hp_ae, hunb, hmom, hpos_in, hpos_out, hsml, hdrift, hh_cont,
    hpoiss, hvar_pos, isMarkovKernel_imcKernel_of_hasUniversalSLLN hπ_π₀ zero_lt_one hp_ae hunb
      hQ_lln, isProbabilityMeasure_imcInvariantMeasure hπ_π₀ zero_lt_one hp_ae hunb,
    invariant_imcKernel_imcInvariantMeasure hQ_inv 1,
    map_fst_imcInvariantMeasure hπ_π₀ zero_lt_one hp_ae hunb,
    fun μ _ hμ ↦ eq_imcInvariantMeasure_of_invariant hπ_π₀ zero_lt_one hp_ae hunb hQ_uniq hμ,
    hasUniversalSLLN_imcKernel hπ_π₀ zero_lt_one hp_ae hunb hQ_inv hQ_lln,
    fun ξ _ ↦ tendstoInDistribution_imc_Icc hπ_π₀ zero_lt_one hp_ae hunb hQ_inv hQ_lln hpoiss ξ
      HasLaw.id, fun R' hunb' hpoiss' ↦ ?_, hgeom⟩
  obtain ⟨hvar_int, hlp_ae⟩ := integrable_var_and_ae_memLp_of_poisson hunb' hpoiss'
  exact imcAsympVar_imcOptRepKernel_le zero_lt_one measurable_realTargetDensity hunb'
    hh_cont.measurable hvar_int hlp_ae

end ContinuumWitness

/-! ### 2. Compiling 4-Point Errata Counterexamples on `Bool` -/

section ErrataCounterexamples

/-- **Counterexample for the unnormalized SLLN without unbiasedness**: on `Bool`, with
`π₀ = uniformBoolMeasure`, `Q = swapBoolKernel`, `R₀ = Kernel.const Bool (Measure.dirac 2)`,
`ξ = Measure.dirac (true, 0)`, and `g = fun _ ↦ 1`, all instrumental and Markovianity hypotheses
hold, yet without `IsUnbiasedRepKernel` we have `imcInvariantMeasure π₀ R₀ 1 Set.univ = 2`
(`¬ IsProbabilityMeasure (imcInvariantMeasure π₀ R₀ 1)`) and the Cesàro averages of `g` do not
converge almost surely to `∫ p, g p ∂imcInvariantMeasure π₀ R₀ 1`. -/
theorem erratum_slln_without_unbiased_bool :
    ∃ (π₀ : Measure Bool) (_ : IsProbabilityMeasure π₀)
      (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q)
      (R₀ : Kernel Bool ℕ) (_ : IsMarkovKernel R₀) (_ : IsMarkovKernel (imcKernel Q R₀))
      (ξ : Measure (Bool × ℕ)) (_ : IsProbabilityMeasure ξ) (g : Bool × ℕ → ℝ),
      Nontrivial Bool ∧ Q.Invariant π₀ ∧ Q.HasUniversalSLLN π₀ ∧ Measurable g ∧
      Integrable g (imcInvariantMeasure π₀ R₀ 1) ∧ imcInvariantMeasure π₀ R₀ 1 Set.univ = 2 ∧
      ¬ IsProbabilityMeasure (imcInvariantMeasure π₀ R₀ 1) ∧
      ¬ (∀ᵐ ω ∂markovChainLaw ξ (imcKernel Q R₀),
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)) atTop
          (𝓝 (∫ p, g p ∂imcInvariantMeasure π₀ R₀ 1))) := by
  let π₀ : Measure Bool := uniformBoolMeasure
  let Q : Kernel Bool Bool := swapBoolKernel
  let R₀ : Kernel Bool ℕ := Kernel.const Bool (Measure.dirac 2)
  let ξ : Measure (Bool × ℕ) := Measure.dirac (true, 0)
  let g : Bool × ℕ → ℝ := fun _ ↦ 1
  have hQ_inv : Q.Invariant π₀ := invariant_swapBoolKernel_uniformBoolMeasure
  have hQ_lln : Q.HasUniversalSLLN π₀ := hasUniversalSLLN_swapBoolKernel_uniformBoolMeasure
  have hρ_one : ∀ b : Bool, repAcceptProb R₀ b = 1 := fun b ↦ by
    rw [repAcceptProb_eq_one_sub_zero]; simp [R₀]
  have hpos_acc : 0 < ∫ b, repAcceptProb R₀ b ∂π₀ := by
    simp_rw [hρ_one]; rw [integral_const, probReal_univ, one_smul]; exact zero_lt_one
  have hP_mk : IsMarkovKernel (imcKernel Q R₀) :=
    isMarkovKernel_imcKernel_of_hasUniversalSLLN_pos hQ_lln hpos_acc
  have huniv : imcInvariantMeasure π₀ R₀ 1 Set.univ = 2 := by
    rw [imcInvariantMeasure_apply _ _ _ .univ]
    have hterm : ∀ k : ℕ,
        (∫⁻ b in (fun b : Bool ↦ (b, k)) ⁻¹' Set.univ, R₀ b (Set.Ici (k + 1)) ∂π₀) =
          if k ∈ ({0, 1} : Finset ℕ) then 1 else 0 := fun k ↦ by
      rw [preimage_univ, Measure.restrict_univ]
      by_cases hk : k ≤ 1
      · have h1 : ∀ b : Bool, R₀ b (Set.Ici (k + 1)) = 1 := fun _ ↦
          Measure.dirac_apply_of_mem (mem_Ici.mpr (by omega))
        have hmem : k ∈ ({0, 1} : Finset ℕ) := by simp; omega
        simp_rw [h1]; rw [lintegral_const, measure_univ, mul_one, ite_eq_left hmem]
      · have h0 : ∀ b : Bool, R₀ b (Set.Ici (k + 1)) = 0 := fun _ ↦ by
          dsimp only [R₀]; rw [Kernel.const_apply, Measure.dirac_apply' _ measurableSet_Ici,
            indicator_of_notMem (by simp; omega)]
        have hnot : k ∉ ({0, 1} : Finset ℕ) := by simp; omega
        simp_rw [h0]; rw [lintegral_zero, ite_eq_right hnot]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun k hk ↦ ite_eq_right hk,
      Finset.sum_pair zero_ne_one]
    norm_num
  have hfin : IsFiniteMeasure (imcInvariantMeasure π₀ R₀ 1) :=
    ⟨by rw [huniv]; exact ENNReal.ofNat_lt_top⟩
  have hnot_prob : ¬ IsProbabilityMeasure (imcInvariantMeasure π₀ R₀ 1) := fun hp ↦ by
    have h1 := hp.measure_univ; rw [huniv] at h1; norm_num at h1
  have hnot_cesaro : ¬ (∀ᵐ ω ∂markovChainLaw ξ (imcKernel Q R₀),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)) atTop
        (𝓝 (∫ p, g p ∂imcInvariantMeasure π₀ R₀ 1))) := by
    intro hae; obtain ⟨ω, hω⟩ := hae.exists
    have h2 : ∫ p, g p ∂imcInvariantMeasure π₀ R₀ 1 = 2 := by
      dsimp only [g]
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def, huniv, ENNReal.toReal_ofNat]
    rw [h2] at hω
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (ω k)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' <| (eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [g, hn0]
    exact absurd (tendsto_nhds_unique h1 hω) (by norm_num)
  exact ⟨π₀, inferInstance, Q, inferInstance, R₀, inferInstance, hP_mk, ξ, inferInstance, g,
    inferInstance, hQ_inv, hQ_lln, measurable_const, integrable_const 1, huniv, hnot_prob,
    hnot_cesaro⟩

private noncomputable def erratumHeavyFalseMeasure : Measure ℕ :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 + Measure.sum fun k : ℕ ↦
    (ENNReal.ofReal (2 / 9) * ENNReal.ofReal (1 / 9) ^ k) • Measure.dirac (3 ^ (k + 1))

private lemma isProbabilityMeasure_erratumHeavyFalseMeasure :
    IsProbabilityMeasure erratumHeavyFalseMeasure := ⟨by
  rw [erratumHeavyFalseMeasure, add_apply, smul_apply, Measure.sum_apply _ .univ]
  simp_rw [smul_apply, Measure.dirac_apply' _ .univ, indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [show 1 - ENNReal.ofReal (1 / 9) = ENNReal.ofReal (8 / 9) by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private lemma lintegral_natCast_erratumHeavyFalseMeasure :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂erratumHeavyFalseMeasure = ENNReal.ofReal 1 := by
  rw [erratumHeavyFalseMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, Nat.cast_zero, mul_zero, zero_add, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (2 / 9) * ENNReal.ofReal (1 / 9) ^ k *
      ((3 ^ (k + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 / 3) * ENNReal.ofReal (1 / 3) ^ k := fun k ↦ by
    rw [show ((3 ^ (k + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 * ENNReal.ofReal 3 ^ k by
        rw [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ENNReal.ofReal_ofNat],
      show ENNReal.ofReal (2 / 9) * ENNReal.ofReal (1 / 9) ^ k *
          (ENNReal.ofReal 3 * ENNReal.ofReal 3 ^ k) =
        (ENNReal.ofReal (2 / 9) * ENNReal.ofReal 3) *
          (ENNReal.ofReal (1 / 9) ^ k * ENNReal.ofReal 3 ^ k) by ring,
      ← ENNReal.ofReal_mul (by norm_num), ← mul_pow, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [show 1 - ENNReal.ofReal (1 / 3) = ENNReal.ofReal (2 / 3) by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num,
    ENNReal.mul_inv_cancel (by simp) ENNReal.ofReal_ne_top, ENNReal.ofReal_one]

/-- **Counterexample for the uncentered second-moment Poisson hypothesis**: on `Bool`, with
`π = π₀ = uniformBoolMeasure`, `Q = Kernel.const Bool π₀`, `ϱ = fun _ ↦ 1`,
`h b = if b then 2 else 0`, `H b = if b then 1 else -1`, `R₀ true = Measure.dirac 1`, and
`R₀ false` having geometric-ternary tail `(2 / 9) * (1 / 9)^k` at `3^{k+1}` plus `(3 / 4)` at `0`,
all literal hypotheses hold including the uncentered bound
`∫⁻ p, ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (h p.1) ^ 2) ∂(imcInstAugMeasure π₀ R₀) < ⊤`, yet the
centered second moment equals `⊤` and `¬ HasImcPoissonHypothesis Q R₀ π π₀ h H`. -/
theorem erratum_clt_uncentered_moment_bool :
    ∃ (π π₀ : Measure Bool) (_ : IsProbabilityMeasure π) (_ : IsProbabilityMeasure π₀)
      (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q) (R₀ : Kernel Bool ℕ) (ϱ h H : Bool → ℝ),
      Nontrivial Bool ∧ π ≪ π₀ ∧ Q.Invariant π₀ ∧ Q.HasUniversalSLLN π₀ ∧
      (ϱ =ᵐ[π₀] imcWeight π π₀ 1) ∧ IsUnbiasedRepKernel R₀ ϱ ∧
      Measurable h ∧ Integrable h π ∧ Measurable H ∧ MemLp H 2 π₀ ∧ (∀ b, Integrable H (Q b)) ∧
      (∀ b, H b - ∫ y, H y ∂(Q b) = imcWeight π π₀ 1 b * imcCenteredObs π h b) ∧
      (∫⁻ p : Bool × ℕ,
        ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (h p.1) ^ 2) ∂(imcInstAugMeasure π₀ R₀) < ⊤) ∧
      (∫⁻ p : Bool × ℕ, ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (imcCenteredObs π h p.1) ^ 2)
        ∂(imcInstAugMeasure π₀ R₀) = ⊤) ∧
      ¬ HasImcPoissonHypothesis Q R₀ π π₀ h H := by
  let π₀ : Measure Bool := uniformBoolMeasure
  let Q : Kernel Bool Bool := Kernel.const Bool π₀
  let ϱ : Bool → ℝ := fun _ ↦ 1
  let h : Bool → ℝ := fun b ↦ if b then 2 else 0
  let H : Bool → ℝ := fun b ↦ if b then 1 else -1
  let R₀ : Kernel Bool ℕ :=
    { toFun := fun b ↦ if b then Measure.dirac 1 else erratumHeavyFalseMeasure
      measurable' := Measurable.of_discrete }
  have hR₀_mk : IsMarkovKernel R₀ := ⟨fun b ↦ by
    cases b; · exact isProbabilityMeasure_erratumHeavyFalseMeasure
    · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac 1))⟩
  obtain ⟨hQ_inv, _, hQ_lln⟩ := invariant_and_slln_const π₀
  have hϱ_ae : ϱ =ᵐ[π₀] imcWeight π₀ π₀ 1 :=
    ae_of_all _ fun b ↦ (imcWeight_uniformBoolMeasure_self b).symm
  have hunb : IsUnbiasedRepKernel R₀ ϱ := isUnbiasedRepKernel_iff.mpr
    ⟨hR₀_mk, fun _ ↦ zero_le_one, fun b ↦ by
      cases b; · exact lintegral_natCast_erratumHeavyFalseMeasure
      · simp [R₀, ϱ]⟩
  have hh_mean : ∫ y, h y ∂π₀ = 1 := by dsimp [π₀]; rw [integral_uniformBoolMeasure]; norm_num [h]
  have hH_mean : ∫ y, H y ∂π₀ = 0 := by dsimp [π₀]; rw [integral_uniformBoolMeasure]; norm_num [H]
  have hpoiss_eq : ∀ b : Bool,
      H b - ∫ y, H y ∂(Q b) = imcWeight π₀ π₀ 1 b * imcCenteredObs π₀ h b := fun b ↦ by
    dsimp only [Q, π₀]; rw [Kernel.const_apply, hH_mean, sub_zero,
      imcWeight_uniformBoolMeasure_self b, one_mul, imcCenteredObs_apply, hh_mean]
    cases b <;> norm_num [h, H]
  have hH_lp : MemLp H 2 π₀ := MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (ae_of_all _ fun b ↦ by cases b <;> norm_num [H])
  have hunc_lt : ∫⁻ p : Bool × ℕ,
      ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (h p.1) ^ 2) ∂(imcInstAugMeasure π₀ R₀) < ⊤ := by
    rw [imcInstAugMeasure_def, Measure.lintegral_compProd Measurable.of_discrete,
      lintegral_fintype, Fintype.sum_bool]
    have hf : ∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) ^ 2 * (h false) ^ 2) ∂(R₀ false) = 0 := by simp [h]
    have ht : ∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) ^ 2 * (h true) ^ 2) ∂(R₀ true) =
        ENNReal.ofReal 4 := by
      change ∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) ^ 2 * (2 : ℝ) ^ 2) ∂Measure.dirac 1 = _
      rw [lintegral_dirac]; norm_num
    rw [hf, zero_mul, add_zero, ht]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top π₀ {true})
  have hcen_top : ∫⁻ p : Bool × ℕ,
      ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (imcCenteredObs π₀ h p.1) ^ 2)
        ∂(imcInstAugMeasure π₀ R₀) = ⊤ := by
    rw [imcInstAugMeasure_def, Measure.lintegral_compProd Measurable.of_discrete,
      lintegral_fintype, Fintype.sum_bool]
    have hh0_f : (imcCenteredObs π₀ h false) ^ 2 = 1 := by
      rw [imcCenteredObs_apply, hh_mean]; norm_num [h]
    have hfalse_top : ∫⁻ n : ℕ,
        ENNReal.ofReal ((n : ℝ) ^ 2 * (imcCenteredObs π₀ h false) ^ 2) ∂(R₀ false) = ⊤ := by
      simp_rw [hh0_f, mul_one]
      change ∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) ^ 2) ∂erratumHeavyFalseMeasure = ⊤
      rw [erratumHeavyFalseMeasure, lintegral_add_measure, lintegral_sum_measure]
      simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      have hterm : ∀ k : ℕ, ENNReal.ofReal (2 / 9) * ENNReal.ofReal (1 / 9) ^ k *
          ENNReal.ofReal (((3 ^ (k + 1) : ℕ) : ℝ) ^ 2) = ENNReal.ofReal 2 := fun k ↦ by
        have hsq : ENNReal.ofReal (((3 ^ (k + 1) : ℕ) : ℝ) ^ 2) =
            ENNReal.ofReal 9 * ENNReal.ofReal 9 ^ k := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm (k + 1) 2, pow_mul, pow_succ',
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
          norm_num
        rw [hsq, show ENNReal.ofReal (2 / 9) * ENNReal.ofReal (1 / 9) ^ k *
            (ENNReal.ofReal 9 * ENNReal.ofReal 9 ^ k) =
          (ENNReal.ofReal (2 / 9) * ENNReal.ofReal 9) *
            (ENNReal.ofReal (1 / 9) ^ k * ENNReal.ofReal 9 ^ k) by ring,
          ← ENNReal.ofReal_mul (by norm_num), ← mul_pow, ← ENNReal.ofReal_mul (by norm_num),
          show (1 / 9 : ℝ) * 9 = 1 by norm_num, ENNReal.ofReal_one, one_pow, mul_one]
        norm_num
      simp_rw [hterm]; rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simp), add_top]
    dsimp only [π₀]
    rw [hfalse_top, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      ENNReal.top_mul (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top), add_top]
  exact ⟨π₀, π₀, inferInstance, inferInstance, Q, inferInstance, R₀, ϱ, h, H,
    inferInstance, Measure.AbsolutelyContinuous.rfl, hQ_inv, hQ_lln, hϱ_ae, hunb,
    Measurable.of_discrete, Integrable.of_finite, Measurable.of_discrete, hH_lp,
    fun _ ↦ Integrable.of_finite, hpoiss_eq, hunc_lt, hcen_top,
    fun hp ↦ lt_irrefl ⊤ (hcen_top ▸ (hasImcPoissonHypothesis_iff.mp hp).2.2.2.2.2.2)⟩

/-- **Counterexample for unconditional strict positivity of the asymptotic variance**: on `Bool`,
with `π = π₀ = uniformBoolMeasure`, `Q = Kernel.const Bool π₀`, `ϱ = fun _ ↦ 1`,
`R₀ = Kernel.const Bool (Measure.dirac 1)`, `h = fun _ ↦ 0`, `H = fun _ ↦ 0`, and
`ξ = uniformBoolMeasure`, every hypothesis of the central limit theorem holds, yet
`imcAsympVar π π₀ R₀ 1 h H = 0` and there exists no `v : ℝ≥0` with `0 < v` to whose Gaussian law
`gaussianReal 0 v` the normalized partial sums converge in distribution. -/
theorem erratum_clt_strict_pos_var_bool :
    ∃ (π π₀ : Measure Bool) (_ : IsProbabilityMeasure π) (_ : IsProbabilityMeasure π₀)
      (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q)
      (R₀ : Kernel Bool ℕ) (_ : IsMarkovKernel (imcKernel Q R₀))
      (ϱ h H : Bool → ℝ) (ξ : Measure Bool) (_ : IsProbabilityMeasure ξ),
      Nontrivial Bool ∧ π ≪ π₀ ∧ Q.Invariant π₀ ∧ Q.HasUniversalSLLN π₀ ∧
      (ϱ =ᵐ[π₀] imcWeight π π₀ 1) ∧ IsUnbiasedRepKernel R₀ ϱ ∧
      HasImcPoissonHypothesis Q R₀ π π₀ h H ∧
      (∫⁻ p : Bool × ℕ,
        ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (h p.1) ^ 2) ∂(imcInstAugMeasure π₀ R₀) < ⊤) ∧
      imcAsympVar π π₀ R₀ 1 h H = 0 ∧
      ¬ ∃ v : ℝ≥0, 0 < v ∧
        TendstoInDistribution
          (fun (n : ℕ) (ω : ℕ → Bool × ℕ) ↦
            (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (h (ω i).1 - ∫ y, h y ∂π))
          atTop id (fun _ ↦ markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀))
          (gaussianReal 0 v) := by
  let π₀ : Measure Bool := uniformBoolMeasure
  let Q : Kernel Bool Bool := Kernel.const Bool π₀
  let ϱ : Bool → ℝ := fun _ ↦ 1
  let R₀ : Kernel Bool ℕ := Kernel.const Bool (Measure.dirac 1)
  let h : Bool → ℝ := fun _ ↦ 0
  let H : Bool → ℝ := 0
  obtain ⟨hQ_inv, _, hQ_lln⟩ := invariant_and_slln_const π₀
  have hϱ_ae : ϱ =ᵐ[π₀] imcWeight π₀ π₀ 1 :=
    ae_of_all _ fun b ↦ (imcWeight_uniformBoolMeasure_self b).symm
  have hunb : IsUnbiasedRepKernel R₀ ϱ :=
    isUnbiasedRepKernel_iff.mpr ⟨inferInstance, fun _ ↦ zero_le_one, fun _ ↦ by simp [R₀, ϱ]⟩
  have hP_mk : IsMarkovKernel (imcKernel Q R₀) :=
    isMarkovKernel_imcKernel_of_hasUniversalSLLN Measure.AbsolutelyContinuous.rfl zero_lt_one
      hϱ_ae hunb hQ_lln
  have hpoiss : HasImcPoissonHypothesis Q R₀ π₀ π₀ h H :=
    hasImcPoissonHypothesis_iff.mpr ⟨measurable_const, Integrable.of_finite, measurable_const,
      MemLp.zero, fun _ ↦ Integrable.of_finite, fun _ ↦ by simp [H, h], by simp [h]⟩
  have hvar0 : imcAsympVar π₀ π₀ R₀ 1 h H = 0 := imcAsympVar_const_zero π₀ π₀ R₀ 1 0
  have hnot_pos : ¬ ∃ v : ℝ≥0, 0 < v ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → Bool × ℕ) ↦
          (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (h (ω i).1 - ∫ y, h y ∂π₀))
        atTop id (fun _ ↦ markovChainLaw (imcCltInitMeasure π₀ Q R₀) (imcKernel Q R₀))
        (gaussianReal 0 v) := by
    rintro ⟨v, hv_pos, htend⟩
    have hclt0 := tendstoInDistribution_imc_Icc Measure.AbsolutelyContinuous.rfl zero_lt_one
      hϱ_ae hunb hQ_inv hQ_lln hpoiss π₀
      (HasLaw.id (μ := gaussianReal 0 (imcAsympVar π₀ π₀ R₀ 1 h H).toNNReal))
    have hmeas_eq : (gaussianReal 0 v).map id =
        (gaussianReal 0 (imcAsympVar π₀ π₀ R₀ 1 h H).toNNReal).map id :=
      congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique htend.tendsto hclt0.tendsto)
    rw [Measure.map_id, Measure.map_id, hvar0, Real.toNNReal_zero] at hmeas_eq
    exact hv_pos.ne' (gaussianReal_ext_iff.mp hmeas_eq).2
  exact ⟨π₀, π₀, inferInstance, inferInstance, Q, inferInstance, R₀, hP_mk, ϱ, h, H, π₀,
    inferInstance, inferInstance, Measure.AbsolutelyContinuous.rfl, hQ_inv, hQ_lln, hϱ_ae, hunb,
    hpoiss, by simp [h], hvar0, hnot_pos⟩

/-- **Counterexample for the swapped optimal remaining-replica formula**: on `Bool`, with
`ϱ b = if b then 5 / 4 else 3 / 4`, we have `0 < ϱ b` for all `b` and `1 ≤ ϱ true`, yet
`remRepKernel (imcOptRepKernel ϱ hϱ) true` assigns mass `3 / 4` to `{0}`, refuting the swapped
formula `(1 - fract(ϱ true)) • δ_{⌊ϱ true⌋₊} + fract(ϱ true) • δ_{⌊ϱ true⌋₊ - 1}` (which assigns
mass `1 / 4` to `{0}`). -/
theorem erratum_remRepKernel_imcOptRepKernel_swapped_bool :
    ∃ (ϱ : Bool → ℝ) (hϱ : Measurable ϱ),
      Nontrivial Bool ∧ (∀ b, 0 < ϱ b) ∧ 1 ≤ ϱ true ∧
      remRepKernel (imcOptRepKernel ϱ hϱ) true ≠
        ENNReal.ofReal (1 - Int.fract (ϱ true)) • Measure.dirac ⌊ϱ true⌋₊ +
          ENNReal.ofReal (Int.fract (ϱ true)) • Measure.dirac (⌊ϱ true⌋₊ - 1) := by
  let ϱ : Bool → ℝ := fun b ↦ if b then (5 / 4 : ℝ) else (3 / 4 : ℝ)
  have hϱ : Measurable ϱ := Measurable.of_discrete
  refine ⟨ϱ, hϱ, inferInstance, fun b ↦ by cases b <;> norm_num [ϱ], by norm_num [ϱ], fun heq ↦ ?_⟩
  have h0 := congrArg (fun μ : Measure ℕ ↦ (μ {0}).toReal) heq
  have hfl_54 : ⌊(5 / 4 : ℝ)⌋₊ = 1 ∧ Int.fract (5 / 4 : ℝ) = 1 / 4 :=
    ⟨by rw [Nat.floor_eq_iff (by norm_num)]; norm_num,
      by rw [Int.fract, show ⌊(5 / 4 : ℝ)⌋ = 1 by rw [Int.floor_eq_iff]; norm_num]; norm_num⟩
  have hfl_14 : ⌊(1 / 4 : ℝ)⌋₊ = 0 ∧ Int.fract (1 / 4 : ℝ) = 1 / 4 :=
    ⟨by norm_num,
      by rw [Int.fract, show ⌊(1 / 4 : ℝ)⌋ = 0 by rw [Int.floor_eq_iff]; norm_num]; norm_num⟩
  have hlhs : remRepKernel (imcOptRepKernel ϱ hϱ) true {0} = ENNReal.ofReal (3 / 4) := by
    rw [remRepKernel_imcOptRepKernel_of_one_le hϱ (by norm_num [ϱ])]
    change shiftedBernoulliNatMeasure (5 / 4 - 1) {0} = _
    rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num, shiftedBernoulliNatMeasure_singleton,
      hfl_14.1, hfl_14.2]
    norm_num
  have hrhs : (ENNReal.ofReal (1 - Int.fract (ϱ true)) • Measure.dirac ⌊ϱ true⌋₊ +
      ENNReal.ofReal (Int.fract (ϱ true)) • Measure.dirac (⌊ϱ true⌋₊ - 1)) {0} =
        ENNReal.ofReal (1 / 4) := by
    change (ENNReal.ofReal (1 - Int.fract (5 / 4)) • Measure.dirac ⌊(5 / 4 : ℝ)⌋₊ +
        ENNReal.ofReal (Int.fract (5 / 4)) • Measure.dirac (⌊(5 / 4 : ℝ)⌋₊ - 1)) {0} = _
    rw [hfl_54.1, hfl_54.2]; simp
  rw [hlhs, hrhs, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at h0
  norm_num at h0

/-- **Counterexample for the unnormalized small-set minorization lift**: on `Bool`, with
`η = 1 / 4`, `ε = 1`, `ν = uniformBoolMeasure`, `Q true = ν`, `Q false = Measure.dirac false`,
`R₀ true = (2⁻¹) • δ_0 + (2⁻¹) • δ_1`, and `R₀ false = δ_0`, all hypotheses of the small-set
lifting lemma hold, yet `imcSmallMeasure ν R₀ Set.univ ≠ 1` and no probability measure `ν_tilde` on
`Bool × ℕ` minorizes `imcKernel Q R₀` on `imcAcceptSet R₀ η ×ˢ {0}` with the unscaled constant
`ε`. -/
theorem erratum_smallset_unnormalized_bool :
    ∃ (η ε : ℝ) (ν : Measure Bool) (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q)
      (R₀ : Kernel Bool ℕ) (_ : IsMarkovKernel R₀),
      Nontrivial Bool ∧ η ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ε ∧
      IsSmallSetDoeblinMinorized Q (imcAcceptSet R₀ η) ε ν ∧
      0 < ν (imcAcceptSet R₀ η ∩ {b : Bool | 0 < R₀ b {1}}) ∧
      imcSmallMeasure ν R₀ Set.univ ≠ 1 ∧
      ¬ ∃ ν_tilde : Measure (Bool × ℕ), IsProbabilityMeasure ν_tilde ∧
        IsSmallSetDoeblinMinorized (imcKernel Q R₀) (imcAcceptSet R₀ η ×ˢ {0}) ε ν_tilde := by
  let ν : Measure Bool := uniformBoolMeasure
  let Q : Kernel Bool Bool :=
    { toFun := fun b ↦ if b then ν else Measure.dirac false, measurable' := Measurable.of_discrete }
  have hQ_mk : IsMarkovKernel Q := ⟨fun b ↦ by
    cases b; · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac false))
    · exact inferInstanceAs (IsProbabilityMeasure ν)⟩
  let μ_true : Measure ℕ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  let R₀ : Kernel Bool ℕ :=
    { toFun := fun b ↦ if b then μ_true else Measure.dirac 0
      measurable' := Measurable.of_discrete }
  have hR₀_mk : IsMarkovKernel R₀ := ⟨fun b ↦ by
    cases b; · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
    · refine ⟨?_⟩; change μ_true Set.univ = 1; simp [μ_true, ENNReal.inv_two_add_inv_two]⟩
  have hρ_val : ∀ b : Bool, repAcceptProb R₀ b = if b then 1 / 2 else 0 := fun b ↦ by
    rw [repAcceptProb_eq_one_sub_zero]
    cases b
    · change 1 - (Measure.dirac (0 : ℕ)).real {0} = 0; simp
    · have hμ0 : μ_true {0} = 2⁻¹ := by
        dsimp only [μ_true]; rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply_of_mem (mem_singleton 0),
          Measure.dirac_apply' 1 (measurableSet_singleton 0), indicator_of_notMem (by simp),
          mul_one, mul_zero, add_zero]
      change 1 - μ_true.real {0} = 1 / 2
      rw [measureReal_def, hμ0, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have hC_eq : imcAcceptSet R₀ (1 / 4) = {true} := by
    ext b; rw [mem_imcAcceptSet_iff, hρ_val b]; cases b <;> simp; norm_num
  have hminQ : IsSmallSetDoeblinMinorized Q (imcAcceptSet R₀ (1 / 4)) 1 ν :=
    isSmallSetDoeblinMinorized_iff.mpr ⟨zero_le_one, inferInstance, fun b hb s _ ↦ by
      rw [hC_eq, mem_singleton_iff] at hb; subst hb; simp [Q]⟩
  have hpos_inter : 0 < ν (imcAcceptSet R₀ (1 / 4) ∩ {b : Bool | 0 < R₀ b {1}}) :=
    (by simp [ν, uniformBoolMeasure_singleton] : 0 < ν {true}).trans_le
      (measure_mono (singleton_subset_iff.mpr
        ⟨by rw [hC_eq]; rfl, by change 0 < μ_true {1}; simp [μ_true]⟩))
  have hsmall_ne : imcSmallMeasure ν R₀ Set.univ ≠ 1 := by
    rw [imcSmallMeasure_univ, lintegral_fintype, Fintype.sum_bool]
    simp only [hρ_val, ↓reduceIte, Bool.false_eq_true, ENNReal.ofReal_zero, zero_mul, add_zero,
      ν, uniformBoolMeasure_singleton]
    intro h1; have htr := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_one] at htr
    norm_num at htr
  have hS_false : imcAcceptKernel Q R₀ false Set.univ = 0 := by
    let ρ := repAcceptProb R₀
    have hρ_m : Measurable ρ := measurable_repAcceptProb R₀
    have hQr_pow : ∀ k : ℕ, (rejectionRejectKernel Q ρ ^ k) false = Measure.dirac false := by
      intro k; induction k with
      | zero => simp [Kernel.one_def, Kernel.id_apply]
      | succ k ih =>
        rw [show k + 1 = 1 + k by omega, Kernel.pow_add _ 1 k, pow_one, Kernel.comp_apply, ih,
          Measure.dirac_bind (rejectionRejectKernel Q ρ).measurable,
          rejectionRejectKernel_apply_of_mem_Icc Q hρ_m (repAcceptProb_mem_Icc R₀) false]
        ext s hs; rw [withDensity_apply _ hs, ← lintegral_indicator hs]
        change ∫⁻ b, s.indicator (fun z ↦ ENNReal.ofReal (1 - repAcceptProb R₀ z)) b
          ∂Measure.dirac false = Measure.dirac false s
        rw [lintegral_dirac, Measure.dirac_apply' _ hs]
        by_cases hf : false ∈ s
        · rw [indicator_of_mem hf, indicator_of_mem hf, hρ_val false]; simp
        · simp [hf]
    have hQa_false : rejectionAcceptKernel Q ρ false Set.univ = 0 := by
      rw [rejectionAcceptKernel_apply_of_le_one Q hρ_m (repAcceptProb_le_one R₀) false,
        withDensity_apply _ .univ, Measure.restrict_univ]
      change ∫⁻ b, ENNReal.ofReal (repAcceptProb R₀ b) ∂Measure.dirac false = 0
      rw [lintegral_dirac, hρ_val false]; simp
    rw [imcAcceptKernel_def, rejectionSubKernel_def, Kernel.sum_apply' _ false .univ]
    exact tsum_eq_zero_iff.mpr fun k ↦ by
      change (rejectionAcceptKernel Q ρ ∘ₖ (rejectionRejectKernel Q ρ ^ k)) false Set.univ = 0
      rw [Kernel.comp_apply, hQr_pow k, Measure.dirac_bind (rejectionAcceptKernel Q ρ).measurable,
        hQa_false]
  have hS_true_lt : (imcAcceptKernel Q R₀ true Set.univ).toReal < 1 := by
    have hbell := integral_imcAcceptKernel_eq_add Q R₀ (h := fun _ ↦ (1 : ℝ)) measurable_const
      ⟨1, fun _ ↦ by norm_num⟩ true
    have hint_ν : ∀ f : Bool → ℝ, ∫ y, f y ∂(Q true) = (1 / 2) * f false + (1 / 2) * f true :=
      fun f ↦ integral_uniformBoolMeasure f
    rw [show (∫ _, (1 : ℝ) ∂imcAcceptKernel Q R₀ true) =
        (imcAcceptKernel Q R₀ true Set.univ).toReal by
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def], hint_ν, hint_ν] at hbell
    simp only [mul_one, hρ_val, Bool.false_eq_true, ↓reduceIte, integral_const, smul_eq_mul,
      measureReal_def, hS_false, ENNReal.toReal_zero, mul_zero, zero_add] at hbell
    linarith
  have hnot_lift : ¬ ∃ ν_tilde : Measure (Bool × ℕ), IsProbabilityMeasure ν_tilde ∧
      IsSmallSetDoeblinMinorized (imcKernel Q R₀) (imcAcceptSet R₀ (1 / 4) ×ˢ {0}) 1 ν_tilde := by
    rintro ⟨ν_tilde, hprob_tilde, hmin_tilde⟩
    have hle := hmin_tilde.le_apply (x := (true, 0)) ⟨by rw [hC_eq]; rfl, rfl⟩ .univ
    rw [ENNReal.ofReal_one, hprob_tilde.measure_univ, mul_one, imcKernel_zero,
      Measure.compProd_apply_univ] at hle
    have hreal_ge : 1 ≤ (imcAcceptKernel Q R₀ true Set.univ).toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top (measure_ne_top _ _)).mpr hle
    linarith
  exact ⟨1 / 4, 1, ν, Q, hQ_mk, R₀, hR₀_mk, inferInstance, ⟨by norm_num, by norm_num⟩,
    zero_lt_one, hminQ, hpos_inter, hsmall_ne, hnot_lift⟩

end ErrataCounterexamples

end Papers.arxiv_2207_08271
