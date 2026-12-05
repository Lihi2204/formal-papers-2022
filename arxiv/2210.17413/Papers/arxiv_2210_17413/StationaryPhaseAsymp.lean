module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2210_17413.StationaryPhase
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PaperLib.Analysis.Asymptotics.GevreyBorel.StokesSmoothing
import PaperLib.Analysis.SpecialFunctions.Mehler
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Analysis.Calculus.Morse.LocalNormalForm
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# One-Dimensional Principal-Value Oscillatory Asymptotics (`Lemma 3`)

Formalizes `Lemma 3` of M. N. Demchenko, *Asymptotic properties of
solutions to a certain ultrahyperbolic equation* (`arXiv:2210.17413`), establishing the rapid
$O(s^{-N})$ asymptotic expansion of $\mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{z} F(z) e^{i s z}\,dz$
around $i\pi F(0)$ with quantitative Schwartz seminorm control. Multidimensional regular and
principal-value stationary phase (`Lemma 4`) are
formalized in `Papers.arxiv_2210_17413.PVStationaryPhase`.

## Main declarations

- `norm_pvIntegral1D_cexp_sub_le`, `pvIntegral1D_cexp_asymp`: asymptotic expansion
  $\mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{z} F(z) e^{i s z}\,dz = i\pi F(0) + O(s^{-N})$ as
  $s \to +\infty$ (`Lemma 3`).

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 546–576.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function LineDeriv MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap unitInterval

section Lemma3OneDimPV

private lemma schwartz_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : 𝓢(E, F)) (n : WithTop ℕ∞) (hn : n ≤ ∞) :
    ContDiff ℝ n u :=
  (u.smooth (⊤ : ℕ∞)).of_le hn

private lemma schwartz_contDiffAt_nat {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : 𝓢(E, F)) (k : ℕ) (x : E) :
    ContDiffAt ℝ k u x :=
  (schwartz_contDiff u k (WithTop.coe_le_coe.mpr le_top)).contDiffAt

private lemma schwartzFunctional_mono_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (p : ℕ) (F : 𝓢(E, ℂ)) :
    schwartzFunctional k₁ p F ≤ schwartzFunctional k₂ p F := by
  change (⨆ (j : Fin (k₁ + 1)) (x : E), (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ j.1 F x‖) ≤
    schwartzFunctional k₂ p F
  refine ciSup_le fun j ↦ ciSup_le fun x ↦ ?_
  exact norm_iteratedFDeriv_le_schwartzFunctional F ((Nat.le_of_lt_succ j.2).trans hk) p x

private noncomputable def gaussian1D : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (V := ℝ) (b := 1) zero_lt_one

private lemma norm_iteratedFDeriv_fderiv_eq (g : ℝ → ℂ) (k : ℕ) (z : ℝ) :
    ‖iteratedFDeriv ℝ k (fderiv ℝ g) z‖ = ‖iteratedFDeriv ℝ (k + 1) g z‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  dsimp only [Function.comp_apply]
  rw [LinearIsometryEquiv.norm_map]

private lemma gaussian1D_apply (z : ℝ) : gaussian1D z = (Real.exp (-z ^ 2) : ℂ) := by
  rw [gaussian1D, SchwartzMap.gaussian_apply, Real.norm_eq_abs, neg_one_mul]
  norm_cast
  rw [sq_abs]

private lemma hasPolyDeriv_linear (s : ℝ) : HasPolyDerivativeBound (fun z : ℝ ↦ s * z) := by
  refine ⟨contDiff_const.mul contDiff_id, fun k ↦ ?_⟩
  rcases k with _ | _ | k
  · refine ⟨|s| + 1, 1, by positivity, fun z ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, pow_one]
    have hz : |z| ≤ 1 + |z| := by linarith [abs_nonneg z]
    calc |s| * |z| ≤ (|s| + 1) * |z| := by gcongr; linarith
      _ ≤ (|s| + 1) * (1 + |z|) := by gcongr
  · refine ⟨|s| + 1, 0, by positivity, fun z ↦ ?_⟩
    rw [norm_iteratedFDeriv_one, Real.norm_eq_abs]
    have hfd : fderiv ℝ (fun w : ℝ ↦ s * w) z = s • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp
    rw [hfd, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one, pow_zero, mul_one]
    linarith
  · refine ⟨1, 0, zero_lt_one, fun z ↦ ?_⟩
    have h1 : iteratedFDeriv ℝ 1 (fun w : ℝ ↦ s * w) =
        fun _ : ℝ ↦
          (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm (s • ContinuousLinearMap.id ℝ ℝ) := by
      ext w
      simp [iteratedFDeriv_one_apply]
    have hge2 : ∀ m : ℕ, iteratedFDeriv ℝ (m + 2) (fun w : ℝ ↦ s * w) = 0 := by
      intro m
      induction m with
      | zero =>
        ext w
        rw [iteratedFDeriv_succ_eq_comp_left, h1]
        simp
      | succ m ih =>
        ext w
        rw [iteratedFDeriv_succ_eq_comp_left, ih]
        simp
    rw [hge2 k]
    simp

private lemma hasTemperateGrowth_cexp_linear (s : ℝ) :
    (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))).HasTemperateGrowth := by
  obtain ⟨C, M, _, hb⟩ := hasPolyComplexDerivBound_cexp_phase (hasPolyDeriv_linear s)
  refine ⟨(contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id))).cexp, fun k ↦ ⟨M k, C k * (1 + 1) ^ k, fun z ↦ ?_⟩⟩
  simpa [one_mul] using hb 1 k z

private lemma pvIntegral1D_gaussian_cexp (s : ℝ) :
    pvIntegral1D (fun z : ℝ ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) =
      Complex.I * (Real.pi : ℂ) * (TauCeti.Real.erf (s / 2) : ℂ) := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
    (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) gaussian1D
  have htg := hasTemperateGrowth_cexp_linear s
  have hg_eq : (g : ℝ → ℂ) =
      fun z : ℝ ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) := by
    ext z; rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, mul_comm]
  let f_real : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2) * (Real.sin (s * z) / z)
  have hf_bound : ∀ z : ℝ, ‖(f_real z : ℂ)‖ ≤ |s| * Real.exp (-z ^ 2) := by
    intro z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases hz : z = 0
    · simp [hz]
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hz)]
      calc |Real.sin (s * z)| ≤ |s * z| := Real.abs_sin_le_abs
        _ = |s| * |z| := abs_mul s z
  have htrunc_eq : ∀ ε : ℝ, 0 < ε →
      (∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * g z) =
        (2 * Complex.I) * ∫ z in Ioi ε, (f_real z : ℂ) := by
    intro ε hε
    have hsplit : {z : ℝ | ε < |z|} = Iio (-ε) ∪ Ioi ε := by
      ext z; simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · rw [abs_of_neg hz]
        exact ⟨fun h ↦ Or.inl (by linarith), fun h ↦ by rcases h with h | h <;> linarith⟩
      · simp [hε.not_gt]
      · rw [abs_of_pos hz]
        exact ⟨fun h ↦ Or.inr (by linarith), fun h ↦ by rcases h with h | h <;> linarith⟩
    have hdisj : Disjoint (Iio (-ε)) (Ioi ε) := by
      rw [Set.disjoint_left]; intro z h1 h2; simp only [mem_Iio, mem_Ioi] at h1 h2; linarith
    have hint_all : IntegrableOn (fun z : ℝ ↦ ((z : ℂ))⁻¹ * g z) {z : ℝ | ε < |z|} volume := by
      refine (schwartz_integrable_real g).integrableOn.bdd_mul (c := ε⁻¹)
        Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_abs).measurableSet]
        with z hz
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]; exact inv_anti₀ hε hz.le
    rw [hsplit] at hint_all
    have hint1 := hint_all.mono_set subset_union_left
    have hint2 := hint_all.mono_set subset_union_right
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    have hneg_part : (∫ z in Iio (-ε), ((z : ℂ))⁻¹ * g z) =
        ∫ z in Ioi ε, ((-z : ℂ))⁻¹ * g (-z) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Iio (-ε) = Ioi ε := by ext z; simp
      rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
      simp
    have hint_neg : IntegrableOn (fun z : ℝ ↦ ((-z : ℂ))⁻¹ * g (-z)) (Ioi ε) volume := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have h1 : IntegrableOn ((fun z : ℝ ↦ ((-z : ℂ))⁻¹ * g (-z)) ∘ Neg.neg)
          (Neg.neg ⁻¹' Ioi ε) volume := by
        have hpre2 : Neg.neg ⁻¹' Ioi ε = Iio (-ε) := by ext z; simp
        rw [hpre2]
        exact hint1.congr_fun (fun z _ ↦ by simp) measurableSet_Iio
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp h1
    rw [hneg_part, ← integral_add hint_neg hint2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : ε < z) ↦ ?_
    have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    simp only [hg_eq, gaussian1D_apply, f_real, neg_sq, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_neg]
    have hsin : Complex.exp (Complex.I * ((s : ℂ) * (z : ℂ))) -
        Complex.exp (Complex.I * ((s : ℂ) * -(z : ℂ))) =
        2 * Complex.I * ((Real.sin (s * z) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    calc ((-z : ℂ))⁻¹ *
          ((Real.exp (-z ^ 2) : ℂ) * Complex.exp (Complex.I * ((s : ℂ) * -(z : ℂ)))) +
          ((z : ℂ))⁻¹ *
            ((Real.exp (-z ^ 2) : ℂ) * Complex.exp (Complex.I * ((s : ℂ) * (z : ℂ))))
        = ((z : ℂ))⁻¹ * (Real.exp (-z ^ 2) : ℂ) *
            (Complex.exp (Complex.I * ((s : ℂ) * (z : ℂ))) -
              Complex.exp (Complex.I * ((s : ℂ) * -(z : ℂ)))) := by
          rw [inv_neg]; ring
      _ = ((z : ℂ))⁻¹ * (Real.exp (-z ^ 2) : ℂ) *
            (2 * Complex.I * ((Real.sin (s * z) : ℝ) : ℂ)) := by rw [hsin]
      _ = 2 * Complex.I * ((Real.exp (-z ^ 2) : ℂ) * (((Real.sin (s * z) : ℝ) : ℂ) / (z : ℂ))) := by
          ring
  have hf_meas : AEStronglyMeasurable (fun z : ℝ ↦ (f_real z : ℂ)) volume := by
    refine Complex.continuous_ofReal.measurable.comp_aemeasurable ?_ |>.aestronglyMeasurable
    fun_prop
  have hbound_int : Integrable (fun z : ℝ ↦ |s| * Real.exp (-z ^ 2)) volume := by
    simpa using (integrable_exp_neg_mul_sq zero_lt_one).const_mul |s|
  have hdom : Tendsto (fun ε : ℝ ↦ (2 * Complex.I) * ∫ z in Ioi ε, (f_real z : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 * Complex.I) * ∫ z in Ioi (0 : ℝ), (f_real z : ℂ))) := by
    refine Tendsto.const_mul _ ?_
    have hlim_ind := tendsto_integral_filter_of_dominated_convergence
      (F := fun (ε : ℝ) (z : ℝ) ↦ (Ioi ε).indicator (fun w : ℝ ↦ (f_real w : ℂ)) z)
      (f := (Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ (f_real w : ℂ)))
      (l := 𝓝[>] (0 : ℝ))
      (fun z : ℝ ↦ |s| * Real.exp (-z ^ 2))
      (eventually_nhdsWithin_of_forall fun ε _ ↦ hf_meas.indicator measurableSet_Ioi)
      (eventually_nhdsWithin_of_forall fun ε _ ↦ ae_of_all _ fun z ↦ by
        rw [norm_indicator_eq_indicator_norm]
        by_cases hz : z ∈ Ioi ε
        · rw [indicator_of_mem hz]; exact hf_bound z
        · rw [indicator_of_notMem hz]; positivity)
      hbound_int
      (ae_of_all _ fun z ↦ ?_)
    · rw [integral_indicator measurableSet_Ioi] at hlim_ind
      refine hlim_ind.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
      rw [integral_indicator measurableSet_Ioi]
    · by_cases hz : 0 < z
      · rw [indicator_of_mem (mem_Ioi.mpr hz)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hz)] with ε hε
        rw [indicator_of_mem (mem_Ioi.mpr hε)]
      · rw [indicator_of_notMem hz]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [indicator_of_notMem (by simp only [mem_Ioi]; linarith)]
  have heven : ∫ z in Ioi (0 : ℝ), f_real z = (1 / 2 : ℝ) * ∫ z : ℝ, f_real z := by
    have hf_real_int : Integrable f_real volume := by
      refine hbound_int.mono' ?_ ?_
      · fun_prop
      · filter_upwards with z; simpa using hf_bound z
    have hsplit_univ : (∫ z : ℝ, f_real z) =
        (∫ z in Iic (0 : ℝ), f_real z) + (∫ z in Ioi (0 : ℝ), f_real z) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_real_int.integrableOn hf_real_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hneg_iic : (∫ z in Iic (0 : ℝ), f_real z) = ∫ z in Ioi (0 : ℝ), f_real z := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext z; simp
      rw [← setIntegral_congr_set Iio_ae_eq_Iic, ← hpre]
      have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        f_real (Ioi (0 : ℝ))
      have h2 : (∫ x in Neg.neg ⁻¹' Ioi (0 : ℝ), f_real (-x)) =
          ∫ x in Neg.neg ⁻¹' Ioi (0 : ℝ), f_real x := by
        refine setIntegral_congr_fun (by measurability) fun z _ ↦ ?_
        simp [f_real, mul_neg, Real.sin_neg, neg_div_neg_eq]
      rw [← h2, h1]
    linarith
  have herf_eq : ∫ z : ℝ, f_real z = Real.pi * TauCeti.Real.erf (s / 2) := by
    have h := Asymptotics.integral_exp_neg_mul_sq_mul_sin_div_eq_pi_mul_erf (a := 1) zero_lt_one s
    simpa [f_real, Real.sqrt_one] using h
  have hlim_g : Tendsto (fun ε : ℝ ↦ ∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * g z)
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * (Real.pi : ℂ) * (TauCeti.Real.erf (s / 2) : ℂ))) := by
    refine (hdom.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (htrunc_eq ε hε).symm)).trans ?_
    have hofreal : (∫ z in Ioi (0 : ℝ), (f_real z : ℂ)) =
        ((∫ z in Ioi (0 : ℝ), f_real z : ℝ) : ℂ) := integral_ofReal
    rw [hofreal, heven, herf_eq, Complex.ofReal_mul, Complex.ofReal_mul]
    have hval : (2 * Complex.I) * (((1 / 2 : ℝ) : ℂ) * ((Real.pi : ℂ) *
        (TauCeti.Real.erf (s / 2) : ℂ))) =
        Complex.I * (Real.pi : ℂ) * (TauCeti.Real.erf (s / 2) : ℂ) := by
      push_cast; ring
    rw [hval]
  rw [← hg_eq]
  exact tendsto_nhds_unique (tendsto_pvTruncated1D g) hlim_g

private lemma norm_pvIntegral1D_gaussian_sub_le (N : ℕ) :
    ∃ C > 0, ∀ s : ℝ, 0 < s →
      ‖pvIntegral1D (fun z : ℝ ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ)‖ ≤ C * s ^ (-(N : ℝ)) := by
  refine ⟨Real.pi * ((N.factorial : ℝ) * 4 ^ N + 1), by positivity, fun s hs ↦ ?_⟩
  rw [pvIntegral1D_gaussian_cexp s]
  have hdiff : Complex.I * (Real.pi : ℂ) * (TauCeti.Real.erf (s / 2) : ℂ) -
      Complex.I * (Real.pi : ℂ) =
      -(Complex.I * (Real.pi : ℂ) * (TauCeti.Real.erfc (s / 2) : ℂ)) := by
    rw [TauCeti.Real.erfc_def, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hdiff, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have herfc_nn : 0 ≤ TauCeti.Real.erfc (s / 2) := by
    rw [TauCeti.Real.erfc_def]; linarith [TauCeti.Real.erf_le_one (s / 2)]
  rw [Real.norm_of_nonneg herfc_nn]
  have herfc_le_exp : TauCeti.Real.erfc (s / 2) ≤ Real.exp (-(s / 2) ^ 2) := by
    have hk := TauCeti.Real.erfc_le_komatsu (x := s / 2) (by linarith)
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hden : 2 ≤ Real.sqrt Real.pi * (s / 2 + Real.sqrt ((s / 2) ^ 2 + 4 / Real.pi)) := by
      have h1 : Real.sqrt (4 / Real.pi) ≤ s / 2 + Real.sqrt ((s / 2) ^ 2 + 4 / Real.pi) := by
        have : 4 / Real.pi ≤ (s / 2) ^ 2 + 4 / Real.pi := le_add_of_nonneg_left (sq_nonneg _)
        linarith [Real.sqrt_le_sqrt this]
      calc (2 : ℝ) = Real.sqrt Real.pi * Real.sqrt (4 / Real.pi) := by
            rw [← Real.sqrt_mul Real.pi_pos.le, mul_div_cancel₀ _ Real.pi_pos.ne',
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        _ ≤ Real.sqrt Real.pi * (s / 2 + Real.sqrt ((s / 2) ^ 2 + 4 / Real.pi)) :=
            mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
    have hpref : 2 / (Real.sqrt Real.pi * (s / 2 + Real.sqrt ((s / 2) ^ 2 + 4 / Real.pi))) ≤ 1 :=
      (div_le_one (by positivity)).mpr hden
    exact hk.trans (mul_le_of_le_one_left (Real.exp_pos _).le hpref)
  have hexp_le : Real.exp (-(s / 2) ^ 2) ≤ ((N.factorial : ℝ) * 4 ^ N + 1) * s ^ (-(N : ℝ)) := by
    by_cases hs1 : 1 ≤ s
    · have hx_nn : 0 ≤ (s / 2) ^ 2 := sq_nonneg _
      have hsum := Real.sum_le_exp_of_nonneg hx_nn (N + 1)
      have hterm : ((s / 2) ^ 2) ^ N / (N.factorial : ℝ) ≤ Real.exp ((s / 2) ^ 2) :=
        (Finset.single_le_sum (fun k _ ↦ by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans hsum
      have hx_pos : 0 < ((s / 2) ^ 2) ^ N := by positivity
      rw [Real.exp_neg]
      have hinv : (Real.exp ((s / 2) ^ 2))⁻¹ ≤ (N.factorial : ℝ) / ((s / 2) ^ 2) ^ N := by
        rw [le_div_iff₀ hx_pos, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
        rw [div_le_iff₀ (by positivity)] at hterm
        linarith
      have hpow_eq : (N.factorial : ℝ) / ((s / 2) ^ 2) ^ N =
          (N.factorial : ℝ) * 4 ^ N * s ^ (-(2 * N : ℝ)) := by
        rw [Real.rpow_neg hs.le]
        have h1 : ((s / 2) ^ 2) ^ N = s ^ (2 * N) / (4 : ℝ) ^ N := by
          calc ((s / 2) ^ 2) ^ N = (s ^ 2 / 4) ^ N := by ring
            _ = (s ^ 2) ^ N / (4 : ℝ) ^ N := div_pow _ _ _
            _ = s ^ (2 * N) / (4 : ℝ) ^ N := by rw [← pow_mul]
        rw [h1, div_div_eq_mul_div, div_eq_mul_inv]
        have h2 : s ^ ((2 * N : ℝ)) = s ^ (2 * N) := by
          rw [show (2 * N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        rw [h2]
      have hmono : s ^ (-(2 * N : ℝ)) ≤ s ^ (-(N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [Nat.cast_nonneg (α := ℝ) N])
      calc (Real.exp ((s / 2) ^ 2))⁻¹
          ≤ (N.factorial : ℝ) * 4 ^ N * s ^ (-(2 * N : ℝ)) := hpow_eq ▸ hinv
        _ ≤ (N.factorial : ℝ) * 4 ^ N * s ^ (-(N : ℝ)) := by gcongr
        _ ≤ ((N.factorial : ℝ) * 4 ^ N + 1) * s ^ (-(N : ℝ)) := by
            gcongr; linarith
    · push Not at hs1
      have h1_le : 1 ≤ s ^ (-(N : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1.le
        (by linarith [Nat.cast_nonneg (α := ℝ) N])
      calc Real.exp (-(s / 2) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        _ ≤ ((N.factorial : ℝ) * 4 ^ N + 1) * s ^ (-(N : ℝ)) := by
            nlinarith [show (0 : ℝ) ≤ (N.factorial : ℝ) * 4 ^ N by positivity]
  calc Real.pi * TauCeti.Real.erfc (s / 2)
      ≤ Real.pi * Real.exp (-(s / 2) ^ 2) := mul_le_mul_of_nonneg_left herfc_le_exp Real.pi_pos.le
    _ ≤ Real.pi * (((N.factorial : ℝ) * 4 ^ N + 1) * s ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_le Real.pi_pos.le
    _ = Real.pi * ((N.factorial : ℝ) * 4 ^ N + 1) * s ^ (-(N : ℝ)) := by ring

private lemma hadamard_unitInterval_bound (G : 𝓢(ℝ, ℂ)) (k p : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    (1 + |z|) ^ p *
      ‖iteratedFDeriv ℝ k (fun w : ℝ ↦ _root_.hadamardFactor G 0 w 1) z‖ ≤
      (2 : ℝ) ^ p * schwartzFunctional (k + 1) p G := by
  let h : ℝ → ℂ := fun u ↦ fderiv ℝ G u 1
  have hh_smooth : ContDiff ℝ ∞ h :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp
      ((G.smooth (⊤ : ℕ∞)).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))
  let f : I → ℝ → ℂ := fun t w ↦ h ((t : ℝ) • w)
  have hf_smooth : ∀ t : I, ContDiffOn ℝ ∞ (f t) univ := by
    intro t
    have h1 : ContDiff ℝ ∞ (fun w : ℝ ↦ h ((t : ℝ) • w)) :=
      hh_smooth.comp (contDiff_id.const_smul (t : ℝ))
    exact h1.contDiffOn
  have hjets : ∀ m : ℕ, ContinuousOn (fun q : I × ℝ ↦ iteratedFDeriv ℝ m (f q.1) q.2)
      (univ ×ˢ univ) := by
    intro m
    have heq : (fun q : I × ℝ ↦ iteratedFDeriv ℝ m (f q.1) q.2) =
        fun q : I × ℝ ↦ (q.1 : ℝ) ^ m • iteratedFDeriv ℝ m h ((q.1 : ℝ) • q.2) := by
      funext q
      exact congrFun (iteratedFDeriv_comp_const_smul (i := m) (q.1 : ℝ)
        (hh_smooth.of_le (WithTop.coe_le_coe.mpr le_top))) q.2
    rw [heq]
    refine Continuous.continuousOn ?_
    have hcont_m := hh_smooth.continuous_iteratedFDeriv (m := m) (by simp)
    exact ((continuous_subtype_val.comp continuous_fst).pow m).smul
      (hcont_m.comp ((continuous_subtype_val.comp continuous_fst).smul continuous_snd))
  have hrep : (fun w : ℝ ↦ _root_.hadamardFactor G 0 w 1) = fun w : ℝ ↦ ∫ t : I, f t w := by
    ext w
    have h1 : _root_.hadamardFactor G 0 w 1 =
        ∫ t in Icc (0 : ℝ) 1, fderiv ℝ G (0 + t • (w - 0)) 1 := by
      rw [hadamardFactor_eq_integral_Icc]
      have hint_Icc :
          IntegrableOn (fun t : ℝ ↦ fderiv ℝ G (0 + t • (w - 0))) (Icc (0 : ℝ) 1) volume := by
        refine (((G.smooth (⊤ : ℕ∞)).fderiv_right
          (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous.comp ?_).integrableOn_Icc
        fun_prop
      dsimp only
      exact ContinuousLinearMap.integral_apply hint_Icc (1 : ℝ)
    have h2 : (∫ t in Icc (0 : ℝ) 1, fderiv ℝ G (0 + t • (w - 0)) 1) = ∫ t : I, f t w := by
      have hmp := unitInterval.measurePreserving_coe
      have hemb : MeasurableEmbedding ((↑) : I → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Icc
      have hpre : ((↑) : I → ℝ) ⁻¹' Icc (0 : ℝ) 1 = univ := by ext t; simp
      have h3 := hmp.setIntegral_preimage_emb hemb (fun u ↦ fderiv ℝ G (0 + u • (w - 0)) 1)
        (Icc (0 : ℝ) 1)
      rw [hpre, setIntegral_univ, Measure.restrict_restrict measurableSet_Icc, inter_self] at h3
      refine h3.symm.trans (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
      dsimp only [f, h]
      rw [zero_add, sub_zero]
    rw [h1, h2]
  rw [hrep, TauCeti.iteratedFDeriv_integral_of_continuous_jets isOpen_univ hf_smooth hjets k
    (mem_univ z)]
  have hnorm_le : ‖∫ t : I, iteratedFDeriv ℝ k (f t) z‖ ≤
      schwartzFunctional (k + 1) p G := by
    have hpt : ∀ t : I, ‖iteratedFDeriv ℝ k (f t) z‖ ≤ schwartzFunctional (k + 1) p G := by
      intro t
      have h1 : iteratedFDeriv ℝ k (f t) z = (t : ℝ) ^ k • iteratedFDeriv ℝ k h ((t : ℝ) • z) :=
        congrFun (iteratedFDeriv_comp_const_smul (i := k) (t : ℝ)
          (hh_smooth.of_le (WithTop.coe_le_coe.mpr le_top))) z
      rw [h1, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg t.2.1]
      have ht_pow : (t : ℝ) ^ k ≤ 1 := pow_le_one₀ t.2.1 t.2.2
      have hderiv_1 : ‖iteratedFDeriv ℝ k h ((t : ℝ) • z)‖ ≤
          ‖iteratedFDeriv ℝ (k + 1) G ((t : ℝ) • z)‖ := by
        have happly : h = (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)) ∘ fderiv ℝ G := rfl
        rw [happly, (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).iteratedFDeriv_comp_left
          ((G.smooth (⊤ : ℕ∞)).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt
          (WithTop.coe_le_coe.mpr le_top)]
        refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
        have happ : ‖ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
          simpa using L.le_opNorm (1 : ℝ)
        rw [norm_iteratedFDeriv_fderiv_eq (G : ℝ → ℂ) k ((t : ℝ) • z)]
        nlinarith [norm_nonneg (iteratedFDeriv ℝ (k + 1) G ((t : ℝ) • z))]
      have hsf :=
        norm_iteratedFDeriv_le_schwartzFunctional G (le_rfl : k + 1 ≤ k + 1) p ((t : ℝ) • z)
      have h1_le : (1 : ℝ) ≤ (1 + ‖(t : ℝ) • z‖) ^ p :=
        one_le_pow₀ (by linarith [norm_nonneg ((t : ℝ) • z)])
      calc (t : ℝ) ^ k * ‖iteratedFDeriv ℝ k h ((t : ℝ) • z)‖
          ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) G ((t : ℝ) • z)‖ :=
            mul_le_mul ht_pow hderiv_1 (norm_nonneg _) zero_le_one
        _ ≤ (1 + ‖(t : ℝ) • z‖) ^ p * ‖iteratedFDeriv ℝ (k + 1) G ((t : ℝ) • z)‖ := by
            nlinarith [norm_nonneg (iteratedFDeriv ℝ (k + 1) G ((t : ℝ) • z))]
        _ ≤ schwartzFunctional (k + 1) p G := hsf
    calc ‖∫ t : I, iteratedFDeriv ℝ k (f t) z‖
        ≤ ∫ t : I, ‖iteratedFDeriv ℝ k (f t) z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : I, schwartzFunctional (k + 1) p G := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const _) (ae_of_all _ hpt)
      _ = schwartzFunctional (k + 1) p G := by
          rw [integral_const, probReal_univ, one_smul]
  have h1z : (1 + |z|) ^ p ≤ (2 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
  exact mul_le_mul h1z hnorm_le (norm_nonneg _) (by positivity)

private lemma iteratedDeriv_inv_eq :
    ∀ (N : ℕ) (u : ℝ), u ≠ 0 →
      iteratedDeriv N (fun x : ℝ ↦ x⁻¹) u =
        (-1 : ℝ) ^ N * (N.factorial : ℝ) * (u ^ (N + 1))⁻¹
  | 0, u, _ => by simp
  | N + 1, u, hu => by
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv N (fun x : ℝ ↦ x⁻¹) =ᶠ[𝓝 u]
          fun x : ℝ ↦ (-1 : ℝ) ^ N * (N.factorial : ℝ) * (x ^ (N + 1))⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hu] with x hx; exact iteratedDeriv_inv_eq N x hx
      rw [hev.deriv_eq]
      have hd1 : HasDerivAt (fun x : ℝ ↦ (x ^ (N + 1))⁻¹)
          (-(((N + 1 : ℕ) : ℝ) * u ^ N * 1) / (u ^ (N + 1)) ^ 2) u :=
        ((hasDerivAt_id u).pow (N + 1)).inv (pow_ne_zero _ hu)
      rw [(hd1.const_mul ((-1 : ℝ) ^ N * (N.factorial : ℝ))).deriv]
      field_simp [hu]; rw [Nat.factorial_succ, pow_succ]; push_cast; ring

private lemma hadamard_away_bound (G : 𝓢(ℝ, ℂ)) (hG0 : G 0 = 0) (k p : ℕ) {z : ℝ} (hz : 1 ≤ |z|) :
    (1 + |z|) ^ p *
      ‖iteratedFDeriv ℝ k (fun w : ℝ ↦ _root_.hadamardFactor G 0 w 1) z‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i.factorial : ℝ) + 1) *
        schwartzFunctional (k + 1) p G := by
  let C : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i.factorial : ℝ)
  have hopen : IsOpen {w : ℝ | 1 / 2 < |w|} := isOpen_lt continuous_const continuous_abs
  have hz_mem : z ∈ {w : ℝ | 1 / 2 < |w|} := by simp only [mem_ofPred_eq]; linarith
  have heq_on : EqOn (fun w : ℝ ↦ _root_.hadamardFactor G 0 w 1)
      (fun w : ℝ ↦ ((w : ℂ))⁻¹ * G w) {w : ℝ | 1 / 2 < |w|} := by
    intro w (hw : 1 / 2 < |w|)
    have hw0 : w ≠ 0 := abs_pos.mp (by linarith)
    have h1 := ContDiff.sub_eq_hadamardFactor_apply G (schwartz_contDiff G 1 (by norm_num)) 0 w
    rw [hG0, sub_zero, sub_zero] at h1
    have h2 : _root_.hadamardFactor G 0 w w = (w : ℂ) * _root_.hadamardFactor G 0 w 1 := by
      have hsm : _root_.hadamardFactor G 0 w w = _root_.hadamardFactor G 0 w (w • (1 : ℝ)) := by
        simp
      rw [hsm, ContinuousLinearMap.map_smul_of_tower, Algebra.smul_def, Complex.coe_algebraMap]
    dsimp only
    rw [h1, h2, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hw0)]
  have hinv_contDiffAt : ∀ w ∈ {w : ℝ | 1 / 2 < |w|},
      ContDiffAt ℝ ∞ (fun x : ℝ ↦ ((x : ℂ))⁻¹) w := by
    intro w (hw : 1 / 2 < |w|)
    have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp (by linarith))
    exact Complex.ofRealCLM.contDiff.contDiffAt.inv hw0
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hopen.uniqueDiffOn
      (((ContDiff.contDiff_hadamardFactor G (G.smooth (⊤ : ℕ∞)) 0).clm_apply
        contDiff_const).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt hz_mem,
    iteratedFDerivWithin_congr heq_on hz_mem]
  have hleib : ‖iteratedFDerivWithin ℝ k (fun w : ℝ ↦ ((w : ℂ))⁻¹ * G w)
      {w : ℝ | 1 / 2 < |w|} z‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w : ℝ ↦ ((w : ℂ))⁻¹) z‖ *
          ‖iteratedFDeriv ℝ (k - i) G z‖ := by
    have h1 := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (𝕜' := ℂ)
      (f := fun w : ℝ ↦ ((w : ℂ))⁻¹) (g := (G : ℝ → ℂ))
      (fun w hw ↦ (hinv_contDiffAt w hw).contDiffWithinAt)
      ((G.smooth (⊤ : ℕ∞)).contDiffOn) hopen.uniqueDiffOn hz_mem (n := k)
      (WithTop.coe_le_coe.mpr le_top)
    simpa only [smul_eq_mul,
      iteratedFDerivWithin_eq_iteratedFDeriv hopen.uniqueDiffOn
        ((hinv_contDiffAt z hz_mem).of_le (WithTop.coe_le_coe.mpr le_top)) hz_mem,
      iteratedFDerivWithin_eq_iteratedFDeriv hopen.uniqueDiffOn
        ((G.smooth (⊤ : ℕ∞)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hz_mem] using h1
  calc (1 + |z|) ^ p * ‖iteratedFDerivWithin ℝ k (fun w : ℝ ↦ ((w : ℂ))⁻¹ * G w)
        {w : ℝ | 1 / 2 < |w|} z‖
      ≤ (1 + |z|) ^ p * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w : ℝ ↦ ((w : ℂ))⁻¹) z‖ *
            ‖iteratedFDeriv ℝ (k - i) G z‖ :=
        mul_le_mul_of_nonneg_left hleib (by positivity)
    _ = ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w : ℝ ↦ ((w : ℂ))⁻¹) z‖ *
            ((1 + |z|) ^ p * ‖iteratedFDeriv ℝ (k - i) G z‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * (i.factorial : ℝ) * schwartzFunctional (k + 1) p G := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hinv_norm : ‖iteratedFDeriv ℝ i (fun w : ℝ ↦ ((w : ℂ))⁻¹) z‖ ≤ (i.factorial : ℝ) := by
          have hz0 : z ≠ 0 := abs_pos.mp (by linarith)
          have hfn : (fun w : ℝ ↦ ((w : ℂ))⁻¹) = Complex.ofRealCLM ∘ (fun w : ℝ ↦ w⁻¹) := by
            ext w; simp
          rw [hfn, Complex.ofRealCLM.iteratedFDeriv_comp_left (f := fun w : ℝ ↦ w⁻¹)
            ((contDiffAt_id.inv hz0).of_le (WithTop.coe_le_coe.mpr le_top))
            (WithTop.coe_le_coe.mpr le_top)]
          refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
          have hclm_le : ‖Complex.ofRealCLM‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
            simp
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
            iteratedDeriv_inv_eq i z hz0, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, Nat.abs_cast, abs_inv, abs_pow]
          have hpow1 : 1 ≤ |z| ^ (i + 1) := one_le_pow₀ hz
          have hinv_r : (i.factorial : ℝ) * (|z| ^ (i + 1))⁻¹ ≤ (i.factorial : ℝ) := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) i.factorial]
          nlinarith [show 0 ≤ (i.factorial : ℝ) * (|z| ^ (i + 1))⁻¹ by positivity]
        have hsf := norm_iteratedFDeriv_le_schwartzFunctional G
          (Nat.sub_le k i |>.trans (Nat.le_succ k)) p z
        rw [Real.norm_eq_abs] at hsf
        exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_norm (by positivity)) hsf
          (by positivity) (by positivity)
    _ = C * schwartzFunctional (k + 1) p G := by rw [← Finset.sum_mul]
    _ ≤ (C + 1) * schwartzFunctional (k + 1) p G := by
        have := schwartzFunctional_nonneg (k + 1) p G
        gcongr
        linarith

private noncomputable def schwartzDivIdOfZero (G : 𝓢(ℝ, ℂ)) (hG0 : G 0 = 0) : 𝓢(ℝ, ℂ) where
  toFun z := _root_.hadamardFactor G 0 z 1
  smooth' :=
    ((ContDiff.contDiff_hadamardFactor G (G.smooth (⊤ : ℕ∞)) 0).clm_apply contDiff_const)
  decay' p k := by
    let C := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i.factorial : ℝ) + 1
    refine ⟨max ((2 : ℝ) ^ p) C * schwartzFunctional (k + 1) p G, fun z ↦ ?_⟩
    rw [Real.norm_eq_abs]
    have hzp : |z| ^ p ≤ (1 + |z|) ^ p :=
      pow_le_pow_left₀ (abs_nonneg z) (by linarith [abs_nonneg z]) p
    refine (mul_le_mul_of_nonneg_right hzp (norm_nonneg _)).trans ?_
    by_cases hz : |z| ≤ 1
    · exact (hadamard_unitInterval_bound G k p hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (schwartzFunctional_nonneg _ _ _))
    · push Not at hz
      exact (hadamard_away_bound G hG0 k p hz.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (schwartzFunctional_nonneg _ _ _))

private lemma schwartzDivIdOfZero_apply_ne {G : 𝓢(ℝ, ℂ)} (hG0 : G 0 = 0) {z : ℝ} (hz : z ≠ 0) :
    schwartzDivIdOfZero G hG0 z = ((z : ℂ))⁻¹ * G z := by
  change _root_.hadamardFactor G 0 z 1 = ((z : ℂ))⁻¹ * G z
  have h1 := ContDiff.sub_eq_hadamardFactor_apply G (schwartz_contDiff G 1 (by norm_num)) 0 z
  rw [hG0, sub_zero, sub_zero] at h1
  have h3 : _root_.hadamardFactor G 0 z z = (z : ℂ) * _root_.hadamardFactor G 0 z 1 := by
    have hsm : _root_.hadamardFactor G 0 z z = _root_.hadamardFactor G 0 z (z • (1 : ℝ)) := by simp
    rw [hsm, ContinuousLinearMap.map_smul_of_tower, Algebra.smul_def, Complex.coe_algebraMap]
  rw [h1, h3, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hz)]

private lemma schwartzFunctional_schwartzDivIdOfZero_le (k p : ℕ) :
    ∃ C > 0, ∀ (G : 𝓢(ℝ, ℂ)) (hG0 : G 0 = 0),
      schwartzFunctional k p (schwartzDivIdOfZero G hG0) ≤ C * schwartzFunctional (k + 1) p G := by
  let C_tot : ℝ := max ((2 : ℝ) ^ p)
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i.factorial : ℝ) + 1)
  refine ⟨C_tot, by positivity, fun G hG0 ↦ ?_⟩
  change (⨆ (j : Fin (k + 1)) (z : ℝ),
    (1 + ‖z‖) ^ p * ‖iteratedFDeriv ℝ j.1 (schwartzDivIdOfZero G hG0) z‖) ≤
    C_tot * schwartzFunctional (k + 1) p G
  refine ciSup_le fun j ↦ ciSup_le fun z ↦ ?_
  rw [Real.norm_eq_abs]
  have hj_le : j.1 ≤ k := Nat.le_of_lt_succ j.2
  have hsf_mono := schwartzFunctional_mono_order (Nat.add_le_add_right hj_le 1) p G
  by_cases hz : |z| ≤ 1
  · calc (1 + |z|) ^ p * ‖iteratedFDeriv ℝ j.1 (schwartzDivIdOfZero G hG0) z‖
        ≤ (2 : ℝ) ^ p * schwartzFunctional (j.1 + 1) p G := hadamard_unitInterval_bound G j.1 p hz
      _ ≤ (2 : ℝ) ^ p * schwartzFunctional (k + 1) p G := by gcongr
      _ ≤ C_tot * schwartzFunctional (k + 1) p G :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (schwartzFunctional_nonneg _ _ _)
  · push Not at hz
    have hsum_le : (∑ i ∈ Finset.range (j.1 + 1), (j.1.choose i : ℝ) * (i.factorial : ℝ) + 1) ≤
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i.factorial : ℝ) + 1) := by
      have h1 : (∑ i ∈ Finset.range (j.1 + 1), (j.1.choose i : ℝ) * (i.factorial : ℝ)) ≤
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i.factorial : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.add_le_add_right hj_le 1)) fun _ _ _ ↦ by positivity).trans ?_
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hch : j.1.choose i ≤ k.choose i := Nat.choose_le_choose i hj_le
        gcongr
      linarith
    calc (1 + |z|) ^ p * ‖iteratedFDeriv ℝ j.1 (schwartzDivIdOfZero G hG0) z‖
        ≤ (∑ i ∈ Finset.range (j.1 + 1), (j.1.choose i : ℝ) * (i.factorial : ℝ) + 1) *
            schwartzFunctional (j.1 + 1) p G := hadamard_away_bound G hG0 j.1 p hz.le
      _ ≤ (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i.factorial : ℝ) + 1) *
            schwartzFunctional (k + 1) p G := by
          have := schwartzFunctional_nonneg (j.1 + 1) p G
          gcongr
      _ ≤ C_tot * schwartzFunctional (k + 1) p G :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (schwartzFunctional_nonneg _ _ _)

private lemma integral_schwartz_cexp_linear_bound (N : ℕ) :
    ∃ C > 0, ∀ (H : 𝓢(ℝ, ℂ)) {s : ℝ}, 0 < s →
      ‖∫ z : ℝ, H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))‖ ≤
        C * schwartzFunctional N 2 H * s ^ (-(N : ℝ)) := by
  let I2 : ℝ := ∫ z : ℝ, (1 + |z|) ^ (-2 : ℝ)
  have hI2_pos : 0 < I2 := by
    have hint : Integrable (fun z : ℝ ↦ (1 + |z|) ^ (-2 : ℝ)) volume := by
      simpa [Real.norm_eq_abs] using (integrable_one_add_norm_rpow_neg (E := ℝ))
    have hcont : Continuous (fun z : ℝ ↦ (1 + |z|) ^ (-2 : ℝ)) :=
      Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inl (by positivity))
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hint (fun z ↦ by positivity)
      (x := 0) (by norm_num)
  refine ⟨I2 + 1, by positivity, ?_⟩
  have hstep : ∀ (u : 𝓢(ℝ, ℂ)) {s : ℝ}, 0 < s →
      (∫ z : ℝ, u z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) =
        (Complex.I * (s : ℂ))⁻¹ *
          ∫ z : ℝ, (-deriv u z) * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) := by
    intro u s hs
    let E_exp : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))
    have hE_cont : Continuous E_exp := by fun_prop
    have hd_u : ∀ z : ℝ, HasDerivAt (u : ℝ → ℂ) (deriv u z) z := fun z ↦
      ((u.smooth (⊤ : ℕ∞)).differentiable (by norm_cast) z).hasDerivAt
    have hd_exp : ∀ z : ℝ, HasDerivAt E_exp (Complex.I * (s : ℂ) * E_exp z) z := by
      intro z
      have h1 : HasDerivAt (fun w : ℝ ↦ Complex.I * ((s * w : ℝ) : ℂ)) (Complex.I * (s : ℂ)) z := by
        have hlin : HasDerivAt (fun w : ℝ ↦ ((s * w : ℝ) : ℂ)) (s : ℂ) z := by
          simpa using ((hasDerivAt_id z).const_mul s).ofReal_comp
        simpa using hlin.const_mul Complex.I
      simpa [E_exp, mul_comm] using h1.cexp
    have hw_int : Integrable (fun z : ℝ ↦ deriv u z * E_exp z) volume := by
      let w : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ u
      have hw : (w : ℝ → ℂ) = deriv u := funext fun z ↦ by simp [w]
      rw [← hw]
      have h1 := (schwartz_integrable_real w).bdd_mul (c := 1) hE_cont.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simp [E_exp, Complex.norm_exp])
      simpa only [mul_comm] using h1
    have hu_exp_int : Integrable (fun z : ℝ ↦ u z * E_exp z) volume := by
      have h1 := (schwartz_integrable_real u).bdd_mul (c := 1) hE_cont.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simp [E_exp, Complex.norm_exp])
      simpa only [mul_comm] using h1
    have h_ibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := (u : ℝ → ℂ)) (u' := deriv u) (v := E_exp)
      (v' := fun z ↦ Complex.I * (s : ℂ) * E_exp z)
      (fun z _ ↦ hd_u z) (fun z _ ↦ hd_exp z)
      (by
        change Integrable (fun z : ℝ ↦ u z * (Complex.I * (s : ℂ) * E_exp z)) volume
        have heq_mul : (fun z : ℝ ↦ u z * (Complex.I * (s : ℂ) * E_exp z)) =
            fun z : ℝ ↦ (Complex.I * (s : ℂ)) * (u z * E_exp z) := funext fun z ↦ by ring
        rw [heq_mul]; exact hu_exp_int.const_mul _)
      hw_int hu_exp_int
    have h_is0 : Complex.I * (s : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')
    have hlin1 : (∫ z : ℝ, u z * (Complex.I * (s : ℂ) * E_exp z)) =
        (Complex.I * (s : ℂ)) * ∫ z : ℝ, u z * E_exp z := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have hlin2 : (∫ z : ℝ, (-deriv u z) * E_exp z) = -(∫ z : ℝ, deriv u z * E_exp z) := by
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [hlin1] at h_ibp
    rw [hlin2, ← h_ibp, inv_mul_cancel_left₀ h_is0]
  have hiter : ∀ (m : ℕ) (H : 𝓢(ℝ, ℂ)) {s : ℝ}, 0 < s →
      ∃ H_m : 𝓢(ℝ, ℂ),
        schwartzFunctional 0 2 H_m ≤ schwartzFunctional m 2 H ∧
        (∫ z : ℝ, H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) =
          ((Complex.I * (s : ℂ))⁻¹) ^ m *
            ∫ z : ℝ, H_m z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) := by
    intro m
    induction m with
    | zero =>
      intro H s _
      exact ⟨H, le_rfl, by simp⟩
    | succ m ih =>
      intro H s hs
      let H1 : 𝓢(ℝ, ℂ) := -(SchwartzMap.derivCLM ℝ ℂ H)
      have hH1_fn : ∀ z : ℝ, H1 z = -deriv H z := fun z ↦ by
        change -(SchwartzMap.derivCLM ℝ ℂ H z) = -deriv H z
        simp [SchwartzMap.derivCLM_apply]
      have hH1_sf : schwartzFunctional m 2 H1 ≤ schwartzFunctional (m + 1) 2 H := by
        change (⨆ (j : Fin (m + 1)) (z : ℝ),
          (1 + ‖z‖) ^ 2 * ‖iteratedFDeriv ℝ j.1 H1 z‖) ≤ schwartzFunctional (m + 1) 2 H
        refine ciSup_le fun j ↦ ciSup_le fun z ↦ ?_
        have hderiv_norm : ‖iteratedFDeriv ℝ j.1 H1 z‖ = ‖iteratedFDeriv ℝ (j.1 + 1) H z‖ := by
          have hfn : (H1 : ℝ → ℂ) = -(fun w : ℝ ↦ fderiv ℝ H w 1) := by
            ext w
            change -(SchwartzMap.derivCLM ℝ ℂ H w) = -(fderiv ℝ H w 1)
            rw [SchwartzMap.derivCLM_apply, fderiv_eq_smul_deriv]
            simp
          change ‖iteratedFDeriv ℝ j.1 (H1 : ℝ → ℂ) z‖ = ‖iteratedFDeriv ℝ (j.1 + 1) H z‖
          rw [hfn, iteratedFDeriv_neg_apply, norm_neg,
            ← norm_iteratedFDeriv_fderiv_eq (H : ℝ → ℂ) j.1 z]
          have h1 : ∀ v : Fin j.1 → ℝ,
              iteratedFDeriv ℝ j.1 (fun w : ℝ ↦ fderiv ℝ H w (1 : ℝ)) z v =
                ((iteratedFDeriv ℝ j.1 (fderiv ℝ H) z) v) (1 : ℝ) := by
            intro v
            have h2 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).iteratedFDeriv_comp_left
              (f := fderiv ℝ (H : ℝ → ℂ))
              (((H.smooth (⊤ : ℕ∞)).fderiv_right
                (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt (x := z))
              (WithTop.coe_le_coe.mpr le_top) (i := j.1)
            exact congrFun (congrArg DFunLike.coe h2) v
          have hclm_1 : ∀ L : ℝ →L[ℝ] ℂ, ‖L 1‖ = ‖L‖ := fun L ↦ by
            refine le_antisymm ?_ ?_
            · simpa using L.le_opNorm (1 : ℝ)
            · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
              have hx : L x = x • L 1 := by rw [← map_smul, smul_eq_mul, mul_one]
              rw [hx, norm_smul, Real.norm_eq_abs, mul_comm]
          refine le_antisymm ?_ ?_
          · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
            rw [h1 v, hclm_1]
            exact (iteratedFDeriv ℝ j.1 (fderiv ℝ H) z).le_opNorm v
          · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
            rw [← hclm_1, ← h1 v]
            exact (iteratedFDeriv ℝ j.1 (fun w : ℝ ↦ fderiv ℝ H w (1 : ℝ)) z).le_opNorm v
        rw [hderiv_norm]
        exact norm_iteratedFDeriv_le_schwartzFunctional H
          (Nat.add_le_add_right (Nat.le_of_lt_succ j.2) 1) 2 z
      obtain ⟨H_m, hHm_sf, hHm_eq⟩ := ih H1 hs
      refine ⟨H_m, hHm_sf.trans hH1_sf, ?_⟩
      have hint_H1 : (∫ z : ℝ, (-deriv H z) * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) =
          ∫ z : ℝ, H1 z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) :=
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hH1_fn z])
      rw [hstep H hs, hint_H1, hHm_eq, pow_succ', ← mul_assoc]
  intro H s hs
  obtain ⟨H_N, hHN_sf, hHN_eq⟩ := hiter N H hs
  rw [hHN_eq, norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hs.le]
  have hint_le : ‖∫ z : ℝ, H_N z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))‖ ≤
      I2 * schwartzFunctional 0 2 H_N := by
    have hpt : ∀ z : ℝ,
        ‖H_N z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))‖ ≤
          schwartzFunctional 0 2 H_N * (1 + |z|) ^ (-2 : ℝ) := by
      intro z
      rw [norm_mul, Complex.norm_exp, mul_re, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im]
      simp only [zero_mul, one_mul, zero_sub, neg_zero, Real.exp_zero, mul_one]
      have hsf := norm_apply_le_schwartzFunctional H_N 0 2 z
      rw [Real.norm_eq_abs] at hsf
      have hpos : 0 < (1 + |z|) ^ (2 : ℕ) := by positivity
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hsf
    calc ‖∫ z : ℝ, H_N z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))‖
        ≤ ∫ z : ℝ, ‖H_N z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : ℝ, schwartzFunctional 0 2 H_N * (1 + |z|) ^ (-2 : ℝ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ?_ (ae_of_all _ hpt)
          simpa [Real.norm_eq_abs] using
            (integrable_one_add_norm_rpow_neg (E := ℝ)).const_mul _
      _ = I2 * schwartzFunctional 0 2 H_N := by rw [integral_const_mul, mul_comm]
  have hsf_nn := schwartzFunctional_nonneg N 2 H
  have hs_pow_nn : 0 ≤ s ^ (-(N : ℝ)) := by positivity
  calc s ^ (-(N : ℝ)) * ‖∫ z : ℝ, H_N z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))‖
      ≤ s ^ (-(N : ℝ)) * (I2 * schwartzFunctional 0 2 H_N) :=
        mul_le_mul_of_nonneg_left hint_le hs_pow_nn
    _ ≤ s ^ (-(N : ℝ)) * (I2 * schwartzFunctional N 2 H) := by gcongr
    _ ≤ (I2 + 1) * schwartzFunctional N 2 H * s ^ (-(N : ℝ)) := by nlinarith

/-- Quantitative one-dimensional principal-value oscillatory bound (`Lemma 3`, display
`(\ref{z-asymp})`):
for $F \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, $N \ge 0$, and $s > 0$,
$$
\left|\mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{z} F(z) e^{i s z}\,dz - i\pi F(0)\right|
  \le C_N |F|_{N+1,2}\, s^{-N}.
$$ -/
theorem norm_pvIntegral1D_cexp_sub_le_uniform (N : ℕ) :
    ∃ C > 0, ∀ (F : 𝓢(ℝ, ℂ)) {s : ℝ}, 0 < s →
      ‖pvIntegral1D (fun z : ℝ ↦ F z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * F 0‖ ≤
        C * schwartzFunctional (N + 1) 2 F * s ^ (-(N : ℝ)) := by
  obtain ⟨Cg, hCg, hgauss⟩ := norm_pvIntegral1D_gaussian_sub_le N
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := schwartzFunctional_schwartzDivIdOfZero_le N 2
  obtain ⟨Cint, hCint, hint⟩ := integral_schwartz_cexp_linear_bound N
  have hgsf := schwartzFunctional_nonneg (N + 1) 2 gaussian1D
  let C_tot : ℝ := Cg + Cint * Cdiv * (1 + schwartzFunctional (N + 1) 2 gaussian1D)
  refine ⟨C_tot, by positivity, fun F {s} hs ↦ ?_⟩
  let G : 𝓢(ℝ, ℂ) := F - F 0 • gaussian1D
  have hG0 : G 0 = 0 := by simp [G, gaussian1D_apply]
  let H : 𝓢(ℝ, ℂ) := schwartzDivIdOfZero G hG0
  have hpv_split :
      pvIntegral1D (fun z : ℝ ↦ F z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) =
        F 0 * pvIntegral1D
            (fun z : ℝ ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) +
          pvIntegral1D (fun z : ℝ ↦ G z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) := by
    have heq : (fun z : ℝ ↦ F z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) =
        fun z : ℝ ↦ (F 0 * (gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) +
          G z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) := by
      ext z; simp only [G, sub_apply, smul_apply, smul_eq_mul]; ring
    let F_osc : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
      (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) F
    let Ga_osc : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
      (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) gaussian1D
    let G_osc : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
      (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) G
    have htg := hasTemperateGrowth_cexp_linear s
    have hF_osc : (F_osc : ℝ → ℂ) =
        fun z ↦ F z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) :=
      funext fun z ↦ by rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, mul_comm]
    have hGa_osc : (Ga_osc : ℝ → ℂ) =
        fun z ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) :=
      funext fun z ↦ by rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, mul_comm]
    have hG_osc : (G_osc : ℝ → ℂ) =
        fun z ↦ G z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) :=
      funext fun z ↦ by rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, mul_comm]
    rw [← hF_osc, ← hGa_osc, ← hG_osc]
    refine tendsto_nhds_unique (tendsto_pvTruncated1D F_osc) ?_
    refine (((tendsto_pvTruncated1D Ga_osc).const_mul (F 0)).add
      (tendsto_pvTruncated1D G_osc)).congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have hint1 : IntegrableOn (fun z : ℝ ↦ ((z : ℂ))⁻¹ * Ga_osc z) {z : ℝ | ε < |z|} volume := by
      refine (schwartz_integrable_real Ga_osc).integrableOn.bdd_mul (c := ε⁻¹)
        Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_abs).measurableSet]
        with z hz
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]; exact inv_anti₀ hε hz.le
    have hint2 : IntegrableOn (fun z : ℝ ↦ ((z : ℂ))⁻¹ * G_osc z) {z : ℝ | ε < |z|} volume := by
      refine (schwartz_integrable_real G_osc).integrableOn.bdd_mul (c := ε⁻¹)
        Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_abs).measurableSet]
        with z hz
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]; exact inv_anti₀ hε hz.le
    rw [← integral_const_mul, ← integral_add (hint1.const_mul _) hint2]
    refine setIntegral_congr_fun (isOpen_lt continuous_const continuous_abs).measurableSet
      fun z _ ↦ ?_
    rw [hF_osc, hGa_osc, hG_osc, heq]; ring
  have hpv_G_eq :
      pvIntegral1D (fun z : ℝ ↦ G z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) =
        ∫ z : ℝ, H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) := by
    have hE_cont : Continuous (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) := by
      fun_prop
    have hintH :
        Integrable (fun z : ℝ ↦ H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) volume := by
      have h1 := (schwartz_integrable_real H).bdd_mul (c := 1) hE_cont.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simp [Complex.norm_exp])
      simpa only [mul_comm] using h1
    let G_osc : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
      (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) G
    have htg := hasTemperateGrowth_cexp_linear s
    have hG_osc : (G_osc : ℝ → ℂ) =
        fun z ↦ G z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) :=
      funext fun z ↦ by rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, mul_comm]
    have hlim_H : Tendsto (fun ε : ℝ ↦ ∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * G_osc z)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ z : ℝ, H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)))) := by
      have hdom_H := tendsto_integral_filter_of_dominated_convergence
        (F := fun (ε : ℝ) (z : ℝ) ↦
          {w : ℝ | ε < |w|}.indicator
            (fun w : ℝ ↦ H w * Complex.exp (Complex.I * ((s * w : ℝ) : ℂ))) z)
        (f := fun z : ℝ ↦ H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)))
        (l := 𝓝[>] (0 : ℝ))
        (fun z : ℝ ↦ ‖H z‖)
        (eventually_nhdsWithin_of_forall fun ε _ ↦
          hintH.aestronglyMeasurable.indicator
            (isOpen_lt continuous_const continuous_abs).measurableSet)
        (eventually_nhdsWithin_of_forall fun ε _ ↦ ae_of_all _ fun z ↦ by
          rw [norm_indicator_eq_indicator_norm]
          by_cases hz : z ∈ {w : ℝ | ε < |w|}
          · rw [indicator_of_mem hz]; simp [Complex.norm_exp]
          · rw [indicator_of_notMem hz]; positivity)
        (schwartz_integrable_real H).norm
        ?_
      · refine hdom_H.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
        rw [integral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet]
        refine setIntegral_congr_fun (isOpen_lt continuous_const continuous_abs).measurableSet
          fun z (hz : ε < |z|) ↦ ?_
        have hz0 : z ≠ 0 := abs_pos.mp (lt_trans hε hz)
        rw [hG_osc, ← mul_assoc, ← schwartzDivIdOfZero_apply_ne hG0 hz0]
      · have hae0 : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := by
          rw [ae_iff]
          simp
        filter_upwards [hae0] with z hz
        have habs : 0 < |z| := abs_pos.mpr hz
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds habs)] with ε hε
        rw [indicator_of_mem hε]
    rw [← hG_osc]
    exact tendsto_nhds_unique (tendsto_pvTruncated1D G_osc) hlim_H
  have hF0_le : ‖F 0‖ ≤ schwartzFunctional (N + 1) 2 F := by
    simpa using norm_apply_le_schwartzFunctional F (N + 1) 2 (0 : ℝ)
  have hG_sf : schwartzFunctional (N + 1) 2 G ≤
      (1 + schwartzFunctional (N + 1) 2 gaussian1D) * schwartzFunctional (N + 1) 2 F := by
    change (⨆ (k : Fin (N + 2)) (z : ℝ),
      (1 + ‖z‖) ^ 2 * ‖iteratedFDeriv ℝ k.1 G z‖) ≤
      (1 + schwartzFunctional (N + 1) 2 gaussian1D) * schwartzFunctional (N + 1) 2 F
    refine ciSup_le fun k ↦ ciSup_le fun z ↦ ?_
    rw [Real.norm_eq_abs]
    have hpt : iteratedFDeriv ℝ k.1 G z =
        iteratedFDeriv ℝ k.1 F z - F 0 • iteratedFDeriv ℝ k.1 gaussian1D z := by
      change iteratedFDeriv ℝ k.1 ((F : ℝ → ℂ) - (F 0 • (gaussian1D : ℝ → ℂ))) z =
        iteratedFDeriv ℝ k.1 F z - F 0 • iteratedFDeriv ℝ k.1 gaussian1D z
      rw [iteratedFDeriv_sub_apply (f := (F : ℝ → ℂ))
        (g := F 0 • (gaussian1D : ℝ → ℂ))
        (schwartz_contDiffAt_nat F k.1 z)
        ((schwartz_contDiffAt_nat gaussian1D k.1 z).const_smul (F 0)),
        iteratedFDeriv_const_smul_apply (f := (gaussian1D : ℝ → ℂ))
          (schwartz_contDiffAt_nat gaussian1D k.1 z)]
    rw [hpt]
    have htri : ‖iteratedFDeriv ℝ k.1 F z - F 0 • iteratedFDeriv ℝ k.1 gaussian1D z‖ ≤
        ‖iteratedFDeriv ℝ k.1 F z‖ + ‖F 0‖ * ‖iteratedFDeriv ℝ k.1 gaussian1D z‖ :=
      (norm_sub_le _ _).trans (by rw [norm_smul])
    have hk_le : k.1 ≤ N + 1 := Nat.le_of_lt_succ k.2
    have h1 := norm_iteratedFDeriv_le_schwartzFunctional F hk_le 2 z
    have h2 := norm_iteratedFDeriv_le_schwartzFunctional gaussian1D hk_le 2 z
    have hF_nn := schwartzFunctional_nonneg (N + 1) 2 F
    rw [Real.norm_eq_abs] at h1 h2
    calc (1 + |z|) ^ 2 * ‖iteratedFDeriv ℝ k.1 F z - F 0 • iteratedFDeriv ℝ k.1 gaussian1D z‖
        ≤ (1 + |z|) ^ 2 * ‖iteratedFDeriv ℝ k.1 F z‖ +
            ‖F 0‖ * ((1 + |z|) ^ 2 * ‖iteratedFDeriv ℝ k.1 gaussian1D z‖) := by
          have : 0 ≤ (1 + |z|) ^ (2 : ℕ) := by positivity
          nlinarith
      _ ≤ schwartzFunctional (N + 1) 2 F +
            schwartzFunctional (N + 1) 2 F * schwartzFunctional (N + 1) 2 gaussian1D := by
          gcongr
      _ = (1 + schwartzFunctional (N + 1) 2 gaussian1D) * schwartzFunctional (N + 1) 2 F := by ring
  rw [hpv_split, hpv_G_eq]
  have hrewrite : F 0 * pvIntegral1D
        (fun z : ℝ ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) +
      (∫ z : ℝ, H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
      Complex.I * (Real.pi : ℂ) * F 0 =
      F 0 * (pvIntegral1D
          (fun z : ℝ ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ)) +
      (∫ z : ℝ, H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) := by ring
  rw [hrewrite]
  have hterm1 : ‖F 0 * (pvIntegral1D
        (fun z : ℝ ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
      Complex.I * (Real.pi : ℂ))‖ ≤ Cg * schwartzFunctional (N + 1) 2 F * s ^ (-(N : ℝ)) := by
    rw [norm_mul]
    calc ‖F 0‖ * ‖pvIntegral1D
            (fun z : ℝ ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
            Complex.I * (Real.pi : ℂ)‖
        ≤ schwartzFunctional (N + 1) 2 F * (Cg * s ^ (-(N : ℝ))) :=
          mul_le_mul hF0_le (hgauss s hs) (norm_nonneg _)
            (schwartzFunctional_nonneg (N + 1) 2 F)
      _ = Cg * schwartzFunctional (N + 1) 2 F * s ^ (-(N : ℝ)) := by ring
  have hterm2 : ‖∫ z : ℝ, H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))‖ ≤
      Cint * Cdiv * (1 + schwartzFunctional (N + 1) 2 gaussian1D) *
        schwartzFunctional (N + 1) 2 F * s ^ (-(N : ℝ)) := by
    have h1 := (hint H hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hdiv G hG0) hCint.le) (by positivity))
    calc ‖∫ z : ℝ, H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))‖
        ≤ Cint * (Cdiv * schwartzFunctional (N + 1) 2 G) * s ^ (-(N : ℝ)) := h1
      _ ≤ Cint * (Cdiv * ((1 + schwartzFunctional (N + 1) 2 gaussian1D) *
            schwartzFunctional (N + 1) 2 F)) * s ^ (-(N : ℝ)) := by
          gcongr
      _ = Cint * Cdiv * (1 + schwartzFunctional (N + 1) 2 gaussian1D) *
            schwartzFunctional (N + 1) 2 F * s ^ (-(N : ℝ)) := by ring
  calc ‖F 0 * (pvIntegral1D
          (fun z : ℝ ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
          Complex.I * (Real.pi : ℂ)) +
        ∫ z : ℝ, H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))‖
      ≤ ‖F 0 * (pvIntegral1D
          (fun z : ℝ ↦ gaussian1D z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
          Complex.I * (Real.pi : ℂ))‖ +
        ‖∫ z : ℝ, H z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))‖ := norm_add_le _ _
    _ ≤ Cg * schwartzFunctional (N + 1) 2 F * s ^ (-(N : ℝ)) +
        Cint * Cdiv * (1 + schwartzFunctional (N + 1) 2 gaussian1D) *
          schwartzFunctional (N + 1) 2 F * s ^ (-(N : ℝ)) := add_le_add hterm1 hterm2
    _ = C_tot * schwartzFunctional (N + 1) 2 F * s ^ (-(N : ℝ)) := by dsimp [C_tot]; ring

/-- Quantitative one-dimensional principal-value oscillatory bound (`Lemma 3`, display
`(\ref{z-asymp})`) for a fixed
$F \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem norm_pvIntegral1D_cexp_sub_le (F : 𝓢(ℝ, ℂ)) (N : ℕ) :
    ∃ C > 0, ∀ s : ℝ, 0 < s →
      ‖pvIntegral1D (fun z : ℝ ↦ F z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * F 0‖ ≤
        C * schwartzFunctional (N + 1) 2 F * s ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, h⟩ := norm_pvIntegral1D_cexp_sub_le_uniform N
  exact ⟨C, hC, fun s hs ↦ h F hs⟩

/-- Asymptotic expansion of one-dimensional principal-value oscillatory integrals
(`Lemma 3`): for $F \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and $N \ge 0$,
$$
\mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{z} F(z) e^{i s z}\,dz - i\pi F(0) = O(s^{-N}),
  \qquad s \to +\infty.
$$ -/
theorem pvIntegral1D_cexp_asymp (F : 𝓢(ℝ, ℂ)) (N : ℕ) :
    (fun s : ℝ ↦
      pvIntegral1D (fun z : ℝ ↦ F z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * F 0) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(N : ℝ))) := by
  obtain ⟨C, _, hC⟩ := norm_pvIntegral1D_cexp_sub_le F N
  refine Asymptotics.IsBigO.of_bound (C * schwartzFunctional (N + 1) 2 F) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC s hs

end Lemma3OneDimPV

end Papers.arxiv_2210_17413
