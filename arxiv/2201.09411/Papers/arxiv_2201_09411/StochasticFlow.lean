module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09411.GaussianWienerSeries
public import Papers.arxiv_2201_09411.SingularShowalter

import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2201_09411.IndexFunctions
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bounded Auxiliary Functions, Stochastic Integrands, and $Q$-Wiener Process

This module formalizes the bounded auxiliary functions, Paley–Wiener–Zygmund stochastic
integrands, horizon-extension isometries, stochastic Fubini identity, and infinite-dimensional
$Q$-Wiener process for Stochastic Asymptotical Regularization (SAR) in Ye Zhang and Chuchu Chen,
*Stochastic asymptotical regularization for linear inverse problems* (`arXiv:2201.09411v1`,
`ChenZhang.tex`); the modal and Hilbert-space SAR flows live in
downstream modules:

1. **Bounded auxiliary functions and modal Wiener integrands**: essential boundedness predicate
   `IsBoundedAuxFun` and supremum norm `auxSupNorm` on `[0, ∞)`, horizon-extension isometry
   for Paley–Wiener–Zygmund integrals, damped Ornstein–Uhlenbeck integrands `modalSarIntegrand`,
   and undamped noise integrands `modalNoiseIntegrand`.
2. **$Q$-Wiener process**: `qWienerL2` and `qWienerIncrementL2`, exact
   mean-square trace identity, centered Gaussian law, and centered covariance operator `t • Q`.

## Main declarations

* `Papers.arxiv_2201_09411.IsBoundedAuxFun`, `Papers.arxiv_2201_09411.auxSupNorm`,
  `Papers.arxiv_2201_09411.modalSarIntegrand`, `Papers.arxiv_2201_09411.modalNoiseIntegrand`
* `Papers.arxiv_2201_09411.qWienerL2`, `Papers.arxiv_2201_09411.qWienerIncrementL2`,
  `Papers.arxiv_2201_09411.norm_qWienerL2_sq`,
  `Papers.arxiv_2201_09411.hasGaussianLaw_qWienerL2`,
  `Papers.arxiv_2201_09411.centeredCovarianceOperator_qWienerL2`

## Source correspondence

* `ChenZhang.tex` (`arXiv:2201.09411v1`):
  Section 1 (Eqs. (5), (6), lines 115–123) and
  Section 2 (Proposition 1, Eqs. (7)–(9); Proposition 3, Eqs. (16)–(18), lines 145–182, 289–307).
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2201_09411

/-! ### 1. Bounded Auxiliary Functions, Horizon Extensions, and Modal Wiener Integrands -/

section BoundedAuxAndIntegrands

/-- Essential boundedness of the auxiliary noise-scaling function `f : ℝ → ℝ` on `[0, ∞)`,
formalizing `f ∈ L^∞(ℝ_+)`. -/
def IsBoundedAuxFun (f : ℝ → ℝ) : Prop :=
  MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Ici 0))

theorem isBoundedAuxFun_def (f : ℝ → ℝ) :
    IsBoundedAuxFun f = MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Ici 0)) := by
  rfl

theorem isBoundedAuxFun_iff (f : ℝ → ℝ) :
    IsBoundedAuxFun f ↔ MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Ici 0)) :=
  Iff.rfl

/-- Essential supremum norm `‖f‖_{L^∞(ℝ_+)}` of an auxiliary function `f` on `[0, ∞)`. -/
noncomputable def auxSupNorm (f : ℝ → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm f ⊤ (MeasureTheory.volume.restrict (Set.Ici 0))).toReal

theorem auxSupNorm_def (f : ℝ → ℝ) :
    auxSupNorm f =
      (MeasureTheory.eLpNorm f ⊤ (MeasureTheory.volume.restrict (Set.Ici 0))).toReal := by
  rfl

/-- Nonnegativity of `auxSupNorm f`. -/
theorem auxSupNorm_nonneg (f : ℝ → ℝ) : 0 ≤ auxSupNorm f :=
  ENNReal.toReal_nonneg

@[simp]
theorem auxSupNorm_zero : auxSupNorm 0 = 0 := by
  simp [auxSupNorm_def]

/-- Pointwise boundedness criterion on `[0, ∞)` for `IsBoundedAuxFun`. -/
theorem IsBoundedAuxFun.of_bound {f : ℝ → ℝ} {M : ℝ}
    (hmeas : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hb : ∀ s ≥ 0, |f s| ≤ M) : IsBoundedAuxFun f := by
  rw [isBoundedAuxFun_iff]
  refine memLp_top_of_bound hmeas M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  simpa only [Real.norm_eq_abs] using hb s hs

/-- Any function continuous on `(0, ∞)` is a.e. strongly measurable on `[0, ∞)` with respect to
Lebesgue measure. -/
theorem aestronglyMeasurable_Ici_of_continuousOn_Ioi {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) :
    AEStronglyMeasurable f (volume.restrict (Ici 0)) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  exact hf.aestronglyMeasurable (s := Ioi (0 : ℝ)) measurableSet_Ioi

theorem isBoundedAuxFun_zero : IsBoundedAuxFun 0 := by
  rw [isBoundedAuxFun_iff]
  exact MemLp.zero

/-- Constant functions on `ℝ` belong to `IsBoundedAuxFun`. -/
theorem isBoundedAuxFun_const (c : ℝ) : IsBoundedAuxFun (fun _ ↦ c) :=
  IsBoundedAuxFun.of_bound aestronglyMeasurable_const (M := |c|) fun _ _ ↦ le_rfl

/-- Upper bound `auxSupNorm f ≤ M` from a pointwise bound `|f s| ≤ M` on `[0, ∞)`. -/
theorem auxSupNorm_le_of_bound {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s ≥ 0, |f s| ≤ M) : auxSupNorm f ≤ M := by
  rw [auxSupNorm_def]
  by_cases hmeas : AEStronglyMeasurable f (volume.restrict (Ici 0))
  · have hle : eLpNorm f ⊤ (volume.restrict (Ici 0)) ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top hmeas]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hb s hs)
    exact (ENNReal.toReal_le_toReal (hle.trans_lt ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr hle |>.trans (by rw [ENNReal.toReal_ofReal hM])
  · rw [eLpNorm_of_not_aestronglyMeasurable hmeas, ENNReal.toReal_top]
    exact hM

/-- Almost-everywhere bound `|f s| ≤ auxSupNorm f` on `volume.restrict (Ici 0)`. -/
theorem ae_abs_le_auxSupNorm_Ici {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) :
    ∀ᵐ s ∂(volume.restrict (Ici 0)), |f s| ≤ auxSupNorm f := by
  rw [isBoundedAuxFun_iff] at hf
  have hmeas := hf.aestronglyMeasurable
  have htop : eLpNormEssSup f (volume.restrict (Ici 0)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hmeas]
    exact hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Ici 0))] with s hs
  rw [auxSupNorm_def, eLpNorm_exponent_top hmeas]
  have htr := (ENNReal.toReal_le_toReal (eNorm_ne_top (x := f s)) htop).mpr hs
  simpa only [toReal_eNorm, Real.norm_eq_abs] using htr

private lemma map_coe_timeMeasure_eq (T : ℝ≥0) :
    (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
  have hsub : Ioc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun u hu ↦ mem_Ici.mpr hu.1.le
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]

private lemma quasiMeasurePreserving_coe_timeMeasure (T : ℝ≥0) :
    QuasiMeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure T) (volume.restrict (Ici 0)) := by
  refine ⟨NNReal.continuous_coe.measurable.aemeasurable, ?_⟩
  rw [map_coe_timeMeasure_eq]
  exact Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono (s := Ioc (0 : ℝ) T) (s' := Ici 0) (fun _ hu ↦ hu.1.le) le_rfl)

/-- Almost-everywhere bound `|f s| ≤ auxSupNorm f` with respect to `timeMeasure T`. -/
theorem ae_abs_le_auxSupNorm_timeMeasure {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    ∀ᵐ s : ℝ≥0 ∂timeMeasure T, |f (s : ℝ)| ≤ auxSupNorm f :=
  (quasiMeasurePreserving_coe_timeMeasure T).ae (ae_abs_le_auxSupNorm_Ici hf)

private lemma aestronglyMeasurable_timeMeasure_of_isBoundedAuxFun {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    AEStronglyMeasurable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := by
  rw [isBoundedAuxFun_iff] at hf
  exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_coe_timeMeasure T)

private lemma ae_mem_Ioc_timeMeasure (T : ℝ≥0) :
    ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
  rw [timeMeasure_def]
  exact ae_restrict_mem measurableSet_Ioc

private lemma integral_timeMeasure_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ≥0) (g : ℝ → E) :
    ∫ s, g (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..(T : ℝ), g u := by
  have hmap := map_coe_timeMeasure_eq T
  by_cases hint : IntegrableOn g (Ioc (0 : ℝ) T) volume
  · have hmeas : AEStronglyMeasurable g ((timeMeasure T).map ((↑) : ℝ≥0 → ℝ)) := by
      rw [hmap]; exact hint.aestronglyMeasurable
    rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable hmeas]
  · have hnot_map : ¬ Integrable g ((timeMeasure T).map ((↑) : ℝ≥0 → ℝ)) := by
      rw [hmap]; exact hint
    have hnot_dom : ¬ Integrable (fun s : ℝ≥0 ↦ g (s : ℝ)) (timeMeasure T) := fun h ↦
      hnot_map (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr h)
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot_dom, integral_undef hint]

private lemma integrable_continuous_timeMeasure (T : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    Integrable g (timeMeasure T) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hg).isBounded.exists_norm_le
  have hsupp : MemLp ((Icc 0 T).indicator g) 2 (timeMeasure T) := by
    refine MemLp.of_bound (hg.aestronglyMeasurable.indicator measurableSet_Icc) (max C 0) ?_
    filter_upwards with s
    by_cases hs : s ∈ Icc 0 T
    · rw [indicator_of_mem hs]
      exact (hC (g s) ⟨s, hs, rfl⟩).trans (le_max_left C 0)
    · rw [indicator_of_notMem hs, norm_zero]
      exact le_max_right C 0
  have hmem : MemLp g 2 (timeMeasure T) := by
    refine hsupp.ae_eq ?_
    filter_upwards [ae_mem_Ioc_timeMeasure T] with s hs
    exact indicator_of_mem (Ioc_subset_Icc_self hs) _
  exact hmem.integrable one_le_two

/-- Every `f` satisfying `IsBoundedAuxFun f` yields an `L²(timeMeasure T)` Ornstein–Uhlenbeck
integrand `s ↦ √q_j * exp(-lam_j^2 * (T - s)) * f(s)`. -/
theorem IsBoundedAuxFun.memLp_modalSarIntegrand {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (lam_j q_j : ℝ) (T : ℝ≥0) :
    MemLp (fun s : ℝ≥0 ↦ Real.sqrt q_j * Real.exp (-lam_j ^ 2 * ((T : ℝ) - s)) * f s) 2
      (timeMeasure T) := by
  have hcont : Continuous (fun s : ℝ≥0 ↦
      Real.sqrt q_j * Real.exp (-lam_j ^ 2 * ((T : ℝ) - s))) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ≥0 ↦ Real.sqrt q_j * Real.exp (-lam_j ^ 2 * ((T : ℝ) - s)) * f s)
      (timeMeasure T) :=
    hcont.aestronglyMeasurable.mul (aestronglyMeasurable_timeMeasure_of_isBoundedAuxFun hf T)
  refine MemLp.of_bound hmeas (|Real.sqrt q_j| * auxSupNorm f) ?_
  filter_upwards [ae_mem_Ioc_timeMeasure T, ae_abs_le_auxSupNorm_timeMeasure hf T] with s hs hfs
  have hsub_nonneg : 0 ≤ (T : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hs.2)
  have hexp_le : Real.exp (-lam_j ^ 2 * ((T : ℝ) - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam_j])
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |Real.sqrt q_j| * Real.exp (-lam_j ^ 2 * ((T : ℝ) - s)) * |f s|
      ≤ |Real.sqrt q_j| * 1 * auxSupNorm f := by gcongr
    _ = |Real.sqrt q_j| * auxSupNorm f := by ring

/-- Modal Ornstein–Uhlenbeck Wiener integrand on `(0, T]`, representing
`s ↦ √q_j * exp(-lam_j^2 * (T - s)) * f(s)` when `IsBoundedAuxFun f` (and `0` otherwise). -/
noncomputable def modalSarIntegrand (lam_j q_j : ℝ) (f : ℝ → ℝ) (T : ℝ≥0) :
    Lp ℝ 2 (timeMeasure T) := by
  classical
  exact if hf : IsBoundedAuxFun f then
    (hf.memLp_modalSarIntegrand lam_j q_j T).toLp
      (fun s : ℝ≥0 ↦ Real.sqrt q_j * Real.exp (-lam_j ^ 2 * ((T : ℝ) - s)) * f s)
  else 0

theorem modalSarIntegrand_def (lam_j q_j : ℝ) (f : ℝ → ℝ) (T : ℝ≥0) :
    modalSarIntegrand lam_j q_j f T =
      @dite _ (IsBoundedAuxFun f) (Classical.propDecidable _)
        (fun hf ↦ (hf.memLp_modalSarIntegrand lam_j q_j T).toLp
          (fun s : ℝ≥0 ↦ Real.sqrt q_j * Real.exp (-lam_j ^ 2 * ((T : ℝ) - s)) * f s))
        (fun _ ↦ 0) := by rfl

theorem modalSarIntegrand_of_not_isBoundedAuxFun (lam_j q_j : ℝ) {f : ℝ → ℝ}
    (hf : ¬ IsBoundedAuxFun f) (T : ℝ≥0) :
    modalSarIntegrand lam_j q_j f T = 0 := by
  classical
  rw [modalSarIntegrand_def]
  exact dite_eq_right_iff.mpr fun h ↦ (hf h).elim

@[simp]
theorem modalSarIntegrand_zero_horizon (lam_j q_j : ℝ) (f : ℝ → ℝ) :
    modalSarIntegrand lam_j q_j f 0 = 0 := by
  apply norm_eq_zero.mp
  have h0 : eLpNorm (⇑(modalSarIntegrand lam_j q_j f 0)) 2 (timeMeasure 0) = 0 := by
    simp [timeMeasure_zero]
  rw [Lp.norm_def, h0, ENNReal.toReal_zero]

/-- Almost-everywhere evaluation of `modalSarIntegrand` under `IsBoundedAuxFun f`. -/
theorem coeFn_modalSarIntegrand (lam_j q_j : ℝ) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (T : ℝ≥0) :
    ⇑(modalSarIntegrand lam_j q_j f T) =ᵐ[timeMeasure T]
      fun s : ℝ≥0 ↦ Real.sqrt q_j * Real.exp (-lam_j ^ 2 * ((T : ℝ) - s)) * f s := by
  classical
  rw [modalSarIntegrand_def]
  split_ifs
  exact (hf.memLp_modalSarIntegrand lam_j q_j T).coeFn_toLp

/-- Squared `L²(timeMeasure T)` norm of `modalSarIntegrand`. -/
theorem norm_modalSarIntegrand_sq (lam_j : ℝ) {q_j : ℝ} (hq : 0 ≤ q_j) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    ‖modalSarIntegrand lam_j q_j f T‖ ^ 2 =
      ∫ s in (0 : ℝ)..(T : ℝ),
        q_j * Real.exp (-2 * lam_j ^ 2 * ((T : ℝ) - s)) * (f s) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    ← integral_timeMeasure_eq_intervalIntegral T
      (fun u ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((T : ℝ) - u)) * (f u) ^ 2)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_modalSarIntegrand lam_j q_j hf T] with s hs
  rw [hs, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hq, sq (Real.exp _),
    ← Real.exp_add]
  congr 2
  ring

private lemma intervalIntegral_exp_neg_two_mul_sub {lam_j : ℝ} (hlam : 0 < lam_j) {a b : ℝ}
    (hab : a ≤ b) :
    (∫ s in a..b, Real.exp (-2 * lam_j ^ 2 * (b - s))) =
      (1 - Real.exp (-2 * lam_j ^ 2 * (b - a))) / (2 * lam_j ^ 2) := by
  have hc : 2 * lam_j ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun s ↦ Real.exp (-2 * lam_j ^ 2 * (b - s)) / (2 * lam_j ^ 2)
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt F (Real.exp (-2 * lam_j ^ 2 * (b - s))) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ -2 * lam_j ^ 2 * (b - u)) (2 * lam_j ^ 2) s :=
      (((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul (-2 * lam_j ^ 2)).congr_deriv
        (by ring)
    refine (hlin.exp.div_const (2 * lam_j ^ 2)).congr_deriv ?_
    field_simp [hc]
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-2 * lam_j ^ 2 * (b - s))) volume a b :=
    (by fun_prop : Continuous fun s ↦ Real.exp (-2 * lam_j ^ 2 * (b - s))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have _ := hab
  simp only [F, sub_self, mul_zero, Real.exp_zero]
  ring

/-- Sharp Ornstein–Uhlenbeck upper bound on `‖modalSarIntegrand lam_j q_j f T‖ ^ 2`. -/
theorem norm_modalSarIntegrand_sq_le {lam_j q_j : ℝ} (hlam : 0 < lam_j) (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    ‖modalSarIntegrand lam_j q_j f T‖ ^ 2 ≤
      (q_j / (2 * lam_j ^ 2)) * (auxSupNorm f) ^ 2 *
        (1 - Real.exp (-2 * lam_j ^ 2 * (T : ℝ))) := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hmaj_cont : Continuous (fun s : ℝ≥0 ↦
      q_j * Real.exp (-2 * lam_j ^ 2 * ((T : ℝ) - s)) * (auxSupNorm f) ^ 2) := by fun_prop
  have hmaj_int : Integrable
      (fun s : ℝ≥0 ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((T : ℝ) - s)) * (auxSupNorm f) ^ 2)
      (timeMeasure T) :=
    integrable_continuous_timeMeasure T hmaj_cont
  have hint_lhs : Integrable (fun s ↦ ‖modalSarIntegrand lam_j q_j f T s‖ ^ 2) (timeMeasure T) :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  have hae_le : (fun s ↦ ‖modalSarIntegrand lam_j q_j f T s‖ ^ 2) ≤ᵐ[timeMeasure T]
      fun s : ℝ≥0 ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((T : ℝ) - s)) * (auxSupNorm f) ^ 2 := by
    filter_upwards [coeFn_modalSarIntegrand lam_j q_j hf T,
      ae_abs_le_auxSupNorm_timeMeasure hf T] with s hs hfs
    rw [hs, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hq, sq (Real.exp _),
      ← Real.exp_add, show -lam_j ^ 2 * ((T : ℝ) - s) + -lam_j ^ 2 * ((T : ℝ) - s) =
        -2 * lam_j ^ 2 * ((T : ℝ) - s) by ring]
    have hsq_le : (f s) ^ 2 ≤ (auxSupNorm f) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hfs 2
    exact mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hq (Real.exp_pos _).le)
  refine (integral_mono_ae hint_lhs hmaj_int hae_le).trans_eq ?_
  rw [integral_timeMeasure_eq_intervalIntegral T
    (fun u ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((T : ℝ) - u)) * (auxSupNorm f) ^ 2)]
  have hpull : (∫ u in (0 : ℝ)..(T : ℝ),
      q_j * Real.exp (-2 * lam_j ^ 2 * ((T : ℝ) - u)) * (auxSupNorm f) ^ 2) =
      (q_j * (auxSupNorm f) ^ 2) *
        ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (-2 * lam_j ^ 2 * ((T : ℝ) - u)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hpull, intervalIntegral_exp_neg_two_mul_sub hlam T.coe_nonneg, sub_zero]
  ring

/-- Uniform-in-`T` upper bound
`‖modalSarIntegrand lam_j q_j f T‖ ^ 2 ≤ (q_j / (2 lam_j^2)) * (auxSupNorm f)^2`. -/
theorem norm_modalSarIntegrand_sq_le_div {lam_j q_j : ℝ} (hlam : 0 < lam_j) (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    ‖modalSarIntegrand lam_j q_j f T‖ ^ 2 ≤ (q_j / (2 * lam_j ^ 2)) * (auxSupNorm f) ^ 2 := by
  refine (norm_modalSarIntegrand_sq_le hlam hq hf T).trans ?_
  have hexp_pos : 0 < Real.exp (-2 * lam_j ^ 2 * (T : ℝ)) := Real.exp_pos _
  exact mul_le_of_le_one_right (by positivity) (by linarith)

/-- Every `f` satisfying `IsBoundedAuxFun f` yields an `L²(timeMeasure T)` undamped noise
integrand `s ↦ √q_j * f(s)`. -/
theorem IsBoundedAuxFun.memLp_modalNoiseIntegrand {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (q_j : ℝ) (T : ℝ≥0) :
    MemLp (fun s : ℝ≥0 ↦ Real.sqrt q_j * f s) 2 (timeMeasure T) := by
  have hmeas : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Real.sqrt q_j * f s) (timeMeasure T) :=
    aestronglyMeasurable_const.mul (aestronglyMeasurable_timeMeasure_of_isBoundedAuxFun hf T)
  refine MemLp.of_bound hmeas (|Real.sqrt q_j| * auxSupNorm f) ?_
  filter_upwards [ae_abs_le_auxSupNorm_timeMeasure hf T] with s hfs
  rw [Real.norm_eq_abs, abs_mul]
  gcongr

/-- Undamped modal Wiener integrand on `(0, T]`, representing `s ↦ √q_j * f(s)` when
`IsBoundedAuxFun f` (and `0` otherwise). -/
noncomputable def modalNoiseIntegrand (q_j : ℝ) (f : ℝ → ℝ) (T : ℝ≥0) :
    Lp ℝ 2 (timeMeasure T) := by
  classical
  exact if hf : IsBoundedAuxFun f then
    (hf.memLp_modalNoiseIntegrand q_j T).toLp (fun s : ℝ≥0 ↦ Real.sqrt q_j * f s)
  else 0

theorem modalNoiseIntegrand_def (q_j : ℝ) (f : ℝ → ℝ) (T : ℝ≥0) :
    modalNoiseIntegrand q_j f T =
      @dite _ (IsBoundedAuxFun f) (Classical.propDecidable _)
        (fun hf ↦ (hf.memLp_modalNoiseIntegrand q_j T).toLp
          (fun s : ℝ≥0 ↦ Real.sqrt q_j * f s))
        (fun _ ↦ 0) := by rfl

theorem modalNoiseIntegrand_of_not_isBoundedAuxFun (q_j : ℝ) {f : ℝ → ℝ}
    (hf : ¬ IsBoundedAuxFun f) (T : ℝ≥0) :
    modalNoiseIntegrand q_j f T = 0 := by
  classical
  rw [modalNoiseIntegrand_def]
  exact dite_eq_right_iff.mpr fun h ↦ (hf h).elim

@[simp]
theorem modalNoiseIntegrand_zero_horizon (q_j : ℝ) (f : ℝ → ℝ) :
    modalNoiseIntegrand q_j f 0 = 0 := by
  apply norm_eq_zero.mp
  have h0 : eLpNorm (⇑(modalNoiseIntegrand q_j f 0)) 2 (timeMeasure 0) = 0 := by
    simp [timeMeasure_zero]
  rw [Lp.norm_def, h0, ENNReal.toReal_zero]

/-- Almost-everywhere evaluation of `modalNoiseIntegrand` under `IsBoundedAuxFun f`. -/
theorem coeFn_modalNoiseIntegrand (q_j : ℝ) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    ⇑(modalNoiseIntegrand q_j f T) =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ Real.sqrt q_j * f s := by
  classical
  rw [modalNoiseIntegrand_def]
  split_ifs
  exact (hf.memLp_modalNoiseIntegrand q_j T).coeFn_toLp

/-- Squared `L²(timeMeasure T)` norm of `modalNoiseIntegrand`. -/
theorem norm_modalNoiseIntegrand_sq {q_j : ℝ} (hq : 0 ≤ q_j) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    ‖modalNoiseIntegrand q_j f T‖ ^ 2 = ∫ s in (0 : ℝ)..(T : ℝ), q_j * (f s) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    ← integral_timeMeasure_eq_intervalIntegral T (fun u ↦ q_j * (f u) ^ 2)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_modalNoiseIntegrand q_j hf T] with s hs
  rw [hs, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hq]

/-- Upper bound `‖modalNoiseIntegrand q_j f T‖ ^ 2 ≤ q_j * (auxSupNorm f) ^ 2 * T`. -/
theorem norm_modalNoiseIntegrand_sq_le {q_j : ℝ} (hq : 0 ≤ q_j) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) (T : ℝ≥0) :
    ‖modalNoiseIntegrand q_j f T‖ ^ 2 ≤ q_j * (auxSupNorm f) ^ 2 * (T : ℝ) := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hint_lhs : Integrable (fun s ↦ ‖modalNoiseIntegrand q_j f T s‖ ^ 2) (timeMeasure T) :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  have hae : (fun s ↦ ‖modalNoiseIntegrand q_j f T s‖ ^ 2) ≤ᵐ[timeMeasure T]
      fun _ : ℝ≥0 ↦ q_j * (auxSupNorm f) ^ 2 := by
    filter_upwards [coeFn_modalNoiseIntegrand q_j hf T,
      ae_abs_le_auxSupNorm_timeMeasure hf T] with s hs hfs
    rw [hs, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hq]
    have hsq : (f s) ^ 2 ≤ (auxSupNorm f) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hfs 2
    exact mul_le_mul_of_nonneg_left hsq hq
  refine (integral_mono_ae hint_lhs (integrable_const _) hae).trans_eq ?_
  rw [integral_const, measureReal_def, timeMeasure_univ, ENNReal.coe_toReal, smul_eq_mul,
    mul_comm]

/-! #### Horizon-extension linear isometry for deterministic Wiener integrals -/

private lemma timeMeasure_restrict_of_le {s T : ℝ≥0} (hsT : s ≤ T) :
    (timeMeasure T).restrict (Ioc 0 s) = timeMeasure s := by
  rw [timeMeasure_restrict, min_eq_left hsT]

private lemma memLp_indicator_extendTime {s T : ℝ≥0} (hsT : s ≤ T)
    (g : Lp ℝ 2 (timeMeasure s)) :
    MemLp ((Ioc 0 s).indicator ⇑g) 2 (timeMeasure T) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
    timeMeasure_restrict_of_le hsT]
  exact Lp.memLp g

private noncomputable def extendTimeFun {s T : ℝ≥0} (hsT : s ≤ T)
    (g : Lp ℝ 2 (timeMeasure s)) : Lp ℝ 2 (timeMeasure T) :=
  (memLp_indicator_extendTime hsT g).toLp ((Ioc 0 s).indicator ⇑g)

private lemma coeFn_extendTimeFun {s T : ℝ≥0} (hsT : s ≤ T) (g : Lp ℝ 2 (timeMeasure s)) :
    ⇑(extendTimeFun hsT g) =ᵐ[timeMeasure T] (Ioc 0 s).indicator ⇑g :=
  (memLp_indicator_extendTime hsT g).coeFn_toLp

private lemma ae_restrict_of_ae_timeMeasure_le {s T : ℝ≥0} (hsT : s ≤ T) {p : ℝ≥0 → Prop}
    (hp : ∀ᵐ u ∂timeMeasure s, p u) :
    ∀ᵐ u ∂timeMeasure T, u ∈ Ioc 0 s → p u := by
  rw [← ae_restrict_iff' measurableSet_Ioc, timeMeasure_restrict_of_le hsT]
  exact hp

private noncomputable def extendTimeLp {s T : ℝ≥0} (hsT : s ≤ T) :
    Lp ℝ 2 (timeMeasure s) →ₗᵢ[ℝ] Lp ℝ 2 (timeMeasure T) where
  toFun := extendTimeFun hsT
  map_add' g₁ g₂ := by
    apply Lp.ext
    have hadd_s : ∀ᵐ u ∂timeMeasure s, (g₁ + g₂) u = g₁ u + g₂ u := Lp.coeFn_add g₁ g₂
    filter_upwards [coeFn_extendTimeFun hsT (g₁ + g₂),
      Lp.coeFn_add (extendTimeFun hsT g₁) (extendTimeFun hsT g₂),
      coeFn_extendTimeFun hsT g₁, coeFn_extendTimeFun hsT g₂,
      ae_restrict_of_ae_timeMeasure_le hsT hadd_s] with u hu hadd hu₁ hu₂ h12
    rw [hu, hadd, Pi.add_apply, hu₁, hu₂]
    by_cases hus : u ∈ Ioc 0 s
    · rw [indicator_of_mem hus, indicator_of_mem hus, indicator_of_mem hus, h12 hus]
    · simp [hus]
  map_smul' c g := by
    apply Lp.ext
    have hsmul_s : ∀ᵐ u ∂timeMeasure s, (c • g) u = c * g u := Lp.coeFn_smul c g
    filter_upwards [coeFn_extendTimeFun hsT (c • g),
      Lp.coeFn_smul c (extendTimeFun hsT g),
      coeFn_extendTimeFun hsT g,
      ae_restrict_of_ae_timeMeasure_le hsT hsmul_s] with u hu hsmul hug hcg
    rw [RingHom.id_apply, hu, hsmul, Pi.smul_apply, hug, smul_eq_mul]
    by_cases hus : u ∈ Ioc 0 s
    · rw [indicator_of_mem hus, indicator_of_mem hus, hcg hus]
    · simp [hus]
  norm_map' g := by
    change ‖extendTimeFun hsT g‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (coeFn_extendTimeFun hsT g),
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
      timeMeasure_restrict_of_le hsT]

private lemma coeFn_extendTimeLp {s T : ℝ≥0} (hsT : s ≤ T) (g : Lp ℝ 2 (timeMeasure s)) :
    ⇑(extendTimeLp hsT g) =ᵐ[timeMeasure T] (Ioc 0 s).indicator ⇑g :=
  coeFn_extendTimeFun hsT g

private lemma extendTimeLp_indicatorConstLp_Ioc {s T : ℝ≥0} (hsT : s ≤ T) {a b : ℝ≥0}
    (hab : a ≤ b) :
    extendTimeLp hsT
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) =
      indicatorConstLp 2 (s := Ioc a (min b s)) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) := by
  have _ := hab
  apply Lp.ext
  have hind_s : ∀ᵐ u ∂timeMeasure s,
      (indicatorConstLp (μ := timeMeasure s) 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) (1 : ℝ)) u = (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) u :=
    indicatorConstLp_coeFn
  filter_upwards [coeFn_extendTimeLp hsT
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)),
    ae_restrict_of_ae_timeMeasure_le hsT hind_s,
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (s := Ioc a (min b s))
      (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with u hu₁ hu₂ hu₃
  rw [hu₁, hu₃]
  by_cases hus : u ∈ Ioc 0 s
  · rw [indicator_of_mem hus, hu₂ hus]
    have hmem : u ∈ Ioc a b ↔ u ∈ Ioc a (min b s) :=
      ⟨fun h ↦ ⟨h.1, le_min h.2 hus.2⟩, fun h ↦ ⟨h.1, (le_min_iff.mp h.2).1⟩⟩
    by_cases hab_u : u ∈ Ioc a b
    · rw [indicator_of_mem hab_u, indicator_of_mem (hmem.mp hab_u)]
    · rw [indicator_of_notMem hab_u, indicator_of_notMem (mt hmem.mpr hab_u)]
  · have hnot : u ∉ Ioc a (min b s) := fun h ↦
      hus ⟨(zero_le : (0 : ℝ≥0) ≤ a).trans_lt h.1, (le_min_iff.mp h.2).2⟩
    rw [indicator_of_notMem hus, indicator_of_notMem hnot]

private lemma wienerIntegralL2_extendTimeLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {s T : ℝ≥0} (hsT : s ≤ T)
    (g : Lp ℝ 2 (timeMeasure s)) :
    hB.wienerIntegralL2 T (extendTimeLp hsT g) = hB.wienerIntegralL2 s g := by
  let L : Lp ℝ 2 (timeMeasure s) →L[ℝ] Lp ℝ 2 P :=
    (hB.wienerIntegralL2 T).toContinuousLinearMap.comp (extendTimeLp hsT).toContinuousLinearMap
  have hL : L = (hB.wienerIntegralL2 s).toContinuousLinearMap := by
    refine hB.eq_wienerIntegralL2_of_indicatorConstLp_Ioc s L fun a b hab ↦ ?_
    change hB.wienerIntegralL2 T
      (extendTimeLp hsT (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) 1)) = hB.toL2 (min b s) - hB.toL2 (min a s)
    rw [extendTimeLp_indicatorConstLp_Ioc hsT hab, hB.wienerIntegralL2_indicatorConstLp_Ioc]
    by_cases hle : a ≤ min b s
    · have ha_s : a ≤ s := (le_min_iff.mp hle).2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, one_smul,
        min_eq_left ((min_le_right b s).trans hsT), min_eq_left (ha_s.trans hsT), min_eq_left ha_s]
    · have hs_lt_a : s < a := by
        by_contra hnot
        exact hle (le_min hab (not_lt.mp hnot))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, min_eq_right (hs_lt_a.le.trans hab),
        min_eq_right hs_lt_a.le, sub_self]
  exact DFunLike.congr_fun hL g

private lemma hilbertWienerSeriesL2_extendTimeLp {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) {s T : ℝ≥0} (hsT : s ≤ T)
    (g : ℕ → Lp ℝ 2 (timeMeasure s)) :
    hilbertWienerSeriesL2 hβ e T (fun j ↦ extendTimeLp hsT (g j)) =
      hilbertWienerSeriesL2 hβ e s g := by
  rw [hilbertWienerSeriesL2_def, hilbertWienerSeriesL2_def]
  refine tsum_congr fun j ↦ ?_
  rw [hilbertWienerTermL2_def, hilbertWienerTermL2_def,
    wienerIntegralL2_extendTimeLp (hβ.isPreBrownian j) hsT (g j)]

/-! #### Continuity and stochastic Fubini for modal Wiener integrals -/

private lemma norm_extendTimeLp_modalSarIntegrand_sub_sq_le (lam_j q_j : ℝ) (f : ℝ → ℝ)
    {t₁ t₂ T : ℝ≥0} (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    ‖extendTimeLp ht₁ (modalSarIntegrand lam_j q_j f t₁) -
      extendTimeLp ht₂ (modalSarIntegrand lam_j q_j f t₂)‖ ^ 2 ≤
      |Real.sqrt q_j| ^ 2 * (auxSupNorm f) ^ 2 *
        (2 * |(t₁ : ℝ) - (t₂ : ℝ)| +
          2 * (T : ℝ) *
            (Real.exp (-lam_j ^ 2 * (t₁ : ℝ)) - Real.exp (-lam_j ^ 2 * (t₂ : ℝ))) ^ 2 *
            Real.exp (2 * lam_j ^ 2 * (T : ℝ))) := by
  by_cases hf : IsBoundedAuxFun f
  · rw [← Lp.integral_norm_sq_eq_norm_sq]
    let K : ℝ := (Real.exp (-lam_j ^ 2 * (t₁ : ℝ)) - Real.exp (-lam_j ^ 2 * (t₂ : ℝ))) ^ 2 *
      Real.exp (2 * lam_j ^ 2 * (T : ℝ))
    let maj : ℝ≥0 → ℝ := fun s ↦ |Real.sqrt q_j| ^ 2 * (auxSupNorm f) ^ 2 *
      (2 * (Ioc (min t₁ t₂) (max t₁ t₂)).indicator (fun _ ↦ (1 : ℝ)) s + 2 * K)
    have hmaj_int : Integrable maj (timeMeasure T) :=
      ((((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul 2).add
        (integrable_const (2 * K))).const_mul _
    have hint_lhs : Integrable
        (fun s ↦ ‖(extendTimeLp ht₁ (modalSarIntegrand lam_j q_j f t₁) -
          extendTimeLp ht₂ (modalSarIntegrand lam_j q_j f t₂)) s‖ ^ 2) (timeMeasure T) :=
      (Lp.memLp _).integrable_norm_pow (by norm_num)
    have hae_le : (fun s ↦ ‖(extendTimeLp ht₁ (modalSarIntegrand lam_j q_j f t₁) -
          extendTimeLp ht₂ (modalSarIntegrand lam_j q_j f t₂)) s‖ ^ 2) ≤ᵐ[timeMeasure T] maj := by
      filter_upwards [Lp.coeFn_sub (extendTimeLp ht₁ (modalSarIntegrand lam_j q_j f t₁))
          (extendTimeLp ht₂ (modalSarIntegrand lam_j q_j f t₂)),
        coeFn_extendTimeLp ht₁ (modalSarIntegrand lam_j q_j f t₁),
        coeFn_extendTimeLp ht₂ (modalSarIntegrand lam_j q_j f t₂),
        ae_restrict_of_ae_timeMeasure_le ht₁ (coeFn_modalSarIntegrand lam_j q_j hf t₁),
        ae_restrict_of_ae_timeMeasure_le ht₂ (coeFn_modalSarIntegrand lam_j q_j hf t₂),
        ae_abs_le_auxSupNorm_timeMeasure hf T,
        ae_mem_Ioc_timeMeasure T] with s hsub he₁ he₂ hv₁ hv₂ hfs hsT
      rw [hsub, Pi.sub_apply, he₁, he₂, Real.norm_eq_abs, sq_abs]
      dsimp only [maj]
      have hqf : (Real.sqrt q_j * f s) ^ 2 ≤ |Real.sqrt q_j| ^ 2 * (auxSupNorm f) ^ 2 := by
        rw [mul_pow, ← sq_abs (Real.sqrt q_j), ← sq_abs (f s)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hfs 2) (sq_nonneg _)
      have hK_nn : 0 ≤ K := by positivity
      have hind_nn : 0 ≤ (Ioc (min t₁ t₂) (max t₁ t₂)).indicator (fun _ ↦ (1 : ℝ)) s :=
        indicator_nonneg (fun _ _ ↦ zero_le_one) s
      by_cases hs₁ : s ≤ t₁ <;> by_cases hs₂ : s ≤ t₂
      · have hm₁ : s ∈ Ioc 0 t₁ := ⟨hsT.1, hs₁⟩
        have hm₂ : s ∈ Ioc 0 t₂ := ⟨hsT.1, hs₂⟩
        rw [indicator_of_mem hm₁, indicator_of_mem hm₂, hv₁ hm₁, hv₂ hm₂]
        have hfac : Real.sqrt q_j * Real.exp (-lam_j ^ 2 * ((t₁ : ℝ) - s)) * f s -
            Real.sqrt q_j * Real.exp (-lam_j ^ 2 * ((t₂ : ℝ) - s)) * f s =
            (Real.sqrt q_j * f s) *
              (Real.exp (-lam_j ^ 2 * (t₁ : ℝ)) - Real.exp (-lam_j ^ 2 * (t₂ : ℝ))) *
              Real.exp (lam_j ^ 2 * (s : ℝ)) := by
          rw [show -lam_j ^ 2 * ((t₁ : ℝ) - s) = -lam_j ^ 2 * (t₁ : ℝ) + lam_j ^ 2 * s by ring,
            show -lam_j ^ 2 * ((t₂ : ℝ) - s) = -lam_j ^ 2 * (t₂ : ℝ) + lam_j ^ 2 * s by ring,
            Real.exp_add, Real.exp_add]
          ring
        have hs_le_T : (s : ℝ) ≤ T := by exact_mod_cast hsT.2
        have hexp_s : Real.exp (lam_j ^ 2 * (s : ℝ)) ^ 2 ≤ Real.exp (2 * lam_j ^ 2 * (T : ℝ)) := by
          rw [sq, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam_j])
        rw [hfac, mul_pow, mul_pow, mul_assoc]
        exact (mul_le_mul hqf (mul_le_mul_of_nonneg_left hexp_s (sq_nonneg _))
          (by positivity) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      · have hm₁ : s ∈ Ioc 0 t₁ := ⟨hsT.1, hs₁⟩
        have hm₂ : s ∉ Ioc 0 t₂ := fun h ↦ hs₂ h.2
        have hmem : s ∈ Ioc (min t₁ t₂) (max t₁ t₂) :=
          ⟨(min_le_right t₁ t₂).trans_lt (not_le.mp hs₂), hs₁.trans (le_max_left t₁ t₂)⟩
        rw [indicator_of_mem hm₁, indicator_of_notMem hm₂, sub_zero, hv₁ hm₁,
          indicator_of_mem hmem, mul_one]
        have hsub_nn : 0 ≤ (t₁ : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hs₁)
        have hexp_le : Real.exp (-lam_j ^ 2 * ((t₁ : ℝ) - s)) ^ 2 ≤ 1 :=
          pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam_j]))
        calc (Real.sqrt q_j * Real.exp (-lam_j ^ 2 * ((t₁ : ℝ) - s)) * f s) ^ 2
            = (Real.sqrt q_j * f s) ^ 2 * Real.exp (-lam_j ^ 2 * ((t₁ : ℝ) - s)) ^ 2 := by ring
          _ ≤ (|Real.sqrt q_j| ^ 2 * (auxSupNorm f) ^ 2) * 1 :=
            mul_le_mul hqf hexp_le (sq_nonneg _) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · have hm₁ : s ∉ Ioc 0 t₁ := fun h ↦ hs₁ h.2
        have hm₂ : s ∈ Ioc 0 t₂ := ⟨hsT.1, hs₂⟩
        have hmem : s ∈ Ioc (min t₁ t₂) (max t₁ t₂) :=
          ⟨(min_le_left t₁ t₂).trans_lt (not_le.mp hs₁), hs₂.trans (le_max_right t₁ t₂)⟩
        rw [indicator_of_notMem hm₁, indicator_of_mem hm₂, zero_sub, neg_sq, hv₂ hm₂,
          indicator_of_mem hmem, mul_one]
        have hsub_nn : 0 ≤ (t₂ : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hs₂)
        have hexp_le : Real.exp (-lam_j ^ 2 * ((t₂ : ℝ) - s)) ^ 2 ≤ 1 :=
          pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam_j]))
        calc (Real.sqrt q_j * Real.exp (-lam_j ^ 2 * ((t₂ : ℝ) - s)) * f s) ^ 2
            = (Real.sqrt q_j * f s) ^ 2 * Real.exp (-lam_j ^ 2 * ((t₂ : ℝ) - s)) ^ 2 := by ring
          _ ≤ (|Real.sqrt q_j| ^ 2 * (auxSupNorm f) ^ 2) * 1 :=
            mul_le_mul hqf hexp_le (sq_nonneg _) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · have hm₁ : s ∉ Ioc 0 t₁ := fun h ↦ hs₁ h.2
        have hm₂ : s ∉ Ioc 0 t₂ := fun h ↦ hs₂ h.2
        rw [indicator_of_notMem hm₁, indicator_of_notMem hm₂, sub_self, zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (by linarith)
    refine (integral_mono_ae hint_lhs hmaj_int hae_le).trans_eq ?_
    dsimp only [maj]
    rw [integral_const_mul,
      integral_add (((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul 2)
        (integrable_const (2 * K)),
      integral_const_mul, integral_indicator measurableSet_Ioc, setIntegral_const,
      integral_const, smul_eq_mul, smul_eq_mul, mul_one, measureReal_def, measureReal_def,
      timeMeasure_Ioc, min_eq_left (max_le ht₁ ht₂), timeMeasure_univ, ENNReal.coe_toReal]
    have hdiff_nn : 0 ≤ ((max t₁ t₂ : ℝ≥0) : ℝ) - ((min t₁ t₂ : ℝ≥0) : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast min_le_max)
    rw [ENNReal.toReal_ofReal hdiff_nn]
    have habs_eq : ((max t₁ t₂ : ℝ≥0) : ℝ) - ((min t₁ t₂ : ℝ≥0) : ℝ) = |(t₁ : ℝ) - (t₂ : ℝ)| := by
      push_cast; rw [max_sub_min_eq_abs, abs_sub_comm]
    rw [habs_eq]
    dsimp only [K]
    ring
  · simp only [modalSarIntegrand_of_not_isBoundedAuxFun lam_j q_j hf, map_zero, sub_self,
      norm_zero, zero_pow two_ne_zero]
    positivity

/-- Quantitative `L²(P)` increment bound for modal Ornstein–Uhlenbeck Wiener integrals on
`[0, T]`. -/
theorem norm_wienerIntegralL2_modalSarIntegrand_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (lam_j q_j : ℝ)
    (f : ℝ → ℝ) {t₁ t₂ T : ℝ≥0} (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    ‖hB.wienerIntegralL2 t₁ (modalSarIntegrand lam_j q_j f t₁) -
      hB.wienerIntegralL2 t₂ (modalSarIntegrand lam_j q_j f t₂)‖ ^ 2 ≤
      |Real.sqrt q_j| ^ 2 * (auxSupNorm f) ^ 2 *
        (2 * |(t₁ : ℝ) - (t₂ : ℝ)| +
          2 * (T : ℝ) *
            (Real.exp (-lam_j ^ 2 * (t₁ : ℝ)) - Real.exp (-lam_j ^ 2 * (t₂ : ℝ))) ^ 2 *
            Real.exp (2 * lam_j ^ 2 * (T : ℝ))) := by
  rw [← wienerIntegralL2_extendTimeLp hB ht₁, ← wienerIntegralL2_extendTimeLp hB ht₂,
    ← map_sub, hB.norm_wienerIntegralL2]
  exact norm_extendTimeLp_modalSarIntegrand_sub_sq_le lam_j q_j f ht₁ ht₂

/-- Continuity in `t : ℝ≥0` of the modal Ornstein–Uhlenbeck Wiener integral in `Lp ℝ 2 P`. -/
theorem continuous_wienerIntegralL2_modalSarIntegrand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (lam_j q_j : ℝ)
    (f : ℝ → ℝ) :
    Continuous (fun t : ℝ≥0 ↦ hB.wienerIntegralL2 t (modalSarIntegrand lam_j q_j f t)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let T : ℝ≥0 := t₀ + 1
  have ht₀T : t₀ ≤ T := le_self_add
  let bound : ℝ≥0 → ℝ := fun t ↦ Real.sqrt (|Real.sqrt q_j| ^ 2 * (auxSupNorm f) ^ 2 *
    (2 * |(t : ℝ) - (t₀ : ℝ)| +
      2 * (T : ℝ) *
        (Real.exp (-lam_j ^ 2 * (t : ℝ)) - Real.exp (-lam_j ^ 2 * (t₀ : ℝ))) ^ 2 *
        Real.exp (2 * lam_j ^ 2 * (T : ℝ))))
  have hbound_tend : Tendsto bound (𝓝 t₀) (𝓝 0) := by
    have hc : Continuous bound := by dsimp only [bound]; fun_prop
    simpa [bound] using hc.tendsto t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hbound_tend
  filter_upwards [isOpen_Iio.mem_nhds (lt_add_of_pos_right t₀ zero_lt_one)] with t (ht : t < T)
  have htT : t ≤ T := ht.le
  rw [Real.norm_of_nonneg (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt
    (norm_wienerIntegralL2_modalSarIntegrand_sub_sq_le hB lam_j q_j f htT ht₀T)

/-- Stochastic Fubini integration-by-parts identity:
`∫₀ᵀ √q_j e^{-λ_j²(T - s)} f(s) dβ_j(s) = -λ_j² ∫₀ᵀ (∫₀ˢ √q_j e^{-λ_j²(s - u)} f(u) dβ_j(u)) ds
+ ∫₀ᵀ √q_j f(s) dβ_j(s)`. -/
theorem modalSarIntegrand_stochastic_fubini {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (lam_j q_j : ℝ) (f : ℝ → ℝ) (T : ℝ≥0) :
    hB.wienerIntegralL2 T (modalSarIntegrand lam_j q_j f T) =
      -(lam_j ^ 2 • ∫ s in (0 : ℝ)..(T : ℝ),
          hB.wienerIntegralL2 s.toNNReal (modalSarIntegrand lam_j q_j f s.toNNReal)) +
        hB.wienerIntegralL2 T (modalNoiseIntegrand q_j f T) := by
  by_cases hf : IsBoundedAuxFun f
  · let g_s : ℝ → Lp ℝ 2 (timeMeasure T) := fun s ↦
      if hs : s.toNNReal ≤ T then
        extendTimeLp hs (modalSarIntegrand lam_j q_j f s.toNNReal)
      else 0
    have hg_cont : ContinuousOn g_s (Icc 0 (T : ℝ)) := by
      intro s₀ hs₀
      have hs₀T : s₀.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s₀ hs₀.1]; exact hs₀.2
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      let bound : ℝ → ℝ := fun s ↦ Real.sqrt (|Real.sqrt q_j| ^ 2 * (auxSupNorm f) ^ 2 *
        (2 * |(s.toNNReal : ℝ) - (s₀.toNNReal : ℝ)| +
          2 * (T : ℝ) *
            (Real.exp (-lam_j ^ 2 * (s.toNNReal : ℝ)) -
              Real.exp (-lam_j ^ 2 * (s₀.toNNReal : ℝ))) ^ 2 *
            Real.exp (2 * lam_j ^ 2 * (T : ℝ))))
      have hbt : Tendsto bound (𝓝[Icc 0 (T : ℝ)] s₀) (𝓝 0) := by
        have hc : Continuous bound := by dsimp only [bound]; fun_prop
        simpa [bound] using (hc.tendsto s₀).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hbt
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hsT : s.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
      simp only [g_s, hsT, hs₀T, ↓reduceDIte, Real.norm_of_nonneg (norm_nonneg _)]
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt
        (norm_extendTimeLp_modalSarIntegrand_sub_sq_le lam_j q_j f hsT hs₀T)
    have hg_int : IntervalIntegrable g_s volume 0 (T : ℝ) :=
      hg_cont.intervalIntegrable_of_Icc T.coe_nonneg
    have hcomm_W : (∫ s in (0 : ℝ)..(T : ℝ),
        hB.wienerIntegralL2 s.toNNReal (modalSarIntegrand lam_j q_j f s.toNNReal)) =
        hB.wienerIntegralL2 T (∫ s in (0 : ℝ)..(T : ℝ), g_s s) := by
      have hcongr : (∫ s in (0 : ℝ)..(T : ℝ),
          hB.wienerIntegralL2 s.toNNReal (modalSarIntegrand lam_j q_j f s.toNNReal)) =
          ∫ s in (0 : ℝ)..(T : ℝ), (hB.wienerIntegralL2 T).toContinuousLinearMap (g_s s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le T.coe_nonneg] at hs
        have hsT : s.toNNReal ≤ T := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
        simp only [g_s, hsT, ↓reduceDIte, LinearIsometry.coe_toContinuousLinearMap]
        exact (wienerIntegralL2_extendTimeLp hB hsT _).symm
      rw [hcongr, (hB.wienerIntegralL2 T).toContinuousLinearMap.intervalIntegral_comp_comm hg_int]
      rfl
    rw [hcomm_W, ← map_smul, ← map_neg, ← map_add]
    congr 1
    refine ext_inner_right ℝ fun h ↦ ?_
    rw [inner_add_left, inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial]
    have hinner_int : ⟪∫ s in (0 : ℝ)..(T : ℝ), g_s s, h⟫_ℝ =
        ∫ s in (0 : ℝ)..(T : ℝ), ⟪g_s s, h⟫_ℝ := by
      rw [real_inner_comm]
      have h1 := ((innerSL ℝ h).intervalIntegral_comp_comm hg_int).symm
      refine h1.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
      simp only [innerSL_apply_apply]
      exact real_inner_comm (g_s s) h
    rw [hinner_int]
    let Φ : ℝ → ℝ≥0 → ℝ := fun s u ↦
      if (u : ℝ) ≤ s then
        (Real.sqrt q_j * Real.exp (-lam_j ^ 2 * (s - (u : ℝ))) * f (u : ℝ)) * h u
      else 0
    have hinner_eq : ∀ s ∈ uIcc (0 : ℝ) (T : ℝ),
        ⟪g_s s, h⟫_ℝ = ∫ u, Φ s u ∂timeMeasure T := by
      intro s hs
      rw [uIcc_of_le T.coe_nonneg] at hs
      have hsT : s.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
      simp only [g_s, hsT, ↓reduceDIte]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_extendTimeLp hsT (modalSarIntegrand lam_j q_j f s.toNNReal),
        ae_restrict_of_ae_timeMeasure_le hsT (coeFn_modalSarIntegrand lam_j q_j hf s.toNNReal),
        ae_mem_Ioc_timeMeasure T] with u hu hval huT
      rw [hu, RCLike.inner_apply, conj_trivial]
      dsimp only [Φ]
      by_cases hus : (u : ℝ) ≤ s
      · have hum : u ∈ Ioc 0 s.toNNReal :=
          ⟨huT.1, by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hus⟩
        rw [indicator_of_mem hum, hval hum, Real.coe_toNNReal s hs.1,
          ite_eq_left_iff.mpr fun h' ↦ absurd hus h', mul_comm]
      · have hum : u ∉ Ioc 0 s.toNNReal := fun h' ↦ by
          have : (u : ℝ) ≤ s := by
            have := h'.2; rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1] at this; exact this
          exact hus this
        rw [indicator_of_notMem hum, ite_eq_right_iff.mpr fun h' ↦ absurd h' hus, mul_zero]
    rw [intervalIntegral.integral_congr hinner_eq]
    have hprod_int : Integrable (Function.uncurry Φ)
        ((volume.restrict (uIoc (0 : ℝ) T)).prod (timeMeasure T)) := by
      have hf_meas : AEStronglyMeasurable (fun p : ℝ × ℝ≥0 ↦ f (p.2 : ℝ))
          ((volume.restrict (uIoc (0 : ℝ) T)).prod (timeMeasure T)) :=
        (aestronglyMeasurable_timeMeasure_of_isBoundedAuxFun hf T).comp_snd
      have hh_meas : AEStronglyMeasurable (fun p : ℝ × ℝ≥0 ↦ h p.2)
          ((volume.restrict (uIoc (0 : ℝ) T)).prod (timeMeasure T)) :=
        (Lp.stronglyMeasurable h).aestronglyMeasurable.comp_snd
      have hker_meas : AEStronglyMeasurable
          (fun p : ℝ × ℝ≥0 ↦ Real.sqrt q_j * Real.exp (-lam_j ^ 2 * (p.1 - (p.2 : ℝ))))
          ((volume.restrict (uIoc (0 : ℝ) T)).prod (timeMeasure T)) := by fun_prop
      have hset : MeasurableSet {p : ℝ × ℝ≥0 | (p.2 : ℝ) ≤ p.1} :=
        measurableSet_le (NNReal.continuous_coe.measurable.comp measurable_snd) measurable_fst
      have hmeas : AEStronglyMeasurable (Function.uncurry Φ)
          ((volume.restrict (uIoc (0 : ℝ) T)).prod (timeMeasure T)) := by
        have heq : Function.uncurry Φ = {p : ℝ × ℝ≥0 | (p.2 : ℝ) ≤ p.1}.indicator
            (fun p ↦ Real.sqrt q_j * Real.exp (-lam_j ^ 2 * (p.1 - (p.2 : ℝ))) *
              f p.2 * h p.2) := by
          ext ⟨s, u⟩; simp [Φ, indicator]
        rw [heq]
        exact ((hker_meas.mul hf_meas).mul hh_meas).indicator hset
      have hdom : Integrable (fun p : ℝ × ℝ≥0 ↦ |Real.sqrt q_j| * auxSupNorm f * |h p.2|)
          ((volume.restrict (uIoc (0 : ℝ) T)).prod (timeMeasure T)) := by
        have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) T)) :=
          isFiniteMeasure_restrict.mpr (by simp)
        have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (uIoc (0 : ℝ) T)) :=
          integrable_const _
        have h2 : Integrable (fun u : ℝ≥0 ↦ |Real.sqrt q_j| * auxSupNorm f * |h u|)
            (timeMeasure T) :=
          ((Lp.memLp h).integrable one_le_two).norm.const_mul _
        simpa using h1.mul_prod h2
      refine hdom.mono' hmeas ?_
      have hae_f : ∀ᵐ p : ℝ × ℝ≥0 ∂(volume.restrict (uIoc (0 : ℝ) T)).prod (timeMeasure T),
          |f (p.2 : ℝ)| ≤ auxSupNorm f :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_abs_le_auxSupNorm_timeMeasure hf T)
      filter_upwards [hae_f] with ⟨s, u⟩ hfu
      dsimp only [Function.uncurry, Φ]
      by_cases hus : (u : ℝ) ≤ s
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hus h', Real.norm_eq_abs, abs_mul, abs_mul,
          abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-lam_j ^ 2 * (s - (u : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam_j, sub_nonneg.mpr hus])
        calc |Real.sqrt q_j| * Real.exp (-lam_j ^ 2 * (s - (u : ℝ))) * |f u| * |h u|
            ≤ |Real.sqrt q_j| * 1 * auxSupNorm f * |h u| := by gcongr
          _ = |Real.sqrt q_j| * auxSupNorm f * |h u| := by ring
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hus, norm_zero]
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (auxSupNorm_nonneg f)) (abs_nonneg _)
    have hae_fub : ∀ᵐ u ∂timeMeasure T,
        -(lam_j ^ 2 * ∫ s in (0 : ℝ)..(T : ℝ), Φ s u) +
          ⟪(modalNoiseIntegrand q_j f T) u, h u⟫_ℝ =
          ⟪(modalSarIntegrand lam_j q_j f T) u, h u⟫_ℝ := by
      filter_upwards [coeFn_modalSarIntegrand lam_j q_j hf T,
        coeFn_modalNoiseIntegrand q_j hf T, ae_mem_Ioc_timeMeasure T] with u hsar hnoise huT
      rw [hsar, hnoise, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
      have hu_le : (u : ℝ) ≤ T := by exact_mod_cast huT.2
      have hsplit : (∫ s in (0 : ℝ)..(T : ℝ), Φ s u) =
          ∫ s in (u : ℝ)..(T : ℝ),
            (Real.sqrt q_j * Real.exp (-lam_j ^ 2 * (s - (u : ℝ))) * f (u : ℝ)) * h u := by
        have h1 : IntervalIntegrable (fun s ↦ Φ s u) volume 0 (u : ℝ) := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
          have hne : ∀ᵐ s ∂volume, s ≠ (u : ℝ) := by
            rw [ae_iff]; simp
          refine (ae_restrict_iff' measurableSet_uIoc).mpr (hne.mono fun s hsu hs_mem ↦ ?_)
          rw [uIoc_of_le u.coe_nonneg] at hs_mem
          have hlt : s < (u : ℝ) := lt_of_le_of_ne hs_mem.2 hsu
          simp [Φ, not_le.mpr hlt]
        have h2 : IntervalIntegrable (fun s ↦ Φ s u) volume (u : ℝ) (T : ℝ) := by
          have hcont : Continuous fun s : ℝ ↦
              (Real.sqrt q_j * Real.exp (-lam_j ^ 2 * (s - (u : ℝ))) * f (u : ℝ)) * h u := by
            fun_prop
          refine (hcont.intervalIntegrable (u : ℝ) T).congr_ae ?_
          refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun s hs ↦ ?_)
          rw [uIoc_of_le hu_le] at hs
          simp [Φ, hs.1.le]
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        have hzero : (∫ s in (0 : ℝ)..(u : ℝ), Φ s u) = 0 := by
          rw [intervalIntegral.integral_of_le u.coe_nonneg]
          refine setIntegral_eq_zero_of_ae_eq_zero ?_
          have hne : ∀ᵐ s ∂volume, s ≠ (u : ℝ) := by
            rw [ae_iff]; simp
          filter_upwards [hne] with s hsu hs
          simp [Φ, not_le.mpr (lt_of_le_of_ne hs.2 hsu)]
        rw [hzero, zero_add]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hu_le] at hs
        simp [Φ, hs.1]
      rw [hsplit]
      have hftc : lam_j ^ 2 * ∫ s in (u : ℝ)..(T : ℝ),
          (Real.sqrt q_j * Real.exp (-lam_j ^ 2 * (s - (u : ℝ))) * f (u : ℝ)) * h u =
          (1 - Real.exp (-lam_j ^ 2 * ((T : ℝ) - (u : ℝ)))) *
            (Real.sqrt q_j * f (u : ℝ) * h u) := by
        by_cases hlam0 : lam_j = 0
        · simp [hlam0]
        · have hc : lam_j ^ 2 ≠ 0 := pow_ne_zero 2 hlam0
          have hpull : (∫ s in (u : ℝ)..(T : ℝ),
              (Real.sqrt q_j * Real.exp (-lam_j ^ 2 * (s - (u : ℝ))) * f (u : ℝ)) * h u) =
              (Real.sqrt q_j * f (u : ℝ) * h u) *
                ∫ s in (u : ℝ)..(T : ℝ), Real.exp (-lam_j ^ 2 * (s - (u : ℝ))) := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun s _ ↦ by ring
          rw [hpull]
          let F : ℝ → ℝ := fun s ↦ -Real.exp (-lam_j ^ 2 * (s - (u : ℝ))) / lam_j ^ 2
          have hderiv : ∀ s ∈ uIcc (u : ℝ) (T : ℝ),
              HasDerivAt F (Real.exp (-lam_j ^ 2 * (s - (u : ℝ)))) s := by
            intro s _
            have hlin : HasDerivAt (fun x : ℝ ↦ -lam_j ^ 2 * (x - (u : ℝ))) (-lam_j ^ 2) s :=
              (((hasDerivAt_id s).sub_const (u : ℝ)).const_mul (-lam_j ^ 2)).congr_deriv (by ring)
            refine (hlin.exp.neg.div_const (lam_j ^ 2)).congr_deriv ?_
            field_simp [hc]
          have hintF : IntervalIntegrable (fun s ↦ Real.exp (-lam_j ^ 2 * (s - (u : ℝ))))
              volume (u : ℝ) T :=
            (by fun_prop : Continuous fun s ↦ Real.exp (-lam_j ^ 2 * (s - (u : ℝ))))
              |>.intervalIntegrable _ _
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF]
          simp only [F, sub_self, mul_zero, Real.exp_zero]
          field_simp [hc]
          ring
      rw [hftc]
      ring
    have hint_phi : Integrable (fun u : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(T : ℝ), Φ s u) (timeMeasure T) := by
      have h1 := hprod_int.integral_prod_right
      refine h1.congr (ae_of_all _ fun u ↦ ?_)
      dsimp only [Function.uncurry]
      rw [intervalIntegral.integral_of_le T.coe_nonneg, uIoc_of_le T.coe_nonneg]
    have hint_noise : Integrable (fun u ↦ ⟪(modalNoiseIntegrand q_j f T) u, h u⟫_ℝ)
        (timeMeasure T) :=
      (Lp.memLp (modalNoiseIntegrand q_j f T)).integrable_inner (Lp.memLp h)
    have hint_phi_neg :
        Integrable (fun u : ℝ≥0 ↦ -(lam_j ^ 2 * ∫ s in (0 : ℝ)..(T : ℝ), Φ s u))
          (timeMeasure T) :=
      (hint_phi.const_mul (lam_j ^ 2)).neg
    rw [intervalIntegral_integral_swap hprod_int, ← integral_const_mul, ← integral_neg,
      L2.inner_def, L2.inner_def]
    rw [show (∫ a : ℝ≥0, -(lam_j ^ 2 * ∫ x in (0 : ℝ)..(T : ℝ), Φ x a) ∂timeMeasure T) +
        ∫ a : ℝ≥0, ⟪(modalNoiseIntegrand q_j f T) a, h a⟫_ℝ ∂timeMeasure T =
        ∫ a : ℝ≥0, (-(lam_j ^ 2 * ∫ x in (0 : ℝ)..(T : ℝ), Φ x a) +
          ⟪(modalNoiseIntegrand q_j f T) a, h a⟫_ℝ) ∂timeMeasure T from
        (integral_add hint_phi_neg hint_noise).symm]
    exact (integral_congr_ae hae_fub).symm
  · simp [modalSarIntegrand_of_not_isBoundedAuxFun lam_j q_j hf,
      modalNoiseIntegrand_of_not_isBoundedAuxFun q_j hf]

end BoundedAuxAndIntegrands

/-! ### 2. $Q$-Wiener Process on $X$ -/

section QWienerDefs

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma orthonormal_coe_u {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    Orthonormal ℝ (fun j : ℕ ↦ (u j : X)) :=
  (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr u.orthonormal

/-- Infinite-dimensional $Q$-Wiener process $B_t = \sum_j \sqrt{q_j}\, \beta_j(t)\, u_j$ in
`Lp X 2 P` along a Hilbert basis `u` of `(ker A)ᗮ` (Eq. (6), line 120). -/
noncomputable def qWienerL2 {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) (t : ℝ≥0) :
    Lp X 2 P :=
  hilbertWienerSeriesL2 hβ (fun j ↦ (u j : X)) t
    (fun j ↦ Lp.const 2 (timeMeasure t) (Real.sqrt (q j)))

theorem qWienerL2_def {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) (t : ℝ≥0) :
    qWienerL2 hβ u q t =
      hilbertWienerSeriesL2 hβ (fun j ↦ (u j : X)) t
        (fun j ↦ Lp.const 2 (timeMeasure t) (Real.sqrt (q j))) := by rfl

@[simp]
theorem qWienerL2_zero {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) :
    qWienerL2 hβ u q 0 = 0 := by
  rw [qWienerL2_def, hilbertWienerSeriesL2_horizon_zero]

/-- Increment `B_b - B_a` of the $Q$-Wiener process in `Lp X 2 P`. -/
noncomputable def qWienerIncrementL2 {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) (a b : ℝ≥0) :
    Lp X 2 P :=
  qWienerL2 hβ u q b - qWienerL2 hβ u q a

theorem qWienerIncrementL2_def {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) (a b : ℝ≥0) :
    qWienerIncrementL2 hβ u q a b = qWienerL2 hβ u q b - qWienerL2 hβ u q a := by rfl

@[simp]
theorem qWienerIncrementL2_self {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) (a : ℝ≥0) :
    qWienerIncrementL2 hβ u q a a = 0 :=
  sub_self _

@[simp]
theorem qWienerIncrementL2_zero_left {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) (b : ℝ≥0) :
    qWienerIncrementL2 hβ u q 0 b = qWienerL2 hβ u q b := by
  rw [qWienerIncrementL2_def, qWienerL2_zero, sub_zero]

end QWienerDefs

section QWienerProperties

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma norm_lpConst_timeMeasure_sq (t : ℝ≥0) (c : ℝ) :
    ‖Lp.const 2 (timeMeasure t) c‖ ^ 2 = (t : ℝ) * c ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hae : (fun s ↦ ‖(Lp.const 2 (timeMeasure t) c) s‖ ^ 2) =ᵐ[timeMeasure t]
      fun _ ↦ c ^ 2 := by
    filter_upwards [Lp.coeFn_const 2 (timeMeasure t) c] with s hs
    rw [hs, Function.const_apply, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, integral_const, measureReal_def, timeMeasure_univ,
    ENNReal.coe_toReal, smul_eq_mul]

private lemma summable_norm_lpConst_sqrt_q_sq (t : ℝ≥0) {q : ℕ → ℝ}
    (hq_nn : ∀ j, 0 ≤ q j) (hq : Summable q) :
    Summable fun j : ℕ ↦ ‖Lp.const 2 (timeMeasure t) (Real.sqrt (q j))‖ ^ 2 := by
  refine (hq.mul_left (t : ℝ)).congr fun j ↦ ?_
  rw [norm_lpConst_timeMeasure_sq, Real.sq_sqrt (hq_nn j)]

/-- Exact mean-square trace identity `‖B_t‖_{L²(P; X)}^2 = t * ∑' j, q j`. -/
theorem norm_qWienerL2_sq {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {q : ℕ → ℝ}
    (hq_nn : ∀ j, 0 ≤ q j) (hq : Summable q) (t : ℝ≥0) :
    ‖qWienerL2 hβ u q t‖ ^ 2 = (t : ℝ) * ∑' j, q j := by
  rw [qWienerL2_def, norm_hilbertWienerSeriesL2_sq hβ (orthonormal_coe_u u) t
    (summable_norm_lpConst_sqrt_q_sq t hq_nn hq), ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [norm_lpConst_timeMeasure_sq, Real.sq_sqrt (hq_nn j)]

/-- Zero Bochner expectation of the $Q$-Wiener process `qWienerL2`. -/
@[simp]
theorem integral_qWienerL2 {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ) (t : ℝ≥0) :
    ∫ ω, (qWienerL2 hβ u q t) ω ∂P = 0 := by
  rw [qWienerL2_def, integral_hilbertWienerSeriesL2_eq_zero]

/-- Representation of `qWienerIncrementL2` on `[a, b]` (`a ≤ b ≤ T`) inside a common horizon
`timeMeasure T` via `indicatorConstLp` on `Ioc a b`. -/
theorem qWienerIncrementL2_eq_hilbertWienerSeriesL2 {A : X →L[ℝ] Y}
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {q : ℕ → ℝ}
    (hq_nn : ∀ j, 0 ≤ q j) (hq : Summable q) {a b T : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) :
    qWienerIncrementL2 hβ u q a b =
      hilbertWienerSeriesL2 hβ (fun j ↦ (u j : X)) T
        (fun j ↦ indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
          (measure_ne_top _ _) (Real.sqrt (q j))) := by
  have haT : a ≤ T := hab.trans hbT
  rw [qWienerIncrementL2_def, qWienerL2_def, qWienerL2_def,
    ← hilbertWienerSeriesL2_extendTimeLp hβ (fun j ↦ (u j : X)) hbT,
    ← hilbertWienerSeriesL2_extendTimeLp hβ (fun j ↦ (u j : X)) haT]
  have hsb : Summable fun j : ℕ ↦
      ‖extendTimeLp hbT (Lp.const 2 (timeMeasure b) (Real.sqrt (q j)))‖ ^ 2 := by
    simpa only [LinearIsometry.norm_map] using summable_norm_lpConst_sqrt_q_sq b hq_nn hq
  have hsa : Summable fun j : ℕ ↦
      ‖extendTimeLp haT (Lp.const 2 (timeMeasure a) (Real.sqrt (q j)))‖ ^ 2 := by
    simpa only [LinearIsometry.norm_map] using summable_norm_lpConst_sqrt_q_sq a hq_nn hq
  rw [← hilbertWienerSeriesL2_sub hβ (orthonormal_coe_u u) T hsb hsa]
  congr 1
  ext j : 1
  apply Lp.ext
  have hc_b : ∀ᵐ s ∂timeMeasure b,
      (Lp.const 2 (timeMeasure b) (Real.sqrt (q j))) s = Real.sqrt (q j) :=
    Lp.coeFn_const 2 (timeMeasure b) (Real.sqrt (q j))
  have hc_a : ∀ᵐ s ∂timeMeasure a,
      (Lp.const 2 (timeMeasure a) (Real.sqrt (q j))) s = Real.sqrt (q j) :=
    Lp.coeFn_const 2 (timeMeasure a) (Real.sqrt (q j))
  filter_upwards [Lp.coeFn_sub
      (extendTimeLp hbT (Lp.const 2 (timeMeasure b) (Real.sqrt (q j))))
      (extendTimeLp haT (Lp.const 2 (timeMeasure a) (Real.sqrt (q j)))),
    coeFn_extendTimeLp hbT (Lp.const 2 (timeMeasure b) (Real.sqrt (q j))),
    coeFn_extendTimeLp haT (Lp.const 2 (timeMeasure a) (Real.sqrt (q j))),
    ae_restrict_of_ae_timeMeasure_le hbT hc_b,
    ae_restrict_of_ae_timeMeasure_le haT hc_a,
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (s := Ioc a b)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := Real.sqrt (q j)),
    ae_mem_Ioc_timeMeasure T] with s hsub hb_ind ha_ind hb_c ha_c hind hsT
  simp only [Pi.sub_apply] at hsub ⊢
  rw [hsub, hb_ind, ha_ind, hind]
  by_cases hsa_mem : s ∈ Ioc 0 a
  · have hsb_mem : s ∈ Ioc 0 b := ⟨hsa_mem.1, hsa_mem.2.trans hab⟩
    have hnot : s ∉ Ioc a b := fun h ↦ (lt_irrefl s (hsa_mem.2.trans_lt h.1)).elim
    rw [indicator_of_mem hsb_mem, indicator_of_mem hsa_mem, hb_c hsb_mem, ha_c hsa_mem,
      indicator_of_notMem hnot]
    exact sub_self _
  · have h0s : 0 < s := hsT.1
    have ha_lt_s : a < s := not_le.mp fun hle ↦ hsa_mem ⟨h0s, hle⟩
    by_cases hsb_mem : s ∈ Ioc 0 b
    · have hab_mem : s ∈ Ioc a b := ⟨ha_lt_s, hsb_mem.2⟩
      rw [indicator_of_mem hsb_mem, indicator_of_notMem hsa_mem, hb_c hsb_mem, sub_zero,
        indicator_of_mem hab_mem]
    · have hnot : s ∉ Ioc a b := fun h ↦ hsb_mem ⟨h0s, h.2⟩
      rw [indicator_of_notMem hsb_mem, indicator_of_notMem hsa_mem, sub_zero,
        indicator_of_notMem hnot]

/-- Exact mean-square norm `‖B_b - B_a‖_{L²(P; X)}^2 = (b - a) * ∑' j, q j` for `a ≤ b`. -/
theorem norm_qWienerIncrementL2_sq {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {q : ℕ → ℝ}
    (hq_nn : ∀ j, 0 ≤ q j) (hq : Summable q) {a b : ℝ≥0} (hab : a ≤ b) :
    ‖qWienerIncrementL2 hβ u q a b‖ ^ 2 = ((b : ℝ) - (a : ℝ)) * ∑' j, q j := by
  rw [qWienerIncrementL2_eq_hilbertWienerSeriesL2 hβ u hq_nn hq hab le_rfl]
  have hnorm_ind (j : ℕ) :
      ‖indicatorConstLp (μ := timeMeasure b) 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) (Real.sqrt (q j))‖ ^ 2 = ((b : ℝ) - (a : ℝ)) * q j := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), one_div, ENNReal.toReal_ofNat,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hq_nn j),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul measureReal_nonneg]
    norm_num
    rw [measureReal_def, timeMeasure_Ioc, min_self,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hab)), mul_comm]
  have hsum_ind : Summable fun j : ℕ ↦
      ‖indicatorConstLp (μ := timeMeasure b) 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) (Real.sqrt (q j))‖ ^ 2 :=
    (hq.mul_left ((b : ℝ) - (a : ℝ))).congr fun j ↦ (hnorm_ind j).symm
  rw [norm_hilbertWienerSeriesL2_sq hβ (orthonormal_coe_u u) b hsum_ind, ← tsum_mul_left]
  exact tsum_congr hnorm_ind

/-- Bilinear modal expansion `⟪Q x, y⟫_ℝ = ∑' j, q j * ⟪u j, x⟫_ℝ * ⟪u j, y⟫_ℝ` for any
covariance operator satisfying `IsDiagonalizedOn Q A u q`. -/
private lemma hasSum_inner_isDiagonalizedOn {Q : X →L[ℝ] X} {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {q : ℕ → ℝ}
    (hQ : IsDiagonalizedOn Q A u q) (x y : X) :
    HasSum (fun j : ℕ ↦ q j * ⟪(u j : X), x⟫_ℝ * ⟪(u j : X), y⟫_ℝ) ⟪Q x, y⟫_ℝ := by
  let K : Submodule ℝ X := LinearMap.ker (A : X →ₗ[ℝ] Y)
  have : K.HasOrthogonalProjection := inferInstance
  have hadj : Q.adjoint = Q := hQ.isSelfAdjoint.star_eq
  let wx : Kᗮ := Kᗮ.orthogonalProjectionOnto x
  let wy : Kᗮ := Kᗮ.orthogonalProjectionOnto y
  have hQx : Q x = Q (wx : X) := by
    conv_lhs => rw [(K.starProjection_add_starProjection_orthogonal x).symm]
    rw [map_add, hQ.apply_ker _ (K.starProjection_apply_mem x), zero_add,
      Kᗮ.coe_orthogonalProjectionOnto_apply x]
  have hQw_mem : Q (wx : X) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, hQ.apply_ker z hz, inner_zero_left]
  have hinner_eq : ⟪Q x, y⟫_ℝ = ⟪Q (wx : X), (wy : X)⟫_ℝ := by
    have hperp : ⟪Q (wx : X), K.starProjection y⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hQw_mem _ (K.starProjection_apply_mem y)
    rw [hQx]
    conv_lhs => rw [(K.starProjection_add_starProjection_orthogonal y).symm]
    rw [inner_add_right, hperp, zero_add, Kᗮ.coe_orthogonalProjectionOnto_apply y]
  rw [hinner_eq]
  have hs := (u.hasSum_inner_smul_apply (Q ∘L Kᗮ.subtypeL) wx).mapL (innerSL ℝ (wy : X))
  simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hs
  rw [real_inner_comm (Q (wx : X)) (wy : X)] at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [hQ.apply_u j, smul_smul, real_inner_smul_right]
  have hux : ⟪u j, wx⟫_ℝ = ⟪(u j : X), x⟫_ℝ :=
    Kᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (u j) x
  have huy : ⟪(wy : X), (u j : X)⟫_ℝ = ⟪(u j : X), y⟫_ℝ := by
    rw [real_inner_comm]
    exact Kᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (u j) y
  rw [hux, huy]
  ring

/-- Centered Gaussian law of `qWienerL2` on a separable real Hilbert space `X`. -/
theorem hasGaussianLaw_qWienerL2 [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {q : ℕ → ℝ}
    (hq_nn : ∀ j, 0 ≤ q j) (hq : Summable q) (t : ℝ≥0) :
    HasGaussianLaw (qWienerL2 hβ u q t) P :=
  hasGaussianLaw_hilbertWienerSeriesL2 hβ (orthonormal_coe_u u) t
    (summable_norm_lpConst_sqrt_q_sq t hq_nn hq)

/-- The centered covariance operator of `qWienerL2` at time `t` equals `(t : ℝ) • Q`. -/
theorem centeredCovarianceOperator_qWienerL2 [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {Q : X →L[ℝ] X} {A : X →L[ℝ] Y}
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {q : ℕ → ℝ}
    (hQ : IsDiagonalizedOn Q A u q) (hq : Summable q) (t : ℝ≥0) :
    centeredCovarianceOperator (P.map (qWienerL2 hβ u q t)) = (t : ℝ) • Q := by
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [qWienerL2_def, inner_centeredCovarianceOperator_hilbertWienerSeriesL2 hβ
    (orthonormal_coe_u u) t (summable_norm_lpConst_sqrt_q_sq t hQ.q_nonneg hq) x y,
    smul_apply, real_inner_smul_left]
  have hhas := (hasSum_inner_isDiagonalizedOn hQ x y).mul_left (t : ℝ)
  rw [← hhas.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [norm_lpConst_timeMeasure_sq, Real.sq_sqrt (hQ.q_nonneg j)]
  ring

end QWienerProperties

end Papers.arxiv_2201_09411
