module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10055.Fresnel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Contour-Rotated Fresnel Representation and Regularity Infrastructure

This module formalizes Step 1 and the regularity/derivative-bound infrastructure for Step 2 of
Theorem 3.3 (`satz_Greensfunction`) from Peter Schlosser, *Time evolution of superoscillations
for the Schrödinger equation on `ℝ \ {0}`*, `arXiv:2203.10055v1`, factored under
`SatisfiesGreensCoreOn (doubleSector α)` for reuse in Theorem 3.3 and Corollary 3.4.

## Main declarations

* `Papers.«arxiv-2203.10055».greensExt_eq_exp_mul_reduced`: oscillatory Gaussian decomposition
  `G(t, x, z) = exp(i a(t) (z - x)^2) G̃(t, x, z)`.
* `Papers.«arxiv-2203.10055».integrable_rotated_greens_of_core`: absolute integrability on `ℝ`
  of `y ↦ Gext t x (y e^{i α}) F(y e^{i α})`.
* `Papers.«arxiv-2203.10055».hasWaveFunctionLimit_of_core`,
  `Papers.«arxiv-2203.10055».waveFunction_eq_rotated_integral`: existence of the wave function
  limit `Ψ(t, x; F)` and its contour-rotated Fresnel representation (`main.tex:437-455`).
* `Papers.«arxiv-2203.10055».waveFunction_add`, `Papers.«arxiv-2203.10055».waveFunction_smul`,
  `Papers.«arxiv-2203.10055».waveFunction_finset_sum`: linearity of `waveFunction` on `𝒜_q(ℂ)`.
* `Papers.«arxiv-2203.10055».integrable_exp_quad_lin_rpow_real`,
  `Papers.«arxiv-2203.10055».hasDerivAt_greensExt_x`,
  `Papers.«arxiv-2203.10055».norm_deriv_x_greensExt_le`: kernel derivative formulas and bounds.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Real Interval

namespace Papers.arxiv_2203_10055

/-! ### Local absolute continuity, punctured `C^1`, and Carathéodory measurability helpers -/

private lemma sin_pos_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
private lemma cos_pos_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hα.2], hα.2⟩
private lemma ae_ne_zero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
  rw [ae_iff]; exact measure_mono_null (fun (y : ℝ) hy ↦ not_not.mp hy) (measure_singleton 0)
/-- Contour ray `y ↦ y e^{i α}` in the double sector `doubleSector α`. -/
abbrev rotRayC (α y : ℝ) : ℂ := (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
lemma norm_rotRayC (α y : ℝ) : ‖rotRayC α y‖ = |y| := by
  rw [rotRayC, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
lemma isLocallyACOn_congr {I : Set ℝ} {f g : ℝ → ℂ} (hf : IsLocallyACOn I f)
    (heq : Set.EqOn f g I) : IsLocallyACOn I g := by
  rw [isLocallyACOn_def] at hf ⊢
  exact fun x hx y hy hsub ↦ (hf x hx y hy hsub).congr (heq.mono hsub)
lemma isLocallyACOn_mul_const {I : Set ℝ} {f : ℝ → ℂ} (hf : IsLocallyACOn I f) (c : ℂ) :
    IsLocallyACOn I (fun s ↦ f s * c) := by
  rw [isLocallyACOn_def] at hf ⊢
  exact fun x hx y hy hsub ↦ by simpa [mul_comm c] using (hf x hx y hy hsub).const_smul c
lemma isLocallyACOn_continuousAt {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℂ}
    (hf : IsLocallyACOn I f) {x : ℝ} (hx : x ∈ I) : ContinuousAt f x := by
  rw [isLocallyACOn_def] at hf; rcases Metric.isOpen_iff.mp hI x hx with ⟨r, hr, hball⟩
  have hsub : Icc (x - r / 2) (x + r / 2) ⊆ I := fun u hu ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have huIcc : uIcc (x - r / 2) (x + r / 2) = Icc (x - r / 2) (x + r / 2) :=
    uIcc_of_le (by linarith)
  exact (huIcc ▸ (hf _ (hsub ⟨le_rfl, by linarith⟩) _ (hsub ⟨by linarith, le_rfl⟩)
    (huIcc ▸ hsub)).continuousOn).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
lemma isLocallyACOn_continuousOn {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℂ}
    (hf : IsLocallyACOn I f) : ContinuousOn f I :=
  fun _ hx ↦ (isLocallyACOn_continuousAt hI hf hx).continuousWithinAt
lemma exists_rat_Ioo_subset_of_isOpen {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ p : ℚ × ℚ, (p.1 : ℝ) < p.2 ∧ x ∈ Ioo (p.1 : ℝ) p.2 ∧ Icc (p.1 : ℝ) p.2 ⊆ I := by
  rcases Metric.isOpen_iff.mp hI x hx with ⟨r, hr, hball⟩
  rcases exists_rat_btwn (sub_lt_self x (half_pos hr)) with ⟨q₁, _, hq₁⟩
  rcases exists_rat_btwn (lt_add_of_pos_right x (half_pos hr)) with ⟨q₂, hq₂, _⟩
  refine ⟨(q₁, q₂), hq₁.trans hq₂, ⟨hq₁, hq₂⟩, fun u hu ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
lemma ae_hasDerivAt_of_integral_sub {I : Set ℝ} (hI_open : IsOpen I)
    {f g : ℝ → ℂ} (hg : LocallyIntegrableOn g I volume)
    (hfg : ∀ x ∈ I, ∀ y ∈ I, f y - f x = ∫ s in x..y, g s) :
    ∀ᵐ s : ℝ, s ∈ I → HasDerivAt f (g s) s := by
  have hrat : ∀ p : ℚ × ℚ, ∀ᵐ s : ℝ,
      (p.1 : ℝ) < p.2 → Icc (p.1 : ℝ) p.2 ⊆ I → s ∈ Ioo (p.1 : ℝ) p.2 →
        HasDerivAt f (g s) s := fun p ↦ by
    by_cases hp : (p.1 : ℝ) < p.2 ∧ Icc (p.1 : ℝ) p.2 ⊆ I
    · have hint : IntervalIntegrable g volume (p.1 : ℝ) p.2 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.1.le).mpr
          (((hg.mono_set hp.2).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      filter_upwards [hint.ae_hasDerivAt_integral] with s hs _ _ hs_mem
      have hu : uIcc (p.1 : ℝ) p.2 = Icc (p.1 : ℝ) p.2 := uIcc_of_le hp.1.le
      refine ((hs (hu ▸ Ioo_subset_Icc_self hs_mem) (p.1 : ℝ)
        (hu ▸ left_mem_Icc.mpr hp.1.le)).const_add (f p.1)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs_mem.1 hs_mem.2] with u hu_mem
      exact eq_add_of_sub_eq' (hfg (p.1 : ℝ) (hp.2 (left_mem_Icc.mpr hp.1.le)) u
        (hp.2 (Ioo_subset_Icc_self hu_mem)))
    · exact Filter.Eventually.of_forall fun _ h1 h2 ↦ (hp ⟨h1, h2⟩).elim
  filter_upwards [ae_all_iff.mpr hrat] with s hs hsI
  rcases exists_rat_Ioo_subset_of_isOpen hI_open hsI with ⟨p, hlt, hs_mem, hsub⟩
  exact hs p hlt hsub hs_mem
lemma isLocallyACOn_ae_differentiableAt {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : I.OrdConnected) {f : ℝ → ℂ} (hf : IsLocallyACOn I f) :
    ∀ᵐ s : ℝ, s ∈ I → DifferentiableAt ℝ f s := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · rcases (isLocallyACOn_iff_exists_locallyIntegrableOn hI_open hI_conn hne f).mp hf with
      ⟨g, hg, hfg⟩
    filter_upwards [ae_hasDerivAt_of_integral_sub hI_open hg hfg] with s hs hsI
    exact (hs hsI).differentiableAt
lemma hasDerivAt_of_isLocallyACOn_deriv {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : I.OrdConnected) {f : ℝ → ℂ} (hf : IsLocallyACOn I f)
    (hdf : IsLocallyACOn I (deriv f)) {x : ℝ} (hx : x ∈ I) : HasDerivAt f (deriv f x) x := by
  have hmeas : StronglyMeasurableAtFilter (deriv f) (𝓝 x) volume := ⟨I, hI_open.mem_nhds hx,
    (isLocallyACOn_continuousOn hI_open hdf).aestronglyMeasurable hI_open.measurableSet⟩
  have hd := ((intervalIntegral.integral_hasStrictDerivAt_right IntervalIntegrable.refl hmeas
    (isLocallyACOn_continuousAt hI_open hdf hx)).hasDerivAt).const_add (f x)
  rw [isLocallyACOn_def] at hf; refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hI_open.mem_nhds hx] with u hu
  exact eq_add_of_sub_eq'
    (hf x hx u hu (hI_conn.uIcc_subset hx hu)).integral_deriv_eq_sub_of_finiteDimensional.symm
lemma hasDerivAt_of_isLocallyACPunctured_deriv {f : ℝ → ℂ}
    (hf : IsLocallyACPunctured f) (hdf : IsLocallyACPunctured (deriv f)) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt f (deriv f x) x ∧ ContinuousAt f x ∧ ContinuousAt (deriv f) x := by
  rcases (isLocallyACPunctured_def f).mp hf with ⟨hf_neg, hf_pos⟩
  rcases (isLocallyACPunctured_def (deriv f)).mp hdf with ⟨hdf_neg, hdf_pos⟩
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact ⟨hasDerivAt_of_isLocallyACOn_deriv isOpen_Iio ordConnected_Iio hf_neg hdf_neg hlt,
      isLocallyACOn_continuousAt isOpen_Iio hf_neg hlt,
      isLocallyACOn_continuousAt isOpen_Iio hdf_neg hlt⟩
  · exact ⟨hasDerivAt_of_isLocallyACOn_deriv isOpen_Ioi ordConnected_Ioi hf_pos hdf_pos hgt,
      isLocallyACOn_continuousAt isOpen_Ioi hf_pos hgt,
      isLocallyACOn_continuousAt isOpen_Ioi hdf_pos hgt⟩

lemma measurable_indicator_of_isOpen {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℂ}
    (hg : ContinuousOn g U) : Measurable (U.indicator g) := by
  classical
  refine measurable_of_isOpen fun O hO ↦ ?_
  rcases continuousOn_iff'.mp hg O hO with ⟨V, hV_open, hV_eq⟩
  have hpre : U.indicator g ⁻¹' O = (V ∩ U) ∪ (if (0 : ℂ) ∈ O then Uᶜ else ∅) := by
    ext y; by_cases hy : y ∈ U
    · have hiff : g y ∈ O ↔ y ∈ V := by simpa [hy] using Set.ext_iff.mp hV_eq y
      by_cases h0 : (0 : ℂ) ∈ O <;> simp [Set.indicator, hy, hiff, h0]
    · by_cases h0 : (0 : ℂ) ∈ O <;> simp [Set.indicator, hy, h0]
  rw [hpre]; refine (hV_open.inter hU).measurableSet.union ?_
  by_cases h0 : (0 : ℂ) ∈ O <;> simp [h0, hU.measurableSet.compl]
lemma measurable_piecewise_punctured_of_continuousOn {g : ℝ → ℂ}
    (hg : ContinuousOn g puncturedReal) : Measurable (puncturedReal.indicator g) :=
  measurable_indicator_of_isOpen isOpen_puncturedReal hg

lemma measurable_caratheodory_open {Ω : Type*} [MeasurableSpace Ω] {I : Set ℝ}
    (hI : IsOpen I) {W : Set Ω} (hW : MeasurableSet W) {h : ℝ → Ω → ℂ}
    (hcont : ∀ ω ∈ W, ContinuousOn (fun s ↦ h s ω) I)
    (hmeas : ∀ s ∈ I, Measurable (W.indicator (h s))) :
    Measurable ((I ×ˢ W).indicator (Function.uncurry h)) := by
  classical
  let qPt : ℕ → ℤ → ℝ := fun n k ↦ (k : ℝ) / (2 : ℝ) ^ n
  let fiber : ℕ → ℤ → Ω → ℂ := fun n k ↦
    if qPt n k ∈ I then W.indicator (h (qPt n k)) else 0
  have hfiber_meas : ∀ n k, Measurable (fiber n k) := fun n k ↦ by
    dsimp only [fiber]; split_ifs with hk
    · exact hmeas (qPt n k) hk
    · exact measurable_const
  let idx : ℕ → ℝ → ℤ := fun n s ↦ ⌊s * (2 : ℝ) ^ n⌋
  have hidx_meas : ∀ n, Measurable (idx n) := fun n ↦
    Int.measurable_floor.comp (measurable_id.mul_const _)
  let approx : ℕ → ℝ × Ω → ℂ := fun n ↦
    (I ×ˢ W).indicator (fun p ↦ fiber n (idx n p.1) p.2)
  have hS_meas : MeasurableSet (I ×ˢ W) := hI.measurableSet.prod hW
  have happrox_meas : ∀ n, Measurable (approx n) := fun n ↦ by
    refine Measurable.indicator (fun U hU ↦ ?_) hS_meas
    rw [show (fun p : ℝ × Ω ↦ fiber n (idx n p.1) p.2) ⁻¹' U =
        ⋃ k : ℤ, (idx n ⁻¹' {k}) ×ˢ (fiber n k ⁻¹' U) by ext ⟨s, ω⟩; simp]
    exact MeasurableSet.iUnion fun k ↦
      ((hidx_meas n) (measurableSet_singleton k)).prod ((hfiber_meas n k) hU)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  by_cases hp : p ∈ I ×ˢ W
  · rcases hp with ⟨hpI, hpW⟩
    have hq_tendsto : Tendsto (fun n : ℕ ↦ qPt n (idx n p.1)) atTop (𝓝 p.1) := by
      have hdist : ∀ n : ℕ, |qPt n (idx n p.1) - p.1| ≤ ((2 : ℝ)⁻¹) ^ n := fun n ↦ by
        dsimp only [qPt, idx]; have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hle₁ := (div_le_iff₀ h2n).mpr (Int.floor_le (p.1 * (2 : ℝ) ^ n))
        have hle₂ := (le_div_iff₀ h2n).mpr (Int.lt_floor_add_one (p.1 * (2 : ℝ) ^ n)).le
        rw [add_div, one_div, ← inv_pow] at hle₂; rw [abs_sub_le_iff]
        exact ⟨by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) n], by linarith⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (Real.norm_eq_abs _).symm ▸ hdist n)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    dsimp only [approx]
    rw [Set.indicator_of_mem (⟨hpI, hpW⟩ : p ∈ I ×ˢ W)]
    refine ((hcont p.2 hpW).continuousAt (hI.mem_nhds hpI) |>.tendsto.comp hq_tendsto).congr' ?_
    filter_upwards [hq_tendsto.eventually (hI.mem_nhds hpI)] with n hnI
    dsimp only [Function.comp_def, fiber]
    rw [Set.indicator_of_mem (⟨hpI, hpW⟩ : p ∈ I ×ˢ W)]
    split_ifs with hmem
    · rw [Set.indicator_of_mem hpW]
    · exact (hmem hnI).elim
  · simp [approx, hp]
private lemma differentiableAt_iff_rat_cauchy_of_continuousOn {I : Set ℝ} (hI : IsOpen I)
    {g : ℝ → ℂ} (hg : ContinuousOn g I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ g s ↔
      ∀ m : ℕ, ∃ k : ℕ, ∀ q₁ q₂ : ℚ, q₁ ≠ 0 → q₂ ≠ 0 →
        |(q₁ : ℝ)| < ((k : ℝ) + 1)⁻¹ → |(q₂ : ℝ)| < ((k : ℝ) + 1)⁻¹ →
        s + (q₁ : ℝ) ∈ I → s + (q₂ : ℝ) ∈ I →
        ‖((q₁ : ℝ) : ℂ)⁻¹ * (g (s + q₁) - g s) -
          ((q₂ : ℝ) : ℂ)⁻¹ * (g (s + q₂) - g s)‖ ≤ ((m : ℝ) + 1)⁻¹ := by
  let dq : ℝ → ℂ := fun r ↦ (r : ℂ)⁻¹ * (g (s + r) - g s)
  constructor
  · intro hd m
    have hsl : Tendsto dq (𝓝[≠] 0) (𝓝 (deriv g s)) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).congr'
        (Filter.Eventually.of_forall fun r ↦ by simp [dq, Complex.real_smul])
    set ε : ℝ := (((m : ℝ) + 1)⁻¹) / 2; have hε : 0 < ε := by positivity
    rcases Metric.tendsto_nhdsWithin_nhds.mp hsl ε hε with ⟨δ, hδ, hball⟩
    rcases exists_nat_gt δ⁻¹ with ⟨k, hk⟩
    have hk_lt : ((k : ℝ) + 1)⁻¹ < δ := (inv_lt_comm₀ (by positivity) hδ).mpr (by linarith)
    refine ⟨k, fun q₁ q₂ hq₁ hq₂ h₁ h₂ _ _ ↦ ?_⟩
    have hd₁ := hball (Rat.cast_ne_zero.mpr hq₁)
      (by rw [Real.dist_eq, sub_zero]; exact h₁.trans hk_lt)
    have hd₂ := hball (Rat.cast_ne_zero.mpr hq₂)
      (by rw [Real.dist_eq, sub_zero]; exact h₂.trans hk_lt)
    rw [← dist_eq_norm]
    have htri : dist (dq (q₁ : ℝ)) (dq (q₂ : ℝ)) ≤
        dist (dq (q₁ : ℝ)) (deriv g s) + dist (deriv g s) (dq (q₂ : ℝ)) :=
      dist_triangle _ _ _
    rw [dist_comm (deriv g s) (dq (q₂ : ℝ))] at htri
    exact htri.trans (by dsimp [ε] at hd₁ hd₂; linarith)
  · intro hcauchy
    rcases Metric.isOpen_iff.mp hI s hs with ⟨r₀, hr₀, hballI⟩
    have hc : Cauchy ((𝓝[≠] (0 : ℝ)).map dq) := by
      rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      rcases exists_nat_gt (2 / ε) with ⟨m, hm⟩
      have hm_le : ((m : ℝ) + 1)⁻¹ < ε := (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr
        (by linarith [(div_lt_iff₀ hε).mp hm])
      rcases hcauchy m with ⟨k, hk⟩
      set δ : ℝ := min (((k : ℝ) + 1)⁻¹) (r₀ / 2)
      have hδ : 0 < δ := lt_min (by positivity) (half_pos hr₀)
      have hδ_lt : δ < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
      let U : Set ℝ := {r : ℝ | r ≠ 0 ∧ |r| < δ}
      have hU_mem : U ∈ 𝓝[≠] (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with r hr0 hr_ball
        exact ⟨hr0, by simpa [Real.dist_eq] using hr_ball⟩
      refine ⟨dq '' U, Filter.image_mem_map hU_mem, ?_⟩
      rintro _ ⟨r₁, ⟨hr₁0, hr₁δ⟩, rfl⟩ _ ⟨r₂, ⟨hr₂0, hr₂δ⟩, rfl⟩
      have hcont_dq : ∀ r : ℝ, r ≠ 0 → |r| < r₀ → ContinuousAt dq r := fun r hr0 hrr₀ ↦ by
        have hsr : s + r ∈ I := hballI (by rw [Metric.mem_ball, Real.dist_eq]; simp [hrr₀])
        have hg_at : ContinuousAt (fun u : ℝ ↦ g (s + u)) r :=
          ContinuousAt.comp (f := fun u : ℝ ↦ s + u) (hg.continuousAt (hI.mem_nhds hsr))
            (continuous_const.add continuous_id).continuousAt
        exact (Complex.continuous_ofReal.continuousAt.inv₀
          (Complex.ofReal_ne_zero.mpr hr0)).mul (hg_at.sub continuousAt_const)
      refine lt_of_le_of_lt ?_ hm_le
      by_contra! hgt; set η : ℝ := (dist (dq r₁) (dq r₂) - ((m : ℝ) + 1)⁻¹) / 3
      have hη : 0 < η := by dsimp [η]; linarith
      have hex_q : ∀ r : ℝ, r ≠ 0 → |r| < δ → ∃ q : ℚ, q ≠ 0 ∧ |(q : ℝ)| < δ ∧
          s + (q : ℝ) ∈ I ∧ dist (dq q) (dq r) < η := fun r hr0 hrδ ↦ by
        rcases Metric.continuousAt_iff.mp (hcont_dq r hr0 (hrδ.trans hδ_lt)) η hη with ⟨d, hd, hb⟩
        set e : ℝ := min (min d (|r| / 2)) (δ - |r|)
        have he : 0 < e := lt_min (lt_min hd (half_pos (abs_pos.mpr hr0))) (sub_pos.mpr hrδ)
        rcases exists_rat_btwn (lt_add_of_pos_right r he) with ⟨q, hq_lo, hq_hi⟩
        have hqd : |(q : ℝ) - r| < e := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hq0 : q ≠ 0 := fun h0 ↦ by
          have he_le : e ≤ |r| / 2 := (min_le_left _ _).trans (min_le_right _ _)
          rw [h0, Rat.cast_zero, zero_sub, abs_neg] at hqd; linarith
        have hqa : |(q : ℝ)| < δ :=
          by linarith [abs_sub_abs_le_abs_sub (q : ℝ) r, min_le_right (min d (|r| / 2)) (δ - |r|)]
        exact ⟨q, hq0, hqa, hballI (by rw [Metric.mem_ball, Real.dist_eq]; simp [hqa.trans hδ_lt]),
          hb (hqd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩
      rcases hex_q r₁ hr₁0 hr₁δ with ⟨q₁, hq₁0, hq₁a, hq₁I, hdq₁⟩
      rcases hex_q r₂ hr₂0 hr₂δ with ⟨q₂, hq₂0, hq₂a, hq₂I, hdq₂⟩
      have hrat_le : dist (dq q₁) (dq q₂) ≤ ((m : ℝ) + 1)⁻¹ := by
        rw [dist_eq_norm]
        exact hk q₁ q₂ hq₁0 hq₂0 (hq₁a.trans_le (min_le_left _ _))
          (hq₂a.trans_le (min_le_left _ _)) hq₁I hq₂I
      rw [dist_comm (dq q₁) (dq r₁)] at hdq₁
      linarith [dist_triangle4 (dq r₁) (dq q₁) (dq q₂) (dq r₂),
        show 3 * η = dist (dq r₁) (dq r₂) - ((m : ℝ) + 1)⁻¹ by dsimp [η]; ring]
    rcases cauchy_map_iff_exists_tendsto.mp hc with ⟨L, hL⟩
    exact (hasDerivAt_iff_tendsto_slope_zero.mpr (hL.congr' (Filter.Eventually.of_forall fun r ↦ by
      simp [dq, Complex.real_smul]))).differentiableAt
lemma aestronglyMeasurable_deriv_caratheodory {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {I : Set ℝ} (hI : IsOpen I) {W : Set Ω} (hW : MeasurableSet W)
    {h : ℝ → Ω → ℂ} (hcont : ∀ ω ∈ W, ContinuousOn (fun s ↦ h s ω) I)
    (hmeas : ∀ s ∈ I, Measurable (W.indicator (h s)))
    (hdiff : ∀ ω ∈ W, ∀ᵐ s : ℝ ∂volume, s ∈ I → DifferentiableAt ℝ (fun u ↦ h u ω) s) :
    AEStronglyMeasurable
      ((I ×ˢ W).indicator (fun p : ℝ × Ω ↦ deriv (fun u ↦ h u p.2) p.1))
      (volume.prod μ) := by
  let h₀ : ℝ × Ω → ℂ := (I ×ˢ W).indicator (Function.uncurry h)
  have hh₀_meas : Measurable h₀ := measurable_caratheodory_open hI hW hcont hmeas
  let dqRat : ℚ → ℝ × Ω → ℂ := fun q p ↦
    (((q : ℝ))⁻¹ : ℂ) * (h₀ (p.1 + (q : ℝ), p.2) - h₀ p)
  have hdq_meas : ∀ q : ℚ, Measurable (dqRat q) := fun q ↦ measurable_const.mul
    ((hh₀_meas.comp ((measurable_fst.add_const (q : ℝ)).prodMk measurable_snd)).sub hh₀_meas)
  let goodRat : Set (ℝ × Ω) := ⋂ m : ℕ, ⋃ k : ℕ, ⋂ q₁ : ℚ, ⋂ q₂ : ℚ,
    {p : ℝ × Ω | q₁ ≠ 0 → q₂ ≠ 0 → |(q₁ : ℝ)| < ((k : ℝ) + 1)⁻¹ →
      |(q₂ : ℝ)| < ((k : ℝ) + 1)⁻¹ → p.1 + (q₁ : ℝ) ∈ I → p.1 + (q₂ : ℝ) ∈ I →
      ‖dqRat q₁ p - dqRat q₂ p‖ ≤ ((m : ℝ) + 1)⁻¹}
  have hgood_meas : MeasurableSet goodRat := by
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iInter fun q₁ ↦ MeasurableSet.iInter fun q₂ ↦ ?_
    by_cases hcond : q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ |(q₁ : ℝ)| < ((k : ℝ) + 1)⁻¹ ∧
        |(q₂ : ℝ)| < ((k : ℝ) + 1)⁻¹
    · rcases hcond with ⟨hq₁, hq₂, hk₁, hk₂⟩
      have hset : {p : ℝ × Ω | q₁ ≠ 0 → q₂ ≠ 0 → |(q₁ : ℝ)| < ((k : ℝ) + 1)⁻¹ →
          |(q₂ : ℝ)| < ((k : ℝ) + 1)⁻¹ → p.1 + (q₁ : ℝ) ∈ I → p.1 + (q₂ : ℝ) ∈ I →
          ‖dqRat q₁ p - dqRat q₂ p‖ ≤ ((m : ℝ) + 1)⁻¹} =
        ({p : ℝ × Ω | p.1 + (q₁ : ℝ) ∈ I} ∩ {p : ℝ × Ω | p.1 + (q₂ : ℝ) ∈ I})ᶜ ∪
          {p : ℝ × Ω | ‖dqRat q₁ p - dqRat q₂ p‖ ≤ ((m : ℝ) + 1)⁻¹} := by
        ext p; simp [hq₁, hq₂, hk₁, hk₂, imp_iff_not_or, or_assoc]
      rw [hset]
      exact ((hI.measurableSet.preimage (measurable_fst.add_const _)).inter
        (hI.measurableSet.preimage (measurable_fst.add_const _))).compl.union
        (measurableSet_le ((hdq_meas q₁).sub (hdq_meas q₂)).norm measurable_const)
    · have hset : {p : ℝ × Ω | q₁ ≠ 0 → q₂ ≠ 0 → |(q₁ : ℝ)| < ((k : ℝ) + 1)⁻¹ →
          |(q₂ : ℝ)| < ((k : ℝ) + 1)⁻¹ → p.1 + (q₁ : ℝ) ∈ I → p.1 + (q₂ : ℝ) ∈ I →
          ‖dqRat q₁ p - dqRat q₂ p‖ ≤ ((m : ℝ) + 1)⁻¹} = univ := by
        ext p; simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro a b c d; exact (hcond ⟨a, b, c, d⟩).elim
      rw [hset]; exact MeasurableSet.univ
  let S : Set (ℝ × Ω) := I ×ˢ W; have hS_meas : MeasurableSet S := hI.measurableSet.prod hW
  let bad : Set (ℝ × Ω) := S \ goodRat
  have hbad_meas : MeasurableSet bad := hS_meas.diff hgood_meas
  have hgood_iff : ∀ s ∈ I, ∀ ω ∈ W,
      (s, ω) ∈ goodRat ↔ DifferentiableAt ℝ (fun u ↦ h u ω) s := fun s hs ω hω ↦ by
    rw [differentiableAt_iff_rat_cauchy_of_continuousOn hI (hcont ω hω) hs]
    simp only [goodRat, mem_iInter, mem_iUnion, mem_ofPred_eq]
    refine forall_congr' fun m ↦ exists_congr fun k ↦ forall_congr' fun q₁ ↦
      forall_congr' fun q₂ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun h₁I ↦
      imp_congr_right fun h₂I ↦ ?_
    simp [dqRat, h₀, S, Set.indicator_of_mem (show (s, ω) ∈ S from ⟨hs, hω⟩),
      Set.indicator_of_mem (show (s + q₁, ω) ∈ S from ⟨h₁I, hω⟩),
      Set.indicator_of_mem (show (s + q₂, ω) ∈ S from ⟨h₂I, hω⟩)]
  have hbad_zero : (volume.prod μ) bad = 0 := by
    rw [Measure.prod_apply_symm hbad_meas]
    have hae_ω : ∀ᵐ ω : Ω ∂μ, volume ((fun s : ℝ ↦ (s, ω)) ⁻¹' bad) = 0 :=
      Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ W
        · rw [show (fun s : ℝ ↦ (s, ω)) ⁻¹' bad =
              {s : ℝ | ¬ (s ∈ I → DifferentiableAt ℝ (fun u ↦ h u ω) s)} by
            ext s; exact ⟨fun ⟨⟨hsI, _⟩, hng⟩ hi ↦ hng ((hgood_iff s hsI ω hω).mpr (hi hsI)),
              fun hn ↦ let ⟨h1, h2⟩ := Classical.not_imp.mp hn; ⟨⟨h1, hω⟩, fun hg ↦
                h2 ((hgood_iff s h1 ω hω).mp hg)⟩⟩]
          exact ae_iff.mp (hdiff ω hω)
        · rw [show (fun s : ℝ ↦ (s, ω)) ⁻¹' bad = ∅ by ext s; simp [bad, S, hω], measure_empty]
    rw [lintegral_congr_ae hae_ω, lintegral_zero]
  let seq : ℕ → ℝ × Ω → ℂ := fun n ↦
    S.indicator (fun p ↦ (((n : ℝ) + 1) : ℂ) * (h₀ (p.1 + ((n : ℝ) + 1)⁻¹, p.2) - h₀ p))
  have hseq_meas : ∀ n, AEStronglyMeasurable (seq n) (volume.prod μ) := fun n ↦
    ((measurable_const.mul ((hh₀_meas.comp
      ((measurable_fst.add_const _).prodMk measurable_snd)).sub
      hh₀_meas)).indicator hS_meas).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas ?_
  filter_upwards [compl_mem_ae_iff.mpr hbad_zero] with p hp_nbad
  by_cases hpS : p ∈ S
  · rcases hpS with ⟨hpI, hpW⟩
    have hdiff_p := (hgood_iff p.1 hpI p.2 hpW).mp
      (by by_contra hng; exact hp_nbad ⟨⟨hpI, hpW⟩, hng⟩)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ by
        simp [one_div], Filter.Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩
    have hevI : ∀ᶠ n : ℕ in atTop, p.1 + ((n : ℝ) + 1)⁻¹ ∈ I :=
      (by simpa using tendsto_const_nhds.add (hinv.mono_right nhdsWithin_le_nhds) :
        Tendsto (fun n : ℕ ↦ p.1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 p.1)).eventually (hI.mem_nhds hpI)
    rw [Set.indicator_of_mem (⟨hpI, hpW⟩ : p ∈ S)]
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hdiff_p.hasDerivAt).comp hinv).congr' ?_
    filter_upwards [hevI] with n hnI
    dsimp only [Function.comp_def, seq, h₀]
    rw [Set.indicator_of_mem (⟨hpI, hpW⟩ : p ∈ S),
      Set.indicator_of_mem (⟨hnI, hpW⟩ : (p.1 + ((n : ℝ) + 1)⁻¹, p.2) ∈ S),
      Set.indicator_of_mem (⟨hpI, hpW⟩ : p ∈ S), Complex.real_smul]
    simp [Function.uncurry]
  · simp [seq, S, hpS]

/-! ### Step 1: Subquadratic bounds, Fresnel representation, and linearity -/

private lemma max_mem_Ioo {p q : ℝ} (hp : p ∈ Ioo 0 2) (hq : q ∈ Ioo 0 2) : max p q ∈ Ioo 0 2 :=
  ⟨lt_of_lt_of_le hp.1 (le_max_left p q), max_lt hp.2 hq.2⟩
private lemma rpow_le_one_add_rpow_max {p q r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hpq : p ≤ q) :
    r ^ p ≤ 1 + r ^ q := by
  rcases le_or_gt r 1 with hr1 | hr1
  · linarith [Real.rpow_le_one hr hr1 hp.le, Real.rpow_nonneg hr q]
  · linarith [Real.rpow_le_rpow_of_exponent_le hr1.le hpq]
private lemma combined_exp_bound {p q : ℝ} (hp : p ∈ Ioo 0 2) (hq : q ∈ Ioo 0 2)
    {A₀ B₀ A B : ℝ} (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {g F : ℂ → ℂ} {z : ℂ} (hg : ‖g z‖ ≤ A₀ * Real.exp (B₀ * ‖z‖ ^ p))
    (hF : ‖F z‖ ≤ A * Real.exp (B * ‖z‖ ^ q)) :
    ‖g z * F z‖ ≤ (A * A₀ * Real.exp (B₀ + B)) * Real.exp ((B₀ + B) * ‖z‖ ^ max p q) := by
  have hp_le := rpow_le_one_add_rpow_max hp.1 (norm_nonneg z) (le_max_left p q)
  have hq_le := rpow_le_one_add_rpow_max hq.1 (norm_nonneg z) (le_max_right p q)
  calc
    ‖g z * F z‖ = ‖g z‖ * ‖F z‖ := norm_mul _ _
    _ ≤ (A₀ * Real.exp (B₀ * ‖z‖ ^ p)) * (A * Real.exp (B * ‖z‖ ^ q)) :=
      mul_le_mul hg hF (norm_nonneg _) (mul_nonneg hA₀ (Real.exp_nonneg _))
    _ = A * A₀ * Real.exp (B₀ * ‖z‖ ^ p + B * ‖z‖ ^ q) := by rw [Real.exp_add]; ring
    _ ≤ A * A₀ * Real.exp ((B₀ + B) * (1 + ‖z‖ ^ max p q)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hA hA₀)
      nlinarith [mul_le_mul_of_nonneg_left hp_le hB₀, mul_le_mul_of_nonneg_left hq_le hB]
    _ = (A * A₀ * Real.exp (B₀ + B)) * Real.exp ((B₀ + B) * ‖z‖ ^ max p q) := by
      rw [mul_add, mul_one, Real.exp_add]; ring

/-- Oscillatory Gaussian factorization `G(t, x, z) = exp(i a(t) (z - x)^2) G̃(t, x, z)`
(`Eq_G_decomposition`). -/
theorem greensExt_eq_exp_mul_reduced (a : ℝ → ℝ) (Gext : ℝ → ℝ → ℂ → ℂ)
    (t x : ℝ) (z : ℂ) :
    Gext t x z =
      Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) *
        reducedGreensKernel a Gext t x z := by
  rw [reducedGreensKernel_def, ← mul_assoc, ← Complex.exp_add,
    show Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2 +
      -Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2 = 0 by ring, Complex.exp_zero, one_mul]

/-- Absolute integrability on `ℝ` of the contour-rotated Green's integrand
`y ↦ Gext t x (y e^{i α}) F(y e^{i α})` under `SatisfiesGreensCoreOn (doubleSector α)`. -/
theorem integrable_rotated_greens_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun y : ℝ ↦
      Gext t x ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
        F ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, hhol, _, _, _, haPos, _, p, hp, A₀, _, _, B₀, _, _, hc, hbnd, _, _⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨hF_diff, A, hA, B, hB, hF_bnd⟩
  let f : ℂ → ℂ := fun z ↦ reducedGreensKernel a Gext t x z * F z
  have hred_cont : ContinuousOn (fun z ↦ reducedGreensKernel a Gext t x z) (doubleSector α) :=
    ((Continuous.continuousOn (by fun_prop : Continuous fun z : ℂ ↦
      Complex.exp (-Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2))).mul (hhol t ht x hx).1).congr
      fun z _ ↦ reducedGreensKernel_def a Gext t x z
  have hf_cont : ContinuousOn f (doubleSector α) := hred_cont.mul hF_diff.continuous.continuousOn
  have hA₀ := (hc A₀ (by simp)).2 t ht x hx; have hB₀ := (hc B₀ (by simp)).2 t ht x hx
  refine (integrable_fresnel_doubleSector_rotated_zero (x := x) (haPos t ht) hα hf_cont
    (by positivity) (by positivity) (max_mem_Ioo hp hq) fun z hz ↦
      combined_exp_bound hp hq hA₀ hB₀ hA hB (hbnd t ht x hx z hz).1 (hF_bnd z)).congr
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [f]; rw [← mul_assoc, ← greensExt_eq_exp_mul_reduced])

/-- Step 1 of Theorem 3.3 (`main.tex:437-455`): under `SatisfiesGreensCoreOn (doubleSector α)`,
the Gaussian-regularized wave function integral converges as `ε → 0⁺` to the contour-rotated
Fresnel integral along `ℝ e^{i α}`. -/
theorem hasWaveFunctionLimit_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) :
    HasWaveFunctionLimit G F t x
      (Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
        Gext t x ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          F ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, hreal, hhol, _, _, _, haPos, _, p, hp, A₀, _, _, B₀, _, _, hc, hbnd, _, _⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨hF_diff, A, hA, B, hB, hF_bnd⟩
  let f : ℂ → ℂ := fun z ↦ reducedGreensKernel a Gext t x z * F z
  have hred_cont : ContinuousOn (fun z ↦ reducedGreensKernel a Gext t x z) (doubleSector α) :=
    ((Continuous.continuousOn (by fun_prop : Continuous fun z : ℂ ↦
      Complex.exp (-Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2))).mul (hhol t ht x hx).1).congr
      fun z _ ↦ reducedGreensKernel_def a Gext t x z
  have hred_holo : DifferentiableOn ℂ (fun z ↦ reducedGreensKernel a Gext t x z)
      (interior (doubleSector α)) :=
    ((Differentiable.differentiableOn (by fun_prop : Differentiable ℂ fun z : ℂ ↦
      Complex.exp (-Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2))).mul (hhol t ht x hx).2).congr
      fun z _ ↦ reducedGreensKernel_def a Gext t x z
  have hf_cont : ContinuousOn f (doubleSector α) := hred_cont.mul hF_diff.continuous.continuousOn
  have hf_holo : DifferentiableOn ℂ f (interior (doubleSector α)) :=
    hred_holo.mul hF_diff.differentiableOn
  have hA₀ := (hc A₀ (by simp)).2 t ht x hx; have hB₀ := (hc B₀ (by simp)).2 t ht x hx
  have hcor := cor_fresnel_integral (x := x) (haPos t ht) hα hf_cont hf_holo (by positivity)
    (by positivity) (max_mem_Ioo hp hq)
    (fun z hz ↦ combined_exp_bound hp hq hA₀ hB₀ hA hB (hbnd t ht x hx z hz).1 (hF_bnd z)) 0
  have hae : ∀ ε : ℝ, (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) *
      Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - x) ^ 2) * f y) =ᵐ[volume]
      (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) := fun ε ↦ by
    filter_upwards [ae_ne_zero] with y hy; dsimp only [f]
    rw [Complex.ofReal_zero, sub_zero, ← mul_assoc _ (reducedGreensKernel _ _ _ _ _),
      mul_assoc (Complex.exp (-(ε : ℂ) * (y : ℂ) ^ 2)), ← greensExt_eq_exp_mul_reduced,
      hreal t ht x hx y hy, Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hrot : (∫ y : ℝ, Complex.exp (Complex.I * (a t : ℂ) *
      ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
      f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) =
      ∫ y : ℝ, Gext t x ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
        F ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [f]; rw [← mul_assoc, ← greensExt_eq_exp_mul_reduced])
  rw [hasWaveFunctionLimit_def]
  exact ⟨Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ (hcor.1 ε hε).congr (hae ε),
    hrot ▸ hcor.2.2.2.congr' (Filter.Eventually.of_forall fun ε ↦ integral_congr_ae (hae ε))⟩

/-- Contour-rotated integral formula (`main.tex:454`, `Eq_Psi_Fresnel`) for `waveFunction`. -/
theorem waveFunction_eq_rotated_integral {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) :
    waveFunction G F t x =
      Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
        Gext t x ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          F ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) :=
  (hasWaveFunctionLimit_of_core hα hcore hq hF ht hx).waveFunction_eq

/-- Additivity of `waveFunction G · t x` on `expGrowthEntireSpace q`. -/
theorem waveFunction_add {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : F₁ ∈ expGrowthEntireSpace q) (hF₂ : F₂ ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) :
    waveFunction G (fun z ↦ F₁ z + F₂ z) t x =
      waveFunction G F₁ t x + waveFunction G F₂ t x := by
  have hadd : (fun z ↦ F₁ z + F₂ z) ∈ expGrowthEntireSpace q :=
    (expGrowthEntireSpace q).add_mem hF₁ hF₂
  rw [waveFunction_eq_rotated_integral hα hcore hq hadd ht hx,
    waveFunction_eq_rotated_integral hα hcore hq hF₁ ht hx,
    waveFunction_eq_rotated_integral hα hcore hq hF₂ ht hx, ← mul_add]
  congr 1; simp_rw [mul_add]
  exact integral_add (integrable_rotated_greens_of_core hα hcore hq hF₁ ht hx)
    (integrable_rotated_greens_of_core hα hcore hq hF₂ ht hx)

/-- Scalar linearity of `waveFunction G · t x` on `expGrowthEntireSpace q`. -/
theorem waveFunction_smul {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) (c : ℂ) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) :
    waveFunction G (fun z ↦ c * F z) t x = c * waveFunction G F t x := by
  have hsm : (fun z ↦ c * F z) ∈ expGrowthEntireSpace q :=
    (expGrowthEntireSpace q).smul_mem hF c
  rw [waveFunction_eq_rotated_integral hα hcore hq hsm ht hx,
    waveFunction_eq_rotated_integral hα hcore hq hF ht hx,
    show (∫ y : ℝ, Gext t x (rotRayC α y) * (c * F (rotRayC α y))) =
      c * ∫ y : ℝ, Gext t x (rotRayC α y) * F (rotRayC α y) by
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        ring)]
  ring

/-- Finite-sum linearity of `waveFunction G · t x` on `expGrowthEntireSpace q`. -/
theorem waveFunction_finset_sum {ι : Type*} (s : Finset ι) {α : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 2)) {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ}
    {M N : Matrix (Fin 2) (Fin 2) ℂ} {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) (c : ι → ℂ) (F : ι → ℂ → ℂ)
    (hF : ∀ l ∈ s, F l ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) :
    waveFunction G (fun z ↦ ∑ l ∈ s, c l * F l z) t x =
      ∑ l ∈ s, c l * waveFunction G (F l) t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using waveFunction_smul hα hcore hq 0 (expGrowthEntireSpace q).one_mem ht hx
  | @insert a₀ s ha₀ ih =>
    have hs_mem : (fun z ↦ ∑ l ∈ s, c l * F l z) ∈ expGrowthEntireSpace q := by
      rw [show (fun z ↦ ∑ l ∈ s, c l * F l z) = ∑ l ∈ s, fun z ↦ c l * F l z by ext z; simp]
      exact Subalgebra.sum_mem (expGrowthEntireSpace q) fun l hl ↦
        (expGrowthEntireSpace q).smul_mem (hF l (Finset.mem_insert_of_mem hl)) (c l)
    have hsm_a : (fun z ↦ c a₀ * F a₀ z) ∈ expGrowthEntireSpace q :=
      (expGrowthEntireSpace q).smul_mem (hF a₀ (Finset.mem_insert_self a₀ s)) (c a₀)
    simp_rw [Finset.sum_insert ha₀]
    rw [waveFunction_add hα hcore hq hsm_a hs_mem ht hx,
      waveFunction_smul hα hcore hq (c a₀) (hF a₀ (Finset.mem_insert_self a₀ s)) ht hx,
      ih (fun l hl ↦ hF l (Finset.mem_insert_of_mem hl))]

/-! ### Kernel derivative formulas and estimates for Step 2 -/

/-- Integrability on `ℝ` of `y ↦ exp(-c y^2 + L |y| + B |y|^p)` for `c > 0`, `B ≥ 0`,
and subquadratic exponent `p ∈ (0, 2)`. -/
theorem integrable_exp_quad_lin_rpow_real {c : ℝ} (hc : 0 < c) (L : ℝ) {B p : ℝ}
    (hB : 0 ≤ B) (hp : p ∈ Ioo 0 2) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * y ^ 2 + L * |y| + B * |y| ^ p)) := by
  set w₁ : ℝ := p / 2; set w₂ : ℝ := 1 - p / 2
  have hw₁ : 0 < w₁ := half_pos hp.1; have hw₂ : 0 < w₂ := by dsimp [w₂]; linarith [hp.2]
  have hc4 : 0 < (c / 4) ^ w₁ := Real.rpow_pos_of_pos (by positivity) w₁
  set α₀ : ℝ := (B + 1) / (c / 4) ^ w₁; have hα₀ : 0 < α₀ := div_pos (by linarith) hc4
  set v : ℝ := α₀ ^ (1 / w₂); have hv : 0 < v := Real.rpow_pos_of_pos hα₀ _
  set C : ℝ := L ^ 2 / c + w₂ * v
  have hdom : ∀ y : ℝ, -c * y ^ 2 + L * |y| + B * |y| ^ p ≤ -(c / 2) * y ^ 2 + C := fun y ↦ by
    set u : ℝ := (c / 4) * y ^ 2; have hu : 0 ≤ u := by positivity
    have hlin : L * |y| ≤ u + L ^ 2 / c := by
      have : 0 ≤ (c * |y| - 2 * L) ^ 2 / (4 * c) := div_nonneg (sq_nonneg _) (by positivity)
      linarith [show (c * |y| - 2 * L) ^ 2 / (4 * c) = u - L * |y| + L ^ 2 / c by
        dsimp [u]; rw [← sq_abs y]; field_simp; ring]
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hu hv.le (by ring)
    have hu_pow : u ^ w₁ = (c / 4) ^ w₁ * |y| ^ p := by
      dsimp [u, w₁]; rw [← sq_abs y, Real.mul_rpow (by positivity) (sq_nonneg |y|),
        ← Real.rpow_natCast |y| 2, ← Real.rpow_mul (abs_nonneg y)]; congr 2; ring
    have hv_pow : v ^ w₂ = α₀ := by
      rw [← Real.rpow_mul hα₀.le, one_div_mul_cancel hw₂.ne', Real.rpow_one]
    have hlhs : u ^ w₁ * v ^ w₂ = (B + 1) * |y| ^ p := by
      rw [hu_pow, hv_pow]; dsimp [α₀]; field_simp [hc4.ne']
    rw [hlhs] at hgm
    have hw₁_le : w₁ * u ≤ u := mul_le_of_le_one_left hu (by dsimp [w₁]; linarith [hp.2])
    dsimp [u, C] at hlin hgm hw₁_le ⊢; nlinarith [Real.rpow_nonneg (abs_nonneg y) p]
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (-c * y ^ 2 + L * |y| + B * |y| ^ p)) :=
    Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_abs)).add
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp.1.le)))
  refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul (Real.exp C)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hdom y])

lemma hasDerivAt_phaseExp_x (a_val x : ℝ) (z : ℂ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (a_val : ℂ) * (z - (s : ℂ)) ^ 2))
      ((-2 * Complex.I * (a_val : ℂ) * (z - (x : ℂ))) *
        Complex.exp (Complex.I * (a_val : ℂ) * (z - (x : ℂ)) ^ 2)) x := by
  have hsub : HasDerivAt (fun s : ℝ ↦ z - (s : ℂ)) (-1 : ℂ) x :=
    ((hasDerivAt_const x z).sub (hasDerivAt_id x).ofReal_comp).congr_deriv (by simp)
  have hsq : HasDerivAt (fun s : ℝ ↦ Complex.I * (a_val : ℂ) * (z - (s : ℂ)) ^ 2)
      (-2 * Complex.I * (a_val : ℂ) * (z - (x : ℂ))) x :=
    (((hasDerivAt_pow 2 (z - (x : ℂ))).scomp x hsub).const_mul
      (Complex.I * (a_val : ℂ))).congr_deriv (by simp [smul_eq_mul]; ring)
  exact ((Complex.hasDerivAt_exp _).scomp x hsq).congr_deriv (by simp [smul_eq_mul, mul_comm])

lemma hasDerivAt_invPhaseExp_x (a_val x : ℝ) (z : ℂ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (a_val : ℂ) * (z - (s : ℂ)) ^ 2))
      ((2 * Complex.I * (a_val : ℂ) * (z - (x : ℂ))) *
        Complex.exp (-Complex.I * (a_val : ℂ) * (z - (x : ℂ)) ^ 2)) x := by
  have h := hasDerivAt_phaseExp_x (-a_val) x z; push_cast at h
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    congr 1; ring)).congr_deriv (by ring)

/-- Exact spatial derivative formula (`main.tex:470`) for `x ↦ Gext t x z` at `x ≠ 0` when
`Gext(·, ·, z) ∈ AC_{1,2}((0, T) × (ℝ \ {0}))`. -/
theorem hasDerivAt_greensExt_x {T : ℝ≥0∞} {Gext : ℝ → ℝ → ℂ → ℂ} (a : ℝ → ℝ)
    {z : ℂ} (hac : MemAC12 T (fun t x ↦ Gext t x z)) {t : ℝ} (ht : t ∈ timeInterval T)
    {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun s ↦ Gext t s z)
      (Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) *
        (-2 * Complex.I * (a t : ℂ) * (z - (x : ℂ)) * reducedGreensKernel a Gext t x z +
          deriv (fun s ↦ reducedGreensKernel a Gext t s z) x)) x := by
  rcases ((memAC12_def T _).mp hac).2 t ht with ⟨hg_ac, hdg_ac⟩
  have hred_diff : DifferentiableAt ℝ (fun s ↦ reducedGreensKernel a Gext t s z) x := by
    rw [show (fun s : ℝ ↦ reducedGreensKernel a Gext t s z) =
        fun s : ℝ ↦ Complex.exp (-Complex.I * (a t : ℂ) * (z - (s : ℂ)) ^ 2) * Gext t s z from
      funext (reducedGreensKernel_def a Gext t · z)]
    exact (hasDerivAt_invPhaseExp_x (a t) x z).differentiableAt.mul
      (hasDerivAt_of_isLocallyACPunctured_deriv hg_ac hdg_ac hx).1.differentiableAt
  exact (((hasDerivAt_phaseExp_x (a t) x z).mul hred_diff.hasDerivAt).congr_deriv
    (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ greensExt_eq_exp_mul_reduced a Gext t s z)

/-- Pointwise norm bound on the spatial derivative `∂_x Gext(t, x, z)` in terms of
`reducedGreensKernel` and `∂_x reducedGreensKernel` (`main.tex:474-476`). -/
theorem norm_deriv_x_greensExt_le {T : ℝ≥0∞} {Gext : ℝ → ℝ → ℂ → ℂ} (a : ℝ → ℝ)
    {z : ℂ} (hac : MemAC12 T (fun t x ↦ Gext t x z)) {t : ℝ} (ht : t ∈ timeInterval T)
    {x : ℝ} (hx : x ≠ 0) :
    ‖deriv (fun s ↦ Gext t s z) x‖ ≤
      ‖Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2)‖ *
        (2 * |a t| * ‖z - (x : ℂ)‖ * ‖reducedGreensKernel a Gext t x z‖ +
          ‖deriv (fun s ↦ reducedGreensKernel a Gext t s z) x‖) := by
  rw [(hasDerivAt_greensExt_x a hac ht hx).deriv, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  have h1 : ‖-2 * Complex.I * (a t : ℂ) * (z - (x : ℂ)) * reducedGreensKernel a Gext t x z‖ =
      2 * |a t| * ‖z - (x : ℂ)‖ * ‖reducedGreensKernel a Gext t x z‖ := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  rw [h1]

lemma norm_deriv_xx_greensExt_le {T : ℝ≥0∞} {Gext : ℝ → ℝ → ℂ → ℂ} (a : ℝ → ℝ)
    {z : ℂ} (hac : MemAC12 T (fun t x ↦ Gext t x z)) {t : ℝ} (ht : t ∈ timeInterval T)
    {x : ℝ} (hx : x ≠ 0) (hdd : DifferentiableAt ℝ (deriv (fun s ↦ Gext t s z)) x) :
    ‖deriv (deriv (fun s ↦ Gext t s z)) x‖ ≤
      ‖Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2)‖ *
        ((2 * |a t| + 4 * |a t| ^ 2 * ‖z - (x : ℂ)‖ ^ 2) * ‖reducedGreensKernel a Gext t x z‖ +
          4 * |a t| * ‖z - (x : ℂ)‖ * ‖deriv (fun s ↦ reducedGreensKernel a Gext t s z) x‖ +
          ‖deriv (deriv (fun s ↦ reducedGreensKernel a Gext t s z)) x‖) := by
  rcases ((memAC12_def T _).mp hac).2 t ht with ⟨hg_ac, hdg_ac⟩
  have hg_diff_all : ∀ s ≠ 0, DifferentiableAt ℝ (fun u ↦ Gext t u z) s := fun s hs ↦
    (hasDerivAt_of_isLocallyACPunctured_deriv hg_ac hdg_ac hs).1.differentiableAt
  have hdred_eq : ∀ s ≠ 0, deriv (fun u ↦ reducedGreensKernel a Gext t u z) s =
      Complex.exp (-Complex.I * (a t : ℂ) * (z - (s : ℂ)) ^ 2) *
        (2 * Complex.I * (a t : ℂ) * (z - (s : ℂ)) * Gext t s z + deriv (fun u ↦ Gext t u z) s) :=
    fun s hs ↦ by
      rw [show (fun u : ℝ ↦ reducedGreensKernel a Gext t u z) =
          fun u : ℝ ↦ Complex.exp (-Complex.I * (a t : ℂ) * (z - (u : ℂ)) ^ 2) * Gext t u z from
        funext (reducedGreensKernel_def a Gext t · z)]
      exact (((hasDerivAt_invPhaseExp_x (a t) s z).mul (hg_diff_all s hs).hasDerivAt).congr_deriv
        (by ring)).deriv
  have hdred_diff : DifferentiableAt ℝ (deriv (fun u ↦ reducedGreensKernel a Gext t u z)) x := by
    have hlin : DifferentiableAt ℝ (fun s : ℝ ↦ 2 * Complex.I * (a t : ℂ) * (z - (s : ℂ))) x :=
      (((hasDerivAt_const x z).sub ((hasDerivAt_id x).ofReal_comp)).const_mul _).differentiableAt
    refine ((hasDerivAt_invPhaseExp_x (a t) x z).differentiableAt.mul
      ((hlin.mul (hg_diff_all x hx)).add hdd)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with s hs; exact hdred_eq s hs
  have hred_diff : DifferentiableAt ℝ (fun u ↦ reducedGreensKernel a Gext t u z) x := by
    rw [show (fun u : ℝ ↦ reducedGreensKernel a Gext t u z) =
        fun u : ℝ ↦ Complex.exp (-Complex.I * (a t : ℂ) * (z - (u : ℂ)) ^ 2) * Gext t u z from
      funext (reducedGreensKernel_def a Gext t · z)]
    exact (hasDerivAt_invPhaseExp_x (a t) x z).differentiableAt.mul (hg_diff_all x hx)
  have hcoeff_hd : HasDerivAt (fun s : ℝ ↦ -2 * Complex.I * (a t : ℂ) * (z - (s : ℂ)))
      (2 * Complex.I * (a t : ℂ)) x := by
    have hsub : HasDerivAt (fun s : ℝ ↦ z - (s : ℂ)) (-1 : ℂ) x :=
      ((hasDerivAt_const x z).sub (hasDerivAt_id x).ofReal_comp).congr_deriv (by simp)
    exact (hsub.const_mul (-2 * Complex.I * (a t : ℂ))).congr_deriv (by ring)
  have hfull_eq : HasDerivAt (deriv (fun u ↦ Gext t u z))
      (Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) *
        ((2 * Complex.I * (a t : ℂ) - 4 * (a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) *
            reducedGreensKernel a Gext t x z +
          (-4 * Complex.I * (a t : ℂ) * (z - (x : ℂ))) *
            deriv (fun u ↦ reducedGreensKernel a Gext t u z) x +
          deriv (deriv (fun u ↦ reducedGreensKernel a Gext t u z)) x)) x := by
    refine (((hasDerivAt_phaseExp_x (a t) x z).mul
      ((hcoeff_hd.mul hred_diff.hasDerivAt).add hdred_diff.hasDerivAt)).congr_of_eventuallyEq
      ?_).congr_deriv ?_
    · filter_upwards [isOpen_ne.mem_nhds hx] with s hs
      exact (hasDerivAt_greensExt_x a hac ht hs).deriv
    · have hI2 : (-2 * Complex.I * (a t : ℂ) * (z - (x : ℂ))) *
          (-2 * Complex.I * (a t : ℂ) * (z - (x : ℂ))) =
          -(4 * (a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) := by
        calc _ = 4 * Complex.I ^ 2 * (a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2 := by ring
          _ = _ := by rw [Complex.I_sq]; ring
      change (-2 * Complex.I * (a t : ℂ) * (z - (x : ℂ))) *
          Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) *
          (-2 * Complex.I * (a t : ℂ) * (z - (x : ℂ)) *
            reducedGreensKernel a Gext t x z +
            deriv (fun u ↦ reducedGreensKernel a Gext t u z) x) +
          Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) *
          ((2 * Complex.I * (a t : ℂ)) * reducedGreensKernel a Gext t x z +
            (-2 * Complex.I * (a t : ℂ) * (z - (x : ℂ))) *
              deriv (fun u ↦ reducedGreensKernel a Gext t u z) x +
            deriv (deriv (fun u ↦ reducedGreensKernel a Gext t u z)) x) = _
      linear_combination reducedGreensKernel a Gext t x z *
        Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) * hI2
  rw [hfull_eq.deriv, norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hc1 : ‖(2 * Complex.I * (a t : ℂ) - 4 * (a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) *
      reducedGreensKernel a Gext t x z‖ ≤
      (2 * |a t| + 4 * |a t| ^ 2 * ‖z - (x : ℂ)‖ ^ 2) * ‖reducedGreensKernel a Gext t x z‖ := by
    rw [norm_mul]; refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hc2 : ‖(-4 * Complex.I * (a t : ℂ) * (z - (x : ℂ))) *
      deriv (fun u ↦ reducedGreensKernel a Gext t u z) x‖ =
      4 * |a t| * ‖z - (x : ℂ)‖ * ‖deriv (fun u ↦ reducedGreensKernel a Gext t u z) x‖ := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  linarith [norm_add_le ((2 * Complex.I * (a t : ℂ) - 4 * (a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) *
      reducedGreensKernel a Gext t x z + (-4 * Complex.I * (a t : ℂ) * (z - (x : ℂ))) *
      deriv (fun u ↦ reducedGreensKernel a Gext t u z) x)
      (deriv (deriv (fun u ↦ reducedGreensKernel a Gext t u z)) x),
    norm_add_le ((2 * Complex.I * (a t : ℂ) - 4 * (a t : ℂ) ^ 2 * (z - (x : ℂ)) ^ 2) *
      reducedGreensKernel a Gext t x z) ((-4 * Complex.I * (a t : ℂ) * (z - (x : ℂ))) *
      deriv (fun u ↦ reducedGreensKernel a Gext t u z) x)]

lemma norm_deriv_t_greensExt_le {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    {t x : ℝ} {z : ℂ} (ha_diff : DifferentiableAt ℝ a t)
    (hg_diff : DifferentiableAt ℝ (fun s ↦ Gext s x z) t) :
    ‖deriv (fun s ↦ Gext s x z) t‖ ≤
      ‖Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2)‖ *
        (|deriv a t| * ‖z - (x : ℂ)‖ ^ 2 * ‖reducedGreensKernel a Gext t x z‖ +
          ‖deriv (fun s ↦ reducedGreensKernel a Gext s x z) t‖) := by
  have hphase_pos : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (Complex.I * (a s : ℂ) * (z - (x : ℂ)) ^ 2))
      ((Complex.I * ((deriv a t : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2) *
        Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2)) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.I * (a s : ℂ) * (z - (x : ℂ)) ^ 2)
        (Complex.I * ((deriv a t : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2) t := by
      simpa [smul_eq_mul] using
        ((ha_diff.hasDerivAt.ofReal_comp.const_mul Complex.I).mul_const ((z - (x : ℂ)) ^ 2))
    exact ((Complex.hasDerivAt_exp _).scomp t hexp).congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hred_diff : DifferentiableAt ℝ (fun s ↦ reducedGreensKernel a Gext s x z) t := by
    rw [show (fun s : ℝ ↦ reducedGreensKernel a Gext s x z) =
        fun s : ℝ ↦ Complex.exp (-Complex.I * (a s : ℂ) * (z - (x : ℂ)) ^ 2) * Gext s x z from
      funext (fun s ↦ reducedGreensKernel_def a Gext s x z)]
    exact ((Complex.differentiable_exp.differentiableAt).comp t
      ((ha_diff.hasDerivAt.ofReal_comp.const_mul (-Complex.I)).mul_const
        ((z - (x : ℂ)) ^ 2)).differentiableAt).mul hg_diff
  have hprod := (hphase_pos.mul hred_diff.hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ greensExt_eq_exp_mul_reduced a Gext s x z)
  rw [hprod.deriv, show ((Complex.I * ((deriv a t : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2) *
      Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2)) *
        reducedGreensKernel a Gext t x z +
      Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) *
        deriv (fun s ↦ reducedGreensKernel a Gext s x z) t =
      Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) *
        (Complex.I * ((deriv a t : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2 * reducedGreensKernel a Gext t x z +
          deriv (fun s ↦ reducedGreensKernel a Gext s x z) t) by ring, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  simp [Complex.norm_real, Real.norm_eq_abs]

lemma isLocallyACOn_integral_of_dominated_deriv {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : I.OrdConnected) (hI_ne : I.Nonempty) (c₀ : ℂ) {H : ℝ → ℝ → ℂ}
    (hH_int : ∀ s ∈ I, Integrable (H s) volume)
    (hH_ac : ∀ y ≠ 0, IsLocallyACOn I (fun s ↦ H s y))
    (hH_meas : ∀ s ∈ I, Measurable (puncturedReal.indicator (H s)))
    (hH_dom : ∀ s₀ ∈ I, ∀ s₁ ∈ I, ∃ w : ℝ → ℝ, ∃ g : ℝ → ℝ,
      Integrable w (volume.restrict (uIoc s₀ s₁)) ∧ (∀ s, 0 ≤ w s) ∧
      Integrable g volume ∧ (∀ y, 0 ≤ g y) ∧
      ∀ᵐ s ∂volume.restrict (uIoc s₀ s₁), ∀ y ≠ 0, ‖deriv (fun u ↦ H u y) s‖ ≤ w s * g y) :
    IsLocallyACOn I (fun s ↦ c₀ * ∫ y : ℝ, H s y) ∧
      (∀ s₀ ∈ I, ∀ s₁ ∈ I, (c₀ * ∫ y : ℝ, H s₁ y) - (c₀ * ∫ y : ℝ, H s₀ y) =
        ∫ s in s₀..s₁, c₀ * ∫ y : ℝ, deriv (fun u ↦ H u y) s) ∧
      (∀ᵐ s : ℝ, s ∈ I → HasDerivAt (fun u ↦ c₀ * ∫ y : ℝ, H u y)
        (c₀ * ∫ y : ℝ, deriv (fun u ↦ H u y) s) s) ∧
      (∀ s₀ ∈ I, ∀ s₁ ∈ I, Integrable (fun p : ℝ × ℝ ↦ deriv (fun u ↦ H u p.2) p.1)
        ((volume.restrict (uIoc s₀ s₁)).prod volume)) := by
  have hd_meas_global := aestronglyMeasurable_deriv_caratheodory volume hI_open
    isOpen_puncturedReal.measurableSet
    (fun y hy ↦ isLocallyACOn_continuousOn hI_open (hH_ac y (mem_puncturedReal_iff.mp hy)))
    hH_meas (fun y hy ↦ isLocallyACOn_ae_differentiableAt hI_open hI_conn
      (hH_ac y (mem_puncturedReal_iff.mp hy)))
  have hprod_int : ∀ s₀ ∈ I, ∀ s₁ ∈ I,
      Integrable (fun p : ℝ × ℝ ↦ deriv (fun u ↦ H u p.2) p.1)
        ((volume.restrict (uIoc s₀ s₁)).prod volume) := fun s₀ hs₀ s₁ hs₁ ↦ by
    rcases hH_dom s₀ hs₀ s₁ hs₁ with ⟨w, g, hw_int, _, hg_int, _, hdom_ae⟩
    have hμ_eq : (volume.restrict (uIoc s₀ s₁)).prod (volume : Measure ℝ) =
        (volume.prod (volume : Measure ℝ)).restrict (uIoc s₀ s₁ ×ˢ (univ : Set ℝ)) := by
      simpa only [Measure.restrict_univ] using Measure.prod_restrict (uIoc s₀ s₁) (univ : Set ℝ)
    have hd_meas_loc : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (fun u ↦ H u p.2) p.1)
        ((volume.restrict (uIoc s₀ s₁)).prod volume) := by
      refine (hμ_eq ▸ hd_meas_global.restrict).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
          exact (uIoc_subset_uIcc.trans (hI_conn.uIcc_subset hs₀ hs₁)) hs),
        Measure.quasiMeasurePreserving_snd.ae ae_ne_zero] with ⟨s, y⟩ hsI hy0
      exact Set.indicator_of_mem (⟨hsI, mem_puncturedReal_iff.mpr hy0⟩ :
        (s, y) ∈ I ×ˢ puncturedReal) _
    refine (hw_int.mul_prod hg_int).mono' hd_meas_loc ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hdom_ae,
      Measure.quasiMeasurePreserving_snd.ae ae_ne_zero] with ⟨s, y⟩ hdom_s hy0
    exact hdom_s y hy0
  have hsub_eq : ∀ s₀ ∈ I, ∀ s₁ ∈ I,
      (c₀ * ∫ y : ℝ, H s₁ y) - (c₀ * ∫ y : ℝ, H s₀ y) =
        ∫ s in s₀..s₁, c₀ * ∫ y : ℝ, deriv (fun u ↦ H u y) s := fun s₀ hs₀ s₁ hs₁ ↦ by
    rw [intervalIntegral.integral_const_mul,
      MeasureTheory.intervalIntegral_integral_swap (hprod_int s₀ hs₀ s₁ hs₁),
      ← mul_sub, ← integral_sub (hH_int s₁ hs₁) (hH_int s₀ hs₀)]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero] with y hy0
    exact ((isLocallyACOn_def I _).mp (hH_ac y hy0) s₀ hs₀ s₁ hs₁
      (hI_conn.uIcc_subset hs₀ hs₁)).integral_deriv_eq_sub_of_finiteDimensional.symm
  have hg_loc : LocallyIntegrableOn (fun s ↦ c₀ * ∫ y : ℝ, deriv (fun u ↦ H u y) s) I volume := by
    rw [locallyIntegrableOn_iff hI_open.isLocallyClosed]; intro K hKI hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨a₀, haK, haMin⟩ := hK.exists_isLeast hKne
      obtain ⟨b₀, hbK, hbMax⟩ := hK.exists_isGreatest hKne
      rcases exists_rat_Ioo_subset_of_isOpen hI_open (hKI haK) with ⟨pL, _, ha_mem, hpL_sub⟩
      rcases exists_rat_Ioo_subset_of_isOpen hI_open (hKI hbK) with ⟨pR, _, hb_mem, hpR_sub⟩
      have hpL1 : (pL.1 : ℝ) ∈ I := hpL_sub (left_mem_Icc.mpr (ha_mem.1.trans ha_mem.2).le)
      have hpR2 : (pR.2 : ℝ) ∈ I := hpR_sub (right_mem_Icc.mpr (hb_mem.1.trans hb_mem.2).le)
      have hlt : (pL.1 : ℝ) < pR.2 := ha_mem.1.trans ((haMin hbK).trans_lt hb_mem.2)
      have hint_uIoc : IntegrableOn (fun s ↦ c₀ * ∫ y : ℝ, deriv (fun u ↦ H u y) s)
          (uIoc (pL.1 : ℝ) pR.2) volume :=
        (hprod_int pL.1 hpL1 pR.2 hpR2).integral_prod_left.const_mul c₀
      refine hint_uIoc.mono_set ?_
      rw [uIoc_of_le hlt.le]
      exact fun s hs ↦ ⟨ha_mem.1.trans_le (haMin hs), (hbMax hs).trans hb_mem.2.le⟩
  exact ⟨(isLocallyACOn_iff_exists_locallyIntegrableOn hI_open hI_conn hI_ne _).mpr
      ⟨_, hg_loc, hsub_eq⟩,
    hsub_eq, ae_hasDerivAt_of_integral_sub hI_open hg_loc hsub_eq, hprod_int⟩

private lemma exists_upper_bound_coeff_x {T : ℝ≥0∞} {Coeff : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry Coeff) (timeInterval T ×ˢ puncturedReal))
    {t : ℝ} (ht : t ∈ timeInterval T) {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ puncturedReal) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ K, Coeff t x ≤ M := by
  rcases hK.exists_bound_of_continuousOn
    (hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hK_sub hx⟩)
    with ⟨C, hC⟩
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _))⟩
private lemma exists_upper_bound_coeff_t {T : ℝ≥0∞} {Coeff : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry Coeff) (timeInterval T ×ˢ puncturedReal))
    {x : ℝ} (hx : x ≠ 0) {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ timeInterval T) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ K, Coeff t x ≤ M := by
  rcases hK.exists_bound_of_continuousOn
    (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨hK_sub ht, mem_puncturedReal_iff.mpr hx⟩) with ⟨C, hC⟩
  exact ⟨max C 0, le_max_right _ _, fun t ht ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC t ht).trans (le_max_left _ _))⟩
private lemma one_add_abs_sq_le_exp_two_abs (u : ℝ) : (1 + |u|) ^ 2 ≤ Real.exp (2 * |u|) := by
  have h1 : 1 + |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by rw [sq, ← Real.exp_add, two_mul])
private lemma norm_phaseExp_rotRayC (α a_val x y : ℝ) :
    ‖Complex.exp (Complex.I * (a_val : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖ ≤
      Real.exp (-(2 * a_val * Real.sin α * Real.cos α) * y ^ 2 + 2 * |a_val| * |x| * |y|) := by
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  rw [show (Complex.I * (a_val : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2).re =
      -(2 * a_val * Real.sin α * Real.cos α) * y ^ 2 + 2 * (a_val * x * Real.sin α) * y by
    simp [rotRayC, sq, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]; ring]
  have hprod : (a_val * x * Real.sin α) * y ≤ |a_val| * |x| * |y| := (le_abs_self _).trans <|
    (by rw [abs_mul, abs_mul, abs_mul] : |(a_val * x * Real.sin α) * y| = _).trans_le <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one α)
        (by positivity)) (abs_nonneg y)).trans_eq (by ring)
  linarith
private lemma norm_sub_rotRayC_le (α x y : ℝ) : ‖rotRayC α y - (x : ℂ)‖ ≤ (1 + |x|) * (1 + |y|) :=
  ((norm_sub_le _ _).trans_eq (by rw [norm_rotRayC, Complex.norm_real, Real.norm_eq_abs])).trans
    (by nlinarith [abs_nonneg x, abs_nonneg y])
lemma deriv_mul_const_complex (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    deriv (fun s ↦ f s * c) x = deriv f x * c := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hf : DifferentiableAt ℝ f x
    · exact (hf.hasDerivAt.mul_const c).deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ f s * c) x := fun hd ↦
        hf (by simpa [mul_inv_cancel_right₀ hc] using hd.mul_const c⁻¹)
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hf, zero_mul]
private lemma exp_rpow_term_le {p q : ℝ} (hp : p ∈ Ioo 0 2) (hq : q ∈ Ioo 0 2)
    {MA MB Bk AF BF : ℝ} (hMA : 0 ≤ MA) (hBk_nn : 0 ≤ Bk) (hAF : 0 ≤ AF) (hBF : 0 ≤ BF)
    (hBk_le : Bk + BF ≤ MB) {y u : ℝ} (hv : u ≤ MA * Real.exp (Bk * |y| ^ p))
    {w : ℂ} (hw : ‖w‖ ≤ AF * Real.exp (BF * |y| ^ q)) :
    u * ‖w‖ ≤ AF * MA * Real.exp MB * Real.exp (MB * |y| ^ max p q) := by
  have hp_le := rpow_le_one_add_rpow_max hp.1 (abs_nonneg y) (le_max_left p q)
  have hq_le := rpow_le_one_add_rpow_max hq.1 (abs_nonneg y) (le_max_right p q)
  calc
    u * ‖w‖ ≤ (MA * Real.exp (Bk * |y| ^ p)) * (AF * Real.exp (BF * |y| ^ q)) :=
      mul_le_mul hv hw (norm_nonneg _) (mul_nonneg hMA (Real.exp_nonneg _))
    _ = AF * MA * Real.exp (Bk * |y| ^ p + BF * |y| ^ q) := by rw [Real.exp_add]; ring
    _ ≤ AF * MA * Real.exp (MB * (1 + |y| ^ max p q)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hAF hMA)
      have h1 := mul_le_mul_of_nonneg_left hp_le hBk_nn
      have h2 := mul_le_mul_of_nonneg_left hq_le hBF
      nlinarith [mul_le_mul_of_nonneg_right hBk_le (by positivity : 0 ≤ 1 + |y| ^ max p q)]
    _ = AF * MA * Real.exp MB * Real.exp (MB * |y| ^ max p q) := by
      rw [mul_add, mul_one, Real.exp_add]; ring
private lemma norm_sub_rotRayC_sq_exp_le (α : ℝ) {x Mx : ℝ} (hx : |x| ≤ Mx) (y : ℝ) :
    ‖rotRayC α y - (x : ℂ)‖ ≤ (1 + Mx) * Real.exp (2 * |y|) ∧
    ‖rotRayC α y - (x : ℂ)‖ ^ 2 ≤ (1 + Mx) ^ 2 * Real.exp (2 * |y|) := by
  have h1 : ‖rotRayC α y - (x : ℂ)‖ ≤ (1 + Mx) * (1 + |y|) :=
    (norm_sub_rotRayC_le α x y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2 : (1 + |y|) ≤ Real.exp (2 * |y|) :=
    (by nlinarith [abs_nonneg y] : 1 + |y| ≤ (1 + |y|) ^ 2).trans (one_add_abs_sq_le_exp_two_abs y)
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith [abs_nonneg x])),
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      ((mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_left (one_add_abs_sq_le_exp_two_abs y)
        (by positivity)))⟩
private lemma phaseExp_rotRayC_le {α c a_min a_max x Mx y : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (_ha_min : a_min ≤ a_max) (hMx : |x| ≤ Mx) (hs_lo : a_min ≤ c) (hs_hi : |c| ≤ a_max) :
    ‖Complex.exp (Complex.I * (c : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖ ≤
      Real.exp (-(2 * a_min * Real.sin α * Real.cos α) * y ^ 2 + 2 * a_max * Mx * |y|) := by
  refine (norm_phaseExp_rotRayC α c x y).trans (Real.exp_le_exp.mpr ?_)
  have hsin := sin_pos_of_mem_Ioo hα; have hcos := cos_pos_of_mem_Ioo hα
  have h2 : -(2 * c * Real.sin α * Real.cos α) * y ^ 2 ≤
      -(2 * a_min * Real.sin α * Real.cos α) * y ^ 2 := by
    have hmul : 2 * a_min * Real.sin α * Real.cos α * y ^ 2 ≤
        2 * c * Real.sin α * Real.cos α * y ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hsin.le) hcos.le)
        (sq_nonneg y)
    linarith
  have h1 : 2 * |c| * |x| * |y| ≤ 2 * a_max * Mx * |y| :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hMx (abs_nonneg x)
      (by linarith [abs_nonneg c])) (abs_nonneg y)
  linarith
lemma spatial_deriv_bound_on_compact {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {K : Set ℝ} (hK : IsCompact K)
    (hK_sub : K ⊆ puncturedReal) :
    ∃ g₁ g₂ : ℝ → ℝ, Integrable g₁ volume ∧ (∀ y, 0 ≤ g₁ y) ∧
      Integrable g₂ volume ∧ (∀ y, 0 ≤ g₂ y) ∧
      (∀ x ∈ K, ∀ y ≠ 0,
        ‖deriv (fun s ↦ Gext t s (rotRayC α y) * F (rotRayC α y)) x‖ ≤ g₁ y) ∧
      (∀ x ∈ K, ∀ y ≠ 0,
        ‖deriv (fun s ↦ deriv (fun u ↦ Gext t u (rotRayC α y)) s * F (rotRayC α y)) x‖ ≤
          g₂ y) := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, _, hpde, _, _, haPos, _,
    p, hp, A₀, A₁, A₂, B₀, B₁, B₂, hc, hbnd, _, _⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨_, AF, hAF, BF, hBF, hF_bnd⟩
  rcases exists_upper_bound_coeff_x (hc A₀ (by simp)).1 ht hK hK_sub with ⟨MA₀, hMA₀, hbA₀⟩
  rcases exists_upper_bound_coeff_x (hc A₁ (by simp)).1 ht hK hK_sub with ⟨MA₁, hMA₁, hbA₁⟩
  rcases exists_upper_bound_coeff_x (hc A₂ (by simp)).1 ht hK hK_sub with ⟨MA₂, hMA₂, hbA₂⟩
  rcases exists_upper_bound_coeff_x (hc B₀ (by simp)).1 ht hK hK_sub with ⟨MB₀, hMB₀, hbB₀⟩
  rcases exists_upper_bound_coeff_x (hc B₁ (by simp)).1 ht hK hK_sub with ⟨MB₁, hMB₁, hbB₁⟩
  rcases exists_upper_bound_coeff_x (hc B₂ (by simp)).1 ht hK hK_sub with ⟨MB₂, hMB₂, hbB₂⟩
  rcases hK.exists_bound_of_continuousOn continuousOn_id with ⟨Mx₀, hMx₀⟩
  set Mx : ℝ := max Mx₀ 0
  have hMx_le : ∀ x ∈ K, |x| ≤ Mx := fun x hx ↦
    (Real.norm_eq_abs x ▸ hMx₀ x hx).trans (le_max_left _ _)
  have hat_pos : 0 < a t := haPos t ht
  set c : ℝ := 2 * a t * Real.sin α * Real.cos α
  have hc_pos : 0 < c := by
    have := sin_pos_of_mem_Ioo hα; have := cos_pos_of_mem_Ioo hα; positivity
  set MB : ℝ := max (max MB₀ MB₁) MB₂ + BF; set pq : ℝ := max p q
  set C₁ : ℝ := AF * (2 * a t * (1 + Mx) * MA₀ + MA₁) * Real.exp MB
  set C₂ : ℝ := AF * ((2 * a t + 4 * (a t) ^ 2 * (1 + Mx) ^ 2) * MA₀ +
    4 * a t * (1 + Mx) * MA₁ + MA₂) * Real.exp MB
  let coreExp : ℝ → ℝ := fun y ↦
    Real.exp (-c * y ^ 2 + (2 * a t * Mx + 2) * |y| + MB * |y| ^ pq)
  have hcore_int : Integrable coreExp volume :=
    integrable_exp_quad_lin_rpow_real hc_pos (2 * a t * Mx + 2) (by positivity)
      (max_mem_Ioo hp hq)
  have hboth : ∀ x ∈ K, ∀ y ≠ 0,
      ‖deriv (fun s ↦ Gext t s (rotRayC α y) * F (rotRayC α y)) x‖ ≤ C₁ * coreExp y ∧
      ‖deriv (fun s ↦ deriv (fun u ↦ Gext t u (rotRayC α y)) s * F (rotRayC α y)) x‖ ≤
        C₂ * coreExp y := fun x hxK y hy0 ↦ by
    have hx0 : x ≠ 0 := mem_puncturedReal_iff.mp (hK_sub hxK)
    have hz : rotRayC α y ∈ doubleSector α := mul_exp_I_mem_doubleSector hα hy0
    have hph : ‖Complex.exp (Complex.I * (a t : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖ ≤
        Real.exp (-c * y ^ 2 + 2 * a t * Mx * |y|) :=
      phaseExp_rotRayC_le hα le_rfl (hMx_le x hxK) le_rfl (abs_of_pos hat_pos).le
    obtain ⟨hzx1, hzx2⟩ := norm_sub_rotRayC_sq_exp_le α (hMx_le x hxK) y
    have hb_all := hbnd t ht x hx0 (rotRayC α y) hz
    have hFb : ‖F (rotRayC α y)‖ ≤ AF * Real.exp (BF * |y| ^ q) := by
      simpa only [norm_rotRayC] using hF_bnd (rotRayC α y)
    have ht0 := exp_rpow_term_le hp hq hMA₀ ((hc B₀ (by simp)).2 t ht x hx0) hAF hBF
      (show B₀ t x + BF ≤ MB from by
        change B₀ t x + BF ≤ max (max MB₀ MB₁) MB₂ + BF
        linarith [(le_max_left MB₀ MB₁).trans (le_max_left _ MB₂), hbB₀ x hxK])
      (norm_rotRayC α y ▸ hb_all.1 |>.trans (mul_le_mul_of_nonneg_right (hbA₀ x hxK)
        (Real.exp_nonneg _))) hFb
    have ht1 := exp_rpow_term_le hp hq hMA₁ ((hc B₁ (by simp)).2 t ht x hx0) hAF hBF
      (show B₁ t x + BF ≤ MB from by
        change B₁ t x + BF ≤ max (max MB₀ MB₁) MB₂ + BF
        linarith [(le_max_right MB₀ MB₁).trans (le_max_left _ MB₂), hbB₁ x hxK])
      (norm_rotRayC α y ▸ hb_all.2.1 |>.trans (mul_le_mul_of_nonneg_right (hbA₁ x hxK)
        (Real.exp_nonneg _))) hFb
    have he₁ : (1 : ℝ) ≤ Real.exp (2 * |y|) := Real.one_le_exp (by positivity)
    refine ⟨?_, ?_⟩
    · rw [deriv_mul_const_complex, norm_mul]
      have hdx := norm_deriv_x_greensExt_le a (hpde _ hz).1 ht hx0
      rw [abs_of_pos hat_pos] at hdx
      have hsum : (2 * a t * ‖rotRayC α y - (x : ℂ)‖ *
            ‖reducedGreensKernel a Gext t x (rotRayC α y)‖ +
            ‖deriv (fun s ↦ reducedGreensKernel a Gext t s (rotRayC α y)) x‖) *
            ‖F (rotRayC α y)‖ ≤
          AF * (2 * a t * (1 + Mx) * MA₀ + MA₁) * Real.exp MB *
            Real.exp (2 * |y|) * Real.exp (MB * |y| ^ pq) := by
        have hp0 := mul_le_mul_of_nonneg_left
          (mul_le_mul hzx1 ht0 (by positivity) (by positivity)) (by positivity : 0 ≤ 2 * a t)
        have hp1 := mul_le_mul he₁ ht1 (by positivity) (by positivity)
        dsimp only [pq] at ht0 ht1 hp0 hp1 ⊢; linarith
      refine (((mul_le_mul_of_nonneg_right hdx (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _)).trans
        (mul_le_mul hph hsum (by positivity) (Real.exp_nonneg _))).trans_eq ?_
      dsimp only [C₁, coreExp]
      rw [mul_assoc (AF * _ * Real.exp MB), ← Real.exp_add, ← mul_assoc,
        mul_comm (Real.exp (-c * y ^ 2 + 2 * a t * Mx * |y|)), mul_assoc, ← Real.exp_add]
      congr 2; ring
    · rw [deriv_mul_const_complex]
      by_cases hdd : DifferentiableAt ℝ (deriv (fun s ↦ Gext t s (rotRayC α y))) x
      · rw [norm_mul]
        have ht2 := exp_rpow_term_le hp hq hMA₂ ((hc B₂ (by simp)).2 t ht x hx0) hAF hBF
          (show B₂ t x + BF ≤ MB from by
            change B₂ t x + BF ≤ max (max MB₀ MB₁) MB₂ + BF
            linarith [le_max_right (max MB₀ MB₁) MB₂, hbB₂ x hxK])
          (norm_rotRayC α y ▸ hb_all.2.2.1 |>.trans (mul_le_mul_of_nonneg_right (hbA₂ x hxK)
            (Real.exp_nonneg _))) hFb
        have hdxx := norm_deriv_xx_greensExt_le a (hpde _ hz).1 ht hx0 hdd
        rw [abs_of_pos hat_pos] at hdxx
        have hsum : ((2 * a t + 4 * a t ^ 2 * ‖rotRayC α y - (x : ℂ)‖ ^ 2) *
              ‖reducedGreensKernel a Gext t x (rotRayC α y)‖ +
            4 * a t * ‖rotRayC α y - (x : ℂ)‖ *
              ‖deriv (fun s ↦ reducedGreensKernel a Gext t s (rotRayC α y)) x‖ +
            ‖deriv (deriv (fun s ↦ reducedGreensKernel a Gext t s (rotRayC α y))) x‖) *
              ‖F (rotRayC α y)‖ ≤
            AF * ((2 * a t + 4 * a t ^ 2 * (1 + Mx) ^ 2) * MA₀ +
              4 * a t * (1 + Mx) * MA₁ + MA₂) * Real.exp MB *
              Real.exp (2 * |y|) * Real.exp (MB * |y| ^ pq) := by
          have hp0_c : 2 * a t + 4 * a t ^ 2 * ‖rotRayC α y - (x : ℂ)‖ ^ 2 ≤
              (2 * a t + 4 * a t ^ 2 * (1 + Mx) ^ 2) * Real.exp (2 * |y|) := by
            have := mul_le_mul_of_nonneg_left hzx2 (by positivity : 0 ≤ 4 * a t ^ 2)
            nlinarith [mul_le_mul_of_nonneg_left he₁ (by positivity : 0 ≤ 2 * a t)]
          have hp0 := mul_le_mul hp0_c ht0 (by positivity) (by positivity)
          have hp1 := mul_le_mul_of_nonneg_left
            (mul_le_mul hzx1 ht1 (by positivity) (by positivity)) (by positivity : 0 ≤ 4 * a t)
          have hp2 := mul_le_mul he₁ ht2 (by positivity) (by positivity)
          dsimp only [pq] at ht0 ht1 ht2 hp0 hp1 hp2 ⊢; linarith
        refine (((mul_le_mul_of_nonneg_right hdxx (norm_nonneg _)).trans_eq
          (mul_assoc _ _ _)).trans
          (mul_le_mul hph hsum (by positivity) (Real.exp_nonneg _))).trans_eq ?_
        dsimp only [C₂, coreExp]
        rw [mul_assoc (AF * _ * Real.exp MB), ← Real.exp_add, ← mul_assoc,
          mul_comm (Real.exp (-c * y ^ 2 + 2 * a t * Mx * |y|)), mul_assoc, ← Real.exp_add]
        congr 2; ring
      · rw [deriv_zero_of_not_differentiableAt hdd, zero_mul, norm_zero]
        dsimp [C₂, coreExp]; positivity
  exact ⟨fun y ↦ C₁ * coreExp y, fun y ↦ C₂ * coreExp y,
    hcore_int.const_mul C₁, fun _ ↦ by dsimp [C₁, coreExp]; positivity,
    hcore_int.const_mul C₂, fun _ ↦ by dsimp [C₂, coreExp]; positivity,
    fun x hx y hy ↦ (hboth x hx y hy).1, fun x hx y hy ↦ (hboth x hx y hy).2⟩
lemma time_deriv_bound_on_compact {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {x : ℝ} (hx : x ≠ 0) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ timeInterval T) (ht₁ : t₁ ∈ timeInterval T) :
    ∃ w g : ℝ → ℝ, Integrable w (volume.restrict (uIoc t₀ t₁)) ∧ (∀ s, 0 ≤ w s) ∧
      Integrable g volume ∧ (∀ y, 0 ≤ g y) ∧
      ∀ᵐ s ∂volume.restrict (uIoc t₀ t₁), ∀ y ≠ 0,
        ‖deriv (fun u ↦ Gext u x (rotRayC α y) * F (rotRayC α y)) s‖ ≤ w s * g y := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, _, _, _, haAC, haPos, _,
    p, hp, A₀, _, A₂, B₀, _, B₂, hc, hbnd, _, _⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨_, AF, hAF, BF, hBF, hF_bnd⟩
  have hK_sub : uIcc t₀ t₁ ⊆ timeInterval T := (ordConnected_timeInterval T).uIcc_subset ht₀ ht₁
  rcases exists_upper_bound_coeff_t (hc A₀ (by simp)).1 hx isCompact_uIcc hK_sub with
    ⟨MA₀, hMA₀, hbA₀⟩
  rcases exists_upper_bound_coeff_t (hc A₂ (by simp)).1 hx isCompact_uIcc hK_sub with
    ⟨MA₂, hMA₂, hbA₂⟩
  rcases exists_upper_bound_coeff_t (hc B₀ (by simp)).1 hx isCompact_uIcc hK_sub with ⟨MB₀, _, hbB₀⟩
  rcases exists_upper_bound_coeff_t (hc B₂ (by simp)).1 hx isCompact_uIcc hK_sub with ⟨MB₂, _, hbB₂⟩
  have ha_ac_loc := (isLocallyACOnReal_def _ _).mp haAC t₀ ht₀ t₁ ht₁ hK_sub
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ :=
    isCompact_uIcc.exists_isMinOn nonempty_uIcc ha_ac_loc.continuousOn
  obtain ⟨Ca_max, hCa_max⟩ := isCompact_uIcc.exists_bound_of_continuousOn ha_ac_loc.continuousOn
  set a_min : ℝ := a t_min; have ha_min_pos : 0 < a_min := haPos t_min (hK_sub ht_min_mem)
  set a_max : ℝ := max Ca_max 0
  have ha_max_le : ∀ s ∈ uIcc t₀ t₁, |a s| ≤ a_max := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hCa_max s hs).trans (le_max_left _ _)
  have ha_min_le_max : a_min ≤ a_max :=
    (le_abs_self _).trans (ha_max_le t_min ht_min_mem)
  set c_min : ℝ := 2 * a_min * Real.sin α * Real.cos α
  have hc_min : 0 < c_min := by
    have := sin_pos_of_mem_Ioo hα; have := cos_pos_of_mem_Ioo hα; positivity
  set MB : ℝ := max MB₀ MB₂ + BF; set pq : ℝ := max p q
  set Ct : ℝ := AF * ((1 + |x|) ^ 2 * MA₀ + MA₂) * Real.exp MB
  let g : ℝ → ℝ := fun y ↦
    Ct * Real.exp (-c_min * y ^ 2 + (2 * a_max * |x| + 2) * |y| + MB * |y| ^ pq)
  have hg_int : Integrable g volume :=
    (integrable_exp_quad_lin_rpow_real hc_min (2 * a_max * |x| + 2) (by positivity)
      (max_mem_Ioo hp hq)).const_mul Ct
  let w : ℝ → ℝ := fun s ↦ 1 + |deriv a s|
  have hw_int : Integrable w (volume.restrict (uIoc t₀ t₁)) :=
    (intervalIntegrable_iff.mp intervalIntegrable_const).add
      (intervalIntegrable_iff.mp ha_ac_loc.intervalIntegrable_deriv_of_finiteDimensional).norm
  refine ⟨w, g, hw_int, fun s ↦ by dsimp [w]; positivity, hg_int,
    fun y ↦ mul_nonneg (by positivity) (Real.exp_nonneg _), ?_⟩
  filter_upwards [ae_restrict_of_ae ha_ac_loc.ae_differentiableAt,
    ae_restrict_mem measurableSet_uIoc] with s ha_diff_imp hs_uIoc y hy0
  have hs_uIcc : s ∈ uIcc t₀ t₁ := uIoc_subset_uIcc hs_uIoc
  have hsT : s ∈ timeInterval T := hK_sub hs_uIcc
  rw [deriv_mul_const_complex]
  by_cases hg_diff : DifferentiableAt ℝ (fun u ↦ Gext u x (rotRayC α y)) s
  · rw [norm_mul]
    have hdt := norm_deriv_t_greensExt_le (ha_diff_imp hs_uIcc) hg_diff
    have hph := phaseExp_rotRayC_le (y := y) hα ha_min_le_max (le_refl |x|) (ht_min_le hs_uIcc)
      (ha_max_le s hs_uIcc)
    have hzx2 := (norm_sub_rotRayC_sq_exp_le α (le_refl |x|) y).2
    have hb_all := hbnd s hsT x hx (rotRayC α y) (mul_exp_I_mem_doubleSector hα hy0)
    have hFb : ‖F (rotRayC α y)‖ ≤ AF * Real.exp (BF * |y| ^ q) := by
      simpa only [norm_rotRayC] using hF_bnd (rotRayC α y)
    have ht0 := exp_rpow_term_le hp hq hMA₀ ((hc B₀ (by simp)).2 s hsT x hx) hAF hBF
      (show B₀ s x + BF ≤ MB from by
        change B₀ s x + BF ≤ max MB₀ MB₂ + BF; linarith [le_max_left MB₀ MB₂, hbB₀ s hs_uIcc])
      (norm_rotRayC α y ▸ hb_all.1 |>.trans (mul_le_mul_of_nonneg_right (hbA₀ s hs_uIcc)
        (Real.exp_nonneg _))) hFb
    have ht2 := exp_rpow_term_le hp hq hMA₂ ((hc B₂ (by simp)).2 s hsT x hx) hAF hBF
      (show B₂ s x + BF ≤ MB from by
        change B₂ s x + BF ≤ max MB₀ MB₂ + BF; linarith [le_max_right MB₀ MB₂, hbB₂ s hs_uIcc])
      (norm_rotRayC α y ▸ hb_all.2.2.2 |>.trans (mul_le_mul_of_nonneg_right (hbA₂ s hs_uIcc)
        (Real.exp_nonneg _))) hFb
    have he₁ : (1 : ℝ) ≤ Real.exp (2 * |y|) := Real.one_le_exp (by positivity)
    have hsum : (|deriv a s| * ‖rotRayC α y - (x : ℂ)‖ ^ 2 *
          ‖reducedGreensKernel a Gext s x (rotRayC α y)‖ +
        ‖deriv (fun u ↦ reducedGreensKernel a Gext u x (rotRayC α y)) s‖) *
        ‖F (rotRayC α y)‖ ≤
        (1 + |deriv a s|) * (AF * ((1 + |x|) ^ 2 * MA₀ + MA₂) * Real.exp MB *
          Real.exp (2 * |y|) * Real.exp (MB * |y| ^ pq)) := by
      have hp0 := mul_le_mul (by linarith : |deriv a s| ≤ 1 + |deriv a s|)
        (mul_le_mul hzx2 ht0 (by positivity) (by positivity)) (by positivity) (by positivity)
      have hp2 := mul_le_mul (by linarith [abs_nonneg (deriv a s)] : 1 ≤ 1 + |deriv a s|)
        (mul_le_mul he₁ ht2 (by positivity) (by positivity)) (by positivity) (by positivity)
      dsimp only [pq] at ht0 ht2 hp0 hp2 ⊢; linarith
    refine (((mul_le_mul_of_nonneg_right hdt (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _)).trans
      (mul_le_mul hph hsum (by positivity) (Real.exp_nonneg _))).trans_eq ?_
    dsimp only [w, g, Ct, c_min]
    have hrearr : Real.exp (-(2 * a_min * Real.sin α * Real.cos α) * y ^ 2 +
          2 * a_max * |x| * |y|) *
        ((1 + |deriv a s|) * (AF * ((1 + |x|) ^ 2 * MA₀ + MA₂) * Real.exp MB *
          Real.exp (2 * |y|) * Real.exp (MB * |y| ^ pq))) =
        (1 + |deriv a s|) * (AF * ((1 + |x|) ^ 2 * MA₀ + MA₂) * Real.exp MB *
          (Real.exp (-(2 * a_min * Real.sin α * Real.cos α) * y ^ 2 +
            2 * a_max * |x| * |y|) * Real.exp (2 * |y|) * Real.exp (MB * |y| ^ pq))) := by ring
    rw [hrearr, ← Real.exp_add, ← Real.exp_add]; congr 3; ring
  · rw [deriv_zero_of_not_differentiableAt hg_diff, zero_mul, norm_zero]
    dsimp [w, g, Ct]; positivity

end Papers.arxiv_2203_10055
