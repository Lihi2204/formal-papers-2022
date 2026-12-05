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

public import Papers.arxiv_2203_10055.GreensFresnelRep
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Regularity and Almost-Everywhere Schrödinger Equation for the Green's Representation

This module formalizes Step 2 of the proof of Theorem 3.3 (`satz_Greensfunction`) from Peter
Schlosser, *Time evolution of superoscillations for the Schrödinger equation on `ℝ \ {0}`*,
`arXiv:2203.10055v1`, factored under `SatisfiesGreensCoreOn (doubleSector α)` for reuse in
Theorem 3.3 and Corollary 3.4.

## Main declarations

* `Papers.«arxiv-2203.10055».deriv_x_waveFunction_eq_rotated_of_core`: contour-rotated integral
  formula for the spatial derivative `∂_x Ψ(t, x)` at every `t ∈ (0, T)` and `x ≠ 0`.
* `Papers.«arxiv-2203.10055».memAC12_waveFunction_of_core`: `AC_{1,2}((0, T) × (ℝ \ {0}))`
  regularity of `waveFunction G F`.
* `Papers.«arxiv-2203.10055».ae_schrodinger_waveFunction_of_core`: almost-everywhere Schrödinger
  equation `i ∂_t Ψ = -∂_xx Ψ + V Ψ` on `(0, T) × (ℝ \ {0})` (`main.tex:456-492`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Real Interval

namespace Papers.arxiv_2203_10055

private lemma ae_ne_zero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
  rw [ae_iff]; exact measure_mono_null (fun (y : ℝ) hy ↦ not_not.mp hy) (measure_singleton 0)

private lemma timeInterval_nonempty {T : ℝ≥0∞} (hT : 0 < T) : (timeInterval T).Nonempty := by
  by_cases htop : T = ⊤
  · subst htop; exact ⟨1, by rw [timeInterval_top]; exact zero_lt_one⟩
  · have hpos : 0 < T.toReal := ENNReal.toReal_pos hT.ne' htop
    exact ⟨T.toReal / 2, mem_timeInterval_iff.mpr ⟨half_pos hpos,
      (ENNReal.ofReal_lt_iff_lt_toReal (half_pos hpos).le htop).mpr (half_lt_self hpos)⟩⟩

private lemma indicator_puncturedReal_prod_eq_add {Ω : Type*} (W : Set Ω) (g : ℝ × Ω → ℂ) :
    (puncturedReal ×ˢ W).indicator g =
      (Iio (0 : ℝ) ×ˢ W).indicator g + (Ioi (0 : ℝ) ×ˢ W).indicator g := by
  ext ⟨x, ω⟩
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have h1 : x ∈ puncturedReal := mem_puncturedReal_iff.mpr hlt.ne
    have h2 : x ∉ Ioi (0 : ℝ) := not_lt.mpr hlt.le
    by_cases hω : ω ∈ W <;> simp [Set.indicator, h1, hlt, h2, hω]
  · simp [Set.indicator]
  · have h1 : x ∈ puncturedReal := mem_puncturedReal_iff.mpr hgt.ne'
    have h2 : x ∉ Iio (0 : ℝ) := not_lt.mpr hgt.le
    by_cases hω : ω ∈ W <;> simp [Set.indicator, h1, hgt, h2, hω]

private lemma ae_eq_prod_of_ae_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f g : X × Y → ℂ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = g (x, y)) : f =ᵐ[μ.prod ν] g := by
  have hs : NullMeasurableSet {p : X × Y | f p ≠ g p} (μ.prod ν) :=
    (hf.nullMeasurableSet_eq_fun hg).compl
  rw [Filter.EventuallyEq, ae_iff]
  change (μ.prod ν) {p : X × Y | f p ≠ g p} = 0
  rw [Measure.prod_apply₀ hs]
  have h0 : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' {p : X × Y | f p ≠ g p}) = 0 :=
    h.mono fun _ hx ↦ ae_iff.mp hx
  rw [lintegral_congr_ae h0, lintegral_zero]

private lemma ae_eq_prod_of_ae_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f g : X × Y → ℂ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = g (x, y)) : f =ᵐ[μ.prod ν] g :=
  (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq_comp
    (ae_eq_prod_of_ae_snd hf.prod_swap hg.prod_swap h)

private lemma measurable_indicator_deriv_x_of_set {Ω : Type*} [MeasurableSpace Ω]
    {W : Set Ω} {f : Ω → ℝ → ℂ} {x : ℝ} (hx : x ≠ 0)
    (hf_meas : ∀ x' ≠ 0, Measurable (W.indicator (fun ω ↦ f ω x')))
    (hf_diff : ∀ ω ∈ W, HasDerivAt (f ω) (deriv (f ω) x) x) :
    Measurable (W.indicator (fun ω ↦ deriv (f ω) x)) := by
  let δ : ℕ → ℝ := fun n ↦ x / (2 * ((n : ℝ) + 1))
  have hδ_ne : ∀ n, δ n ≠ 0 := fun n ↦ div_ne_zero hx (by positivity)
  have hxδ_ne : ∀ n, x + δ n ≠ 0 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 + (2 * ((n : ℝ) + 1))⁻¹ := by positivity
    have heq : x + δ n = x * (1 + (2 * ((n : ℝ) + 1))⁻¹) := by dsimp [δ]; ring
    rw [heq]; exact mul_ne_zero hx hpos.ne'
  let dq : ℕ → Ω → ℂ := fun n ↦
    W.indicator (fun ω ↦ ((δ n : ℂ))⁻¹ * (f ω (x + δ n) - f ω x))
  have hdq_meas : ∀ n, Measurable (dq n) := fun n ↦ by
    have heq : dq n = fun ω ↦ ((δ n : ℂ))⁻¹ *
        (W.indicator (fun ω' ↦ f ω' (x + δ n)) ω - W.indicator (fun ω' ↦ f ω' x) ω) := by
      ext ω; by_cases hω : ω ∈ W <;> simp [dq, Set.indicator, hω]
    rw [heq]; exact measurable_const.mul ((hf_meas _ (hxδ_ne n)).sub (hf_meas _ hx))
  have hδ_lim : Tendsto δ atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hδ_ne⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ by simp [one_div]
    simpa [mul_zero] using (hinv.const_mul (x / 2)).congr fun n ↦ by
      dsimp [δ]; field_simp
  refine measurable_of_tendsto_metrizable hdq_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ W
  · have hd := hf_diff ω hω
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hδ_lim
    rw [Set.indicator_of_mem hω]
    exact hsl.congr fun n ↦ by simp [dq, Set.indicator_of_mem hω, Complex.real_smul]
  · simp [dq, hω]

private lemma measurable_indicator_deriv_x_greensExt_ty {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a) {x : ℝ} (hx : x ≠ 0) :
    Measurable ((timeInterval T ×ˢ puncturedReal).indicator
      (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Gext p.1 s (rotRayC α p.2)) x)) := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, hhol, hpde, _⟩
  refine measurable_indicator_deriv_x_of_set hx (fun x' hx' ↦ ?_) (fun p hp ↦ ?_)
  · exact measurable_caratheodory_open (isOpen_timeInterval T) isOpen_puncturedReal.measurableSet
      (fun y hy ↦ isLocallyACOn_continuousOn (isOpen_timeInterval T)
        ((memAC12_def T _).mp (hpde _ (mul_exp_I_mem_doubleSector hα
          (mem_puncturedReal_iff.mp hy))).1 |>.1 x' hx'))
      (fun t ht ↦ measurable_piecewise_punctured_of_continuousOn
        ((hhol t ht x' hx').1.comp (by fun_prop) fun y hy ↦
          mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hy)))
  · have hz := mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hp.2)
    have hd := hasDerivAt_greensExt_x a (hpde _ hz).1 hp.1 hx
    exact hd.deriv ▸ hd

private lemma aestronglyMeasurable_ac12_pde_terms {T : ℝ≥0∞} {Ψ : ℝ → ℝ → ℂ}
    (hΨ : MemAC12 T Ψ) :
    AEStronglyMeasurable
      ((timeInterval T ×ˢ puncturedReal).indicator (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Ψ s p.2) p.1))
      (volume.prod volume) ∧
    AEStronglyMeasurable
      ((timeInterval T ×ˢ puncturedReal).indicator (fun p : ℝ × ℝ ↦ deriv (deriv (Ψ p.1)) p.2))
      (volume.prod volume) := by
  rcases (memAC12_def T Ψ).mp hΨ with ⟨ht_ac, hx_ac⟩
  have hΨ_cont_x : ∀ t ∈ timeInterval T, ContinuousOn (Ψ t) puncturedReal := fun t ht x hx ↦
    (hasDerivAt_of_isLocallyACPunctured_deriv (hx_ac t ht).1 (hx_ac t ht).2
      (mem_puncturedReal_iff.mp hx)).2.1.continuousWithinAt
  have hm_t : AEStronglyMeasurable
      ((timeInterval T ×ˢ puncturedReal).indicator (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Ψ s p.2) p.1))
      (volume.prod volume) :=
    aestronglyMeasurable_deriv_caratheodory volume (isOpen_timeInterval T)
      isOpen_puncturedReal.measurableSet
      (fun x hx ↦ isLocallyACOn_continuousOn (isOpen_timeInterval T)
        (ht_ac x (mem_puncturedReal_iff.mp hx)))
      (fun t ht ↦ measurable_piecewise_punctured_of_continuousOn (hΨ_cont_x t ht))
      (fun x hx ↦ isLocallyACOn_ae_differentiableAt (isOpen_timeInterval T)
        (ordConnected_timeInterval T) (ht_ac x (mem_puncturedReal_iff.mp hx)))
  have hdx_meas_t : ∀ x : ℝ, x ≠ 0 →
      Measurable ((timeInterval T).indicator (fun t ↦ deriv (Ψ t) x)) := fun x hx ↦
    measurable_indicator_deriv_x_of_set hx
      (fun x' hx' ↦ measurable_indicator_of_isOpen (isOpen_timeInterval T)
        (isLocallyACOn_continuousOn (isOpen_timeInterval T) (ht_ac x' hx')))
      (fun t ht ↦ (hasDerivAt_of_isLocallyACPunctured_deriv (hx_ac t ht).1 (hx_ac t ht).2 hx).1)
  have hm_Iio : AEStronglyMeasurable
      ((Iio (0 : ℝ) ×ˢ timeInterval T).indicator (fun q : ℝ × ℝ ↦ deriv (deriv (Ψ q.2)) q.1))
      (volume.prod volume) :=
    aestronglyMeasurable_deriv_caratheodory volume isOpen_Iio (isOpen_timeInterval T).measurableSet
      (fun t ht ↦ isLocallyACOn_continuousOn isOpen_Iio
        ((isLocallyACPunctured_def _).mp (hx_ac t ht).2).1)
      (fun x (hx : x < 0) ↦ hdx_meas_t x hx.ne)
      (fun t ht ↦ isLocallyACOn_ae_differentiableAt isOpen_Iio ordConnected_Iio
        ((isLocallyACPunctured_def _).mp (hx_ac t ht).2).1)
  have hm_Ioi : AEStronglyMeasurable
      ((Ioi (0 : ℝ) ×ˢ timeInterval T).indicator (fun q : ℝ × ℝ ↦ deriv (deriv (Ψ q.2)) q.1))
      (volume.prod volume) :=
    aestronglyMeasurable_deriv_caratheodory volume isOpen_Ioi (isOpen_timeInterval T).measurableSet
      (fun t ht ↦ isLocallyACOn_continuousOn isOpen_Ioi
        ((isLocallyACPunctured_def _).mp (hx_ac t ht).2).2)
      (fun x (hx : 0 < x) ↦ hdx_meas_t x hx.ne')
      (fun t ht ↦ isLocallyACOn_ae_differentiableAt isOpen_Ioi ordConnected_Ioi
        ((isLocallyACPunctured_def _).mp (hx_ac t ht).2).2)
  have hm_punc : AEStronglyMeasurable
      ((puncturedReal ×ˢ timeInterval T).indicator (fun q : ℝ × ℝ ↦ deriv (deriv (Ψ q.2)) q.1))
      (volume.prod volume) := by
    rw [indicator_puncturedReal_prod_eq_add]; exact hm_Iio.add hm_Ioi
  have hm_xx : AEStronglyMeasurable
      ((timeInterval T ×ˢ puncturedReal).indicator (fun p : ℝ × ℝ ↦ deriv (deriv (Ψ p.1)) p.2))
      (volume.prod volume) := by
    refine hm_punc.prod_swap.congr (Filter.Eventually.of_forall fun ⟨t, x⟩ ↦ ?_)
    by_cases ht : t ∈ timeInterval T <;> by_cases hx : x ∈ puncturedReal <;>
      simp [Set.indicator, ht, hx]
  exact ⟨hm_t, hm_xx⟩

private lemma spatial_ac_and_deriv_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : I.OrdConnected)
    (hI_ne : I.Nonempty) (hI_sub : I ⊆ puncturedReal)
    (hI_ac : ∀ g : ℝ → ℂ, IsLocallyACPunctured g → IsLocallyACOn I g) :
    IsLocallyACOn I (waveFunction G F t) ∧
      (∀ x ∈ I, HasDerivAt (waveFunction G F t)
        (Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
          deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y)) x) ∧
      IsLocallyACOn I (deriv (waveFunction G F t)) ∧
      (∀ᵐ x : ℝ, x ∈ I → deriv (deriv (waveFunction G F t)) x =
        Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
          deriv (deriv (fun s ↦ Gext t s (rotRayC α y))) x * F (rotRayC α y)) := by
  have hcore_orig := hcore
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, hhol, hpde, _⟩
  have hF_cont : Continuous F :=
    ((isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF)).1.continuous
  set cα : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let H₀ : ℝ → ℝ → ℂ := fun x y ↦ Gext t x (rotRayC α y) * F (rotRayC α y)
  let H₁ : ℝ → ℝ → ℂ := fun x y ↦ deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y)
  have hH₀_meas : ∀ x ∈ I, Measurable (puncturedReal.indicator (H₀ x)) := fun x hx ↦ by
    have hx0 : x ≠ 0 := mem_puncturedReal_iff.mp (hI_sub hx)
    exact measurable_piecewise_punctured_of_continuousOn
      (((hhol t ht x hx0).1.comp (by fun_prop) fun y hy ↦
        mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hy)).mul
        (hF_cont.comp (by fun_prop)).continuousOn)
  have hH₁_meas : ∀ x ∈ I, Measurable (puncturedReal.indicator (H₁ x)) := fun x hx ↦ by
    have hx0 : x ≠ 0 := mem_puncturedReal_iff.mp (hI_sub hx)
    have hm1 := (measurable_indicator_deriv_x_greensExt_ty hα hcore_orig hx0).comp
      (continuous_const.prodMk continuous_id : Continuous fun y : ℝ ↦ (t, y)).measurable
    have hmF : Measurable (fun y : ℝ ↦ F (rotRayC α y)) := (hF_cont.comp (by fun_prop)).measurable
    have heq : puncturedReal.indicator (H₁ x) = fun y : ℝ ↦
        ((timeInterval T ×ˢ puncturedReal).indicator
          (fun p : ℝ × ℝ ↦ deriv (fun s ↦ Gext p.1 s (rotRayC α p.2)) x)) (t, y) *
          F (rotRayC α y) := by
      ext y; by_cases hy : y ∈ puncturedReal <;> simp [H₁, Set.indicator, ht, hy]
    rw [heq]; exact hm1.mul hmF
  have hH₀_int : ∀ x ∈ I, Integrable (H₀ x) volume := fun x hx ↦
    integrable_rotated_greens_of_core hα hcore_orig hq hF ht (mem_puncturedReal_iff.mp (hI_sub hx))
  have hH₁_int : ∀ x ∈ I, Integrable (H₁ x) volume := fun x hx ↦ by
    rcases spatial_deriv_bound_on_compact hα hcore_orig hq hF ht isCompact_singleton
      (singleton_subset_iff.mpr (hI_sub hx)) with ⟨g₁, _, hg₁_int, _, _, _, hb₁, _⟩
    have hae_m : AEStronglyMeasurable (H₁ x) volume := by
      refine (hH₁_meas x hx).aestronglyMeasurable.congr ?_
      filter_upwards [ae_ne_zero] with y hy0
      exact Set.indicator_of_mem (mem_puncturedReal_iff.mpr hy0) _
    refine hg₁_int.mono' hae_m ?_
    filter_upwards [ae_ne_zero] with y hy0
    simpa [H₁, deriv_mul_const_complex] using hb₁ x (mem_singleton x) y hy0
  have hH₀_ac : ∀ y ≠ 0, IsLocallyACOn I (fun s ↦ H₀ s y) := fun y hy0 ↦
    isLocallyACOn_mul_const
      (hI_ac _ ((memAC12_def T _).mp (hpde _ (mul_exp_I_mem_doubleSector hα hy0)).1 |>.2 t ht).1) _
  have hH₁_ac : ∀ y ≠ 0, IsLocallyACOn I (fun s ↦ H₁ s y) := fun y hy0 ↦
    isLocallyACOn_mul_const
      (hI_ac _ ((memAC12_def T _).mp (hpde _ (mul_exp_I_mem_doubleSector hα hy0)).1 |>.2 t ht).2) _
  have hdom_pair : ∀ x₀ ∈ I, ∀ x₁ ∈ I,
      (∃ w g : ℝ → ℝ, Integrable w (volume.restrict (uIoc x₀ x₁)) ∧ (∀ s, 0 ≤ w s) ∧
        Integrable g volume ∧ (∀ y, 0 ≤ g y) ∧
        ∀ᵐ s ∂volume.restrict (uIoc x₀ x₁), ∀ y ≠ 0, ‖deriv (fun u ↦ H₀ u y) s‖ ≤ w s * g y) ∧
      (∃ w g : ℝ → ℝ, Integrable w (volume.restrict (uIoc x₀ x₁)) ∧ (∀ s, 0 ≤ w s) ∧
        Integrable g volume ∧ (∀ y, 0 ≤ g y) ∧
        ∀ᵐ s ∂volume.restrict (uIoc x₀ x₁), ∀ y ≠ 0, ‖deriv (fun u ↦ H₁ u y) s‖ ≤ w s * g y) :=
    fun x₀ hx₀ x₁ hx₁ ↦ by
      have hK_sub : uIcc x₀ x₁ ⊆ puncturedReal := (hI_conn.uIcc_subset hx₀ hx₁).trans hI_sub
      rcases spatial_deriv_bound_on_compact hα hcore_orig hq hF ht isCompact_uIcc hK_sub with
        ⟨g₁, g₂, hg₁_i, hg₁_nn, hg₂_i, hg₂_nn, hb₁, hb₂⟩
      have hw : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (uIoc x₀ x₁)) :=
        intervalIntegrable_iff.mp intervalIntegrable_const
      refine ⟨⟨_, g₁, hw, fun _ ↦ zero_le_one, hg₁_i, hg₁_nn, ?_⟩,
        ⟨_, g₂, hw, fun _ ↦ zero_le_one, hg₂_i, hg₂_nn, ?_⟩⟩
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs y hy0
        simpa only [one_mul] using hb₁ s (uIoc_subset_uIcc hs) y hy0
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs y hy0
        simpa only [one_mul] using hb₂ s (uIoc_subset_uIcc hs) y hy0
  rcases isLocallyACOn_integral_of_dominated_deriv hI_open hI_conn hI_ne cα hH₀_int hH₀_ac
    hH₀_meas (fun x₀ hx₀ x₁ hx₁ ↦ (hdom_pair x₀ hx₀ x₁ hx₁).1) with ⟨hac₀, hsub₀, _, _⟩
  rcases isLocallyACOn_integral_of_dominated_deriv hI_open hI_conn hI_ne cα hH₁_int hH₁_ac
    hH₁_meas (fun x₀ hx₀ x₁ hx₁ ↦ (hdom_pair x₀ hx₀ x₁ hx₁).2) with ⟨hac₁, _, hae₁, _⟩
  let Ψ₁ : ℝ → ℂ := fun x ↦ cα * ∫ y : ℝ, H₁ x y
  have hΨ_eq : Set.EqOn (fun x ↦ cα * ∫ y : ℝ, H₀ x y) (waveFunction G F t) I := fun x hx ↦
    (waveFunction_eq_rotated_integral hα hcore_orig hq hF ht
      (mem_puncturedReal_iff.mp (hI_sub hx))).symm
  have hac_Ψ : IsLocallyACOn I (waveFunction G F t) := isLocallyACOn_congr hac₀ hΨ_eq
  have hΨ₁_cont : ContinuousOn Ψ₁ I := isLocallyACOn_continuousOn hI_open hac₁
  have hhd_Ψ : ∀ x ∈ I, HasDerivAt (waveFunction G F t) (Ψ₁ x) x := fun x hx ↦ by
    have hmeas : StronglyMeasurableAtFilter Ψ₁ (𝓝 x) volume :=
      ⟨I, hI_open.mem_nhds hx, hΨ₁_cont.aestronglyMeasurable hI_open.measurableSet⟩
    have hftc := ((intervalIntegral.integral_hasStrictDerivAt_right IntervalIntegrable.refl hmeas
      (isLocallyACOn_continuousAt hI_open hac₁ hx)).hasDerivAt).const_add (waveFunction G F t x)
    refine hftc.congr_of_eventuallyEq ?_
    filter_upwards [hI_open.mem_nhds hx] with u hu
    have hdiff := hsub₀ x hx u hu
    have heq₀ : cα * ∫ y : ℝ, H₀ x y = waveFunction G F t x := hΨ_eq hx
    have heq₁ : cα * ∫ y : ℝ, H₀ u y = waveFunction G F t u := hΨ_eq hu
    change (cα * ∫ y : ℝ, H₀ u y) - (cα * ∫ y : ℝ, H₀ x y) =
      ∫ s in x..u, cα * ∫ y : ℝ, deriv (fun v ↦ H₀ v y) s at hdiff
    rw [heq₀, heq₁] at hdiff
    have heq_int : (∫ s in x..u, cα * ∫ y : ℝ, deriv (fun v ↦ H₀ v y) s) = ∫ s in x..u, Ψ₁ s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [Ψ₁, H₀, H₁]; simp_rw [deriv_mul_const_complex]
    rw [heq_int] at hdiff
    exact eq_add_of_sub_eq' hdiff
  have hdΨ_eq : Set.EqOn Ψ₁ (deriv (waveFunction G F t)) I := fun x hx ↦ ((hhd_Ψ x hx).deriv).symm
  refine ⟨hac_Ψ, hhd_Ψ, isLocallyACOn_congr hac₁ hdΨ_eq, ?_⟩
  filter_upwards [hae₁] with x hx_hd hxI
  have hev : deriv (waveFunction G F t) =ᶠ[𝓝 x] Ψ₁ := by
    filter_upwards [hI_open.mem_nhds hxI] with u hu; exact (hdΨ_eq hu).symm
  rw [((hx_hd hxI).congr_of_eventuallyEq hev).deriv]
  dsimp only [H₁]; simp_rw [deriv_mul_const_complex]

/-- Contour-rotated integral formula (`main.tex:484`, `Eq_Psix_Fresnel`) for the spatial
derivative `∂_x Ψ(t, x)` at every `t ∈ (0, T)` and `x ≠ 0`. -/
theorem deriv_x_waveFunction_eq_rotated_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) :
    deriv (waveFunction G F t) x =
      Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
        deriv (fun s ↦ Gext t s ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) x *
          F ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact ((spatial_ac_and_deriv_of_core hα hcore hq hF ht isOpen_Iio ordConnected_Iio
      ⟨-1, by norm_num⟩ (fun _ (hu : _ < 0) ↦ mem_puncturedReal_iff.mpr hu.ne)
      (fun g hg ↦ ((isLocallyACPunctured_def g).mp hg).1)).2.1 x hlt).deriv
  · exact ((spatial_ac_and_deriv_of_core hα hcore hq hF ht isOpen_Ioi ordConnected_Ioi
      ⟨1, zero_lt_one⟩ (fun _ (hu : 0 < _) ↦ mem_puncturedReal_iff.mpr hu.ne')
      (fun g hg ↦ ((isLocallyACPunctured_def g).mp hg).2)).2.1 x hgt).deriv

private lemma time_ac_and_deriv_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {x : ℝ} (hx : x ≠ 0) :
    IsLocallyACOn (timeInterval T) (fun t ↦ waveFunction G F t x) ∧
      ∀ᵐ t : ℝ, t ∈ timeInterval T → deriv (fun s ↦ waveFunction G F s x) t =
        Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
          deriv (fun s ↦ Gext s x (rotRayC α y)) t * F (rotRayC α y) := by
  have hcore_orig := hcore
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨hT, _, hhol, hpde, _⟩
  have hF_cont : Continuous F :=
    ((isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF)).1.continuous
  set cα : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let Ht : ℝ → ℝ → ℂ := fun t y ↦ Gext t x (rotRayC α y) * F (rotRayC α y)
  have hHt_int : ∀ t ∈ timeInterval T, Integrable (Ht t) volume := fun t ht ↦
    integrable_rotated_greens_of_core hα hcore_orig hq hF ht hx
  have hHt_ac : ∀ y ≠ 0, IsLocallyACOn (timeInterval T) (fun t ↦ Ht t y) := fun y hy0 ↦
    isLocallyACOn_mul_const
      ((memAC12_def T _).mp (hpde _ (mul_exp_I_mem_doubleSector hα hy0)).1 |>.1 x hx) _
  have hHt_meas : ∀ t ∈ timeInterval T, Measurable (puncturedReal.indicator (Ht t)) := fun t ht ↦
    measurable_piecewise_punctured_of_continuousOn
      (((hhol t ht x hx).1.comp (by fun_prop) fun y hy ↦
        mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hy)).mul
        (hF_cont.comp (by fun_prop)).continuousOn)
  rcases isLocallyACOn_integral_of_dominated_deriv (isOpen_timeInterval T)
    (ordConnected_timeInterval T) (timeInterval_nonempty hT) cα hHt_int hHt_ac hHt_meas
    (fun t₀ ht₀ t₁ ht₁ ↦ time_deriv_bound_on_compact hα hcore_orig hq hF hx ht₀ ht₁) with
    ⟨hac_t, _, hae_t, _⟩
  have heq : Set.EqOn (fun t ↦ cα * ∫ y : ℝ, Ht t y) (fun t ↦ waveFunction G F t x)
      (timeInterval T) := fun t ht ↦
    (waveFunction_eq_rotated_integral hα hcore_orig hq hF ht hx).symm
  refine ⟨isLocallyACOn_congr hac_t heq, ?_⟩
  filter_upwards [hae_t] with t ht_hd htT
  have hev : (fun s ↦ waveFunction G F s x) =ᶠ[𝓝 t] fun s ↦ cα * ∫ y : ℝ, Ht s y := by
    filter_upwards [(isOpen_timeInterval T).mem_nhds htT] with s hs; exact (heq hs).symm
  rw [((ht_hd htT).congr_of_eventuallyEq hev).deriv]
  dsimp only [Ht]; simp_rw [deriv_mul_const_complex]

/-- Step 2 regularity (`main.tex:482-491`): under `SatisfiesGreensCoreOn (doubleSector α)`,
`waveFunction G F` belongs to `AC_{1,2}((0, T) × (ℝ \ {0}))`. -/
theorem memAC12_waveFunction_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q) :
    MemAC12 T (waveFunction G F) := by
  rw [memAC12_def]
  refine ⟨fun x hx ↦ (time_ac_and_deriv_of_core hα hcore hq hF hx).1, fun t ht ↦ ?_⟩
  have hneg := spatial_ac_and_deriv_of_core hα hcore hq hF ht isOpen_Iio ordConnected_Iio
    ⟨-1, by norm_num⟩ (fun _ (hu : _ < 0) ↦ mem_puncturedReal_iff.mpr hu.ne)
    (fun g hg ↦ ((isLocallyACPunctured_def g).mp hg).1)
  have hpos := spatial_ac_and_deriv_of_core hα hcore hq hF ht isOpen_Ioi ordConnected_Ioi
    ⟨1, zero_lt_one⟩ (fun _ (hu : 0 < _) ↦ mem_puncturedReal_iff.mpr hu.ne')
    (fun g hg ↦ ((isLocallyACPunctured_def g).mp hg).2)
  exact ⟨(isLocallyACPunctured_def _).mpr ⟨hneg.1, hpos.1⟩,
    (isLocallyACPunctured_def _).mpr ⟨hneg.2.2.1, hpos.2.2.1⟩⟩

private lemma eq_zero_on_puncturedReal_of_rat {g : ℝ → ℂ} (hg : ContinuousOn g puncturedReal)
    (hrat : ∀ r : ℚ, r ≠ 0 → g r = 0) {y : ℝ} (hy : y ≠ 0) : g y = 0 := by
  have hlim : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 (g y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.continuousAt_iff.mp
      (hg.continuousAt (isOpen_puncturedReal.mem_nhds (mem_puncturedReal_iff.mpr hy))) ε hε with
      ⟨δ, hδ, hb⟩
    refine ⟨0, fun _ _ ↦ ?_⟩
    set r₀ : ℝ := min δ (|y| / 2)
    have hr₀ : 0 < r₀ := lt_min hδ (half_pos (abs_pos.mpr hy))
    rcases exists_rat_btwn (lt_add_of_pos_right y hr₀) with ⟨q, hq_lo, hq_hi⟩
    have hqd : |(q : ℝ) - y| < r₀ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hq0 : q ≠ 0 := fun h0 ↦ by
      rw [h0, Rat.cast_zero, zero_sub, abs_neg] at hqd
      linarith [(min_le_right δ (|y| / 2) : r₀ ≤ |y| / 2)]
    have hdist : dist (g (q : ℝ)) (g y) < ε := hb (hqd.trans_le (min_le_left _ _))
    rw [hrat q hq0] at hdist
    exact hdist
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Step 2 Schrödinger equation (`main.tex:487-492`): under
`SatisfiesGreensCoreOn (doubleSector α)`, `waveFunction G F` satisfies `i ∂_t Ψ = -∂_xx Ψ + V Ψ`
almost everywhere on `(0, T) × (ℝ \ {0})`. -/
theorem ae_schrodinger_waveFunction_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ∈ timeInterval T → p.2 ≠ 0 →
      Complex.I * deriv (fun s ↦ waveFunction G F s p.2) p.1 =
        -deriv (deriv (waveFunction G F p.1)) p.2 + V p.1 p.2 * waveFunction G F p.1 p.2 := by
  classical
  have hcore_orig := hcore
  have hmac_Ψ := memAC12_waveFunction_of_core hα hcore_orig hq hF
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, hhol, hpde, _⟩
  have hF_cont : Continuous F :=
    ((isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF)).1.continuous
  let D : Set (ℝ × ℝ) := timeInterval T ×ˢ puncturedReal
  have hD_meas : MeasurableSet D :=
    (isOpen_timeInterval T).measurableSet.prod isOpen_puncturedReal.measurableSet
  set cα : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let H₀ : ℝ → ℝ → ℝ → ℂ := fun t x y ↦ Gext t x (rotRayC α y) * F (rotRayC α y)
  let H₁ : ℝ → ℝ → ℝ → ℂ := fun t x y ↦
    deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y)
  let W₂ : Set (ℝ × ℝ) := puncturedReal ×ˢ puncturedReal
  have hW₂_meas : MeasurableSet W₂ :=
    isOpen_puncturedReal.measurableSet.prod isOpen_puncturedReal.measurableSet
  have hH₀_W₂_meas : ∀ t ∈ timeInterval T,
      Measurable (W₂.indicator (fun q : ℝ × ℝ ↦ H₀ t q.1 q.2)) := fun t ht ↦ by
    rw [indicator_puncturedReal_prod_eq_add]
    have hm_part : ∀ (I : Set ℝ) (hIo : IsOpen I) (hIs : I ⊆ puncturedReal),
        (∀ g : ℝ → ℂ, IsLocallyACPunctured g → IsLocallyACOn I g) →
        Measurable ((I ×ˢ puncturedReal).indicator (fun q : ℝ × ℝ ↦ H₀ t q.1 q.2)) :=
      fun I hIo hIs hIac ↦ measurable_caratheodory_open hIo isOpen_puncturedReal.measurableSet
        (fun y hy ↦ isLocallyACOn_continuousOn hIo (isLocallyACOn_mul_const
          (hIac _ ((memAC12_def T _).mp (hpde _ (mul_exp_I_mem_doubleSector hα
            (mem_puncturedReal_iff.mp hy))).1 |>.2 t ht).1) _))
        (fun x hx ↦ measurable_piecewise_punctured_of_continuousOn
          (((hhol t ht x (mem_puncturedReal_iff.mp (hIs hx))).1.comp (by fun_prop) fun y hy ↦
            mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hy)).mul
            (hF_cont.comp (by fun_prop)).continuousOn))
    exact (hm_part (Iio 0) isOpen_Iio (fun _ (hu : _ < 0) ↦ mem_puncturedReal_iff.mpr hu.ne)
        (fun g hg ↦ ((isLocallyACPunctured_def g).mp hg).1)).add
      (hm_part (Ioi 0) isOpen_Ioi (fun _ (hu : 0 < _) ↦ mem_puncturedReal_iff.mpr hu.ne')
        (fun g hg ↦ ((isLocallyACPunctured_def g).mp hg).2))
  have hf_t_assoc : AEStronglyMeasurable
      ((timeInterval T ×ˢ W₂).indicator
        (fun q : ℝ × (ℝ × ℝ) ↦ deriv (fun s ↦ H₀ s q.2.1 q.2.2) q.1))
      (volume.prod (volume.prod volume)) :=
    aestronglyMeasurable_deriv_caratheodory (volume.prod volume) (isOpen_timeInterval T) hW₂_meas
      (fun q hq ↦ isLocallyACOn_continuousOn (isOpen_timeInterval T) (isLocallyACOn_mul_const
        ((memAC12_def T _).mp (hpde _ (mul_exp_I_mem_doubleSector hα
          (mem_puncturedReal_iff.mp hq.2))).1 |>.1 q.1 (mem_puncturedReal_iff.mp hq.1)) _))
      hH₀_W₂_meas
      (fun q hq ↦ isLocallyACOn_ae_differentiableAt (isOpen_timeInterval T)
        (ordConnected_timeInterval T) (isLocallyACOn_mul_const
          ((memAC12_def T _).mp (hpde _ (mul_exp_I_mem_doubleSector hα
            (mem_puncturedReal_iff.mp hq.2))).1 |>.1 q.1 (mem_puncturedReal_iff.mp hq.1)) _))
  let ft₃ : (ℝ × ℝ) × ℝ → ℂ :=
    ((D ×ˢ puncturedReal).indicator
      (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun s ↦ H₀ s q.1.2 q.2) q.1.1))
  have hft₃_meas : AEStronglyMeasurable ft₃ ((volume.prod volume).prod volume) := by
    refine (hf_t_assoc.comp_measurePreserving
      (measurePreserving_prodAssoc volume volume volume)).congr
      (Filter.Eventually.of_forall fun ⟨⟨t, x⟩, y⟩ ↦ ?_)
    dsimp only [ft₃, Function.comp_def, MeasurableEquiv.prodAssoc]
    by_cases ht : t ∈ timeInterval T <;> by_cases hx : x ∈ puncturedReal <;>
      by_cases hy : y ∈ puncturedReal <;>
      simp [Set.indicator, D, W₂, ht, hx, hy]
  have hH₁_ty_meas : ∀ x : ℝ, x ≠ 0 →
      Measurable (D.indicator (fun q : ℝ × ℝ ↦ H₁ q.1 x q.2)) := fun x hx ↦ by
    have hm1 := measurable_indicator_deriv_x_greensExt_ty hα hcore_orig hx
    have hmF : Measurable (fun q : ℝ × ℝ ↦ F (rotRayC α q.2)) :=
      (hF_cont.comp (by fun_prop)).measurable
    have heq : D.indicator (fun q : ℝ × ℝ ↦ H₁ q.1 x q.2) = fun q ↦
        D.indicator (fun r : ℝ × ℝ ↦ deriv (fun s ↦ Gext r.1 s (rotRayC α r.2)) x) q *
          F (rotRayC α q.2) := by
      ext q; by_cases hq : q ∈ D <;> simp [H₁, Set.indicator, hq]
    rw [heq]; exact hm1.mul hmF
  have hf_xx_perm : AEStronglyMeasurable
      ((puncturedReal ×ˢ D).indicator (fun q : ℝ × (ℝ × ℝ) ↦ deriv (fun u ↦ H₁ q.2.1 u q.2.2) q.1))
      (volume.prod (volume.prod volume)) := by
    rw [indicator_puncturedReal_prod_eq_add]
    have hm_Iio := aestronglyMeasurable_deriv_caratheodory (volume.prod volume) isOpen_Iio hD_meas
      (fun q hq ↦ isLocallyACOn_continuousOn isOpen_Iio (isLocallyACOn_mul_const
        ((isLocallyACPunctured_def _).mp ((memAC12_def T _).mp (hpde _
          (mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hq.2))).1 |>.2 q.1 hq.1).2).1 _))
      (fun x (hx : x < 0) ↦ hH₁_ty_meas x hx.ne)
      (fun q hq ↦ isLocallyACOn_ae_differentiableAt isOpen_Iio ordConnected_Iio
        (isLocallyACOn_mul_const ((isLocallyACPunctured_def _).mp ((memAC12_def T _).mp (hpde _
          (mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hq.2))).1 |>.2 q.1 hq.1).2).1 _))
    have hm_Ioi := aestronglyMeasurable_deriv_caratheodory (volume.prod volume) isOpen_Ioi hD_meas
      (fun q hq ↦ isLocallyACOn_continuousOn isOpen_Ioi (isLocallyACOn_mul_const
        ((isLocallyACPunctured_def _).mp ((memAC12_def T _).mp (hpde _
          (mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hq.2))).1 |>.2 q.1 hq.1).2).2 _))
      (fun x (hx : 0 < x) ↦ hH₁_ty_meas x hx.ne')
      (fun q hq ↦ isLocallyACOn_ae_differentiableAt isOpen_Ioi ordConnected_Ioi
        (isLocallyACOn_mul_const ((isLocallyACPunctured_def _).mp ((memAC12_def T _).mp (hpde _
          (mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hq.2))).1 |>.2 q.1 hq.1).2).2 _))
    exact hm_Iio.add hm_Ioi
  let φ_perm : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id
  have hφ_mp : MeasurePreserving φ_perm
      ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
    (measurePreserving_prodAssoc volume volume volume).comp
      ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod (MeasurePreserving.id _))
  let fxx₃ : (ℝ × ℝ) × ℝ → ℂ :=
    (D ×ˢ puncturedReal).indicator (fun q : (ℝ × ℝ) × ℝ ↦ deriv (fun u ↦ H₁ q.1.1 u q.2) q.1.2)
  have hfxx₃_meas : AEStronglyMeasurable fxx₃ ((volume.prod volume).prod volume) := by
    refine (hf_xx_perm.comp_measurePreserving hφ_mp).congr
      (Filter.Eventually.of_forall fun ⟨⟨t, x⟩, y⟩ ↦ ?_)
    dsimp only [fxx₃, φ_perm, Function.comp_def, Prod.map, Prod.swap, MeasurableEquiv.prodAssoc]
    by_cases ht : t ∈ timeInterval T <;> by_cases hx : x ∈ puncturedReal <;>
      by_cases hy : y ∈ puncturedReal <;>
      simp [Set.indicator, D, ht, hx, hy]
  rcases aestronglyMeasurable_ac12_pde_terms hmac_Ψ with ⟨hlhsB_m, hlhsA_m⟩
  let rhsB : ℝ × ℝ → ℂ := fun p ↦ cα * ∫ y : ℝ, ft₃ (p, y)
  let rhsA : ℝ × ℝ → ℂ := fun p ↦ cα * ∫ y : ℝ, fxx₃ (p, y)
  have hrhsB_m : AEStronglyMeasurable rhsB (volume.prod volume) :=
    (hft₃_meas.integral_prod_right').const_mul cα
  have hrhsA_m : AEStronglyMeasurable rhsA (volume.prod volume) :=
    (hfxx₃_meas.integral_prod_right').const_mul cα
  have hB_ae : D.indicator (fun p : ℝ × ℝ ↦ deriv (fun s ↦ waveFunction G F s p.2) p.1)
      =ᵐ[volume.prod volume] rhsB := by
    refine ae_eq_prod_of_ae_fst hlhsB_m hrhsB_m (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x = 0
    · subst hx
      refine Filter.Eventually.of_forall fun t ↦ ?_
      have h0 : ∀ y : ℝ, ft₃ ((t, 0), y) = 0 := fun y ↦ by simp [ft₃, D]
      simp [D, rhsB, h0]
    · filter_upwards [(time_ac_and_deriv_of_core hα hcore_orig hq hF hx).2] with t ht_eq
      by_cases ht : t ∈ timeInterval T
      · have hpD : (t, x) ∈ D := ⟨ht, mem_puncturedReal_iff.mpr hx⟩
        rw [Set.indicator_of_mem hpD, ht_eq ht]
        dsimp only [rhsB]; congr 1
        refine integral_congr_ae ?_
        filter_upwards [ae_ne_zero] with y hy0
        have hm : ((t, x), y) ∈ D ×ˢ puncturedReal := ⟨hpD, mem_puncturedReal_iff.mpr hy0⟩
        dsimp only [ft₃]
        rw [Set.indicator_of_mem hm]
        simp [H₀, deriv_mul_const_complex]
      · have hpD : (t, x) ∉ D := fun h ↦ ht h.1
        have h0 : ∀ y : ℝ, ft₃ ((t, x), y) = 0 := fun y ↦ by simp [ft₃, D, ht]
        simp [Set.indicator_of_notMem hpD, rhsB, h0]
  have hA_ae : D.indicator (fun p : ℝ × ℝ ↦ deriv (deriv (waveFunction G F p.1)) p.2)
      =ᵐ[volume.prod volume] rhsA := by
    refine ae_eq_prod_of_ae_snd hlhsA_m hrhsA_m (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ timeInterval T
    · have hneg := (spatial_ac_and_deriv_of_core hα hcore_orig hq hF ht isOpen_Iio ordConnected_Iio
        ⟨-1, by norm_num⟩ (fun _ (hu : _ < 0) ↦ mem_puncturedReal_iff.mpr hu.ne)
        (fun g hg ↦ ((isLocallyACPunctured_def g).mp hg).1)).2.2.2
      have hpos := (spatial_ac_and_deriv_of_core hα hcore_orig hq hF ht isOpen_Ioi ordConnected_Ioi
        ⟨1, zero_lt_one⟩ (fun _ (hu : 0 < _) ↦ mem_puncturedReal_iff.mpr hu.ne')
        (fun g hg ↦ ((isLocallyACPunctured_def g).mp hg).2)).2.2.2
      filter_upwards [hneg, hpos, ae_ne_zero] with x hxn hxp hx0
      have hpD : (t, x) ∈ D := ⟨ht, mem_puncturedReal_iff.mpr hx0⟩
      have hd_eq : deriv (deriv (waveFunction G F t)) x =
          cα * ∫ y : ℝ, deriv (deriv (fun s ↦ Gext t s (rotRayC α y))) x * F (rotRayC α y) := by
        rcases lt_or_gt_of_ne hx0 with hlt | hgt
        · exact hxn hlt
        · exact hxp hgt
      rw [Set.indicator_of_mem hpD, hd_eq]
      dsimp only [rhsA]; congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero] with y hy0
      have hm : ((t, x), y) ∈ D ×ˢ puncturedReal := ⟨hpD, mem_puncturedReal_iff.mpr hy0⟩
      dsimp only [fxx₃]
      rw [Set.indicator_of_mem hm]
      simp [H₁, deriv_mul_const_complex]
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hpD : (t, x) ∉ D := fun h ↦ ht h.1
      have h0 : ∀ y : ℝ, fxx₃ ((t, x), y) = 0 := fun y ↦ by simp [fxx₃, D, ht]
      simp [Set.indicator_of_notMem hpD, rhsA, h0]
  rcases countable_iff_exists_surjective.mp (inferInstance : Countable ℚ) with ⟨q_enum, hq_surj⟩
  let r_seq : ℕ → ℝ := fun k ↦ if q_enum k = 0 then 1 else (q_enum k : ℝ)
  have hr_ne : ∀ k, r_seq k ≠ 0 := fun k ↦ by
    dsimp [r_seq]; split_ifs with h0
    · exact one_ne_zero
    · exact Rat.cast_ne_zero.mpr h0
  let z_seq : ℕ → ℂ := fun k ↦ rotRayC α (r_seq k)
  have hz_seq : ∀ k, z_seq k ∈ doubleSector α := fun k ↦ mul_exp_I_mem_doubleSector hα (hr_ne k)
  let den : ℕ → ℝ × ℝ → ℂ := fun k ↦ D.indicator (fun p ↦ Gext p.1 p.2 (z_seq k))
  let num : ℕ → ℝ × ℝ → ℂ := fun k ↦
    D.indicator (fun p ↦ Complex.I * deriv (fun s ↦ Gext s p.2 (z_seq k)) p.1 +
      deriv (deriv (fun s ↦ Gext p.1 s (z_seq k))) p.2)
  have hden_meas : ∀ k, Measurable (den k) := fun k ↦
    measurable_caratheodory_open (isOpen_timeInterval T) isOpen_puncturedReal.measurableSet
      (fun x hx ↦ isLocallyACOn_continuousOn (isOpen_timeInterval T)
        ((memAC12_def T _).mp (hpde _ (hz_seq k)).1 |>.1 x (mem_puncturedReal_iff.mp hx)))
      (fun t ht ↦ measurable_piecewise_punctured_of_continuousOn
        (fun x hx ↦ (hasDerivAt_of_isLocallyACPunctured_deriv
          (((memAC12_def T _).mp (hpde _ (hz_seq k)).1 |>.2 t ht).1)
          (((memAC12_def T _).mp (hpde _ (hz_seq k)).1 |>.2 t ht).2)
          (mem_puncturedReal_iff.mp hx)).2.1.continuousWithinAt))
  have hnum_meas : ∀ k, AEStronglyMeasurable (num k) (volume.prod volume) := fun k ↦ by
    rcases aestronglyMeasurable_ac12_pde_terms (hpde _ (hz_seq k)).1 with ⟨hm1, hm2⟩
    have heq : num k = fun p ↦
        Complex.I * D.indicator (fun q : ℝ × ℝ ↦ deriv (fun s ↦ Gext s q.2 (z_seq k)) q.1) p +
          D.indicator (fun q : ℝ × ℝ ↦ deriv (deriv (fun s ↦ Gext q.1 s (z_seq k))) q.2) p := by
      ext p; by_cases hp : p ∈ D <;> simp [num, Set.indicator, hp]
    rw [heq]; exact (hm1.const_mul Complex.I).add hm2
  let S_idx : ℕ → Set (ℝ × ℝ) := fun k ↦
    {p | den k p ≠ 0} \ ⋃ j ∈ Finset.range k, {p | den j p ≠ 0}
  have hS_meas : ∀ k, MeasurableSet (S_idx k) := fun k ↦
    ((hden_meas k) (measurableSet_singleton 0).compl).diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ (hden_meas j) (measurableSet_singleton 0).compl)
  let V_surr : ℝ × ℝ → ℂ := fun p ↦
    if h : ∃ k, den k p ≠ 0 then num (Nat.find h) p / den (Nat.find h) p else 0
  have hV_surr_meas : AEStronglyMeasurable V_surr (volume.prod volume) := by
    let V_approx : ℕ → ℝ × ℝ → ℂ := fun N p ↦
      ∑ k ∈ Finset.range N, (S_idx k).indicator (fun q ↦ num k q / den k q) p
    have hVa_meas : ∀ N, AEStronglyMeasurable (V_approx N) (volume.prod volume) := fun N ↦ by
      have : V_approx N = fun p ↦ ∑ k ∈ Finset.range N,
          (S_idx k).indicator (fun q ↦ num k q * (den k q)⁻¹) p := by
        ext p; simp [V_approx, div_eq_mul_inv]
      rw [this]
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        ((hnum_meas k).mul (hden_meas k).inv.aestronglyMeasurable).indicator (hS_meas k)
    refine aestronglyMeasurable_of_tendsto_ae atTop hVa_meas
      (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hex : ∃ k, den k p ≠ 0
    · set k₀ := Nat.find hex
      have hk₀_mem : p ∈ S_idx k₀ := ⟨Nat.find_spec hex, by
        simp only [mem_iUnion, Finset.mem_range, not_exists]
        exact fun j hj ↦ Nat.find_min hex hj⟩
      have hk_disj : ∀ k, k ≠ k₀ → p ∉ S_idx k := fun k hne hm ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Nat.find_min hex hlt hm.1
        · exact hm.2 (mem_iUnion₂.mpr ⟨k₀, Finset.mem_range.mpr hgt, Nat.find_spec hex⟩)
      have hval : V_surr p = num k₀ p / den k₀ p := by simp [V_surr, hex, k₀]
      rw [hval]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k₀] with N hN
      dsimp only [V_approx]
      rw [Finset.sum_eq_single k₀
        (fun k _ hne ↦ Set.indicator_of_notMem (hk_disj k hne) _)
        (fun hnot ↦ (hnot (Finset.mem_range.mpr hN)).elim),
        Set.indicator_of_mem hk₀_mem]
    · have h0_val : V_surr p = 0 := by simp [V_surr, hex]
      simp only [not_exists, Decidable.not_not] at hex
      have h0_app : ∀ N, V_approx N p = 0 := fun N ↦
        Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun hm : p ∈ S_idx k ↦ hm.1 (hex k)) _
      simp [h0_val, h0_app]
  have hV_surr_eq : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p ∈ D → ∀ y ≠ 0,
      V_surr p * Gext p.1 p.2 (rotRayC α y) = V p.1 p.2 * Gext p.1 p.2 (rotRayC α y) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hpde (z_seq k) (hz_seq k)).2] with
      ⟨t, x⟩ hpde_all ⟨ht, hx_mem⟩ y hy0
    have hx : x ≠ 0 := mem_puncturedReal_iff.mp hx_mem
    have hpD : (t, x) ∈ D := ⟨ht, hx_mem⟩
    have hrel : ∀ k, num k (t, x) = V t x * den k (t, x) := fun k ↦ by
      have hp_k := hpde_all k ht hx
      dsimp only [num, den]
      rw [Set.indicator_of_mem hpD, Set.indicator_of_mem hpD]
      linear_combination hp_k
    by_cases hex : ∃ k, den k (t, x) ≠ 0
    · set k₀ := Nat.find hex
      have hk₀_ne : den k₀ (t, x) ≠ 0 := Nat.find_spec hex
      have hVs : V_surr (t, x) = V t x := by
        dsimp only [V_surr]
        simp only [hex, ↓reduceDIte]
        change num k₀ (t, x) / den k₀ (t, x) = V t x
        rw [hrel k₀, mul_div_cancel_right₀ _ hk₀_ne]
      rw [hVs]
    · have hVs : V_surr (t, x) = 0 := by simp [V_surr, hex]
      simp only [not_exists, Decidable.not_not] at hex
      have hG0 : Gext t x (rotRayC α y) = 0 := by
        refine eq_zero_on_puncturedReal_of_rat
          ((hhol t ht x hx).1.comp (by fun_prop) fun u hu ↦
            mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hu))
          (fun q hq0 ↦ ?_) hy0
        rcases hq_surj q with ⟨k, hk⟩
        have hr_eq : r_seq k = (q : ℝ) := by simp [r_seq, hk, hq0]
        have hd_k := hex k
        dsimp only [den] at hd_k
        rw [Set.indicator_of_mem hpD] at hd_k
        exact hr_eq ▸ hd_k
      simp [hVs, hG0]
  have hH₀_assoc_meas : Measurable
      ((timeInterval T ×ˢ W₂).indicator (fun r : ℝ × (ℝ × ℝ) ↦ H₀ r.1 r.2.1 r.2.2)) :=
    measurable_caratheodory_open (isOpen_timeInterval T) hW₂_meas
      (fun q hq ↦ isLocallyACOn_continuousOn (isOpen_timeInterval T) (isLocallyACOn_mul_const
        ((memAC12_def T _).mp (hpde _ (mul_exp_I_mem_doubleSector hα
          (mem_puncturedReal_iff.mp hq.2))).1 |>.1 q.1 (mem_puncturedReal_iff.mp hq.1)) _))
      hH₀_W₂_meas
  let hH₀_3 : (ℝ × ℝ) × ℝ → ℂ :=
    (D ×ˢ puncturedReal).indicator (fun q : (ℝ × ℝ) × ℝ ↦ H₀ q.1.1 q.1.2 q.2)
  have hhH₀_3_meas : AEStronglyMeasurable hH₀_3 ((volume.prod volume).prod volume) := by
    refine (hH₀_assoc_meas.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_prodAssoc volume volume volume)).congr
      (Filter.Eventually.of_forall fun ⟨⟨t, x⟩, y⟩ ↦ ?_)
    dsimp only [hH₀_3, Function.comp_def, MeasurableEquiv.prodAssoc]
    by_cases ht : t ∈ timeInterval T <;> by_cases hx : x ∈ puncturedReal <;>
      by_cases hy : y ∈ puncturedReal <;>
      simp [Set.indicator, D, W₂, ht, hx, hy]
  let L₃ : (ℝ × ℝ) × ℝ → ℂ := fun q ↦ Complex.I * ft₃ q + fxx₃ q
  let R₃ : (ℝ × ℝ) × ℝ → ℂ := fun q ↦ V_surr q.1 * hH₀_3 q
  have hL₃_meas : AEStronglyMeasurable L₃ ((volume.prod volume).prod volume) :=
    (hft₃_meas.const_mul Complex.I).add hfxx₃_meas
  have hR₃_meas : AEStronglyMeasurable R₃ ((volume.prod volume).prod volume) :=
    hV_surr_meas.comp_fst.mul hhH₀_3_meas
  have hLR_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), ∀ᵐ y : ℝ ∂volume, L₃ (p, y) = R₃ (p, y) := by
    refine Measure.ae_ae_of_ae_prod (ae_eq_prod_of_ae_fst hL₃_meas hR₃_meas
      (Filter.Eventually.of_forall fun y ↦ ?_))
    by_cases hy0 : y = 0
    · subst hy0
      refine Filter.Eventually.of_forall fun ⟨t, x⟩ ↦ ?_
      simp [L₃, R₃, ft₃, fxx₃, hH₀_3, Set.indicator]
    · filter_upwards [(hpde _ (mul_exp_I_mem_doubleSector hα hy0)).2, hV_surr_eq] with
        ⟨t, x⟩ hpde_y hVs
      by_cases hpD : (t, x) ∈ D
      · rcases hpD with ⟨ht, hx_mem⟩
        have hx : x ≠ 0 := mem_puncturedReal_iff.mp hx_mem
        have hm : ((t, x), y) ∈ D ×ˢ puncturedReal :=
          ⟨⟨ht, hx_mem⟩, mem_puncturedReal_iff.mpr hy0⟩
        have hft_val : ft₃ ((t, x), y) =
            deriv (fun s ↦ Gext s x (rotRayC α y)) t * F (rotRayC α y) := by
          dsimp only [ft₃]; rw [Set.indicator_of_mem hm]; simp [H₀, deriv_mul_const_complex]
        have hfxx_val : fxx₃ ((t, x), y) =
            deriv (deriv (fun s ↦ Gext t s (rotRayC α y))) x * F (rotRayC α y) := by
          dsimp only [fxx₃]; rw [Set.indicator_of_mem hm]; simp [H₁, deriv_mul_const_complex]
        have hhH₀_val : hH₀_3 ((t, x), y) = Gext t x (rotRayC α y) * F (rotRayC α y) := by
          dsimp only [hH₀_3]; rw [Set.indicator_of_mem hm]
        have hVs' : V_surr (t, x) * Gext t x (rotRayC α y) = V t x * Gext t x (rotRayC α y) :=
          hVs ⟨ht, hx_mem⟩ y hy0
        dsimp only [L₃, R₃]
        rw [hft_val, hfxx_val, hhH₀_val, ← mul_assoc (V_surr (t, x)), hVs']
        linear_combination F (rotRayC α y) * hpde_y ht hx
      · have hnot : ((t, x), y) ∉ D ×ˢ puncturedReal := fun h ↦ hpD h.1
        have hft_0 : ft₃ ((t, x), y) = 0 := Set.indicator_of_notMem hnot _
        have hfxx_0 : fxx₃ ((t, x), y) = 0 := Set.indicator_of_notMem hnot _
        have hhH₀_0 : hH₀_3 ((t, x), y) = 0 := Set.indicator_of_notMem hnot _
        simp [L₃, R₃, hft_0, hfxx_0, hhH₀_0]
  filter_upwards [hB_ae, hA_ae, hV_surr_eq, hfxx₃_meas.prodMk_left, hLR_ae] with
    ⟨t, x⟩ hB hA hVs hfxx_y hLR ht hx
  have hpD : (t, x) ∈ D := ⟨ht, mem_puncturedReal_iff.mpr hx⟩
  rw [Set.indicator_of_mem hpD] at hB hA
  have hfxx_int : Integrable (fun y : ℝ ↦ fxx₃ ((t, x), y)) volume := by
    rcases spatial_deriv_bound_on_compact hα hcore_orig hq hF ht isCompact_singleton
      (singleton_subset_iff.mpr (mem_puncturedReal_iff.mpr hx)) with
      ⟨_, g₂, _, _, hg₂_int, _, _, hb₂⟩
    refine hg₂_int.mono' hfxx_y ?_
    filter_upwards [ae_ne_zero] with y hy0
    have hm : ((t, x), y) ∈ D ×ˢ puncturedReal := ⟨hpD, mem_puncturedReal_iff.mpr hy0⟩
    have hfxx_val : fxx₃ ((t, x), y) =
        deriv (fun s ↦ deriv (fun u ↦ Gext t u (rotRayC α y)) s * F (rotRayC α y)) x := by
      dsimp only [fxx₃]; rw [Set.indicator_of_mem hm]
    rw [hfxx_val]
    exact hb₂ x (mem_singleton x) y hy0
  have hH₀_int : Integrable (H₀ t x) volume :=
    integrable_rotated_greens_of_core hα hcore_orig hq hF ht hx
  have hint_eq : (∫ y : ℝ, Complex.I * ft₃ ((t, x), y)) =
      -(∫ y : ℝ, fxx₃ ((t, x), y)) + V t x * ∫ y : ℝ, H₀ t x y := by
    have hae_y : (fun y : ℝ ↦ Complex.I * ft₃ ((t, x), y)) =ᵐ[volume]
        fun y : ℝ ↦ -fxx₃ ((t, x), y) + V t x * H₀ t x y := by
      filter_upwards [hLR, ae_ne_zero] with y hy_eq hy0
      have hm : ((t, x), y) ∈ D ×ˢ puncturedReal := ⟨hpD, mem_puncturedReal_iff.mpr hy0⟩
      have hhH₀_val : hH₀_3 ((t, x), y) = H₀ t x y := by
        dsimp only [hH₀_3]; rw [Set.indicator_of_mem hm]
      dsimp only [L₃, R₃] at hy_eq
      rw [hhH₀_val] at hy_eq
      have hVs_y : V_surr (t, x) * H₀ t x y = V t x * H₀ t x y := by
        dsimp only [H₀]; rw [← mul_assoc, hVs hpD y hy0, mul_assoc]
      rw [hVs_y] at hy_eq
      linear_combination hy_eq
    have hadd := integral_add hfxx_int.neg (hH₀_int.const_mul (V t x))
    have hneg_eq : (∫ y : ℝ, (-fun y ↦ fxx₃ ((t, x), y)) y) = -(∫ y : ℝ, fxx₃ ((t, x), y)) :=
      integral_neg (fun y ↦ fxx₃ ((t, x), y))
    have hmul_eq : (∫ y : ℝ, V t x * H₀ t x y) = V t x * ∫ y : ℝ, H₀ t x y :=
      integral_const_mul (V t x) (H₀ t x)
    exact (integral_congr_ae hae_y).trans (hadd.trans (by rw [hneg_eq, hmul_eq]))
  rw [hB, hA, waveFunction_eq_rotated_integral hα hcore_orig hq hF ht hx]
  dsimp only [rhsB, rhsA]
  have hcm₂ : (∫ y : ℝ, Complex.I * ft₃ ((t, x), y)) = Complex.I * ∫ y : ℝ, ft₃ ((t, x), y) :=
    integral_const_mul Complex.I (fun y ↦ ft₃ ((t, x), y))
  have hlhs : Complex.I * (cα * ∫ y : ℝ, ft₃ ((t, x), y)) =
      cα * ∫ y : ℝ, Complex.I * ft₃ ((t, x), y) := by
    rw [hcm₂, mul_left_comm]
  change Complex.I * (cα * ∫ y : ℝ, ft₃ ((t, x), y)) =
    -(cα * ∫ y : ℝ, fxx₃ ((t, x), y)) +
      V t x * (cα * ∫ y : ℝ, Gext t x (rotRayC α y) * F (rotRayC α y))
  rw [hlhs, hint_eq]
  dsimp only [H₀]; ring

end Papers.arxiv_2203_10055
