module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cardone, Alex Dytso, Cynthia Rush,
   "Entropic CLT for Order Statistics", arXiv:2205.04621 (v1), https://arxiv.org/abs/2205.04621.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.Probability.Distributions.DirichletEntropy
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2205_04621.Defs
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2205_04621.LogDensityTerm
import Papers.arxiv_2205_04621.MomentBounds
import Papers.arxiv_2205_04621.QuantileCalculus
import Papers.arxiv_2205_04621.QuantileError
import Papers.arxiv_2205_04621.UniformEntropy
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Exact KL Decomposition and Theorem 1: Entropic CLT for Order Statistics

This module formalizes the differential-entropy and KL-divergence decomposition (`eq:IntStep`)
and the main Entropic Central Limit Theorem (`thm:EntroVers`) for order statistics from
`arXiv:2205.04621v1` (*Entropic CLT for Order Statistics* by Martina Cardone, Alex Dytso, and
Cynthia Rush). All proofs use only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.04621».betaMeasure_map_quantile_eq_withDensity` and
  `Papers.«arxiv-2205.04621».memLp_id_two_betaMeasure_map_quantile`: Lebesgue density and
  square-integrability of the order-statistic law.
- `Papers.«arxiv-2205.04621».integrable_log_density_quantile_betaMeasure` and
  `Papers.«arxiv-2205.04621».diffEntropy_betaMeasure_map_quantile_eq`: unconditional
  log-density integrability and exact differential entropy `h(X_{(k)})`.
- `Papers.«arxiv-2205.04621».klDiv_betaMeasure_quantile_eq_klGap_sum`,
  `Papers.«arxiv-2205.04621».klDiv_orderStatistic_eq_klGap_sum`, and
  `Papers.«arxiv-2205.04621».klDiv_iIndepFun_orderStatistic_eq_klGap_sum`: exact KL decomposition
  `D(X_{(k)} || G_{n,p}) = K₁ + K₂ + K₃` (`eq:IntStep`, `ISIT_2021_Extended_v4.tex:283-296`).
- `Papers.«arxiv-2205.04621».klDiv_orderStatistic_toReal_isBigO_of_bounded_offset` (plus floor,
  rational, `Measure.pi`, and `iIndepFun` variants): Theorem 1 (`thm:EntroVers`,
  `ISIT_2021_Extended_v4.tex:201-215`), `D(X_{(k)} || G_{n,p}) = O(1 / √n)`.

## Source correspondence

Corresponds to `ISIT_2021_Extended_v4.tex` (`arXiv:2205.04621v1`),
Section 2 (`thm:EntroVers`, `eq:IntStep`, lines 201-311).

## Source formalization notes

None in the main decomposition and `O(1 / √n)` Entropic CLT statement.
-/

public section

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2205_04621

/-! ### 1. Pushforward Density, `MemLp id 2`, and Unconditional Log-Density Integrability -/

private lemma betaPDFReal_of_notMem {α β u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) :
    betaPDFReal α β u = 0 := by rw [betaPDFReal]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu

private lemma betaPDFReal_le_inv_beta {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : ℝ) :
    betaPDFReal α β u ≤ 1 / beta α β := by
  have hbp : 0 ≤ 1 / beta α β := one_div_nonneg.mpr (beta_pos (by linarith) (by linarith)).le
  by_cases hu : 0 < u ∧ u < 1
  · rw [betaPDFReal, ite_eq_left hu, mul_assoc]
    have h1 := Real.rpow_le_one hu.1.le hu.2.le (by linarith : 0 ≤ α - 1)
    have h2 := Real.rpow_le_one (sub_nonneg.mpr hu.2.le) (by linarith) (by linarith : 0 ≤ β - 1)
    have h12 := mul_le_mul h1 h2 (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _) zero_le_one
    exact (mul_le_mul_of_nonneg_left h12 hbp).trans_eq (by ring)
  · rw [betaPDFReal_of_notMem hu]; exact hbp

private lemma ae_betaMeasure_of_ae_restrict_Ioo {α β : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), P u) : ∀ᵐ u ∂betaMeasure α β, P u := by
  rw [ae_iff] at hP ⊢
  obtain ⟨s, hs_sub, hs_meas, hs_null⟩ := exists_measurable_superset_of_null hP
  have hβ_ac : betaMeasure α β ≪ volume :=
    betaMeasure_eq_withDensity_ofReal α β ▸ withDensity_absolutelyContinuous _ _
  have h1 := hβ_ac (by rwa [Measure.restrict_apply hs_meas] at hs_null :
    volume (s ∩ Ioo (0 : ℝ) 1) = 0)
  have h2 : betaMeasure α β (Ioo (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp (ae_mem_Ioo_betaMeasure α β)
  exact measure_mono_null (fun u hu ↦
    if hu0 : u ∈ Ioo (0 : ℝ) 1 then Or.inl ⟨hs_sub hu, hu0⟩ else Or.inr hu0)
    (measure_union_null h1 h2)

private lemma exists_nonneg_measurable_density {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∃ fPos : ℝ → ℝ, Measurable fPos ∧ (∀ x, 0 ≤ fPos x) ∧ f =ᵐ[volume] fPos ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (fPos x)) := by
  let fPos : ℝ → ℝ := fun x ↦ max (hf_meas.mk f x) 0
  have hf_ae : f =ᵐ[volume] fPos := hf_meas.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [fPos]; rw [hx]; exact (max_eq_left (hx ▸ hf_nn x)).symm
  exact ⟨fPos, hf_meas.stronglyMeasurable_mk.measurable.max measurable_const,
    fun _ ↦ le_max_right _ _, hf_ae,
    hμ.trans (withDensity_congr_ae (hf_ae.mono fun x hx ↦ by dsimp only; rw [hx]))⟩

private lemma ae_pos_density_betaMeasure {μ : Measure ℝ} {f : ℝ → ℝ} {α β : ℝ}
    (hprob : IsProbabilityMeasure μ) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEStronglyMeasurable f volume) :
    ∀ᵐ u ∂betaMeasure α β, 0 < f (μ.quantile u) := by
  obtain ⟨fPos, hfPos_meas, hfPos_nn, hf_ae, _⟩ :=
    exists_nonneg_measurable_density hf_nn hf_meas hμ
  have hμ_ac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
  have hμ_Z : μ {x : ℝ | fPos x = 0} = 0 := by
    have hs0 : MeasurableSet {x : ℝ | fPos x = 0} := hfPos_meas (measurableSet_singleton 0)
    rw [hμ, withDensity_apply _ hs0, lintegral_congr_ae (by
      filter_upwards [ae_restrict_of_ae hf_ae, ae_restrict_mem hs0] with x hx hmem
      change fPos x = 0 at hmem; rw [hx, hmem, ENNReal.ofReal_zero]), lintegral_zero]
  have hμ_pos : ∀ᵐ x ∂μ, 0 < f x := by
    filter_upwards [hμ_ac.ae_eq hf_ae, show ∀ᵐ x ∂μ, fPos x ≠ 0 by rw [ae_iff]; simpa using hμ_Z]
      with x hfx hne
    rw [hfx]; exact lt_of_le_of_ne (hfPos_nn x) hne.symm
  exact ae_betaMeasure_of_ae_restrict_Ioo
    ((μ.measurePreserving_quantile).quasiMeasurePreserving.ae hμ_pos)

/-- Explicit Lebesgue density of `(betaMeasure α β).map μ.quantile` when `μ` has density `f ≥ 0`
with respect to Lebesgue measure. -/
theorem betaMeasure_map_quantile_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (betaMeasure α β).map μ.quantile =
      volume.withDensity (fun x ↦ ENNReal.ofReal (betaPDFReal α β (cdf μ x) * f x)) := by
  have _ : NullSingletonClass μ := nullSingletonClass_of_withDensity hf_nn μ hμ
  obtain ⟨fPos, hfPos_meas, _, hf_ae, hμ_pos⟩ :=
    exists_nonneg_measurable_density hf_nn hf_meas hμ
  have h_eq_fPos : (betaMeasure α β).map μ.quantile =
      volume.withDensity (fun x ↦ ENNReal.ofReal (betaPDFReal α β (cdf μ x) * fPos x)) := by
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    have hm_b : Measurable (fun x ↦ betaPDFReal α β (cdf μ x)) :=
      (measurable_betaPDFReal α β).comp (monotone_cdf μ).measurable
    have hm_g : Measurable (fun x ↦ ENNReal.ofReal (betaPDFReal α β (cdf μ x)) * g x) :=
      hm_b.ennreal_ofReal.mul hg
    have hm_dens : Measurable (fun x ↦ ENNReal.ofReal (betaPDFReal α β (cdf μ x) * fPos x)) :=
      (hm_b.mul hfPos_meas).ennreal_ofReal
    calc ∫⁻ x, g x ∂((betaMeasure α β).map μ.quantile)
        = ∫⁻ u, ENNReal.ofReal (betaPDFReal α β u) * g (μ.quantile u) ∂volume := by
          rw [lintegral_map hg μ.measurable_quantile, betaMeasure_eq_withDensity_ofReal]
          exact lintegral_withDensity_eq_lintegral_mul₀
            (measurable_betaPDFReal α β).ennreal_ofReal.aemeasurable
            (hg.comp μ.measurable_quantile).aemeasurable
      _ = ∫⁻ u in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (betaPDFReal α β (cdf μ (μ.quantile u))) * g (μ.quantile u) ∂volume := by
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu : u ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem hu, Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2]
          · rw [indicator_of_notMem hu, betaPDFReal_of_notMem hu, ENNReal.ofReal_zero, zero_mul]
      _ = ∫⁻ x, ENNReal.ofReal (betaPDFReal α β (cdf μ x)) * g x ∂μ :=
          (μ.measurePreserving_quantile).lintegral_comp hm_g
      _ = ∫⁻ x, g x ∂volume.withDensity
            (fun x ↦ ENNReal.ofReal (betaPDFReal α β (cdf μ x) * fPos x)) := by
          nth_rw 1 [hμ_pos]
          rw [lintegral_withDensity_eq_lintegral_mul₀ hfPos_meas.ennreal_ofReal.aemeasurable
              hm_g.aemeasurable,
            lintegral_withDensity_eq_lintegral_mul₀ hm_dens.aemeasurable hg.aemeasurable]
          refine lintegral_congr fun x ↦ ?_
          dsimp only [Pi.mul_apply]
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (fPos x)),
            ← ENNReal.ofReal_mul (betaPDFReal_nonneg hα hβ _)]
  exact h_eq_fPos.trans (withDensity_congr_ae (hf_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx]))

/-- Square-integrability `MemLp id 2` of the `k`-th order-statistic law (`1 ≤ k ≤ n`) when
`∫ |x| ^ r dμ < ∞` with `2 / r < k` and `2 / r - 1 < n - k`. -/
theorem memLp_id_two_betaMeasure_map_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    (hk_gt : 2 / r < (k : ℝ)) (hnk_gt : 2 / r - 1 < (n : ℝ) - (k : ℝ)) :
    MemLp id 2 ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile) := by
  have hint_sq_u : Integrable (fun u : ℝ ↦ (μ.quantile u) ^ 2)
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) :=
    (integrable_abs_quantile_rpow_betaMeasure (by norm_num : (0 : ℝ) < 2) hr hint
      hk hkn hk_gt hnk_gt).congr (ae_of_all _ fun u ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
  exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    ((integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      μ.measurable_quantile.aemeasurable).mpr hint_sq_u)

private lemma neg_mul_log_le_exp_neg_one {t : ℝ} (ht : 0 ≤ t) :
    -(t * Real.log t) ≤ Real.exp (-1) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [(Real.exp_pos (-1)).le]
  · have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (t * Real.exp 1)⁻¹)
    rw [Real.log_inv, Real.log_mul ht_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
    have h2 := mul_le_mul_of_nonneg_left (by linarith : -Real.log t ≤ (t * Real.exp 1)⁻¹) ht_pos.le
    rwa [mul_neg, mul_comm t (Real.exp 1), mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ ht_pos.ne', one_mul, ← Real.exp_neg] at h2

private lemma log_density_and_diffEntropy_of_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    (hk_gt : 2 / r < (k : ℝ)) (hnk_gt : 2 / r - 1 < (n : ℝ) - (k : ℝ))
    (hupper : ∃ u_bd : ℝ → ℝ, Integrable u_bd volume ∧ (∀ x, 0 ≤ u_bd x) ∧
      ∀ᵐ x ∂volume, (betaPDFReal (k : ℝ) ((n + 1 - k : ℕ) : ℝ) (cdf μ x) * f x) *
        Real.log (betaPDFReal (k : ℝ) ((n + 1 - k : ℕ) : ℝ) (cdf μ x) * f x) ≤ u_bd x) :
    Integrable (fun u ↦ Real.log (f (μ.quantile u)))
        (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) ∧
      diffEntropy ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile) =
        ((betaDiffEntropy (k : ℝ) ((n + 1 - k : ℕ) : ℝ) -
          ∫ u, Real.log (f (μ.quantile u))
            ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) : ℝ) : EReal) := by
  set α : ℝ := (k : ℝ); set β : ℝ := ((n + 1 - k : ℕ) : ℝ)
  have ⟨hα, hβ⟩ : 0 < α ∧ 0 < β := ⟨Nat.cast_pos.mpr hk, Nat.cast_pos.mpr (by omega)⟩
  have _ : NullSingletonClass μ := nullSingletonClass_of_withDensity hf_nn μ hμ
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  set P : Measure ℝ := (betaMeasure α β).map μ.quantile
  obtain ⟨u_bd, hu_int, hu_nn, hu_bd⟩ := hupper
  obtain ⟨fPos, hfPos_meas, hfPos_nn, hf_ae, hμ_pos⟩ :=
    exists_nonneg_measurable_density hf_nn hf_meas hμ
  let ρ : ℝ → ℝ := fun x ↦ betaPDFReal α β (cdf μ x) * fPos x
  have hρ_meas : Measurable ρ :=
    ((measurable_betaPDFReal α β).comp (monotone_cdf μ).measurable).mul hfPos_meas
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ mul_nonneg (betaPDFReal_nonneg hα hβ _) (hfPos_nn x)
  have hP_eq : P = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
    (betaMeasure_map_quantile_eq_withDensity hf_nn hf_meas hμ hα hβ).trans
      (withDensity_congr_ae (hf_ae.mono fun x hx ↦ by dsimp only [ρ]; rw [hx]))
  have hP_ac : P ≪ volume := hP_eq ▸ withDensity_absolutelyContinuous _ _
  have hrn : (fun x ↦ (P.rnDeriv volume x).toReal) =ᵐ[volume] ρ := by
    filter_upwards [hP_eq ▸ Measure.rnDeriv_withDensity volume hρ_meas.ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (hρ_nn x)]
  have hρ_int : Integrable ρ volume :=
    integrable_of_eq_withDensity hP_eq hρ_meas.aemeasurable (ae_of_all _ hρ_nn)
  have hρ_sq_int : Integrable (fun x ↦ ρ x * x ^ 2) volume := by
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) P :=
      (memLp_id_two_betaMeasure_map_quantile hk hkn hr hint hk_gt hnk_gt).integrable_sq
    rw [hP_eq, integrable_withDensity_ofReal_iff hρ_meas.aemeasurable (ae_of_all _ hρ_nn)] at hsq
    simpa only [smul_eq_mul] using hsq
  let g : ℝ → ℝ := gaussianPDFReal 0 1
  have hg_pos : ∀ x, 0 < g x := fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero
  have hlog_g : ∀ x, -Real.log (g x) = 2⁻¹ * Real.log (2 * Real.pi) + x ^ 2 / 2 := fun x ↦ by
    rw [show g x = (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
        Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) from rfl,
      Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp]
    simp only [NNReal.coe_one, mul_one, sub_zero]; ring
  let v_bd : ℝ → ℝ := fun x ↦
    g x * Real.exp (-1) + ρ x * (2⁻¹ * Real.log (2 * Real.pi) + x ^ 2 / 2)
  have hv_nn : ∀ x, 0 ≤ v_bd x := fun x ↦ by
    have := (hg_pos x).le; have := hρ_nn x
    have := Real.log_nonneg (by linarith [Real.two_le_pi] : 1 ≤ 2 * Real.pi); positivity
  have hv_int : Integrable v_bd volume :=
    ((integrable_gaussianPDFReal 0 1).mul_const (Real.exp (-1))).add
      (((hρ_int.mul_const (2⁻¹ * Real.log (2 * Real.pi))).add (hρ_sq_int.mul_const (2⁻¹ : ℝ))).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring))
  have hv_bd : ∀ x, -(ρ x * Real.log (ρ x)) ≤ v_bd x := fun x ↦ by
    rcases (hρ_nn x).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, neg_zero]; exact hv_nn x
    · have hkey := neg_mul_log_le_exp_neg_one (div_pos hpos (hg_pos x)).le
      have hid : -(ρ x * Real.log (ρ x)) =
          g x * (-((ρ x / g x) * Real.log (ρ x / g x))) + ρ x * (-Real.log (g x)) := by
        rw [Real.log_div hpos.ne' (hg_pos x).ne']; field_simp [(hg_pos x).ne']; ring
      rw [hid, hlog_g x]
      exact add_le_add (mul_le_mul_of_nonneg_left hkey (hg_pos x).le) le_rfl
  have hρ_log_int : Integrable (fun x ↦ ρ x * Real.log (ρ x)) volume := by
    refine (hu_int.add hv_int).mono'
      (hρ_meas.mul (Real.measurable_log.comp hρ_meas)).aestronglyMeasurable ?_
    filter_upwards [hu_bd, hf_ae] with x hux hfx
    have hρx : ρ x = betaPDFReal α β (cdf μ x) * f x := by dsimp only [ρ]; rw [hfx]
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
    exact ⟨by linarith [hv_bd x, hu_nn x], by linarith [hρx ▸ hux, hv_nn x]⟩
  have hsplit : ∀ x, ρ x * Real.log (ρ x) =
      ρ x * Real.log (betaPDFReal α β (cdf μ x)) + ρ x * Real.log (fPos x) := fun x ↦ by
    dsimp only [ρ]
    by_cases ha : betaPDFReal α β (cdf μ x) = 0
    · simp [ha]
    · by_cases hb : fPos x = 0 <;> [simp [hb]; (rw [Real.log_mul ha hb]; ring)]
  let φ : ℝ → ℝ := fun u ↦ betaPDFReal α β u * Real.log (betaPDFReal α β u)
  have hφ_meas : Measurable φ :=
    (measurable_betaPDFReal α β).mul (Real.measurable_log.comp (measurable_betaPDFReal α β))
  have hφ_cdf_int_μ : Integrable (fun x ↦ φ (cdf μ x)) μ := by
    nth_rw 2 [← (μ.measurePreserving_quantile).map_eq]
    refine (integrable_map_measure
      (hφ_meas.comp (monotone_cdf μ).measurable).aestronglyMeasurable
      μ.measurable_quantile.aemeasurable).mpr
      ((integrable_betaPDFReal_mul_log hα hβ).integrableOn.congr_fun
        (fun u hu ↦ by
          dsimp only [Function.comp_apply]; rw [Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2])
        measurableSet_Ioo)
  have hφ_cdf_eq_int : ∫ x, φ (cdf μ x) ∂μ = -betaDiffEntropy α β := by
    have hm_map : AEStronglyMeasurable (fun x ↦ φ (cdf μ x))
        ((volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile) := by
      rw [(μ.measurePreserving_quantile).map_eq]
      exact (hφ_meas.comp (monotone_cdf μ).measurable).aestronglyMeasurable
    calc ∫ x, φ (cdf μ x) ∂μ
        = ∫ x, φ (cdf μ x) ∂((volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile) := by
          nth_rw 1 [← (μ.measurePreserving_quantile).map_eq]
      _ = ∫ u in Ioo (0 : ℝ) 1, φ (cdf μ (μ.quantile u)) :=
          integral_map μ.measurable_quantile.aemeasurable hm_map
      _ = ∫ u in Ioo (0 : ℝ) 1, φ u := setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2]
      _ = ∫ u, φ u := by
          rw [← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          by_cases hu : u ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem hu]
          · rw [indicator_of_notMem hu]; dsimp only [φ]; rw [betaPDFReal_of_notMem hu, zero_mul]
      _ = -betaDiffEntropy α β := by rw [← neg_integral_betaPDFReal_mul_log hα hβ, neg_neg]
  have h_rho_beta_int : Integrable (fun x ↦ ρ x * Real.log (betaPDFReal α β (cdf μ x))) volume :=
    ((integrable_withDensity_ofReal_iff hfPos_meas.aemeasurable (ae_of_all _ hfPos_nn)).mp
      (by convert hφ_cdf_int_μ using 1; exact hμ_pos.symm)).congr
      (ae_of_all _ fun x ↦ by dsimp only [ρ, φ, smul_eq_mul]; ring)
  have h_rho_beta_eq :
      ∫ x, ρ x * Real.log (betaPDFReal α β (cdf μ x)) ∂volume = -betaDiffEntropy α β := by
    rw [show (fun x ↦ ρ x * Real.log (betaPDFReal α β (cdf μ x))) = fun x ↦ fPos x • φ (cdf μ x)
        from funext fun x ↦ by dsimp only [ρ, φ, smul_eq_mul]; ring,
      ← integral_withDensity_ofReal hfPos_meas.aemeasurable (ae_of_all _ hfPos_nn), ← hμ_pos,
      hφ_cdf_eq_int]
  have h_rho_fPos_int : Integrable (fun x ↦ ρ x * Real.log (fPos x)) volume :=
    (hρ_log_int.sub h_rho_beta_int).congr
      (ae_of_all _ fun x ↦ by rw [Pi.sub_apply]; linarith [hsplit x])
  have h_fPos_int_P : Integrable (fun x ↦ Real.log (fPos x)) P := by
    rw [hP_eq, integrable_withDensity_ofReal_iff hρ_meas.aemeasurable (ae_of_all _ hρ_nn)]
    simpa only [smul_eq_mul] using h_rho_fPos_int
  have hf_ae_P : (fun x ↦ Real.log (f x)) =ᵐ[P] (fun x ↦ Real.log (fPos x)) :=
    (hP_ac.ae_eq hf_ae).mono fun x hx ↦ by dsimp only; rw [hx]
  have h_f_int_P : Integrable (fun x ↦ Real.log (f x)) P := h_fPos_int_P.congr hf_ae_P.symm
  refine ⟨(integrable_map_measure h_f_int_P.aestronglyMeasurable
    μ.measurable_quantile.aemeasurable).mp h_f_int_P, ?_⟩
  have hrn_ae : (fun x ↦ (P.rnDeriv volume x).toReal * Real.log (P.rnDeriv volume x).toReal)
      =ᵐ[volume] fun x ↦ ρ x * Real.log (ρ x) :=
    hrn.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hrn_eq : ∫ x, (P.rnDeriv volume x).toReal * Real.log (P.rnDeriv volume x).toReal ∂volume =
      -betaDiffEntropy α β + ∫ u, Real.log (f (μ.quantile u)) ∂betaMeasure α β := by
    rw [integral_congr_ae hrn_ae, integral_congr_ae (ae_of_all _ hsplit),
      integral_add h_rho_beta_int h_rho_fPos_int, h_rho_beta_eq]
    congr 1
    rw [show ∫ x, ρ x * Real.log (fPos x) ∂volume = ∫ x, Real.log (fPos x) ∂P by
        rw [hP_eq, integral_withDensity_ofReal hρ_meas.aemeasurable (ae_of_all _ hρ_nn)]
        simp only [smul_eq_mul],
      integral_congr_ae hf_ae_P.symm,
      integral_map μ.measurable_quantile.aemeasurable h_f_int_P.aestronglyMeasurable]
  rw [diffEntropy_def, relDiffEntropy_of_integrable hP_ac (hρ_log_int.congr hrn_ae.symm), hrn_eq]
  congr 1; ring

private lemma log_density_and_diffEntropy_aux {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {m : ℝ≥0∞} (hm : 2 ≤ m) (hfm : MemLp f m volume)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ)
    (hk_gt : 2 / r < (k : ℝ)) (hnk_gt : 2 / r - 1 < (n : ℝ) - (k : ℝ)) :
    Integrable (fun u ↦ Real.log (f (μ.quantile u)))
        (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) ∧
      diffEntropy ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile) =
        ((betaDiffEntropy (k : ℝ) ((n + 1 - k : ℕ) : ℝ) -
          ∫ u, Real.log (f (μ.quantile u))
            ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) : ℝ) : EReal) := by
  set α : ℝ := (k : ℝ); set β : ℝ := ((n + 1 - k : ℕ) : ℝ)
  have hα_ge1 : 1 ≤ α := Nat.one_le_cast.mpr hk
  have hβ_ge1 : 1 ≤ β := Nat.one_le_cast.mpr (by omega)
  have ⟨hα, hβ⟩ : 0 < α ∧ 0 < β := ⟨by linarith, by linarith⟩
  obtain ⟨fPos, hfPos_meas, hfPos_nn, hf_ae, hμ_pos⟩ :=
    exists_nonneg_measurable_density hf_nn hfm.aestronglyMeasurable hμ
  have hfPos_int : Integrable fPos volume :=
    integrable_of_eq_withDensity hμ_pos hfPos_meas.aemeasurable (ae_of_all _ hfPos_nn)
  have hfPos_sq_int : Integrable (fun x ↦ fPos x ^ 2) volume :=
    (memLp_two_of_memLp_ge_two hm hfPos_int (hfm.ae_eq hf_ae)).integrable_sq
  set B : ℝ := 1 / beta α β
  have hB_pos : 0 < B := one_div_pos.mpr (beta_pos hα hβ)
  let u_bd : ℝ → ℝ := fun x ↦ B * max (Real.log B) 0 * fPos x + B * fPos x ^ 2
  have hu_nn : ∀ x, 0 ≤ u_bd x := fun x ↦ by have := hfPos_nn x; positivity
  have hu_int : Integrable u_bd volume := (hfPos_int.const_mul _).add (hfPos_sq_int.const_mul _)
  refine log_density_and_diffEntropy_of_upper hf_nn hfm.aestronglyMeasurable hμ hk hkn hr hint
    hk_gt hnk_gt ⟨u_bd, hu_int, hu_nn, ?_⟩
  filter_upwards [hf_ae] with x hx
  set ρx : ℝ := betaPDFReal α β (cdf μ x) * f x
  have hρx_eq : ρx = betaPDFReal α β (cdf μ x) * fPos x := by dsimp only [ρx]; rw [hx]
  have hρx_nn : 0 ≤ ρx := mul_nonneg (betaPDFReal_nonneg hα hβ _) (hf_nn x)
  rcases le_or_gt ρx 1 with hρ1 | hρ1
  · rcases hρx_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact hu_nn x
    · exact (mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hρ1)).trans (hu_nn x)
  · have hρ_le : ρx ≤ B * fPos x :=
      hρx_eq ▸ mul_le_mul_of_nonneg_right (betaPDFReal_le_inv_beta hα_ge1 hβ_ge1 _) (hfPos_nn x)
    have hBf_pos : 0 < B * fPos x := by linarith
    have hf_pos : 0 < fPos x := (mul_pos_iff_of_pos_left hB_pos).mp hBf_pos
    have hlog_Bf : Real.log (B * fPos x) ≤ max (Real.log B) 0 + fPos x := by
      rw [Real.log_mul hB_pos.ne' hf_pos.ne']
      linarith [le_max_left (Real.log B) 0, Real.log_le_sub_one_of_pos hf_pos]
    exact (mul_le_mul hρ_le (Real.log_le_log (by linarith) hρ_le) (Real.log_nonneg hρ1.le)
      hBf_pos.le).trans ((mul_le_mul_of_nonneg_left hlog_Bf hBf_pos.le).trans_eq
        (by dsimp only [u_bd]; ring))

/-- Unconditional integrability of `u ↦ Real.log (f (μ.quantile u))` under
`betaMeasure k (n + 1 - k)` when `f ∈ L^1 ∩ L^m` (`2 ≤ m ≤ ∞`) and `∫ |x|^r dμ < ∞` with
`2 / r < k` and `2 / r - 1 < n - k`. -/
theorem integrable_log_density_quantile_betaMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {m : ℝ≥0∞} (hm : 2 ≤ m)
    (hfm : MemLp f m volume) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ))
    (hnk_gt : 2 / r - 1 < (n : ℝ) - (k : ℝ)) :
    Integrable (fun u ↦ Real.log (f (μ.quantile u)))
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) :=
  (log_density_and_diffEntropy_aux hf_nn hμ hm hfm hk hkn hr hint hk_gt hnk_gt).1

/-- Exact differential entropy identity for the `k`-th order statistic (`1 ≤ k ≤ n`):
`diffEntropy X_{(k)} = betaDiffEntropy k (n + 1 - k) - ∫ log (f (μ.quantile u)) dBeta(k, n+1-k)`.
-/
theorem diffEntropy_betaMeasure_map_quantile_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {m : ℝ≥0∞} (hm : 2 ≤ m)
    (hfm : MemLp f m volume) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ))
    (hnk_gt : 2 / r - 1 < (n : ℝ) - (k : ℝ)) :
    diffEntropy ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile) =
      ((betaDiffEntropy (k : ℝ) ((n + 1 - k : ℕ) : ℝ) -
        ∫ u, Real.log (f (μ.quantile u))
          ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) : ℝ) : EReal) :=
  (log_density_and_diffEntropy_aux hf_nn hμ hm hfm hk hkn hr hint hk_gt hnk_gt).2

/-! ### 2. Exact KL Decomposition (`eq:IntStep`, L283-296) -/

/-- Exact KL decomposition (`eq:IntStep`) in `EReal` under a general nonnegative integrable upper
bound `u_bd` on the positive part of `ρ * log ρ` (covering densities outside `L²`, such as
`eq:Den1`). -/
theorem klDiv_betaMeasure_quantile_eq_klGap_sum_of_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f volume)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ))
    (hnk_gt : 2 / r - 1 < (n : ℝ) - (k : ℝ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf_ne : f (μ.quantile p) ≠ 0)
    (hupper : ∃ u_bd : ℝ → ℝ, Integrable u_bd volume ∧ (∀ x, 0 ≤ u_bd x) ∧
      ∀ᵐ x ∂volume, (betaPDFReal (k : ℝ) ((n + 1 - k : ℕ) : ℝ) (cdf μ x) * f x) *
        Real.log (betaPDFReal (k : ℝ) ((n + 1 - k : ℕ) : ℝ) (cdf μ x) * f x) ≤ u_bd x) :
    (klDiv ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile)
        (gaussianApprox f μ n p) : EReal) =
      ((klGapK1 n k p + klGapK2 μ f n k p + klGapK3 μ f n k p : ℝ) : EReal) := by
  set α : ℝ := (k : ℝ); set β : ℝ := ((n + 1 - k : ℕ) : ℝ)
  let _ : IsProbabilityMeasure (betaMeasure α β) :=
    isProbabilityMeasureBeta (by positivity) (Nat.cast_pos.mpr (by omega))
  set P : Measure ℝ := (betaMeasure α β).map μ.quantile
  have _ : IsProbabilityMeasure P := inferInstance
  have hP_l2 : MemLp id 2 P := memLp_id_two_betaMeasure_map_quantile hk hkn hr hint hk_gt hnk_gt
  have hv_pos : 0 < gaussianApproxVar f μ n p :=
    gaussianApproxVar_pos (hk.trans hkn) hp0 hp1 hf_ne
  have hkl := klDiv_gaussianReal_eq_neg_diffEntropy_add hP_l2 (gaussianApproxMean μ p)
    (Real.toNNReal_pos.mpr hv_pos).ne'
  rw [← gaussianApprox_def f μ n p] at hkl
  obtain ⟨hlog_int, hdiff⟩ :=
    log_density_and_diffEntropy_of_upper hf_nn hf_meas hμ hk hkn hr hint hk_gt hnk_gt hupper
  have hfp_pos : 0 < f (μ.quantile p) := lt_of_le_of_ne (hf_nn _) hf_ne.symm
  have hmse : ∫ x, (x - μ.quantile p) ^ 2 ∂P =
      ∫ u, (μ.quantile u - μ.quantile p) ^ 2 ∂betaMeasure α β :=
    integral_map μ.measurable_quantile.aemeasurable (by fun_prop)
  have hk3_eq : ∫ u, Real.log (f (μ.quantile u)) ∂betaMeasure α β - Real.log (f (μ.quantile p)) =
      klGapK3 μ f n k p := by
    rw [← (by simp : ∫ _ : ℝ, Real.log (f (μ.quantile p)) ∂betaMeasure α β =
      Real.log (f (μ.quantile p))), ← integral_sub hlog_int (integrable_const _), klGapK3_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_density_betaMeasure ‹_› hf_nn hμ hf_meas] with u hfu
    exact (Real.log_div hfu.ne' hfp_pos.ne').symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlog_V : 2⁻¹ * Real.log (2 * Real.pi * gaussianApproxVar f μ n p) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ)) - 1 / 2 -
        Real.log (f (μ.quantile p)) := by
    have hA_pos : 0 < 2 * Real.pi * p * (1 - p) / (n : ℝ) := by positivity
    have hE_pos : 0 < 2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ) := by positivity
    rw [gaussianApproxVar_def,
      show 2 * Real.pi * (p * (1 - p) / ((n : ℝ) * f (μ.quantile p) ^ 2)) =
        (2 * Real.pi * p * (1 - p) / (n : ℝ)) / f (μ.quantile p) ^ 2 by ring,
      Real.log_div hA_pos.ne' (pow_ne_zero 2 hfp_pos.ne'), Real.log_pow,
      show 2 * Real.pi * p * (1 - p) / (n : ℝ) =
        (2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ)) / Real.exp 1 by
        field_simp [hn_pos.ne', (Real.exp_pos 1).ne'],
      Real.log_div hE_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    norm_num; ring
  rw [hkl, hdiff, Real.coe_toNNReal _ hv_pos.le, gaussianApproxMean_def, hmse,
    ← EReal.coe_neg, ← EReal.coe_add, hlog_V]
  congr 1; rw [klGapK1_def, klGapK2_def, ← hk3_eq]; ring

/-- Real-valued KL decomposition under a general nonnegative integrable upper bound `u_bd` on
the positive part of `ρ * log ρ`. -/
theorem toReal_klDiv_betaMeasure_quantile_eq_klGap_sum_of_upper {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_meas : AEStronglyMeasurable f volume)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ))
    (hnk_gt : 2 / r - 1 < (n : ℝ) - (k : ℝ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf_ne : f (μ.quantile p) ≠ 0)
    (hupper : ∃ u_bd : ℝ → ℝ, Integrable u_bd volume ∧ (∀ x, 0 ≤ u_bd x) ∧
      ∀ᵐ x ∂volume, (betaPDFReal (k : ℝ) ((n + 1 - k : ℕ) : ℝ) (cdf μ x) * f x) *
        Real.log (betaPDFReal (k : ℝ) ((n + 1 - k : ℕ) : ℝ) (cdf μ x) * f x) ≤ u_bd x) :
    (klDiv ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile)
        (gaussianApprox f μ n p)).toReal =
      klGapK1 n k p + klGapK2 μ f n k p + klGapK3 μ f n k p := by
  have h := klDiv_betaMeasure_quantile_eq_klGap_sum_of_upper hf_nn hf_meas hμ hk hkn hr hint
    hk_gt hnk_gt hp0 hp1 hf_ne hupper
  have hne : klDiv ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile)
      (gaussianApprox f μ n p) ≠ ⊤ :=
    fun htop ↦ EReal.coe_ne_top _ (by rw [htop, EReal.coe_ennreal_top] at h; exact h.symm)
  rw [← EReal.coe_ennreal_toReal hne] at h
  exact EReal.coe_eq_coe_iff.mp h

/-- Exact KL decomposition (`eq:IntStep`, `ISIT_2021_Extended_v4.tex:283-296`) in `EReal`:
`D(X_{(k)} || G_{n,p}) = K₁ + K₂ + K₃`. -/
theorem klDiv_betaMeasure_quantile_eq_klGap_sum {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {m : ℝ≥0∞} (hm : 2 ≤ m)
    (hfm : MemLp f m volume) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ))
    (hnk_gt : 2 / r - 1 < (n : ℝ) - (k : ℝ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf_ne : f (μ.quantile p) ≠ 0) :
    (klDiv ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile)
        (gaussianApprox f μ n p) : EReal) =
      ((klGapK1 n k p + klGapK2 μ f n k p + klGapK3 μ f n k p : ℝ) : EReal) := by
  set α : ℝ := (k : ℝ); set β : ℝ := ((n + 1 - k : ℕ) : ℝ)
  have hα_ge1 : 1 ≤ α := Nat.one_le_cast.mpr hk
  have hβ_ge1 : 1 ≤ β := Nat.one_le_cast.mpr (by omega)
  have ⟨hα, hβ⟩ : 0 < α ∧ 0 < β := ⟨by linarith, by linarith⟩
  obtain ⟨fPos, hfPos_meas, hfPos_nn, hf_ae, hμ_pos⟩ :=
    exists_nonneg_measurable_density hf_nn hfm.aestronglyMeasurable hμ
  have hfPos_int : Integrable fPos volume :=
    integrable_of_eq_withDensity hμ_pos hfPos_meas.aemeasurable (ae_of_all _ hfPos_nn)
  have hfPos_sq_int : Integrable (fun x ↦ fPos x ^ 2) volume :=
    (memLp_two_of_memLp_ge_two hm hfPos_int (hfm.ae_eq hf_ae)).integrable_sq
  set B : ℝ := 1 / beta α β
  have hB_pos : 0 < B := one_div_pos.mpr (beta_pos hα hβ)
  let u_bd : ℝ → ℝ := fun x ↦ B * max (Real.log B) 0 * fPos x + B * fPos x ^ 2
  have hu_nn : ∀ x, 0 ≤ u_bd x := fun x ↦ by have := hfPos_nn x; positivity
  have hu_int : Integrable u_bd volume := (hfPos_int.const_mul _).add (hfPos_sq_int.const_mul _)
  refine klDiv_betaMeasure_quantile_eq_klGap_sum_of_upper hf_nn hfm.aestronglyMeasurable hμ
    hk hkn hr hint hk_gt hnk_gt hp0 hp1 hf_ne ⟨u_bd, hu_int, hu_nn, ?_⟩
  filter_upwards [hf_ae] with x hx
  set ρx : ℝ := betaPDFReal α β (cdf μ x) * f x
  have hρx_eq : ρx = betaPDFReal α β (cdf μ x) * fPos x := by dsimp only [ρx]; rw [hx]
  have hρx_nn : 0 ≤ ρx := mul_nonneg (betaPDFReal_nonneg hα hβ _) (hf_nn x)
  rcases le_or_gt ρx 1 with hρ1 | hρ1
  · rcases hρx_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact hu_nn x
    · exact (mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hρ1)).trans (hu_nn x)
  · have hρ_le : ρx ≤ B * fPos x :=
      hρx_eq ▸ mul_le_mul_of_nonneg_right (betaPDFReal_le_inv_beta hα_ge1 hβ_ge1 _) (hfPos_nn x)
    have hBf_pos : 0 < B * fPos x := by linarith
    have hf_pos : 0 < fPos x := (mul_pos_iff_of_pos_left hB_pos).mp hBf_pos
    have hlog_Bf : Real.log (B * fPos x) ≤ max (Real.log B) 0 + fPos x := by
      rw [Real.log_mul hB_pos.ne' hf_pos.ne']
      linarith [le_max_left (Real.log B) 0, Real.log_le_sub_one_of_pos hf_pos]
    exact (mul_le_mul hρ_le (Real.log_le_log (by linarith) hρ_le) (Real.log_nonneg hρ1.le)
      hBf_pos.le).trans ((mul_le_mul_of_nonneg_left hlog_Bf hBf_pos.le).trans_eq
        (by dsimp only [u_bd]; ring))

/-- Finiteness of `klDiv ((betaMeasure k (n + 1 - k)).map μ.quantile) (gaussianApprox f μ n p)`. -/
theorem klDiv_betaMeasure_quantile_ne_top {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {m : ℝ≥0∞} (hm : 2 ≤ m)
    (hfm : MemLp f m volume) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ))
    (hnk_gt : 2 / r - 1 < (n : ℝ) - (k : ℝ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf_ne : f (μ.quantile p) ≠ 0) :
    klDiv ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile)
        (gaussianApprox f μ n p) ≠ ⊤ := by
  have h := klDiv_betaMeasure_quantile_eq_klGap_sum hf_nn hμ hm hfm hk hkn hr hint hk_gt hnk_gt
    hp0 hp1 hf_ne
  exact fun htop ↦ EReal.coe_ne_top _ (by rw [htop, EReal.coe_ennreal_top] at h; exact h.symm)

/-- Real-valued KL decomposition `D(X_{(k)} || G_{n,p}).toReal = K₁ + K₂ + K₃`. -/
theorem toReal_klDiv_betaMeasure_quantile_eq_klGap_sum {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {m : ℝ≥0∞} (hm : 2 ≤ m)
    (hfm : MemLp f m volume) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ))
    (hnk_gt : 2 / r - 1 < (n : ℝ) - (k : ℝ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf_ne : f (μ.quantile p) ≠ 0) :
    (klDiv ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile)
        (gaussianApprox f μ n p)).toReal =
      klGapK1 n k p + klGapK2 μ f n k p + klGapK3 μ f n k p := by
  have h := klDiv_betaMeasure_quantile_eq_klGap_sum hf_nn hμ hm hfm hk hkn hr hint hk_gt hnk_gt
    hp0 hp1 hf_ne
  rw [← EReal.coe_ennreal_toReal (klDiv_betaMeasure_quantile_ne_top hf_nn hμ hm hfm hk hkn hr
    hint hk_gt hnk_gt hp0 hp1 hf_ne)] at h
  exact EReal.coe_eq_coe_iff.mp h

private lemma beta_orderStat_fin_params_eq {n : ℕ} (k : Fin n) :
    (k : ℝ) + 1 = (((k : ℕ) + 1 : ℕ) : ℝ) ∧
      (n : ℝ) - (k : ℝ) = ((n + 1 - ((k : ℕ) + 1) : ℕ) : ℝ) :=
  ⟨by push_cast; ring, by rw [Nat.cast_sub (Nat.succ_le_succ k.isLt.le)]; push_cast; ring⟩

/-- Exact KL decomposition (`eq:IntStep`) for `(Measure.pi fun _ : Fin n ↦ μ).map`
applied to `orderStatistic k` (`k : Fin n`). -/
theorem klDiv_orderStatistic_eq_klGap_sum {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {m : ℝ≥0∞} (hm : 2 ≤ m)
    (hfm : MemLp f m volume) {n : ℕ} (k : Fin n) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ) + 1)
    (hnk_gt : 2 / r - 1 < (n : ℝ) - ((k : ℕ) + 1 : ℝ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf_ne : f (μ.quantile p) ≠ 0) :
    (klDiv ((Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic k))
        (gaussianApprox f μ n p) : EReal) =
      ((klGapK1 n ((k : ℕ) + 1) p + klGapK2 μ f n ((k : ℕ) + 1) p +
        klGapK3 μ f n ((k : ℕ) + 1) p : ℝ) : EReal) := by
  rw [map_orderStatistic_pi_eq_map_betaMeasure_quantile k, (beta_orderStat_fin_params_eq k).1,
    (beta_orderStat_fin_params_eq k).2]
  exact klDiv_betaMeasure_quantile_eq_klGap_sum hf_nn hμ hm hfm (Nat.succ_pos _) k.isLt
    hr hint (by exact_mod_cast hk_gt) (by exact_mod_cast hnk_gt) hp0 hp1 hf_ne

/-- Real-valued KL decomposition (`eq:IntStep`) for
`(Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic k)`. -/
theorem toReal_klDiv_orderStatistic_eq_klGap_sum {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {m : ℝ≥0∞} (hm : 2 ≤ m)
    (hfm : MemLp f m volume) {n : ℕ} (k : Fin n) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ) + 1)
    (hnk_gt : 2 / r - 1 < (n : ℝ) - ((k : ℕ) + 1 : ℝ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf_ne : f (μ.quantile p) ≠ 0) :
    (klDiv ((Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic k))
        (gaussianApprox f μ n p)).toReal =
      klGapK1 n ((k : ℕ) + 1) p + klGapK2 μ f n ((k : ℕ) + 1) p +
        klGapK3 μ f n ((k : ℕ) + 1) p := by
  rw [map_orderStatistic_pi_eq_map_betaMeasure_quantile k, (beta_orderStat_fin_params_eq k).1,
    (beta_orderStat_fin_params_eq k).2]
  exact toReal_klDiv_betaMeasure_quantile_eq_klGap_sum hf_nn hμ hm hfm (Nat.succ_pos _) k.isLt
    hr hint (by exact_mod_cast hk_gt) (by exact_mod_cast hnk_gt) hp0 hp1 hf_ne

/-- Exact KL decomposition (`eq:IntStep`) for the law of `orderStatistic k (fun i ↦ X i ω)` of an
i.i.d. family `X : Fin n → Ω → ℝ` under `Q` with common parent law `μ`. -/
theorem klDiv_iIndepFun_orderStatistic_eq_klGap_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X Q) (hlaw : ∀ i, HasLaw (X i) μ Q)
    (k : Fin n) {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {m : ℝ≥0∞} (hm : 2 ≤ m)
    (hfm : MemLp f m volume) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ) + 1)
    (hnk_gt : 2 / r - 1 < (n : ℝ) - ((k : ℕ) + 1 : ℝ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf_ne : f (μ.quantile p) ≠ 0) :
    (klDiv (Q.map fun ω ↦ orderStatistic k fun i ↦ X i ω) (gaussianApprox f μ n p) : EReal) =
      ((klGapK1 n ((k : ℕ) + 1) p + klGapK2 μ f n ((k : ℕ) + 1) p +
        klGapK3 μ f n ((k : ℕ) + 1) p : ℝ) : EReal) := by
  rw [(hasLaw_orderStatistic_iid_map_betaMeasure_quantile hindep hlaw k).map_eq,
    (beta_orderStat_fin_params_eq k).1, (beta_orderStat_fin_params_eq k).2]
  exact klDiv_betaMeasure_quantile_eq_klGap_sum hf_nn hμ hm hfm (Nat.succ_pos _) k.isLt
    hr hint (by exact_mod_cast hk_gt) (by exact_mod_cast hnk_gt) hp0 hp1 hf_ne

/-- Real-valued KL decomposition (`eq:IntStep`) for the law of an i.i.d. order statistic. -/
theorem toReal_klDiv_iIndepFun_orderStatistic_eq_klGap_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X Q) (hlaw : ∀ i, HasLaw (X i) μ Q)
    (k : Fin n) {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {m : ℝ≥0∞} (hm : 2 ≤ m)
    (hfm : MemLp f m volume) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) (hk_gt : 2 / r < (k : ℝ) + 1)
    (hnk_gt : 2 / r - 1 < (n : ℝ) - ((k : ℕ) + 1 : ℝ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf_ne : f (μ.quantile p) ≠ 0) :
    (klDiv (Q.map fun ω ↦ orderStatistic k fun i ↦ X i ω) (gaussianApprox f μ n p)).toReal =
      klGapK1 n ((k : ℕ) + 1) p + klGapK2 μ f n ((k : ℕ) + 1) p +
        klGapK3 μ f n ((k : ℕ) + 1) p := by
  rw [(hasLaw_orderStatistic_iid_map_betaMeasure_quantile hindep hlaw k).map_eq,
    (beta_orderStat_fin_params_eq k).1, (beta_orderStat_fin_params_eq k).2]
  exact toReal_klDiv_betaMeasure_quantile_eq_klGap_sum hf_nn hμ hm hfm (Nat.succ_pos _) k.isLt
    hr hint (by exact_mod_cast hk_gt) (by exact_mod_cast hnk_gt) hp0 hp1 hf_ne

/-! ### 3. Theorem 1: Entropic CLT for Order Statistics (`thm:EntroVers`, L201-215) -/

private lemma eventually_central_orderStat_conditions {p r C : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ → ℕ} (hk : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ k n ∧ k n ≤ n ∧ 2 / r < (k n : ℝ) ∧ 2 / r - 1 < (n : ℝ) - (k n : ℝ) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set B : ℝ := max ((C + max 1 (2 / r) + 1) / p) ((C + max 1 (2 / r) + 1) / (1 - p))
  filter_upwards [hk, eventually_ge_atTop (Nat.ceil B + 1)] with n hkn hn
  have hn_ge : B ≤ (n : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast (by omega : Nat.ceil B ≤ n))
  have hn1 : C + max 1 (2 / r) + 1 ≤ (n : ℝ) * p :=
    (div_le_iff₀ hp0).mp (le_trans (le_max_left _ _) hn_ge)
  have hn2 : C + max 1 (2 / r) + 1 ≤ (n : ℝ) * (1 - p) :=
    (div_le_iff₀ h1p).mp (le_trans (le_max_right _ _) hn_ge)
  have habs := abs_le.mp hkn
  exact ⟨by exact_mod_cast (by linarith [le_max_left 1 (2 / r)] : (1 : ℝ) ≤ (k n : ℝ)),
    by exact_mod_cast (by linarith [le_max_left 1 (2 / r)] : (k n : ℝ) ≤ (n : ℝ)),
    by linarith [le_max_right 1 (2 / r)], by linarith [le_max_right 1 (2 / r)]⟩

private lemma isBigO_one_div_self_one_div_sqrt :
    (fun n : ℕ ↦ 1 / (n : ℝ)) =O[atTop] (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hn_pos.le)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos),
    abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hn_pos))]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsqrt_le

private lemma floor_mul_abs_sub_le {p : ℝ} (hp0 : 0 ≤ p) (n : ℕ) :
    |(⌊(n : ℝ) * p⌋₊ : ℝ) - (n : ℝ) * p| ≤ 1 := by
  have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hp0)
  rw [abs_le]; exact ⟨by linarith [Nat.lt_floor_add_one ((n : ℝ) * p)], by linarith⟩

private lemma map_orderStatistic_pi_eq_beta_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic ⟨k - 1, by omega⟩) =
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map μ.quantile := by
  rw [map_orderStatistic_pi_eq_map_betaMeasure_quantile,
    show ((⟨k - 1, by omega⟩ : Fin n) : ℝ) + 1 = (k : ℝ) by
      simp only [Nat.cast_sub hk, Nat.cast_one]; ring,
    show (n : ℝ) - ((⟨k - 1, by omega⟩ : Fin n) : ℝ) = ((n + 1 - k : ℕ) : ℝ) by
      rw [Nat.cast_sub (hkn.trans (Nat.le_succ n)), Nat.cast_sub hk]; push_cast; ring]

/-- For any bounded-offset central quantile sequence `k n = n * p + O(1)` under the regularity
and moment hypotheses of Theorem 1, `klDiv X_{(k n)} G_{n,p}` is eventually finite. -/
theorem klDiv_orderStatistic_ne_top_eventually {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ}
    {m : ℝ≥0∞} {r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hm : 2 ≤ m) (hfm : MemLp f m volume) (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) {k : ℕ → ℕ} {C : ℝ}
    (hk : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      klDiv ((betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)).map μ.quantile)
        (gaussianApprox f μ n p) ≠ ⊤ := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  filter_upwards [eventually_central_orderStat_conditions (r := r) hp0 hp1 hk] with
    n ⟨hk1, hkn, h1, h2⟩
  exact klDiv_betaMeasure_quantile_ne_top hreg.density_nonneg hreg.withDensity_eq hm hfm hk1 hkn
    hr hint h1 h2 hp0 hp1 hreg.density_quantile_ne_zero

/-- **Theorem 1 (`thm:EntroVers`, general bounded-offset form)**: under the hypotheses of Theorem 1
(`ISIT_2021_Extended_v4.tex:201-215`) and any bounded-offset central quantile sequence
`k n = n * p + O(1)`, `D(X_{(k n)} || G_{n,p}) = O(1 / √n)`. -/
theorem klDiv_orderStatistic_toReal_isBigO_of_bounded_offset {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ}
    {m : ℝ≥0∞} {r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hm : 2 ≤ m) (hfm : MemLp f m volume) (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) {k : ℕ → ℕ} {C : ℝ}
    (hk : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    (fun n : ℕ ↦
      (klDiv ((betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)).map μ.quantile)
        (gaussianApprox f μ n p)).toReal) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  have hev := eventually_central_orderStat_conditions (r := r) hp0 hp1 hk
  have hlog : ∀ᶠ n : ℕ in atTop, Integrable (fun u ↦ Real.log (f (μ.quantile u)))
      (betaMeasure (k n : ℝ) ((n + 1 - k n : ℕ) : ℝ)) := by
    filter_upwards [hev] with n ⟨hk1, hkn, h1, h2⟩
    exact integrable_log_density_quantile_betaMeasure hreg.density_nonneg hreg.withDensity_eq hm hfm
      hk1 hkn hr hint h1 h2
  have hK1 := (klGapK1_isBigO_of_bounded_offset hp0 hp1 hk).trans isBigO_one_div_self_one_div_sqrt
  have hK2 := klGapK2_isBigO_of_bounded_offset hp0 hp1 hreg hr hint hk
  have hK3 := klGapK3_isBigO_of_bounded_offset hp0 hp1 hreg hm hfm ⟨C, hk⟩ hlog
  refine ((hK1.add hK2).add hK3).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with n ⟨hk1, hkn, h1, h2⟩
  exact (toReal_klDiv_betaMeasure_quantile_eq_klGap_sum hreg.density_nonneg hreg.withDensity_eq
    hm hfm hk1 hkn hr hint h1 h2 hp0 hp1 hreg.density_quantile_ne_zero).symm

/-- **Theorem 1 (`thm:EntroVers`, Beta-quantile floor form)**: for `k n = ⌊n * p⌋₊`,
`D(X_{(⌊n * p⌋₊)} || G_{n,p}) = O(1 / √n)`. -/
theorem klDiv_orderStatistic_toReal_isBigO_floor {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ}
    {m : ℝ≥0∞} {r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hm : 2 ≤ m) (hfm : MemLp f m volume) (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) :
    (fun n : ℕ ↦
      (klDiv ((betaMeasure (⌊(n : ℝ) * p⌋₊ : ℝ) ((n + 1 - ⌊(n : ℝ) * p⌋₊ : ℕ) : ℝ)).map
          μ.quantile)
        (gaussianApprox f μ n p)).toReal) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) :=
  klDiv_orderStatistic_toReal_isBigO_of_bounded_offset hp0 hp1 hreg hm hfm hr hint
    (C := 1) (Filter.Eventually.of_forall (floor_mul_abs_sub_le hp0.le))

/-- **Theorem 1 (`thm:EntroVers`, product-measure `orderStatistic` floor form)**: for
`X_{(⌊n * p⌋₊)} = orderStatistic ⟨⌊n * p⌋₊ - 1, _⟩` on `Measure.pi (fun _ : Fin n ↦ μ)`,
`D(X_{(⌊n * p⌋₊)} || G_{n,p}) = O(1 / √n)`. -/
theorem klDiv_pi_orderStatistic_toReal_isBigO_floor {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ}
    {m : ℝ≥0∞} {r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hm : 2 ≤ m) (hfm : MemLp f m volume) (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) :
    (fun n : ℕ ↦
      (klDiv
        (if h : 1 ≤ ⌊(n : ℝ) * p⌋₊ ∧ ⌊(n : ℝ) * p⌋₊ ≤ n then
          (Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic ⟨⌊(n : ℝ) * p⌋₊ - 1, by omega⟩)
        else 0)
        (gaussianApprox f μ n p)).toReal) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  refine (klDiv_orderStatistic_toReal_isBigO_floor hp0 hp1 hreg hm hfm hr hint).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_central_orderStat_conditions (r := r) hp0 hp1
    (Filter.Eventually.of_forall (floor_mul_abs_sub_le hp0.le))] with n ⟨hk1, hkn, _⟩
  rw [dite_eq_left ⟨hk1, hkn⟩, map_orderStatistic_pi_eq_beta_sub hk1 hkn]

/-- **Theorem 1 (`thm:EntroVers`, Beta-quantile rational subsequence form)**: for `p = a / b` with
`0 < a < b` and `n = m * b`, `k = m * a`, `D(X_{(m * a)} || G_{m * b, a / b}) = O(1 / √(m * b))`.
-/
theorem klDiv_orderStatistic_toReal_isBigO_rational {μ : Measure ℝ} {f : ℝ → ℝ}
    {a b : ℕ} {m_lp : ℝ≥0∞} {r : ℝ} (ha : 0 < a) (hab : a < b)
    (hreg : HasRegularQuantileDensity μ f ((a : ℝ) / (b : ℝ))) (hm : 2 ≤ m_lp)
    (hfm : MemLp f m_lp volume) (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) :
    (fun m : ℕ ↦
      (klDiv ((betaMeasure ((m * a : ℕ) : ℝ) ((m * b + 1 - m * a : ℕ) : ℝ)).map μ.quantile)
        (gaussianApprox f μ (m * b) ((a : ℝ) / (b : ℝ)))).toReal) =O[atTop]
      (fun m : ℕ ↦ 1 / Real.sqrt ((m * b : ℕ) : ℝ)) := by
  have hb : 0 < b := lt_trans ha hab
  have hp0 : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by positivity
  have hp1 : (a : ℝ) / (b : ℝ) < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast hab)
  refine ((klDiv_orderStatistic_toReal_isBigO_floor hp0 hp1 hreg hm hfm hr hint).comp_tendsto
    (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦
      le_trans hm (Nat.le_mul_of_pos_right m hb)⟩)).congr' ?_ EventuallyEq.rfl
  filter_upwards with m
  dsimp only [Function.comp_apply]
  rw [show ((m * b : ℕ) : ℝ) * ((a : ℝ) / (b : ℝ)) = ((m * a : ℕ) : ℝ) by
    push_cast; field_simp [(Nat.cast_pos.mpr hb).ne'], Nat.floor_natCast]

/-- **Theorem 1 (`thm:EntroVers`, product-measure `orderStatistic` rational subsequence form)**. -/
theorem klDiv_pi_orderStatistic_toReal_isBigO_rational {μ : Measure ℝ} {f : ℝ → ℝ}
    {a b : ℕ} {m_lp : ℝ≥0∞} {r : ℝ} (ha : 0 < a) (hab : a < b)
    (hreg : HasRegularQuantileDensity μ f ((a : ℝ) / (b : ℝ))) (hm : 2 ≤ m_lp)
    (hfm : MemLp f m_lp volume) (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) :
    (fun m : ℕ ↦
      (klDiv
        (if h : 1 ≤ m then
          (Measure.pi fun _ : Fin (m * b) ↦ μ).map
            (orderStatistic ⟨m * a - 1,
              (Nat.sub_lt (Nat.mul_pos h ha) zero_lt_one).trans
                (Nat.mul_lt_mul_of_pos_left hab h)⟩)
        else 0)
        (gaussianApprox f μ (m * b) ((a : ℝ) / (b : ℝ)))).toReal) =O[atTop]
      (fun m : ℕ ↦ 1 / Real.sqrt ((m * b : ℕ) : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  refine (klDiv_orderStatistic_toReal_isBigO_rational ha hab hreg hm hfm hr hint).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with m hm1
  rw [dite_eq_left hm1, map_orderStatistic_pi_eq_beta_sub (Nat.mul_pos hm1 ha)
    (Nat.mul_le_mul_left m hab.le)]

/-- **Theorem 1 (`thm:EntroVers`, `iIndepFun` floor form)**: for an i.i.d. sequence `X : ℕ → Ω → ℝ`
with common parent law `μ` under `Q`, the KL divergence of the `⌊n * p⌋₊`-th order statistic of the
first `n` observations relative to `G_{n,p}` satisfies `D(X_{(⌊n * p⌋₊)} || G_{n,p}) = O(1 / √n)`.
-/
theorem klDiv_iIndepFun_orderStatistic_toReal_isBigO_floor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X Q)
    (hlaw : ∀ i, HasLaw (X i) μ Q) {f : ℝ → ℝ} {p : ℝ} {m : ℝ≥0∞} {r : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p) (hm : 2 ≤ m) (hfm : MemLp f m volume)
    (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) :
    (fun n : ℕ ↦
      (klDiv
        (if h : 1 ≤ ⌊(n : ℝ) * p⌋₊ ∧ ⌊(n : ℝ) * p⌋₊ ≤ n then
          Q.map (fun ω ↦ orderStatistic ⟨⌊(n : ℝ) * p⌋₊ - 1, by omega⟩ (fun i : Fin n ↦ X i ω))
        else 0)
        (gaussianApprox f μ n p)).toReal) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  refine (klDiv_pi_orderStatistic_toReal_isBigO_floor hp0 hp1 hreg hm hfm hr hint).congr'
    ?_ EventuallyEq.rfl
  filter_upwards with n
  split_ifs with h
  · rw [(hasLaw_orderStatistic_iid_map_betaMeasure_quantile (hindep.precomp Fin.val_injective)
      (fun i ↦ hlaw i) (⟨⌊(n : ℝ) * p⌋₊ - 1, by omega⟩ : Fin n)).map_eq,
      map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  · rfl

/-- **Theorem 1 (`thm:EntroVers`, `iIndepFun` bounded-offset form)**: for an i.i.d. sequence
`X : ℕ → Ω → ℝ` with common parent law `μ` under `Q` and any bounded-offset central quantile
sequence `k n = n * p + O(1)`, `D(X_{(k n)} || G_{n,p}) = O(1 / √n)`. -/
theorem klDiv_iIndepFun_orderStatistic_toReal_isBigO_of_bounded_offset {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X Q) (hlaw : ∀ i, HasLaw (X i) μ Q) {f : ℝ → ℝ} {p : ℝ}
    {m : ℝ≥0∞} {r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hreg : HasRegularQuantileDensity μ f p)
    (hm : 2 ≤ m) (hfm : MemLp f m volume) (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) {k : ℕ → ℕ} {C : ℝ}
    (hk : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - (n : ℝ) * p| ≤ C) :
    (fun n : ℕ ↦
      (klDiv
        (if h : 1 ≤ k n ∧ k n ≤ n then
          Q.map (fun ω ↦ orderStatistic ⟨k n - 1, by omega⟩ (fun i : Fin n ↦ X i ω))
        else 0)
        (gaussianApprox f μ n p)).toReal) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  refine (klDiv_orderStatistic_toReal_isBigO_of_bounded_offset hp0 hp1 hreg hm hfm hr hint
    hk).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_central_orderStat_conditions (r := r) hp0 hp1 hk] with
    n ⟨hk1, hkn, _⟩
  have hc1 : ((⟨k n - 1, by omega⟩ : Fin n) : ℝ) + 1 = (k n : ℝ) := by
    simp [Nat.cast_sub hk1]
  have hc2 : (n : ℝ) - ((⟨k n - 1, by omega⟩ : Fin n) : ℝ) = ((n + 1 - k n : ℕ) : ℝ) := by
    rw [Nat.cast_sub (hkn.trans (Nat.le_succ n)), Nat.cast_sub hk1]; push_cast; ring
  rw [dite_eq_left ⟨hk1, hkn⟩,
    (hasLaw_orderStatistic_iid_map_betaMeasure_quantile (hindep.precomp Fin.val_injective)
      (fun i ↦ hlaw i) (⟨k n - 1, by omega⟩ : Fin n)).map_eq, hc1, hc2]

/-- **Theorem 1 (`thm:EntroVers`, `iIndepFun` rational subsequence form)**: for an i.i.d. sequence
`X : ℕ → Ω → ℝ` with common parent law `μ` under `Q` and `p = a / b` (`0 < a < b`),
`D(X_{(m * a)} || G_{m * b, a / b}) = O(1 / √(m * b))`. -/
theorem klDiv_iIndepFun_orderStatistic_toReal_isBigO_rational {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X Q)
    (hlaw : ∀ i, HasLaw (X i) μ Q) {f : ℝ → ℝ} {a b : ℕ} {m_lp : ℝ≥0∞} {r : ℝ} (ha : 0 < a)
    (hab : a < b) (hreg : HasRegularQuantileDensity μ f ((a : ℝ) / (b : ℝ))) (hm : 2 ≤ m_lp)
    (hfm : MemLp f m_lp volume) (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ |x| ^ r) μ) :
    (fun m : ℕ ↦
      (klDiv
        (if h : 1 ≤ m then
          Q.map (fun ω ↦ orderStatistic
            ⟨m * a - 1, (Nat.sub_lt (Nat.mul_pos h ha) zero_lt_one).trans
              (Nat.mul_lt_mul_of_pos_left hab h)⟩
            (fun i : Fin (m * b) ↦ X i ω))
        else 0)
        (gaussianApprox f μ (m * b) ((a : ℝ) / (b : ℝ)))).toReal) =O[atTop]
      (fun m : ℕ ↦ 1 / Real.sqrt ((m * b : ℕ) : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hreg.isProb
  refine (klDiv_pi_orderStatistic_toReal_isBigO_rational ha hab hreg hm hfm hr hint).congr'
    ?_ EventuallyEq.rfl
  filter_upwards with m
  split_ifs with h
  · rw [(hasLaw_orderStatistic_iid_map_betaMeasure_quantile (hindep.precomp Fin.val_injective)
      (fun i ↦ hlaw i) ⟨m * a - 1, (Nat.sub_lt (Nat.mul_pos h ha) zero_lt_one).trans
        (Nat.mul_lt_mul_of_pos_left hab h)⟩).map_eq,
      map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  · rfl

/-- Unconditional non-vacuity witness for Theorem 1 (`thm:EntroVers`): the `Uniform(0, 1)`
distribution (`uniformMeasure 0 1` with density `uniformDensity`) at `p = 1 / 2`, `m = 2`, `r = 1`
simultaneously satisfies all hypotheses of `klDiv_iIndepFun_orderStatistic_toReal_isBigO_floor`
on the canonical i.i.d. sequence space `ℕ → ℝ` with product law
`Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure (0 : ℝ) 1)`. -/
theorem nonvacuity_thm_EntroVers :
    ∃ (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) (m : ℝ≥0∞) (r : ℝ)
      (Q : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      iIndepFun X Q ∧
      (∀ i, HasLaw (X i) μ Q) ∧
      0 < p ∧ p < 1 ∧
      HasRegularQuantileDensity μ f p ∧
      2 ≤ m ∧
      MemLp f m volume ∧
      0 < r ∧
      Integrable (fun x : ℝ ↦ |x| ^ r) μ ∧
      (fun n : ℕ ↦
        (klDiv
          (if h : 1 ≤ ⌊(n : ℝ) * p⌋₊ ∧ ⌊(n : ℝ) * p⌋₊ ≤ n then
            Q.map (fun ω ↦ orderStatistic ⟨⌊(n : ℝ) * p⌋₊ - 1, by omega⟩
              (fun i : Fin n ↦ X i ω))
          else 0)
          (gaussianApprox f μ n p)).toReal) =O[atTop]
        (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  let μ : Measure ℝ := uniformMeasure (0 : ℝ) 1
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun X Q :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ)
      (X := fun (_ : ℕ) ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)
  have hlaw : ∀ i, HasLaw (X i) μ Q := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).map_eq⟩
  have hreg : HasRegularQuantileDensity μ uniformDensity (1 / 2) :=
    hasRegularQuantileDensity_uniformMeasure (by norm_num) (by norm_num)
  have hint_u : Integrable uniformDensity volume := by
    rw [uniformDensity_def, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)
  have hfm : MemLp uniformDensity 2 volume := by
    refine (memLp_two_iff_integrable_sq hint_u.aestronglyMeasurable).mpr ?_
    refine hint_u.mono' (hint_u.aestronglyMeasurable.pow 2) (Eventually.of_forall fun x ↦ ?_)
    rw [uniformDensity_def, Set.indicator_apply]
    split_ifs <;> simp
  have hint : Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ)) μ :=
    integrable_uniformMeasure
      ((continuous_abs.rpow_const fun _ ↦ Or.inr zero_le_one).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
  exact ⟨μ, uniformDensity, 1 / 2, 2, 1, Q, X, hindep, hlaw, by norm_num, by norm_num, hreg,
    le_rfl, hfm, zero_lt_one, hint,
    klDiv_iIndepFun_orderStatistic_toReal_isBigO_floor hindep hlaw (by norm_num) (by norm_num)
      hreg le_rfl hfm zero_lt_one hint⟩

end Papers.arxiv_2205_04621
