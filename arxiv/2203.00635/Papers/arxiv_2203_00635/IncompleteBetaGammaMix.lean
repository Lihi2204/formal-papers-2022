module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Piergiacomo Sabino,
   "Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes", arXiv:2203.00635,
   https://arxiv.org/abs/2203.00635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.RejectionSampling
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2203_00635.Defs
public import Papers.arxiv_2203_00635.GGSM
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Incomplete Beta Gamma Mixture (`IBGM`) Distribution and Integer-$\gamma$ Expansions

Formalization under standard Lean axioms of the core incomplete beta gamma mixture
$\mathrm{IBGM}(\beta, \gamma, p, \eta)$ distribution from Section 2.2 of `arXiv:2203.00635v1`:
its normalizing constants $C^*_{\beta,\gamma,p,\eta}$ and $C_{\beta,\gamma,p,\eta}$, mixing
density $m^\sharp_{\beta,\gamma,p,\eta}$, GGSM representation, and integer-$\gamma$ binomial
expansions for the mixing density, CDF, and normalizing constant. Moments (Proposition 2.3),
Algorithms IBGM1 and IBGM2, and the L391 rejection-probability erratum are formalized in
`Papers.arxiv_2203_00635.IncompleteBetaGammaAlgo`.

## Main declarations

- **Core IBGM constants, mixing law, and GGSM representation**:
  `Papers.arxiv_2203_00635.ibgmConstCStar_eq_integral_log`,
  `Papers.arxiv_2203_00635.ibgmConstCStar_pos`,
  `Papers.arxiv_2203_00635.ibgmConstC_pos`,
  `Papers.arxiv_2203_00635.ibgmMixPDF_eq_change_var`,
  `Papers.arxiv_2203_00635.ibgmMixPDF_nonneg`,
  `Papers.arxiv_2203_00635.measurable_ibgmMixPDF`,
  `Papers.arxiv_2203_00635.integral_ibgmMixPDF_eq_one`,
  `Papers.arxiv_2203_00635.setIntegral_ibgmMixPDF_Ioi_one_eq_one`,
  `Papers.arxiv_2203_00635.setIntegral_ibgmMixPDF_Ioi_zero_eq_one`,
  `Papers.arxiv_2203_00635.isProbabilityMeasure_ibgmMixMeasure`,
  `Papers.arxiv_2203_00635.ibgmConstCStar_scaling`,
  `Papers.arxiv_2203_00635.hasLaw_ibgmMixMeasure_rpow`,
  `Papers.arxiv_2203_00635.ibgmPDF_eq_ggsmPDF`,
  `Papers.arxiv_2203_00635.ibgmMeasure_eq_ggsmMeasure`,
  `Papers.arxiv_2203_00635.ibgmPDF_nonneg`,
  `Papers.arxiv_2203_00635.measurable_ibgmPDF`,
  `Papers.arxiv_2203_00635.isProbabilityMeasure_ibgmMeasure`,
  `Papers.arxiv_2203_00635.integral_ibgmPDF_eq_one`.
- **Integer-$\gamma$ expansions**:
  `Papers.arxiv_2203_00635.ibgmMixPDF_nat_eq`,
  `Papers.arxiv_2203_00635.ibgmMixCDF`, `Papers.arxiv_2203_00635.ibgmMixCDF_def`,
  `Papers.arxiv_2203_00635.ibgmMixCDF_apply`,
  `Papers.arxiv_2203_00635.setIntegral_ibgmMixPDF_eq_ibgmMixCDF`,
  `Papers.arxiv_2203_00635.ibgmConstCStar_nat_eq`.

## Source correspondence

- `Grabchak_Sabino_PTSOUPTSArxiv.tex` (`arXiv:2203.00635v1`), §2.2
  (, ,
  , L311–350).

## Formalization notes

None in this module; see `Papers.arxiv_2203_00635.IncompleteBetaGammaAlgo` and
`Papers/arxiv_2203_00635/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Core IBGM Constants, Mixing Density, and GGSM Representation -/

private theorem rpow_image_Ioo {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) :
    (fun u : ℝ ↦ u ^ p) '' Ioo a b = Ioo (a ^ p) (b ^ p) := by
  ext t
  constructor
  · rintro ⟨u, ⟨hau, hub⟩, rfl⟩
    exact ⟨Real.rpow_lt_rpow ha.le hau hp,
      Real.rpow_lt_rpow (ha.trans hau).le hub hp⟩
  · rintro ⟨hat, htb⟩
    have ht0 : 0 < t := (Real.rpow_pos_of_pos ha p).trans hat
    refine ⟨t ^ (1 / p), ⟨?_, ?_⟩, ?_⟩
    · have ha1 : a = (a ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul ha.le, mul_one_div_cancel hp.ne', Real.rpow_one]
      rw [ha1]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg ha.le p) hat (one_div_pos.mpr hp)
    · have hb1 : b = (b ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (ha.le.trans hab), mul_one_div_cancel hp.ne', Real.rpow_one]
      rw [hb1]
      exact Real.rpow_lt_rpow ht0.le htb (one_div_pos.mpr hp)
    · dsimp only
      rw [← Real.rpow_mul ht0.le, one_div_mul_cancel hp.ne', Real.rpow_one]

private theorem rpow_injOn_Ioo {a b p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    InjOn (fun u : ℝ ↦ u ^ p) (Ioo a b) := by
  intro u hu v hv huv
  have hu0 : 0 < u := ha.trans hu.1
  have hv0 : 0 < v := ha.trans hv.1
  have := congrArg (fun t : ℝ ↦ t ^ (1 / p)) huv
  dsimp only at this
  rwa [← Real.rpow_mul hu0.le, ← Real.rpow_mul hv0.le, mul_one_div_cancel hp.ne',
    Real.rpow_one, Real.rpow_one] at this

private theorem setLIntegral_rpow_change_var {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo (a ^ p) (b ^ p), g t =
      ∫⁻ u in Ioo a b, ENNReal.ofReal (p * u ^ (p - 1)) * g (u ^ p) := by
  rw [← rpow_image_Ioo ha hab hp]
  have hderiv : ∀ u ∈ Ioo a b, HasDerivWithinAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1))
      (Ioo a b) u := fun u hu ↦
    (Real.hasDerivAt_rpow_const (Or.inl (ha.trans hu.1).ne')).hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
    (rpow_injOn_Ioo ha hp) g]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hpos : 0 ≤ p * u ^ (p - 1) :=
    mul_nonneg hp.le (Real.rpow_nonneg (ha.trans hu.1).le _)
  rw [abs_of_nonneg hpos]

private theorem setIntegral_rpow_change_var {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p)
    (g : ℝ → ℝ) :
    ∫ t in Ioo (a ^ p) (b ^ p), g t =
      ∫ u in Ioo a b, (p * u ^ (p - 1)) * g (u ^ p) := by
  rw [← rpow_image_Ioo ha hab hp]
  have hderiv : ∀ u ∈ Ioo a b, HasDerivWithinAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1))
      (Ioo a b) u := fun u hu ↦
    (Real.hasDerivAt_rpow_const (Or.inl (ha.trans hu.1).ne')).hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    (rpow_injOn_Ioo ha hp) g]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hpos : 0 ≤ p * u ^ (p - 1) :=
    mul_nonneg hp.le (Real.rpow_nonneg (ha.trans hu.1).le _)
  rw [abs_of_nonneg hpos, smul_eq_mul]

private theorem integrableOn_ibgmInner_one {β γ a : ℝ} (hγ : 0 < γ) (ha0 : 0 < a) (ha1 : a < 1) :
    IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (γ - 1) * u ^ (-1 - β)) (Ioo a 1) := by
  have hint_sub : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (γ - 1)) (Ioo a 1) := by
    have hii : IntervalIntegrable (fun s : ℝ ↦ s ^ (γ - 1)) volume 0 (1 - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hcomp := hii.comp_sub_left 1
    rw [sub_zero, sub_sub_cancel] at hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ha1.le).mp hcomp.symm
  have hbd : ∃ C : ℝ, ∀ u ∈ Ioo a 1, ‖u ^ (-1 - β)‖ ≤ C := by
    refine ⟨max (a ^ (-1 - β)) 1, fun u hu ↦ ?_⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha0.trans hu.1).le _)]
    rcases le_or_gt (-1 - β) 0 with hexp | hexp
    · exact (Real.rpow_le_rpow_of_nonpos ha0 hu.1.le hexp).trans (le_max_left _ _)
    · exact ((Real.rpow_le_rpow (ha0.trans hu.1).le hu.2.le hexp.le).trans_eq
        (Real.one_rpow _)).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbd
  refine (hint_sub.const_mul C).mono'
    (by fun_prop : Measurable fun u : ℝ ↦ (1 - u) ^ (γ - 1) * u ^ (-1 - β)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [norm_mul, mul_comm C]
  refine mul_le_mul ?_ (hC u hu) (norm_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)]

private theorem ibgmInner_eq_change_var {β γ p a : ℝ} (hp : 0 < p) (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ u in Ioo a 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) =
      p⁻¹ * ∫ t in Ioo (a ^ p) 1, (1 - t) ^ (γ - 1) * t ^ (-1 - β / p) := by
  have h1 : (1 : ℝ) ^ p = 1 := Real.one_rpow p
  have hsub := setIntegral_rpow_change_var ha0 ha1.le hp
    (fun t : ℝ ↦ (1 - t) ^ (γ - 1) * t ^ (-1 - β / p))
  rw [h1] at hsub
  have hcongr : ∀ u ∈ Ioo a 1,
      p * u ^ (p - 1) * ((1 - u ^ p) ^ (γ - 1) * (u ^ p) ^ (-1 - β / p)) =
        p * ((1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by
    intro u hu
    have hu0 : 0 < u := ha0.trans hu.1
    rw [← Real.rpow_mul hu0.le]
    have hpow : u ^ (p - 1) * u ^ (p * (-1 - β / p)) = u ^ (-1 - β) := by
      rw [← Real.rpow_add hu0]; congr 1; field_simp [hp.ne']; ring
    calc p * u ^ (p - 1) * ((1 - u ^ p) ^ (γ - 1) * u ^ (p * (-1 - β / p)))
        = p * ((1 - u ^ p) ^ (γ - 1) * (u ^ (p - 1) * u ^ (p * (-1 - β / p)))) := by ring
      _ = p * ((1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul] at hsub
  rw [hsub, inv_mul_cancel_left₀ hp.ne']

private theorem integrableOn_ibgmInner {β γ p a : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (ha0 : 0 < a) (ha1 : a < 1) :
    IntegrableOn (fun u : ℝ ↦ (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) (Ioo a 1) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))
      (volume.restrict (Ioo a 1)) :=
    (by fun_prop : Measurable fun u : ℝ ↦ (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · have hsub := setLIntegral_rpow_change_var ha0 ha1.le hp
      (fun t : ℝ ↦ ENNReal.ofReal ((1 - t) ^ (γ - 1) * t ^ (-1 - β / p)))
    rw [Real.one_rpow] at hsub
    have hcongr : ∀ u ∈ Ioo a 1,
        ENNReal.ofReal (p * u ^ (p - 1)) *
          ENNReal.ofReal ((1 - u ^ p) ^ (γ - 1) * (u ^ p) ^ (-1 - β / p)) =
        ENNReal.ofReal p * ENNReal.ofReal ((1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by
      intro u hu
      have hu0 : 0 < u := ha0.trans hu.1
      rw [← ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg hu0.le _)),
        ← ENNReal.ofReal_mul hp.le]
      congr 1
      rw [← Real.rpow_mul hu0.le]
      have hpow : u ^ (p - 1) * u ^ (p * (-1 - β / p)) = u ^ (-1 - β) := by
        rw [← Real.rpow_add hu0]; congr 1; field_simp [hp.ne']; ring
      calc p * u ^ (p - 1) * ((1 - u ^ p) ^ (γ - 1) * u ^ (p * (-1 - β / p)))
          = p * ((1 - u ^ p) ^ (γ - 1) * (u ^ (p - 1) * u ^ (p * (-1 - β / p)))) := by ring
        _ = p * ((1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by rw [hpow]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsub
    have hap1 : a ^ p < 1 := by simpa using Real.rpow_lt_rpow ha0.le ha1 hp
    have hfin := integrableOn_ibgmInner_one (β := β / p) hγ (Real.rpow_pos_of_pos ha0 p) hap1
    have hlt : ∫⁻ t in Ioo (a ^ p) 1,
        ENNReal.ofReal ((1 - t) ^ (γ - 1) * t ^ (-1 - β / p)) < ⊤ := by
      have hnn : 0 ≤ᵐ[volume.restrict (Ioo (a ^ p) 1)]
          fun t : ℝ ↦ (1 - t) ^ (γ - 1) * t ^ (-1 - β / p) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
          (Real.rpow_nonneg ((Real.rpow_pos_of_pos ha0 p).trans ht.1).le _)
      exact (hasFiniteIntegral_iff_ofReal hnn).mp hfin.2
    rw [hsub] at hlt
    exact lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne'] at hlt
      exact lt_irrefl ⊤ hlt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hup : u ^ p ≤ 1 := by simpa using Real.rpow_le_rpow (ha0.trans hu.1).le hu.2.le hp.le
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hup) _)
      (Real.rpow_nonneg (ha0.trans hu.1).le _)

private theorem ibgmInner_nonneg {p : ℝ} (hp : 0 < p) (β γ θ : ℝ) (hθ : 1 < θ) :
    0 ≤ ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
  have ha0 : 0 < 1 / θ := one_div_pos.mpr (zero_lt_one.trans hθ)
  refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := ha0.trans hu.1
  have hup : u ^ p ≤ 1 := by simpa using Real.rpow_le_rpow hu0.le hu.2.le hp.le
  exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hup) _) (Real.rpow_nonneg hu0.le _)

private theorem measurable_ibgmInner (β γ p : ℝ) :
    Measurable fun θ : ℝ ↦ ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
  have hS : MeasurableSet {q : ℝ × ℝ | 1 / q.1 < q.2 ∧ q.2 < 1} :=
    (measurableSet_lt (measurable_const.div measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  have hker : Measurable fun q : ℝ × ℝ ↦
      ({q : ℝ × ℝ | 1 / q.1 < q.2 ∧ q.2 < 1}).indicator
        (fun q : ℝ × ℝ ↦ (1 - q.2 ^ p) ^ (γ - 1) * q.2 ^ (-1 - β)) q :=
    (by fun_prop : Measurable fun q : ℝ × ℝ ↦
      (1 - q.2 ^ p) ^ (γ - 1) * q.2 ^ (-1 - β)).indicator hS
  have heq : (fun θ : ℝ ↦ ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) =
      fun θ : ℝ ↦ ∫ u : ℝ,
        ({q : ℝ × ℝ | 1 / q.1 < q.2 ∧ q.2 < 1}).indicator
          (fun q : ℝ × ℝ ↦ (1 - q.2 ^ p) ^ (γ - 1) * q.2 ^ (-1 - β)) (θ, u) := by
    ext θ
    rw [← integral_indicator measurableSet_Ioo]
    congr 1
  rw [heq]
  exact (StronglyMeasurable.integral_prod_right hker.stronglyMeasurable).measurable

private theorem lintegral_ibgmConstCStar_swap {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) :
    (∫⁻ θ in Ioo 1 η, ENNReal.ofReal (θ⁻¹ *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))) =
      ∫⁻ u in Ioo (1 / η) 1,
        ENNReal.ofReal (Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  set S : Set (ℝ × ℝ) := {q | 1 < q.1 ∧ q.1 < η ∧ 1 / q.1 < q.2 ∧ q.2 < 1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt (measurable_const.div measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const)))
  set F : ℝ × ℝ → ℝ≥0∞ :=
    S.indicator fun q ↦ ENNReal.ofReal (q.1⁻¹ * ((1 - q.2 ^ p) ^ (γ - 1) * q.2 ^ (-1 - β)))
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp
      (by fun_prop : Measurable fun q : ℝ × ℝ ↦
        q.1⁻¹ * ((1 - q.2 ^ p) ^ (γ - 1) * q.2 ^ (-1 - β)))).indicator hS
  have hlhs : (∫⁻ θ in Ioo 1 η, ENNReal.ofReal (θ⁻¹ *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))) =
      ∫⁻ θ, ∫⁻ u, F (θ, u) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Ioo 1 η
    · have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
      have h1θ0 : 0 < 1 / θ := one_div_pos.mpr hθ0
      have h1θ1 : 1 / θ < 1 := (div_lt_one hθ0).mpr hθ.1
      rw [indicator_of_mem hθ, ENNReal.ofReal_mul (inv_nonneg.mpr hθ0.le)]
      have hint := integrableOn_ibgmInner (β := β) hγ hp h1θ0 h1θ1
      have hnn : 0 ≤ᵐ[volume.restrict (Ioo (1 / θ) 1)]
          fun u : ℝ ↦ (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu0 : 0 < u := h1θ0.trans hu.1
        have hup : u ^ p ≤ 1 := by simpa using Real.rpow_le_rpow hu0.le hu.2.le hp.le
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hup) _) (Real.rpow_nonneg hu0.le _)
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Ioo (1 / θ) 1
      · dsimp only [F]
        have hmem : (θ, u) ∈ S := ⟨hθ.1, hθ.2, hu.1, hu.2⟩
        rw [indicator_of_mem hu, indicator_of_mem hmem,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hθ0.le)]
      · dsimp only [F]
        have hnot : (θ, u) ∉ S := fun h ↦ hu ⟨h.2.2.1, h.2.2.2⟩
        rw [indicator_of_notMem hu, indicator_of_notMem hnot]
    · rw [indicator_of_notMem hθ]
      symm
      refine lintegral_eq_zero_iff (hF_meas.comp (measurable_const.prodMk measurable_id)) |>.mpr ?_
      exact ae_of_all _ fun u ↦ by
        dsimp only [F, Function.comp_def, id_eq]
        exact indicator_of_notMem (s := S) (fun h ↦ hθ ⟨h.1, h.2.1⟩) _
  have hrhs : (∫⁻ u in Ioo (1 / η) 1,
        ENNReal.ofReal (Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))) =
      ∫⁻ u, ∫⁻ θ, F (θ, u) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Ioo (1 / η) 1
    · have hu0 : 0 < u := (one_div_pos.mpr hη0).trans hu.1
      have h1u_gt : 1 < 1 / u := (one_lt_div hu0).mpr hu.2
      have h1u_lt : 1 / u < η := (div_lt_iff₀ hu0).mpr (by
        have := (div_lt_iff₀ hη0).mp hu.1; linarith)
      have hslice : (fun θ : ℝ ↦ F (θ, u)) = (Ioo (1 / u) η).indicator fun θ ↦
          ENNReal.ofReal (θ⁻¹) * ENNReal.ofReal ((1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by
        ext θ
        have hiff : (θ, u) ∈ S ↔ θ ∈ Ioo (1 / u) η := by
          simp only [S, mem_ofPred_eq, mem_Ioo]
          constructor
          · rintro ⟨h1, h2, h3, _⟩
            exact ⟨(div_lt_iff₀ hu0).mpr (by
              have := (div_lt_iff₀ (zero_lt_one.trans h1)).mp h3; linarith), h2⟩
          · rintro ⟨h1, h2⟩
            have hθ1 : 1 < θ := h1u_gt.trans h1
            exact ⟨hθ1, h2, (div_lt_iff₀ (zero_lt_one.trans hθ1)).mpr (by
              have := (div_lt_iff₀ hu0).mp h1; linarith), hu.2⟩
        by_cases hθ : θ ∈ Ioo (1 / u) η
        · dsimp only [F]
          rw [indicator_of_mem hθ, indicator_of_mem (hiff.mpr hθ),
            ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans (h1u_gt.trans hθ.1)).le)]
        · dsimp only [F]
          rw [indicator_of_notMem hθ, indicator_of_notMem (mt hiff.mp hθ)]
      rw [indicator_of_mem hu, hslice, lintegral_indicator measurableSet_Ioo,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hint_inv : IntegrableOn (fun θ : ℝ ↦ θ⁻¹) (Ioo (1 / u) η) := by
        apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h1u_lt.le).mp
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h1u_lt.le]
        exact continuousOn_inv₀.mono fun θ hθ ↦
          (zero_lt_one.trans (h1u_gt.trans_le hθ.1)).ne'
      have hnn_inv : 0 ≤ᵐ[volume.restrict (Ioo (1 / u) η)] fun θ : ℝ ↦ θ⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        exact inv_nonneg.mpr (zero_lt_one.trans (h1u_gt.trans hθ.1)).le
      have hlog : ∫ θ in Ioo (1 / u) η, θ⁻¹ = Real.log (η * u) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1u_lt.le,
          integral_inv_of_pos (zero_lt_one.trans h1u_gt) hη0, div_div_eq_mul_div, div_one]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_inv hnn_inv, hlog,
        ← ENNReal.ofReal_mul (Real.log_nonneg (by
          have := (div_lt_iff₀ hη0).mp hu.1; linarith)), mul_assoc]
    · rw [indicator_of_notMem hu]
      symm
      refine lintegral_eq_zero_iff (hF_meas.comp (measurable_id.prodMk measurable_const)) |>.mpr ?_
      exact ae_of_all _ fun θ ↦ by
        dsimp only [F, Function.comp_def, id_eq]
        exact indicator_of_notMem (s := S) (fun h ↦ hu ⟨by
          have hθ0 : 0 < θ := zero_lt_one.trans h.1
          exact (one_div_lt_one_div hη0 hθ0).mpr h.2.1 |>.trans h.2.2.1, h.2.2.2⟩) _
  rw [hlhs, hrhs]
  exact lintegral_lintegral_swap hF_meas.aemeasurable

private theorem integrableOn_ibgmConstCStar_log {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) :
    IntegrableOn (fun u : ℝ ↦ Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))
      (Ioo (1 / η) 1) := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  have h1η0 : 0 < 1 / η := one_div_pos.mpr hη0
  have h1η1 : 1 / η < 1 := (div_lt_one hη0).mpr hη
  have hint := integrableOn_ibgmInner (β := β) hγ hp h1η0 h1η1
  refine (hint.const_mul (Real.log η)).mono'
    (by fun_prop : Measurable fun u : ℝ ↦
      Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu0 : 0 < u := h1η0.trans hu.1
  have hηu_gt : 1 < η * u := by have := (div_lt_iff₀ hη0).mp hu.1; linarith
  have hup : u ^ p ≤ 1 := by simpa using Real.rpow_le_rpow hu0.le hu.2.le hp.le
  have hnn : 0 ≤ (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) :=
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hup) _) (Real.rpow_nonneg hu0.le _)
  rw [mul_assoc, Real.norm_of_nonneg (mul_nonneg (Real.log_pos hηu_gt).le hnn)]
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans hηu_gt) (mul_le_of_le_one_right hη0.le hu.2.le)) hnn

/-- Tonelli representation of the auxiliary normalizing constant $C^*_{\beta,\gamma,p,\eta}$:
$C^*_{\beta,\gamma,p,\eta} = \int_{1/\eta}^1 \log(\eta u)(1 - u^p)^{\gamma - 1} u^{-1 - \beta}\,du$.
-/
theorem ibgmConstCStar_eq_integral_log {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) :
    ibgmConstCStar β γ p η =
      ∫ u in Ioo (1 / η) 1, Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  have h1η0 : 0 < 1 / η := one_div_pos.mpr hη0
  have hint_rhs := integrableOn_ibgmConstCStar_log (β := β) hγ hp hη
  have hnn_rhs : 0 ≤ᵐ[volume.restrict (Ioo (1 / η) 1)]
      fun u : ℝ ↦ Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := h1η0.trans hu.1
    have hηu_gt : 1 < η * u := by have := (div_lt_iff₀ hη0).mp hu.1; linarith
    have hup : u ^ p ≤ 1 := by simpa using Real.rpow_le_rpow hu0.le hu.2.le hp.le
    exact mul_nonneg (mul_nonneg (Real.log_pos hηu_gt).le
      (Real.rpow_nonneg (sub_nonneg.mpr hup) _)) (Real.rpow_nonneg hu0.le _)
  have hnn_lhs : 0 ≤ᵐ[volume.restrict (Ioo 1 η)] fun θ : ℝ ↦
      θ⁻¹ * ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hθ.1).le) (ibgmInner_nonneg hp β γ θ hθ.1)
  have hswap := lintegral_ibgmConstCStar_swap (β := β) hγ hp hη
  have hfin_lhs : IntegrableOn (fun θ : ℝ ↦
      θ⁻¹ * ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) (Ioo 1 η) := by
    refine ⟨(measurable_inv.mul (measurable_ibgmInner β γ p)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn_lhs, hswap]
    exact (hasFiniteIntegral_iff_ofReal hnn_rhs).mp hint_rhs.2
  have hofReal : ENNReal.ofReal (ibgmConstCStar β γ p η) =
      ENNReal.ofReal (∫ u in Ioo (1 / η) 1,
        Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by
    rw [ibgmConstCStar_def, ofReal_integral_eq_lintegral_ofReal hfin_lhs hnn_lhs, hswap,
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs]
  have hnonneg_lhs : 0 ≤ ibgmConstCStar β γ p η := by
    rw [ibgmConstCStar_def]
    exact setIntegral_nonneg measurableSet_Ioo fun θ hθ ↦
      mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hθ.1).le) (ibgmInner_nonneg hp β γ θ hθ.1)
  have hnonneg_rhs : 0 ≤ ∫ u in Ioo (1 / η) 1,
      Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) :=
    integral_nonneg_of_ae hnn_rhs
  exact (ENNReal.ofReal_eq_ofReal_iff hnonneg_lhs hnonneg_rhs).mp hofReal

/-- Strict positivity $C^*_{\beta,\gamma,p,\eta} > 0$ for all $\beta \in \mathbb{R}$,
$\gamma > 0$, $p > 0$, and $\eta > 1$. -/
theorem ibgmConstCStar_pos {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) :
    0 < ibgmConstCStar β γ p η := by
  rw [ibgmConstCStar_eq_integral_log hγ hp hη]
  have hη0 : 0 < η := zero_lt_one.trans hη
  have h1η0 : 0 < 1 / η := one_div_pos.mpr hη0
  have h1η1 : 1 / η < 1 := (div_lt_one hη0).mpr hη
  have hint := integrableOn_ibgmConstCStar_log (β := β) hγ hp hη
  have hpos_on : ∀ u ∈ Ioo (1 / η) 1,
      0 < Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
    intro u hu
    have hu0 : 0 < u := h1η0.trans hu.1
    have hηu_gt : 1 < η * u := by have := (div_lt_iff₀ hη0).mp hu.1; linarith
    have hup : u ^ p < 1 := by simpa using Real.rpow_lt_rpow hu0.le hu.2 hp
    exact mul_pos (mul_pos (Real.log_pos hηu_gt) (Real.rpow_pos_of_pos (sub_pos.mpr hup) _))
      (Real.rpow_pos_of_pos hu0 _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact (hpos_on u hu).le) hint]
  have hsub : Ioo (1 / η) 1 ⊆ Function.support
      (fun u : ℝ ↦ Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) ∩ Ioo (1 / η) 1 :=
    fun u hu ↦ ⟨(hpos_on u hu).ne', hu⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h1η1))
    (measure_mono hsub)

/-- Strict positivity $C_{\beta,\gamma,p,\eta} > 0$ when $\gamma > 0$, $p > 0$, $\eta > 1$,
and $\beta < p\gamma$. -/
theorem ibgmConstC_pos {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) (hβ : β < p * γ) :
    0 < ibgmConstC β γ p η := by
  rw [ibgmConstC_def]
  have hsub : 0 < γ - β / p := by rw [sub_pos, div_lt_iff₀ hp]; linarith
  exact mul_pos (mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos hsub))
    (ibgmConstCStar_pos hγ hp hη)

/-- Change-of-variables representation of the IBGM mixing density on $(1, \eta)$:
$m^\sharp_{\beta,\gamma,p,\eta}(\theta) = (p C^*_{\beta,\gamma,p,\eta})^{-1} \theta^{-1}
\int_{1/\theta^p}^1 (1 - u)^{\gamma - 1} u^{-1 - \beta/p}\,du$. -/
theorem ibgmMixPDF_eq_change_var {β γ p η θ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (h1θ : 1 < θ) (hθη : θ < η) :
    ibgmMixPDF β γ p η θ =
      (p * ibgmConstCStar β γ p η)⁻¹ * θ⁻¹ *
        ∫ u in Ioo (1 / θ ^ p) 1, (1 - u) ^ (γ - 1) * u ^ (-1 - β / p) := by
  have hθ0 : 0 < θ := zero_lt_one.trans h1θ
  have h1θ0 : 0 < 1 / θ := one_div_pos.mpr hθ0
  have h1θ1 : 1 / θ < 1 := (div_lt_one hθ0).mpr h1θ
  rw [ibgmMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, h1θ, hθη⟩).elim,
    ibgmInner_eq_change_var hp h1θ0 h1θ1, Real.div_rpow zero_le_one hθ0.le p, Real.one_rpow,
    mul_inv_rev]
  ring

/-- Pointwise nonnegativity of `ibgmMixPDF β γ p η θ`. -/
theorem ibgmMixPDF_nonneg (β γ p η θ : ℝ) : 0 ≤ ibgmMixPDF β γ p η θ := by
  rw [ibgmMixPDF_apply]; split_ifs with h
  · obtain ⟨hγ, hp, hη, h1θ, _⟩ := h
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (ibgmConstCStar_pos hγ hp hη).le)
      (inv_nonneg.mpr (zero_lt_one.trans h1θ).le)) (ibgmInner_nonneg hp β γ θ h1θ)
  · exact le_rfl

/-- Measurability of `ibgmMixPDF β γ p η`. -/
theorem measurable_ibgmMixPDF (β γ p η : ℝ) : Measurable (ibgmMixPDF β γ p η) := by
  rw [ibgmMixPDF_def]
  by_cases h : 0 < γ ∧ 0 < p ∧ 1 < η
  · have heq : (fun θ : ℝ ↦ if 0 < γ ∧ 0 < p ∧ 1 < η ∧ 1 < θ ∧ θ < η then
          (ibgmConstCStar β γ p η)⁻¹ * θ⁻¹ *
            ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)
        else 0) = (Ioo 1 η).indicator fun θ : ℝ ↦
          (ibgmConstCStar β γ p η)⁻¹ * θ⁻¹ *
            ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
      ext θ; simp [indicator, mem_Ioo, h.1, h.2.1, h.2.2]
    rw [heq]
    exact ((measurable_const.mul measurable_inv).mul (measurable_ibgmInner β γ p)).indicator
      measurableSet_Ioo
  · have heq : (fun θ : ℝ ↦ if 0 < γ ∧ 0 < p ∧ 1 < η ∧ 1 < θ ∧ θ < η then
          (ibgmConstCStar β γ p η)⁻¹ * θ⁻¹ *
            ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)
        else 0) = 0 := by
      ext θ; simp only [Pi.zero_apply]
      exact ite_eq_right_iff.mpr fun hh ↦ (h ⟨hh.1, hh.2.1, hh.2.2.1⟩).elim
    rw [heq]; exact measurable_const

/-- The IBGM mixing density integrates to `1` over `ℝ` for all $\beta \in \mathbb{R}$,
$\gamma > 0$, $p > 0$, and $\eta > 1$. -/
theorem integral_ibgmMixPDF_eq_one {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) :
    ∫ θ, ibgmMixPDF β γ p η θ = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 1 η) fun θ hθ ↦ by
    rw [ibgmMixPDF_apply, ite_eq_right_iff]
    rintro ⟨_, _, _, h1, h2⟩; exact (hθ ⟨h1, h2⟩).elim]
  have hcongr : ∀ θ ∈ Ioo 1 η, ibgmMixPDF β γ p η θ =
      (ibgmConstCStar β γ p η)⁻¹ *
        (θ⁻¹ * ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := fun θ hθ ↦ by
    rw [ibgmMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hθ.1, hθ.2⟩).elim,
      mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← ibgmConstCStar_def,
    inv_mul_cancel₀ (ibgmConstCStar_pos hγ hp hη).ne']

/-- Set integral of `ibgmMixPDF β γ p η` over `(1, ∞)` equals `1`. -/
theorem setIntegral_ibgmMixPDF_Ioi_one_eq_one {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) : ∫ θ in Ioi (1 : ℝ), ibgmMixPDF β γ p η θ = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
    rw [ibgmMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, h1, _⟩; exact (hθ h1).elim]
  exact integral_ibgmMixPDF_eq_one hγ hp hη

/-- Set integral of `ibgmMixPDF β γ p η` over `(0, ∞)` equals `1`. -/
theorem setIntegral_ibgmMixPDF_Ioi_zero_eq_one {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) : ∫ θ in Ioi (0 : ℝ), ibgmMixPDF β γ p η θ = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
    rw [ibgmMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, h1, _⟩
    exact (hθ (zero_lt_one.trans h1)).elim]
  exact integral_ibgmMixPDF_eq_one hγ hp hη

/-- For $\gamma > 0$, $p > 0$, $\eta > 1$, and all $\beta \in \mathbb{R}$,
`ibgmMixMeasure β γ p η` is a probability measure. -/
theorem isProbabilityMeasure_ibgmMixMeasure {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) :
    IsProbabilityMeasure (ibgmMixMeasure β γ p η) := by
  have hint : Integrable (ibgmMixPDF β γ p η) volume := by
    by_contra hni
    have h1 := integral_ibgmMixPDF_eq_one (β := β) hγ hp hη
    rw [integral_undef hni] at h1; exact zero_ne_one h1
  refine ⟨?_⟩
  rw [ibgmMixMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (ibgmMixPDF_nonneg β γ p η)),
    integral_ibgmMixPDF_eq_one hγ hp hη, ENNReal.ofReal_one]

/-- Scaling identity for the auxiliary constant:
$C^*_{\beta/p, \gamma, 1, \eta^p} = p^2 C^*_{\beta, \gamma, p, \eta}$. -/
theorem ibgmConstCStar_scaling {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) :
    ibgmConstCStar (β / p) γ 1 (η ^ p) = p ^ 2 * ibgmConstCStar β γ p η := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  have hηp : 1 < η ^ p := by simpa using Real.rpow_lt_rpow one_pos.le hη hp
  have h1η0 : 0 < 1 / η := one_div_pos.mpr hη0
  have h1η1 : 1 / η < 1 := (div_lt_one hη0).mpr hη
  rw [ibgmConstCStar_eq_integral_log hγ one_pos hηp, ibgmConstCStar_eq_integral_log hγ hp hη]
  have hsub := setIntegral_rpow_change_var h1η0 h1η1.le hp
    (fun t : ℝ ↦ Real.log (η ^ p * t) * (1 - t ^ (1 : ℝ)) ^ (γ - 1) * t ^ (-1 - β / p))
  rw [Real.div_rpow zero_le_one hη0.le p, Real.one_rpow] at hsub
  rw [hsub, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := h1η0.trans hu.1
  rw [Real.rpow_one, ← Real.mul_rpow hη0.le hu0.le, Real.log_rpow (mul_pos hη0 hu0),
    ← Real.rpow_mul hu0.le]
  have hpow : u ^ (p - 1) * u ^ (p * (-1 - β / p)) = u ^ (-1 - β) := by
    rw [← Real.rpow_add hu0]; congr 1; field_simp [hp.ne']; ring
  calc p * u ^ (p - 1) * (p * Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) *
        u ^ (p * (-1 - β / p)))
      = p ^ 2 * (Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) *
          (u ^ (p - 1) * u ^ (p * (-1 - β / p)))) := by ring
    _ = p ^ 2 * (Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by rw [hpow]

/-- Mixing-law power scaling: if $X \sim m^\sharp_{\beta/p, \gamma, 1, \eta^p}$, then
$X^{1/p} \sim m^\sharp_{\beta, \gamma, p, \eta}$. -/
theorem hasLaw_ibgmMixMeasure_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hX : HasLaw X (ibgmMixMeasure (β / p) γ 1 (η ^ p)) P) :
    HasLaw (fun ω ↦ (X ω) ^ (1 / p)) (ibgmMixMeasure β γ p η) P := by
  have hηp : 1 < η ^ p := by simpa using Real.rpow_lt_rpow one_pos.le hη hp
  have hf : Measurable fun x : ℝ ↦ x ^ (1 / p) := by fun_prop
  have hmap : (ibgmMixMeasure (β / p) γ 1 (η ^ p)).map (fun x : ℝ ↦ x ^ (1 / p)) =
      ibgmMixMeasure β γ p η := by
    ext s hs
    rw [Measure.map_apply hf hs, ibgmMixMeasure_def, ibgmMixMeasure_def,
      withDensity_apply _ (hf hs), withDensity_apply _ hs]
    have hsupp1 : ∀ x ∉ Ioo 1 (η ^ p),
        ENNReal.ofReal (ibgmMixPDF (β / p) γ 1 (η ^ p) x) = 0 := fun x hx ↦ by
      rw [ibgmMixPDF_apply, ite_eq_right_iff.mpr fun h ↦ (hx ⟨h.2.2.2.1, h.2.2.2.2⟩).elim,
        ENNReal.ofReal_zero]
    have hsupp2 : ∀ θ ∉ Ioo 1 η, ENNReal.ofReal (ibgmMixPDF β γ p η θ) = 0 := fun θ hθ ↦ by
      rw [ibgmMixPDF_apply, ite_eq_right_iff.mpr fun h ↦ (hθ ⟨h.2.2.2.1, h.2.2.2.2⟩).elim,
        ENNReal.ofReal_zero]
    rw [← lintegral_indicator (hf hs), ← lintegral_indicator hs]
    have hrew1 : (fun x ↦ ((fun x : ℝ ↦ x ^ (1 / p)) ⁻¹' s).indicator
        (fun x ↦ ENNReal.ofReal (ibgmMixPDF (β / p) γ 1 (η ^ p) x)) x) =
        (Ioo 1 (η ^ p)).indicator fun x ↦
          ((fun x : ℝ ↦ x ^ (1 / p)) ⁻¹' s).indicator
            (fun x ↦ ENNReal.ofReal (ibgmMixPDF (β / p) γ 1 (η ^ p) x)) x := by
      ext x; by_cases hx : x ∈ Ioo 1 (η ^ p)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        by_cases hxs : x ∈ (fun x : ℝ ↦ x ^ (1 / p)) ⁻¹' s
        · rw [indicator_of_mem hxs, hsupp1 x hx]
        · rw [indicator_of_notMem hxs]
    have hrew2 : (fun θ ↦ s.indicator (fun θ ↦ ENNReal.ofReal (ibgmMixPDF β γ p η θ)) θ) =
        (Ioo 1 η).indicator fun θ ↦
          s.indicator (fun θ ↦ ENNReal.ofReal (ibgmMixPDF β γ p η θ)) θ := by
      ext θ; by_cases hθ : θ ∈ Ioo 1 η
      · rw [indicator_of_mem hθ]
      · rw [indicator_of_notMem hθ]
        by_cases hθs : θ ∈ s
        · rw [indicator_of_mem hθs, hsupp2 θ hθ]
        · rw [indicator_of_notMem hθs]
    rw [hrew1, lintegral_indicator measurableSet_Ioo, hrew2, lintegral_indicator measurableSet_Ioo]
    have hsub := setLIntegral_rpow_change_var one_pos hη.le hp
      (fun x ↦ ((fun x : ℝ ↦ x ^ (1 / p)) ⁻¹' s).indicator
        (fun x ↦ ENNReal.ofReal (ibgmMixPDF (β / p) γ 1 (η ^ p) x)) x)
    rw [Real.one_rpow] at hsub
    rw [hsub]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
    have hθp_inv : (θ ^ p) ^ (1 / p) = θ := by
      rw [← Real.rpow_mul hθ0.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    have hθp_mem : θ ^ p ∈ Ioo 1 (η ^ p) :=
      ⟨by simpa using Real.rpow_lt_rpow one_pos.le hθ.1 hp,
        Real.rpow_lt_rpow hθ0.le hθ.2 hp⟩
    by_cases hθs : θ ∈ s
    · have hpre : θ ^ p ∈ (fun x : ℝ ↦ x ^ (1 / p)) ⁻¹' s := by
        rw [mem_preimage, hθp_inv]; exact hθs
      rw [indicator_of_mem hpre, indicator_of_mem hθs,
        ← ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg hθ0.le _))]
      congr 1
      rw [ibgmMixPDF_eq_change_var hγ hp hη hθ.1 hθ.2,
        ibgmMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦
          (hn ⟨hγ, one_pos, hηp, hθp_mem.1, hθp_mem.2⟩).elim,
        ibgmConstCStar_scaling hγ hp hη]
      have hcongr_u : ∀ u ∈ Ioo (1 / θ ^ p) 1,
          (1 - u ^ (1 : ℝ)) ^ (γ - 1) * u ^ (-1 - β / p) =
            (1 - u) ^ (γ - 1) * u ^ (-1 - β / p) := fun u _ ↦ by rw [Real.rpow_one]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_u]
      have hθpow : θ ^ (p - 1) * (θ ^ p)⁻¹ = θ⁻¹ := by
        rw [← Real.rpow_neg hθ0.le, ← Real.rpow_add hθ0,
          show p - 1 + -p = -1 by ring, Real.rpow_neg_one]
      have hpne : p ≠ 0 := hp.ne'
      have hCne : ibgmConstCStar β γ p η ≠ 0 := (ibgmConstCStar_pos hγ hp hη).ne'
      calc p * θ ^ (p - 1) * ((p ^ 2 * ibgmConstCStar β γ p η)⁻¹ * (θ ^ p)⁻¹ *
            ∫ u in Ioo (1 / θ ^ p) 1, (1 - u) ^ (γ - 1) * u ^ (-1 - β / p))
          = (p * (p ^ 2 * ibgmConstCStar β γ p η)⁻¹) * (θ ^ (p - 1) * (θ ^ p)⁻¹) *
              ∫ u in Ioo (1 / θ ^ p) 1, (1 - u) ^ (γ - 1) * u ^ (-1 - β / p) := by ring
        _ = (p * ibgmConstCStar β γ p η)⁻¹ * θ⁻¹ *
              ∫ u in Ioo (1 / θ ^ p) 1, (1 - u) ^ (γ - 1) * u ^ (-1 - β / p) := by
            rw [hθpow]; field_simp [hpne, hCne]
    · have hpre : θ ^ p ∉ (fun x : ℝ ↦ x ^ (1 / p)) ⁻¹' s := by
        rw [mem_preimage, hθp_inv]; exact hθs
      rw [indicator_of_notMem hpre, indicator_of_notMem hθs, mul_zero]
  rw [← hmap]
  exact (hasLaw_map hf.aemeasurable).fun_comp hX

/-- GGSM density representation of $\mathrm{IBGM}(\beta, \gamma, p, \eta)$:
$f^\sharp_{\beta,\gamma,p,\eta}(v) = \mathrm{ggsmPDF}(p\gamma - \beta, p,
m^\sharp_{\beta,\gamma,p,\eta})(v)$. -/
theorem ibgmPDF_eq_ggsmPDF {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) (hβ : β < p * γ)
    (v : ℝ) : ibgmPDF β γ p η v = ggsmPDF (p * γ - β) p (ibgmMixPDF β γ p η) v := by
  have hα : 0 < p * γ - β := sub_pos.mpr hβ
  rcases le_or_gt v 0 with hv | hv
  · have hnd : ¬ (0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < v) :=
      fun ⟨_, _, _, _, hv'⟩ ↦ not_lt_of_ge hv hv'
    rw [ibgmPDF_apply, ite_eq_right_iff.mpr fun h ↦ (hnd h).elim, ggsmPDF_of_nonpos _ hv]
  · rw [ibgmPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hβ, hv⟩).elim,
      ggsmPDF_apply, ← integral_const_mul]
    have hsupp : ∀ θ,
        (Ioi (0 : ℝ)).indicator (fun θ ↦ ggaPDF (p * γ - β) p (θ ^ p) v * ibgmMixPDF β γ p η θ) θ =
        (Ioo 1 η).indicator (fun θ ↦ (ibgmConstC β γ p η)⁻¹ * v ^ (p * γ - β - 1) *
          (θ ^ (p * γ - β - 1) * Real.exp (-(v ^ p * θ ^ p)) *
            ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))) θ := by
      intro θ
      by_cases hθ : θ ∈ Ioo 1 η
      · have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
        rw [indicator_of_mem hθ0, indicator_of_mem hθ,
          ggaPDF_of_pos hα hp (Real.rpow_pos_of_pos hθ0 p) hv,
          ibgmMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hθ.1, hθ.2⟩).elim,
          ibgmConstC_def, ← Real.rpow_mul hθ0.le, mul_div_cancel₀ _ hp.ne']
        have hdiv : (p * γ - β) / p = γ - β / p := by field_simp [hp.ne']
        have hθcomb : θ ^ (p * γ - β) * θ⁻¹ = θ ^ (p * γ - β - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hθ0]; congr 1
        rw [hdiv]
        have hpne : p ≠ 0 := hp.ne'
        have hGne : Real.Gamma (γ - β / p) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by rw [← hdiv]; exact div_pos hα hp)).ne'
        have hCne : ibgmConstCStar β γ p η ≠ 0 := (ibgmConstCStar_pos hγ hp hη).ne'
        calc p * θ ^ (p * γ - β) / Real.Gamma (γ - β / p) * v ^ (p * γ - β - 1) *
              Real.exp (-(v ^ p * θ ^ p)) *
              ((ibgmConstCStar β γ p η)⁻¹ * θ⁻¹ *
                ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))
            = (p / Real.Gamma (γ - β / p) * (ibgmConstCStar β γ p η)⁻¹) *
                v ^ (p * γ - β - 1) *
                ((θ ^ (p * γ - β) * θ⁻¹) * Real.exp (-(v ^ p * θ ^ p)) *
                  ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by ring
          _ = (p⁻¹ * Real.Gamma (γ - β / p) * ibgmConstCStar β γ p η)⁻¹ *
                v ^ (p * γ - β - 1) *
                (θ ^ (p * γ - β - 1) * Real.exp (-(v ^ p * θ ^ p)) *
                  ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by
              rw [hθcomb]; field_simp [hpne, hGne, hCne]
      · rw [indicator_of_notMem hθ]
        by_cases hθ0 : 0 < θ
        · rw [indicator_of_mem hθ0, ibgmMixPDF_apply,
            ite_eq_right_iff.mpr fun h ↦ (hθ ⟨h.2.2.2.1, h.2.2.2.2⟩).elim, mul_zero]
        · rw [indicator_of_notMem hθ0]
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ (hsupp θ).symm)

/-- Measure-level GGSM identity
`ibgmMeasure β γ p η = ggsmMeasure (p * γ - β) p (ibgmMixPDF β γ p η)`. -/
theorem ibgmMeasure_eq_ggsmMeasure {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    ibgmMeasure β γ p η = ggsmMeasure (p * γ - β) p (ibgmMixPDF β γ p η) := by
  rw [ibgmMeasure_def, ggsmMeasure_def]; congr 1; ext v
  rw [ibgmPDF_eq_ggsmPDF hγ hp hη hβ v]

/-- Pointwise nonnegativity of `ibgmPDF β γ p η v`. -/
theorem ibgmPDF_nonneg (β γ p η v : ℝ) : 0 ≤ ibgmPDF β γ p η v := by
  by_cases h : 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ
  · rw [ibgmPDF_eq_ggsmPDF h.1 h.2.1 h.2.2.1 h.2.2.2 v]
    exact ggsmPDF_nonneg (ibgmMixPDF_nonneg β γ p η) v
  · rw [ibgmPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩).elim]

/-- Measurability of `ibgmPDF β γ p η`. -/
theorem measurable_ibgmPDF (β γ p η : ℝ) : Measurable (ibgmPDF β γ p η) := by
  by_cases h : 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ
  · have heq : ibgmPDF β γ p η = ggsmPDF (p * γ - β) p (ibgmMixPDF β γ p η) := by
      ext v; exact ibgmPDF_eq_ggsmPDF h.1 h.2.1 h.2.2.1 h.2.2.2 v
    rw [heq]; exact measurable_ggsmPDF (measurable_ibgmMixPDF β γ p η)
  · have heq : ibgmPDF β γ p η = 0 := by
      ext v; simp only [Pi.zero_apply, ibgmPDF_apply]
      exact ite_eq_right_iff.mpr fun hh ↦ (h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩).elim
    rw [heq]; exact measurable_const

/-- For $\gamma > 0$, $p > 0$, $\eta > 1$, and $\beta < p\gamma$, `ibgmMeasure β γ p η` is a
probability measure. -/
theorem isProbabilityMeasure_ibgmMeasure {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) : IsProbabilityMeasure (ibgmMeasure β γ p η) := by
  rw [ibgmMeasure_eq_ggsmMeasure hγ hp hη hβ]
  exact isProbabilityMeasure_ggsmMeasure (sub_pos.mpr hβ) hp (measurable_ibgmMixPDF β γ p η)
    (ibgmMixPDF_nonneg β γ p η) (setIntegral_ibgmMixPDF_Ioi_zero_eq_one hγ hp hη)

/-- The density `ibgmPDF β γ p η` integrates to `1` over `ℝ`. -/
theorem integral_ibgmPDF_eq_one {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) : ∫ v, ibgmPDF β γ p η v = 1 := by
  simp_rw [ibgmPDF_eq_ggsmPDF hγ hp hη hβ]
  exact integral_ggsmPDF_eq_one (sub_pos.mpr hβ) hp (measurable_ibgmMixPDF β γ p η)
    (ibgmMixPDF_nonneg β γ p η) (setIntegral_ibgmMixPDF_Ioi_zero_eq_one hγ hp hη)

/-! ### Section 2: Integer-$\gamma$ Expansions (Equations (7), (8), and $C^*$) -/

private theorem setIntegral_rpow_Ioo_inv_one {θ : ℝ} (hθ : 1 < θ) (s : ℝ) :
    ∫ u in Ioo (1 / θ) 1, u ^ (s - 1) = rpowQuot θ (-s) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have h1θ0 : 0 < 1 / θ := one_div_pos.mpr hθ0
  have h1θ1 : 1 / θ ≤ 1 := (div_le_one hθ0).mpr hθ.le
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1θ1]
  by_cases hs : s = 0
  · subst hs
    rw [neg_zero, rpowQuot_zero, zero_sub,
      intervalIntegral.integral_congr fun u _ ↦ Real.rpow_neg_one u,
      integral_inv_of_pos h1θ0 one_pos, one_div_one_div]
  · have h0 : (0 : ℝ) ∉ uIcc (1 / θ) 1 := by
      rw [uIcc_of_le h1θ1, mem_Icc]; intro h; linarith [h.1]
    have hne : s - 1 ≠ -1 := fun h ↦ hs (by linarith)
    rw [integral_rpow (Or.inr ⟨hne, h0⟩), sub_add_cancel, Real.one_rpow,
      Real.div_rpow zero_le_one hθ0.le s, Real.one_rpow, one_div (θ ^ s),
      ← Real.rpow_neg hθ0.le, rpowQuot_of_ne_zero θ (neg_ne_zero.mpr hs)]
    field_simp [hs]; ring

private theorem ibgmInner_nat_eq {β p θ : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hθ : 1 < θ) :
    ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β) =
      ∑ k ∈ Finset.range γ,
        (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * rpowQuot θ (β - p * k) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have h1θ0 : 0 < 1 / θ := one_div_pos.mpr hθ0
  have h1θ1 : 1 / θ ≤ 1 := (div_le_one hθ0).mpr hθ.le
  have hγ_sub : (γ : ℝ) - 1 = ((γ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hγ, Nat.cast_one]
  have hcongr : ∀ u ∈ Ioo (1 / θ) 1,
      (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β) =
        ∑ k ∈ Finset.range γ,
          ((Nat.choose (γ - 1) k : ℝ) * (-1) ^ k) * u ^ ((p * k - β) - 1) := by
    intro u hu
    have hu0 : 0 < u := h1θ0.trans hu.1
    rw [hγ_sub, Real.rpow_natCast, sub_eq_neg_add, add_pow]
    have hrg : γ - 1 + 1 = γ := Nat.sub_add_cancel hγ
    rw [hrg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Real.rpow_natCast (u ^ p),
      ← Real.rpow_mul hu0.le]
    have hupow : u ^ (p * (k : ℝ)) * u ^ (-1 - β) = u ^ ((p * k - β) - 1) := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    calc (-1) ^ k * u ^ (p * (k : ℝ)) * ↑((γ - 1).choose k) * u ^ (-1 - β)
        = (↑((γ - 1).choose k) * (-1) ^ k) * (u ^ (p * (k : ℝ)) * u ^ (-1 - β)) := by ring
      _ = (↑((γ - 1).choose k) * (-1) ^ k) * u ^ ((p * k - β) - 1) := by rw [hupow]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, setIntegral_rpow_Ioo_inv_one hθ (p * k - β)]
    have hneg : -(p * (k : ℝ) - β) = β - p * k := by ring
    rw [hneg]
  · intro k _
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ ((p * (k : ℝ) - β) - 1)) (uIcc (1 / θ) 1) := by
      rw [uIcc_of_le h1θ1]
      exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦
        Or.inl (h1θ0.trans_le hu.1).ne'
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le h1θ1).mp
      hcont.intervalIntegrable).const_mul _

/-- Integer-$\gamma$ binomial expansion of the IBGM mixing density on $(1, \eta)$ (eq. (7)):
$m^\sharp_{\beta,\gamma,p,\eta}(\theta) = (C^*_{\beta,\gamma,p,\eta})^{-1}
\sum_{k=0}^{\gamma-1} \binom{\gamma-1}{k} (-1)^k \theta^{-1} \mathrm{rpowQuot}(\theta, \beta - pk)$.
-/
theorem ibgmMixPDF_nat_eq {β p η θ : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (h1θ : 1 < θ) (hθη : θ < η) :
    ibgmMixPDF β (γ : ℝ) p η θ =
      (ibgmConstCStar β (γ : ℝ) p η)⁻¹ *
        ∑ k ∈ Finset.range γ,
          (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * θ⁻¹ * rpowQuot θ (β - p * k) := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [ibgmMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγpos, hp, hη, h1θ, hθη⟩).elim,
    ibgmInner_nat_eq hγ h1θ, mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Closed-form CDF formula $M^\sharp_{\beta,\gamma,p,\eta}(y)$ for integer $\gamma \ge 1$
(eq. (8) of `arXiv:2203.00635v1`). -/
def ibgmMixCDF (β : ℝ) (γ : ℕ) (p η y : ℝ) : ℝ :=
  (ibgmConstCStar β (γ : ℝ) p η)⁻¹ *
    ∑ k ∈ Finset.range γ, (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * ibgmLogTerm y (p * k - β)

theorem ibgmMixCDF_def (β : ℝ) (γ : ℕ) (p η : ℝ) :
    ibgmMixCDF β γ p η = fun y ↦
      (ibgmConstCStar β (γ : ℝ) p η)⁻¹ *
        ∑ k ∈ Finset.range γ,
          (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * ibgmLogTerm y (p * k - β) := by rfl

@[simp, grind =]
theorem ibgmMixCDF_apply (β : ℝ) (γ : ℕ) (p η y : ℝ) :
    ibgmMixCDF β γ p η y =
      (ibgmConstCStar β (γ : ℝ) p η)⁻¹ *
        ∑ k ∈ Finset.range γ,
          (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * ibgmLogTerm y (p * k - β) := by rfl

private theorem setIntegral_inv_mul_rpowQuot {y : ℝ} (hy : 1 < y) (s : ℝ) :
    ∫ θ in Ioo 1 y, θ⁻¹ * rpowQuot θ (-s) = ibgmLogTerm y s := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  by_cases hs : s = 0
  · subst hs
    simp only [neg_zero, rpowQuot_zero, ibgmLogTerm_zero]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le]
    have hF : ∀ θ ∈ uIcc 1 y,
        HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 / 2) (θ⁻¹ * Real.log θ) θ := by
      intro θ hθ
      rw [uIcc_of_le hy.le] at hθ
      have hθ0 : θ ≠ 0 := (zero_lt_one.trans_le hθ.1).ne'
      have hd := ((Real.hasDerivAt_log hθ0).pow 2).div_const 2
      convert hd using 1; ring
    have hcont : ContinuousOn (fun θ : ℝ ↦ θ⁻¹ * Real.log θ) (uIcc 1 y) := by
      rw [uIcc_of_le hy.le]
      exact (continuousOn_inv₀.mono fun θ (hθ : θ ∈ Icc 1 y) ↦
        (zero_lt_one.trans_le hθ.1).ne').mul
        (Real.continuousOn_log.mono fun θ (hθ : θ ∈ Icc 1 y) ↦
          (zero_lt_one.trans_le hθ.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    simp
  · rw [ibgmLogTerm_of_ne_zero y hs]
    have hcongr : ∀ θ ∈ Ioo 1 y,
        θ⁻¹ * rpowQuot θ (-s) = s⁻¹ * (θ ^ (-1 : ℝ) - θ ^ (-s - 1)) := by
      intro θ hθ
      have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
      rw [rpowQuot_of_ne_zero θ (neg_ne_zero.mpr hs), Real.rpow_neg_one]
      have hsplit : θ ^ (-s - 1) = θ ^ (-s) * θ⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hθ0, Real.rpow_neg_one]
      rw [hsplit]; field_simp [hs]; ring
    have hint1 : IntegrableOn (fun θ : ℝ ↦ θ ^ (-1 : ℝ)) (Ioo 1 y) := by
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).mp
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hy.le]
      exact ContinuousOn.rpow_const continuousOn_id fun θ hθ ↦
        Or.inl (zero_lt_one.trans_le hθ.1).ne'
    have hint2 : IntegrableOn (fun θ : ℝ ↦ θ ^ (-s - 1)) (Ioo 1 y) := by
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).mp
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hy.le]
      exact ContinuousOn.rpow_const continuousOn_id fun θ hθ ↦
        Or.inl (zero_lt_one.trans_le hθ.1).ne'
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_sub hint1 hint2, setIntegral_rpow_Ioo_one hy (-1),
      setIntegral_rpow_Ioo_one hy (-s - 1), neg_add_cancel, rpowQuot_zero,
      show -s - 1 + 1 = -s by ring, rpowQuot_of_ne_zero y (neg_ne_zero.mpr hs)]
    field_simp [hs]; ring

/-- Closed-form CDF identity on $(1, \eta)$ for integer $\gamma \ge 1$ (eq. (8)):
$\int_1^y m^\sharp_{\beta,\gamma,p,\eta}(\theta)\,d\theta = M^\sharp_{\beta,\gamma,p,\eta}(y)$. -/
theorem setIntegral_ibgmMixPDF_eq_ibgmMixCDF {β p η y : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p)
    (hη : 1 < η) (h1y : 1 < y) (hyη : y ≤ η) :
    ∫ θ in Ioo 1 y, ibgmMixPDF β (γ : ℝ) p η θ = ibgmMixCDF β γ p η y := by
  rw [ibgmMixCDF_apply]
  have hcongr : ∀ θ ∈ Ioo 1 y, ibgmMixPDF β (γ : ℝ) p η θ =
      (ibgmConstCStar β (γ : ℝ) p η)⁻¹ *
        ∑ k ∈ Finset.range γ,
          ((Nat.choose (γ - 1) k : ℝ) * (-1) ^ k) * (θ⁻¹ * rpowQuot θ (-(p * k - β))) := by
    intro θ hθ
    rw [ibgmMixPDF_nat_eq hγ hp hη hθ.1 (hθ.2.trans_le hyη)]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : -(p * (k : ℝ) - β) = β - p * k := by ring
    rw [hneg]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, setIntegral_inv_mul_rpowQuot h1y (p * k - β)]
  · intro k _
    have hinv : ContinuousOn (fun θ : ℝ ↦ θ⁻¹) (Icc 1 y) :=
      continuousOn_inv₀.mono fun θ hθ ↦ (zero_lt_one.trans_le hθ.1).ne'
    have hcont : ContinuousOn (fun θ : ℝ ↦ θ⁻¹ * rpowQuot θ (-(p * k - β))) (uIcc 1 y) := by
      rw [uIcc_of_le h1y.le]
      by_cases hs : -(p * (k : ℝ) - β) = 0
      · simp only [hs, rpowQuot_zero]
        exact hinv.mul (Real.continuousOn_log.mono fun θ hθ ↦ (zero_lt_one.trans_le hθ.1).ne')
      · simp only [rpowQuot_of_ne_zero _ hs]
        exact hinv.mul (((ContinuousOn.rpow_const continuousOn_id fun θ (hθ : θ ∈ Icc 1 y) ↦
          Or.inl (zero_lt_one.trans_le hθ.1).ne').sub continuousOn_const).div_const _)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le h1y.le).mp
      hcont.intervalIntegrable).const_mul _

/-- Closed-form finite-sum formula for $C^*_{\beta,\gamma,p,\eta}$ when
$\gamma \in \{1, 2, \dots\}$:
$C^*_{\beta,\gamma,p,\eta} = \sum_{k=0}^{\gamma-1} \binom{\gamma-1}{k} (-1)^k
\mathrm{ibgmLogTerm}(\eta, pk - \beta)$. -/
theorem ibgmConstCStar_nat_eq {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p)
    (hη : 1 < η) :
    ibgmConstCStar β (γ : ℝ) p η =
      ∑ k ∈ Finset.range γ,
        (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * ibgmLogTerm η (p * k - β) := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h1 := setIntegral_ibgmMixPDF_eq_ibgmMixCDF (β := β) hγ hp hη hη le_rfl
  have hmass : ∫ θ in Ioo 1 η, ibgmMixPDF β (γ : ℝ) p η θ = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
      rw [ibgmMixPDF_apply, ite_eq_right_iff]
      rintro ⟨_, _, _, h1, h2⟩; exact (hθ ⟨h1, h2⟩).elim]
    exact integral_ibgmMixPDF_eq_one hγpos hp hη
  rw [hmass, ibgmMixCDF_apply] at h1
  have hCpos : ibgmConstCStar β (γ : ℝ) p η ≠ 0 := (ibgmConstCStar_pos hγpos hp hη).ne'
  have hmul := congrArg (ibgmConstCStar β (γ : ℝ) p η * ·) h1
  rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hCpos, one_mul] at hmul

end Papers.arxiv_2203_00635
