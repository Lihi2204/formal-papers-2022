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
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2203_00635.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments

/-!
# Generalized Gamma Scale Mixtures, Power-Law Proposals, and Difference Generalized Gamma Laws

Complete formalization under standard Lean axioms of generalized gamma (`GGa`) and generalized
gamma scale mixture (`GGSM`) laws, the power-law proposal family $\ell_{\delta,\eta}$ and its
inverse-transform sampler, and the difference generalized gamma (`DGGa`) distribution from
`arXiv:2203.00635v1`.

## Main declarations

- **Generalized gamma laws**: `Papers.arxiv_2203_00635.ggaPDF_of_pos`,
  `Papers.arxiv_2203_00635.ggaMeasure_eq_withDensity`,
  `Papers.arxiv_2203_00635.isProbabilityMeasure_ggaMeasure`,
  `Papers.arxiv_2203_00635.ggaMeasure_one_eq_gammaMeasure`,
  `Papers.arxiv_2203_00635.hasLaw_ggaMeasure_of_gammaMeasure`,
  `Papers.arxiv_2203_00635.integral_rpow_ggaMeasure`,
  `Papers.arxiv_2203_00635.integral_rpow_ggaMeasure_rpow`.
- **GGSM densities, direct simulation, and rejection sampling**:
  `Papers.arxiv_2203_00635.integral_ggsmPDF_eq_one`,
  `Papers.arxiv_2203_00635.isProbabilityMeasure_ggsmMeasure`,
  `Papers.arxiv_2203_00635.hasLaw_ggsmMeasure`,
  `Papers.arxiv_2203_00635.ggsmPDF_le_ggsmEnvelopeConst_mul_ggaPDF`,
  `Papers.arxiv_2203_00635.one_le_ggsmEnvelopeConst`,
  `Papers.arxiv_2203_00635.ggsmEnvelopeConst_mul_ggaPDF_mul_ggsmAcceptRatio`,
  `Papers.arxiv_2203_00635.ggsmAcceptProb_eq`,
  `Papers.arxiv_2203_00635.ggsmRejectProb_eq`,
  `Papers.arxiv_2203_00635.ggsmAcceptedCondLaw_eq`,
  `Papers.arxiv_2203_00635.ggsmRejectProb_ne_inv_envelopeConst_example`.
- **Power-law proposal family $\ell_{\delta,\eta}$**:
  `Papers.arxiv_2203_00635.rpowQuot_pos`, `Papers.arxiv_2203_00635.tendsto_rpowQuot_zero`,
  `Papers.arxiv_2203_00635.setIntegral_rpow_Ioo_one`,
  `Papers.arxiv_2203_00635.integral_powerMixPDF_eq_one`,
  `Papers.arxiv_2203_00635.isProbabilityMeasure_powerMixMeasure`,
  `Papers.arxiv_2203_00635.hasLaw_powerMixSampler`.
- **Difference generalized gamma laws**:
  `Papers.arxiv_2203_00635.integral_diffScalePDF_cdf_eq_one`,
  `Papers.arxiv_2203_00635.dggaPDF_eq_diffScalePDF`,
  `Papers.arxiv_2203_00635.dggaPDF_eq_setIntegral_Ioo`,
  `Papers.arxiv_2203_00635.igaMixPDF_zero_one_one`,
  `Papers.arxiv_2203_00635.dggaPDF_eq_ggsmPDF`,
  `Papers.arxiv_2203_00635.isProbabilityMeasure_dggaMeasure`,
  `Papers.arxiv_2203_00635.hasLaw_dggaMeasure`.

## Source correspondence

- `Grabchak_Sabino_PTSOUPTSArxiv.tex` (`arXiv:2203.00635v1`), §2 (, L109–154,
  L213–222; §2.3 , L470–490) and §5 (L1018–1020).

## Formalization Notes

- In §2 following Algorithm GGSM2 (L153 of `arXiv:2203.00635v1`), the prose states that "the
  probability of rejection on a given iteration is given by $1/V$"; in fact $1/V$ is the
  single-iteration *acceptance* probability (`ggsmAcceptProb_eq`), while the single-iteration
  *rejection* probability is $1 - 1/V$ (`ggsmRejectProb_eq`), verified on a concrete mixing density
  with $V = e - 1$ in `ggsmRejectProb_ne_inv_envelopeConst_example`.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Generalized Gamma (`GGa`) Distribution -/

/-- Closed-form evaluation of `ggaPDF γ p θ u` on the positive half-line for valid parameters. -/
theorem ggaPDF_of_pos {γ p θ u : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hθ : 0 < θ) (hu : 0 < u) :
    ggaPDF γ p θ u =
      p * θ ^ (γ / p) / Real.Gamma (γ / p) * u ^ (γ - 1) * Real.exp (-(u ^ p * θ)) := by
  have hs : 0 < θ ^ (-1 / p) := Real.rpow_pos_of_pos hθ _
  rw [ggaPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hθ⟩).elim,
    TauCeti.Probability.generalizedGammaPDFReal_of_pos (div_pos hγ hp) hp.ne' hs hu,
    abs_of_pos hp, div_mul_cancel₀ γ hp.ne']
  have hdiv : u / θ ^ (-1 / p) = u * θ ^ (1 / p) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hθ.le]; congr 2; ring
  have hexp : (u / θ ^ (-1 / p)) ^ p = u ^ p * θ := by
    rw [hdiv, Real.mul_rpow hu.le (Real.rpow_nonneg hθ.le _), ← Real.rpow_mul hθ.le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have hpow : (u / θ ^ (-1 / p)) ^ (γ - 1) = u ^ (γ - 1) * θ ^ ((γ - 1) / p) := by
    rw [hdiv, Real.mul_rpow hu.le (Real.rpow_nonneg hθ.le _), ← Real.rpow_mul hθ.le]
    congr 2; ring
  have hθcomb : θ ^ ((γ - 1) / p) / θ ^ (-1 / p) = θ ^ (γ / p) := by
    rw [← Real.rpow_sub hθ]; congr 1; ring
  rw [hexp, hpow]
  calc p / (θ ^ (-1 / p) * Real.Gamma (γ / p)) * (u ^ (γ - 1) * θ ^ ((γ - 1) / p)) *
        Real.exp (-(u ^ p * θ))
      = p * (θ ^ ((γ - 1) / p) / θ ^ (-1 / p)) / Real.Gamma (γ / p) * u ^ (γ - 1) *
          Real.exp (-(u ^ p * θ)) := by ring
    _ = p * θ ^ (γ / p) / Real.Gamma (γ / p) * u ^ (γ - 1) * Real.exp (-(u ^ p * θ)) := by
          rw [hθcomb]

/-- `ggaPDF` vanishes on the nonpositive half-line. -/
theorem ggaPDF_of_nonpos {γ p θ u : ℝ} (hu : u ≤ 0) : ggaPDF γ p θ u = 0 := by
  rw [ggaPDF_apply]; split_ifs
  · exact TauCeti.Probability.generalizedGammaPDFReal_of_nonpos hu
  · rfl

/-- Pointwise nonnegativity of `ggaPDF`. -/
theorem ggaPDF_nonneg (γ p θ u : ℝ) : 0 ≤ ggaPDF γ p θ u := by
  rw [ggaPDF_apply]; split_ifs
  · exact TauCeti.Probability.generalizedGammaPDFReal_nonneg _ _ _ _
  · exact le_rfl

private theorem measurable_uncurry_ggaPDF (γ p : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ ggaPDF γ p q.1 q.2 := by
  by_cases hγp : 0 < γ ∧ 0 < p
  · have hS : MeasurableSet {q : ℝ × ℝ | 0 < q.1} :=
      measurableSet_lt measurable_const measurable_fst
    have harg : Measurable fun q : ℝ × ℝ ↦
        ((γ / p, p, q.1 ^ (-1 / p)), q.2) := by fun_prop
    have hinner : Measurable fun q : ℝ × ℝ ↦
        TauCeti.Probability.generalizedGammaPDFReal (γ / p) p (q.1 ^ (-1 / p)) q.2 :=
      TauCeti.Probability.measurable_uncurry_generalizedGammaPDFReal.comp harg
    convert hinner.indicator hS with q
    by_cases hq : 0 < q.1
    · rw [ggaPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγp.1, hγp.2, hq⟩).elim,
        indicator_of_mem hq]
    · rw [ggaPDF_apply, ite_eq_right_iff.mpr fun hp ↦ (hq hp.2.2).elim,
        indicator_of_notMem hq]
  · have hzero : (fun q : ℝ × ℝ ↦ ggaPDF γ p q.1 q.2) = 0 := by
      ext q
      exact (ggaPDF_apply γ p q.1 q.2).trans
        (ite_eq_right_iff.mpr fun h ↦ (hγp ⟨h.1, h.2.1⟩).elim)
    rw [hzero]; exact measurable_const

/-- Measurability of `ggaPDF γ p θ`. -/
theorem measurable_ggaPDF (γ p θ : ℝ) : Measurable (ggaPDF γ p θ) :=
  (measurable_uncurry_ggaPDF γ p).comp (by fun_prop : Measurable fun u : ℝ ↦ (θ, u))

/-- Lebesgue `withDensity` representation of `ggaMeasure γ p θ`. -/
theorem ggaMeasure_eq_withDensity (γ p θ : ℝ) :
    ggaMeasure γ p θ = volume.withDensity fun u ↦ ENNReal.ofReal (ggaPDF γ p θ u) := by
  rw [ggaMeasure_def]; split_ifs with h
  · rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity]
    congr 1; ext u
    rw [TauCeti.Probability.generalizedGammaPDF_eq_ofReal, ggaPDF_apply,
      ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
  · have hzero : (fun u ↦ ENNReal.ofReal (ggaPDF γ p θ u)) = 0 := by
      ext u; simp [ggaPDF_apply, h]
    rw [hzero, withDensity_zero]

/-- For positive parameters, `ggaMeasure γ p θ` is a probability measure. -/
theorem isProbabilityMeasure_ggaMeasure {γ p θ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hθ : 0 < θ) :
    IsProbabilityMeasure (ggaMeasure γ p θ) := by
  rw [ggaMeasure_of_pos hγ hp hθ]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure
    (div_pos hγ hp) hp.ne' (Real.rpow_pos_of_pos hθ _)

/-- The density `ggaPDF γ p θ` integrates to `1` over `ℝ` for positive parameters. -/
theorem integral_ggaPDF_eq_one {γ p θ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hθ : 0 < θ) :
    ∫ u, ggaPDF γ p θ u = 1 := by
  have _ := isProbabilityMeasure_ggaMeasure hγ hp hθ
  have hmeas := ggaMeasure_eq_withDensity γ p θ
  have hint := TauCeti.Probability.integrable_of_eq_withDensity hmeas
    (measurable_ggaPDF γ p θ).aemeasurable (ae_of_all _ (ggaPDF_nonneg γ p θ))
  have hreal : (ggaMeasure γ p θ).real univ = 1 := probReal_univ
  rwa [hmeas, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (ggaPDF_nonneg γ p θ)) MeasurableSet.univ hint.integrableOn.aemeasurable,
    Measure.restrict_univ] at hreal

/-- When $p = 1$, `ggaMeasure γ 1 θ` coincides with `ProbabilityTheory.gammaMeasure γ θ`. -/
theorem ggaMeasure_one_eq_gammaMeasure {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    ggaMeasure γ 1 θ = ProbabilityTheory.gammaMeasure γ θ := by
  rw [ggaMeasure_of_pos hγ zero_lt_one hθ, div_one, neg_div, div_one,
    TauCeti.Probability.generalizedGammaMeasure_one hγ (Real.rpow_pos_of_pos hθ _),
    Real.rpow_neg_one, inv_inv]

/-- Power-scale transformation turning $X \sim \mathrm{Ga}(\gamma/p, 1)$ into
$(X / \theta)^{1/p} \sim \mathrm{GGa}(\gamma, p, \theta)$. -/
theorem hasLaw_ggaMeasure_of_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {γ p θ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hθ : 0 < θ)
    (hX : HasLaw X (ProbabilityTheory.gammaMeasure (γ / p) 1) P) :
    HasLaw (fun ω ↦ (X ω / θ) ^ (1 / p)) (ggaMeasure γ p θ) P := by
  rw [ggaMeasure_of_pos hγ hp hθ]
  refine (TauCeti.Probability.hasLaw_generalizedGammaMeasure_of_hasLaw_gammaMeasure
    (s := θ ^ (-1 / p)) (div_pos hγ hp) hp.ne' (Real.rpow_pos_of_pos hθ _) hX).congr ?_
  have hXpos : ∀ᵐ ω ∂P, 0 < X ω :=
    (ae_map_iff hX.aemeasurable measurableSet_Ioi).mp
      (hX.map_eq.symm ▸ TauCeti.Probability.ae_pos_gammaMeasure (γ / p) 1)
  filter_upwards [hXpos] with ω hω
  rw [div_eq_mul_inv, Real.mul_rpow hω.le (inv_nonneg.mpr hθ.le), Real.inv_rpow hθ.le,
    ← Real.rpow_neg hθ.le, mul_comm, one_div]
  congr 2; ring

/-- Exact integrability criterion for real-power moments under `ggaMeasure γ p θ`. -/
theorem integrable_rpow_ggaMeasure_iff {γ p θ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hθ : 0 < θ)
    (ξ : ℝ) : Integrable (fun u : ℝ ↦ u ^ ξ) (ggaMeasure γ p θ) ↔ -γ < ξ := by
  rw [ggaMeasure_of_pos hγ hp hθ,
    TauCeti.Probability.integrable_rpow_generalizedGammaMeasure_iff
      (div_pos hγ hp) (Real.rpow_pos_of_pos hθ _) ξ, ← add_div, div_pos_iff_of_pos_right hp]
  constructor <;> intro h <;> linarith

/-- Real-power moment formula for $U \sim \mathrm{GGa}(\gamma, p, \theta)$ when $\xi > -\gamma$. -/
theorem integral_rpow_ggaMeasure {γ p θ ξ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hθ : 0 < θ)
    (hξ : -γ < ξ) :
    ∫ u, u ^ ξ ∂ggaMeasure γ p θ =
      Real.Gamma ((γ + ξ) / p) / Real.Gamma (γ / p) * θ ^ (-ξ / p) := by
  have hshift : 0 < γ / p + ξ / p := by rw [← add_div]; exact div_pos (by linarith) hp
  rw [ggaMeasure_of_pos hγ hp hθ,
    TauCeti.Probability.integral_rpow_generalizedGammaMeasure (div_pos hγ hp) hp.ne'
      (Real.rpow_pos_of_pos hθ _) hshift, ← Real.rpow_mul hθ.le, ← add_div]
  have hexp : -1 / p * ξ = -ξ / p := by ring
  rw [hexp]; ring

/-- Real-power moment formula for $U \sim \mathrm{GGa}(\gamma, p, \theta^p)$ when
$\theta > 0$ and $\xi > -\gamma$. -/
theorem integral_rpow_ggaMeasure_rpow {γ p θ ξ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hθ : 0 < θ)
    (hξ : -γ < ξ) :
    ∫ u, u ^ ξ ∂ggaMeasure γ p (θ ^ p) =
      Real.Gamma ((γ + ξ) / p) / Real.Gamma (γ / p) * θ ^ (-ξ) := by
  rw [integral_rpow_ggaMeasure hγ hp (Real.rpow_pos_of_pos hθ p) hξ, ← Real.rpow_mul hθ.le,
    mul_div_cancel₀ _ hp.ne']

/-! ### Section 2: Generalized Gamma Scale Mixtures (`GGSM`) -/

/-- `ggsmPDF` vanishes on the nonpositive half-line. -/
theorem ggsmPDF_of_nonpos {γ p : ℝ} (m : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    ggsmPDF γ p m u = 0 := by
  simp only [ggsmPDF_apply, ggaPDF_of_nonpos hu, zero_mul, integral_zero]

/-- Pointwise nonnegativity of `ggsmPDF` for a nonnegative mixing function `m`. -/
theorem ggsmPDF_nonneg {γ p : ℝ} {m : ℝ → ℝ} (hm : ∀ θ, 0 ≤ m θ) (u : ℝ) :
    0 ≤ ggsmPDF γ p m u := by
  rw [ggsmPDF_apply]
  exact integral_nonneg fun θ ↦ mul_nonneg (ggaPDF_nonneg γ p (θ ^ p) u) (hm θ)

/-- Measurability of `ggsmPDF γ p m` when `m` is measurable. -/
theorem measurable_ggsmPDF {γ p : ℝ} {m : ℝ → ℝ} (hm : Measurable m) :
    Measurable (ggsmPDF γ p m) := by
  rw [ggsmPDF_def]
  have harg : Measurable fun q : ℝ × ℝ ↦ (q.2 ^ p, q.1) := by fun_prop
  have hker : Measurable (Function.uncurry fun u θ : ℝ ↦ ggaPDF γ p (θ ^ p) u * m θ) :=
    ((measurable_uncurry_ggaPDF γ p).comp harg).mul (hm.comp measurable_snd)
  exact (StronglyMeasurable.integral_prod_right hker.stronglyMeasurable).measurable

private theorem ggaPDF_rpow_le_bound {γ p u : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hu : 0 < u)
    {θ : ℝ} (hθ : 0 < θ) :
    ggaPDF γ p (θ ^ p) u ≤
      p / Real.Gamma (γ / p) * u ^ (-1 : ℝ) *
        Real.exp ((γ / p) * Real.log (γ / p) - γ / p) := by
  have hα : 0 < γ / p := div_pos hγ hp
  set t := u ^ p * θ ^ p
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hu p) (Real.rpow_pos_of_pos hθ p)
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hα)) hα.le
  rw [Real.log_div ht.ne' hα.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hα.ne', mul_one] at hmul
  have htpow : t ^ (γ / p) * Real.exp (-t) ≤
      Real.exp ((γ / p) * Real.log (γ / p) - γ / p) := by
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t), ← Real.exp_add, ← sub_eq_add_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hθp : (θ ^ p) ^ (γ / p) = θ ^ γ := by
    rw [← Real.rpow_mul hθ.le, mul_div_cancel₀ _ hp.ne']
  have htγ : t ^ (γ / p) = u ^ γ * θ ^ γ := by
    rw [Real.mul_rpow (Real.rpow_nonneg hu.le p) (Real.rpow_nonneg hθ.le p),
      ← Real.rpow_mul hu.le, ← Real.rpow_mul hθ.le, mul_div_cancel₀ _ hp.ne']
  have hu_split : u ^ (γ - 1) = u ^ (-1 : ℝ) * u ^ γ := by
    rw [← Real.rpow_add hu]; congr 1; ring
  rw [ggaPDF_of_pos hγ hp (Real.rpow_pos_of_pos hθ p) hu, hθp, hu_split]
  have hrew : p * θ ^ γ / Real.Gamma (γ / p) * (u ^ (-1 : ℝ) * u ^ γ) * Real.exp (-t) =
      (p / Real.Gamma (γ / p) * u ^ (-1 : ℝ)) * (t ^ (γ / p) * Real.exp (-t)) := by
    rw [htγ]; ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left htpow
    (mul_nonneg (div_nonneg hp.le (Real.Gamma_pos_of_pos hα).le) (Real.rpow_nonneg hu.le _))

private theorem integrableOn_ggaPDF_mul_of_integrableOn {γ p : ℝ} {m : ℝ → ℝ}
    (hγ : 0 < γ) (hp : 0 < p) (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_int : IntegrableOn m (Ioi 0))
    (u : ℝ) : IntegrableOn (fun θ ↦ ggaPDF γ p (θ ^ p) u * m θ) (Ioi 0) := by
  rcases le_or_gt u 0 with hu | hu
  · refine integrableOn_zero.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioi
    simp only [ggaPDF_of_nonpos hu, zero_mul]
  · have harg : Measurable fun θ : ℝ ↦ (θ ^ p, u) := by fun_prop
    have hmeas : AEStronglyMeasurable (fun θ ↦ ggaPDF γ p (θ ^ p) u)
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((measurable_uncurry_ggaPDF γ p).comp harg).aestronglyMeasurable
    refine (hm_int.const_mul (p / Real.Gamma (γ / p) * u ^ (-1 : ℝ) *
      Real.exp ((γ / p) * Real.log (γ / p) - γ / p))).mono'
      (hmeas.mul hm_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
    rw [Real.norm_of_nonneg (mul_nonneg (ggaPDF_nonneg _ _ _ _) (hm_nonneg θ))]
    exact mul_le_mul_of_nonneg_right (ggaPDF_rpow_le_bound hγ hp hu hθ) (hm_nonneg θ)

private theorem integrableOn_of_setIntegral_eq_one {s : Set ℝ} {m : ℝ → ℝ}
    (h : ∫ θ in s, m θ = 1) : IntegrableOn m s := by
  by_contra hni; rw [integral_undef hni] at h; exact zero_ne_one h

private theorem ofReal_ggsmPDF_eq_lintegral {γ p : ℝ} {m : ℝ → ℝ}
    (hγ : 0 < γ) (hp : 0 < p) (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_int : IntegrableOn m (Ioi 0))
    (u : ℝ) :
    ENNReal.ofReal (ggsmPDF γ p m u) =
      ∫⁻ θ in Ioi (0 : ℝ), ENNReal.ofReal (ggaPDF γ p (θ ^ p) u * m θ) := by
  rw [ggsmPDF_apply, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_ggaPDF_mul_of_integrableOn hγ hp hm_nonneg hm_int u)
    (ae_of_all _ fun θ ↦ mul_nonneg (ggaPDF_nonneg _ _ _ _) (hm_nonneg θ))]

/-- When `m` is a measurable nonnegative density integrating to `1` on `(0, ∞)`,
`ggsmMeasure γ p m` is a probability measure. -/
theorem isProbabilityMeasure_ggsmMeasure {γ p : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hm : Measurable m) (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_mass : ∫ θ in Ioi (0 : ℝ), m θ = 1) :
    IsProbabilityMeasure (ggsmMeasure γ p m) := by
  have hm_int := integrableOn_of_setIntegral_eq_one hm_mass
  refine ⟨?_⟩
  rw [ggsmMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [ofReal_ggsmPDF_eq_lintegral hγ hp hm_nonneg hm_int]
  have harg : Measurable fun q : ℝ × ℝ ↦ (q.2 ^ p, q.1) := by fun_prop
  have hker : AEMeasurable
      (Function.uncurry fun u θ : ℝ ↦ ENNReal.ofReal (ggaPDF γ p (θ ^ p) u * m θ))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (ENNReal.measurable_ofReal.comp
      (((measurable_uncurry_ggaPDF γ p).comp harg).mul (hm.comp measurable_snd))).aemeasurable
  rw [lintegral_lintegral_swap hker]
  have dinner : ∀ θ ∈ Ioi (0 : ℝ),
      (∫⁻ u, ENNReal.ofReal (ggaPDF γ p (θ ^ p) u * m θ)) = ENNReal.ofReal (m θ) := by
    intro θ hθ
    simp_rw [ENNReal.ofReal_mul (ggaPDF_nonneg _ _ _ _)]
    have hg_meas : Measurable fun u : ℝ ↦ ENNReal.ofReal (ggaPDF γ p (θ ^ p) u) :=
      ENNReal.measurable_ofReal.comp (measurable_ggaPDF γ p (θ ^ p))
    rw [lintegral_mul_const (ENNReal.ofReal (m θ)) hg_meas]
    have _ := isProbabilityMeasure_ggaMeasure hγ hp (Real.rpow_pos_of_pos hθ p)
    have huniv : ∫⁻ u, ENNReal.ofReal (ggaPDF γ p (θ ^ p) u) = 1 := by
      have h2 : ggaMeasure γ p (θ ^ p) univ = 1 := measure_univ
      rwa [ggaMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at h2
    rw [huniv, one_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi dinner,
    ← ofReal_integral_eq_lintegral_ofReal hm_int (ae_of_all _ hm_nonneg), hm_mass,
    ENNReal.ofReal_one]

/-- The GGSM density integrates to `1` over `ℝ`. -/
theorem integral_ggsmPDF_eq_one {γ p : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hm : Measurable m) (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_int : ∫ θ in Ioi (0 : ℝ), m θ = 1) :
    ∫ u, ggsmPDF γ p m u = 1 := by
  have _ := isProbabilityMeasure_ggsmMeasure hγ hp hm hm_nonneg hm_int
  have hint := TauCeti.Probability.integrable_of_eq_withDensity (ggsmMeasure_def γ p m)
    (measurable_ggsmPDF hm).aemeasurable (ae_of_all _ (ggsmPDF_nonneg hm_nonneg))
  have hreal : (ggsmMeasure γ p m).real univ = 1 := probReal_univ
  rwa [ggsmMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (ggsmPDF_nonneg hm_nonneg)) MeasurableSet.univ hint.integrableOn.aemeasurable,
    Measure.restrict_univ] at hreal

/-- The GGSM density integrates to `1` over `(0, ∞)`. -/
theorem setIntegral_ggsmPDF_Ioi_eq_one {γ p : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hm : Measurable m) (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_int : ∫ θ in Ioi (0 : ℝ), m θ = 1) :
    ∫ u in Ioi (0 : ℝ), ggsmPDF γ p m u = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
    ggsmPDF_of_nonpos m (not_lt.mp hu)]
  exact integral_ggsmPDF_eq_one hγ hp hm hm_nonneg hm_int

/-- Direct scale-mixture simulation: if $Y \sim \mathrm{Ga}(\gamma/p, 1)$ and $Z \sim m$ are
independent with $m$ supported on $[0, \infty)$, then $Y^{1/p} / Z \sim \mathrm{GGSM}(\gamma,p,m)$.
-/
theorem hasLaw_ggsmMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ℝ}
    {γ p : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ) (hp : 0 < p) (hm : Measurable m)
    (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_nonpos : ∀ θ ≤ 0, m θ = 0)
    (hm_int : ∫ θ in Ioi (0 : ℝ), m θ = 1) (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (ProbabilityTheory.gammaMeasure (γ / p) 1) P)
    (hZ : HasLaw Z (volume.withDensity fun θ ↦ ENNReal.ofReal (m θ)) P) :
    HasLaw (fun ω ↦ (Y ω) ^ (1 / p) / Z ω) (ggsmMeasure γ p m) P := by
  set μY := ProbabilityTheory.gammaMeasure (γ / p) 1
  set μZ := volume.withDensity fun θ ↦ ENNReal.ofReal (m θ)
  have _ : IsProbabilityMeasure μY := isProbabilityMeasure_gammaMeasure (div_pos hγ hp) one_pos
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hm_intOn := integrableOn_of_setIntegral_eq_one hm_int
  have hm_ofReal : Measurable fun θ ↦ ENNReal.ofReal (m θ) := ENNReal.measurable_ofReal.comp hm
  have hprod : HasLaw (fun ω ↦ (Y ω, Z ω)) (μY.prod μZ) P := hYZ.hasLaw_prod hY hZ
  have hf : Measurable fun q : ℝ × ℝ ↦ q.1 ^ (1 / p) / q.2 := by fun_prop
  have hmap_eq : (μY.prod μZ).map (fun q : ℝ × ℝ ↦ q.1 ^ (1 / p) / q.2) =
      ggsmMeasure γ p m := by
    ext s hs
    rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hf hs)]
    dsimp only [μZ]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume hm_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
    simp_rw [Pi.mul_apply]
    have hcompl0 : ∫⁻ θ in (Ioi (0 : ℝ))ᶜ,
        ENNReal.ofReal (m θ) *
          μY ((fun x ↦ (x, θ)) ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 ^ (1 / p) / q.2) ⁻¹' s)) = 0 := by
      have hcongr0 : ∀ θ ∈ (Ioi (0 : ℝ))ᶜ,
          ENNReal.ofReal (m θ) *
            μY ((fun x ↦ (x, θ)) ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 ^ (1 / p) / q.2) ⁻¹' s)) = 0 := by
        intro θ hθ
        rw [mem_compl_iff, mem_Ioi, not_lt] at hθ
        simp [hm_nonpos θ hθ]
      rw [setLIntegral_congr_fun measurableSet_Ioi.compl hcongr0, lintegral_zero]
    rw [← lintegral_add_compl (μ := volume) _ measurableSet_Ioi, hcompl0, add_zero]
    have hslice : ∀ θ ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (m θ) *
          μY ((fun x ↦ (x, θ)) ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 ^ (1 / p) / q.2) ⁻¹' s)) =
          ∫⁻ u in s, ENNReal.ofReal (ggaPDF γ p (θ ^ p) u * m θ) := by
      intro θ hθ
      have hlawθ : HasLaw (fun y : ℝ ↦ y ^ (1 / p) / θ) (ggaMeasure γ p (θ ^ p)) μY := by
        refine (hasLaw_ggaMeasure_of_gammaMeasure hγ hp (Real.rpow_pos_of_pos hθ p)
          HasLaw.id).congr ?_
        filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (γ / p) 1] with y hy
        dsimp only [id_eq]
        rw [Real.div_rpow hy.le (Real.rpow_nonneg hθ.le p), ← Real.rpow_mul hθ.le,
          mul_one_div_cancel hp.ne', Real.rpow_one]
      have hmeas_eq : μY ((fun x ↦ (x, θ)) ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 ^ (1 / p) / q.2) ⁻¹' s)) =
          ggaMeasure γ p (θ ^ p) s := hlawθ.measure_eq hs
      have hgga_m : Measurable fun a ↦ ENNReal.ofReal (ggaPDF γ p (θ ^ p) a) :=
        ENNReal.measurable_ofReal.comp (measurable_ggaPDF _ _ _)
      rw [hmeas_eq, ggaMeasure_eq_withDensity, withDensity_apply _ hs,
        ← lintegral_const_mul _ hgga_m]
      exact setLIntegral_congr_fun hs fun u _ ↦ by
        rw [← ENNReal.ofReal_mul (hm_nonneg θ), mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hslice]
    have harg : Measurable fun q : ℝ × ℝ ↦ (q.1 ^ p, q.2) := by fun_prop
    have hker : AEMeasurable
        (Function.uncurry fun θ u : ℝ ↦ ENNReal.ofReal (ggaPDF γ p (θ ^ p) u * m θ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict s)) :=
      (ENNReal.measurable_ofReal.comp
        (((measurable_uncurry_ggaPDF γ p).comp harg).mul (hm.comp measurable_fst))).aemeasurable
    rw [lintegral_lintegral_swap hker, ggsmMeasure_def, withDensity_apply _ hs]
    exact setLIntegral_congr_fun hs fun u _ ↦
      (ofReal_ggsmPDF_eq_lintegral hγ hp hm_nonneg hm_intOn u).symm
  rw [← hmap_eq]
  exact (hasLaw_map hf.aemeasurable).fun_comp hprod

private theorem setIntegral_Ioi_zero_eq_Ioi_of_supp {a : ℝ} {g : ℝ → ℝ} (ha : 0 < a)
    (hsupp : ∀ θ < a, g θ = 0) :
    ∫ θ in Ioi (0 : ℝ), g θ = ∫ θ in Ioi a, g θ := by
  have hunion : Ioi (0 : ℝ) = Ioo 0 a ∪ Ici a := (Ioo_union_Ici_eq_Ioi ha).symm
  have hzero : ∀ θ ∈ Ioo (0 : ℝ) a, g θ = 0 := fun θ hθ ↦ hsupp θ hθ.2
  have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ici a) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  by_cases hint : IntegrableOn g (Ici a)
  · rw [hunion, setIntegral_union hdisj measurableSet_Ici
      (integrableOn_zero.congr_fun (fun θ hθ ↦ (hzero θ hθ).symm) measurableSet_Ioo) hint,
      setIntegral_eq_zero_of_forall_eq_zero hzero, zero_add, integral_Ici_eq_integral_Ioi]
  · have hint_a : ¬ IntegrableOn g (Ioi a) := by rwa [← integrableOn_Ici_iff_integrableOn_Ioi]
    have hint_0 : ¬ IntegrableOn g (Ioi (0 : ℝ)) := fun h ↦
      hint (h.mono_set (Ici_subset_Ioi.mpr ha))
    rw [IntegrableOn] at hint_a hint_0
    rw [integral_undef hint_0, integral_undef hint_a]

private theorem ggaPDF_rpow_eq_ggaPDF_mul {γ p a θ u : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (ha : 0 < a) (hθ : 0 < θ) (hu : 0 < u) :
    ggaPDF γ p (θ ^ p) u =
      ggaPDF γ p (a ^ p) u * a ^ (-γ) *
        Real.exp (-(u ^ p) * (θ ^ p - a ^ p)) * θ ^ γ := by
  rw [ggaPDF_of_pos hγ hp (Real.rpow_pos_of_pos hθ p) hu,
    ggaPDF_of_pos hγ hp (Real.rpow_pos_of_pos ha p) hu,
    ← Real.rpow_mul hθ.le, ← Real.rpow_mul ha.le, mul_div_cancel₀ _ hp.ne']
  have ha_cancel : a ^ γ * a ^ (-γ) = 1 := by
    rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
  have hexp_eq : Real.exp (-(u ^ p * a ^ p)) * Real.exp (-(u ^ p) * (θ ^ p - a ^ p)) =
      Real.exp (-(u ^ p * θ ^ p)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc p * θ ^ γ / Real.Gamma (γ / p) * u ^ (γ - 1) * Real.exp (-(u ^ p * θ ^ p))
      = p * (a ^ γ * a ^ (-γ)) / Real.Gamma (γ / p) * u ^ (γ - 1) *
          (Real.exp (-(u ^ p * a ^ p)) * Real.exp (-(u ^ p) * (θ ^ p - a ^ p))) * θ ^ γ := by
        rw [ha_cancel, hexp_eq]; ring
    _ = p * a ^ γ / Real.Gamma (γ / p) * u ^ (γ - 1) * Real.exp (-(u ^ p * a ^ p)) * a ^ (-γ) *
          Real.exp (-(u ^ p) * (θ ^ p - a ^ p)) * θ ^ γ := by ring

private theorem integrableOn_exp_mul_rpow_mul {γ p a u : ℝ} {m : ℝ → ℝ} (hp : 0 < p)
    (ha : 0 < a) (hu : 0 ≤ u) (hm_nonneg : ∀ θ, 0 ≤ m θ)
    (hm_int : IntegrableOn (fun θ ↦ θ ^ γ * m θ) (Ioi a)) :
    IntegrableOn (fun θ ↦ Real.exp (-u * (θ ^ p - a ^ p)) * θ ^ γ * m θ) (Ioi a) := by
  have hprod_meas : AEStronglyMeasurable
      (fun θ ↦ Real.exp (-u * (θ ^ p - a ^ p)) * (θ ^ γ * m θ)) (volume.restrict (Ioi a)) :=
    (by fun_prop : Measurable fun θ : ℝ ↦
      Real.exp (-u * (θ ^ p - a ^ p))).aestronglyMeasurable.mul hm_int.aestronglyMeasurable
  refine hm_int.mono' (by simpa only [mul_assoc] using hprod_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
  have hdiff : 0 ≤ θ ^ p - a ^ p := sub_nonneg.mpr (Real.rpow_le_rpow ha.le hθ.le hp.le)
  have hexp_le : Real.exp (-u * (θ ^ p - a ^ p)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hnonneg : 0 ≤ θ ^ γ * m θ := mul_nonneg (Real.rpow_nonneg (ha.trans hθ).le _) (hm_nonneg θ)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
    (Real.rpow_nonneg (ha.trans hθ).le _)) (hm_nonneg θ)), mul_assoc]
  exact mul_le_of_le_one_left hnonneg hexp_le

private theorem ggsmPDF_eq_ggaPDF_mul_setIntegral {γ p a u : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ)
    (hp : 0 < p) (ha : 0 < a) (hm_supp : ∀ θ < a, m θ = 0) (hu : 0 < u) :
    ggsmPDF γ p m u =
      ggaPDF γ p (a ^ p) u * a ^ (-γ) *
        ∫ θ in Ioi a, Real.exp (-(u ^ p) * (θ ^ p - a ^ p)) * θ ^ γ * m θ := by
  rw [ggsmPDF_apply, setIntegral_Ioi_zero_eq_Ioi_of_supp ha fun θ hθ ↦ by simp [hm_supp θ hθ]]
  have hcongr : ∀ θ ∈ Ioi a, ggaPDF γ p (θ ^ p) u * m θ =
      (ggaPDF γ p (a ^ p) u * a ^ (-γ)) *
        (Real.exp (-(u ^ p) * (θ ^ p - a ^ p)) * θ ^ γ * m θ) := fun θ hθ ↦ by
    rw [ggaPDF_rpow_eq_ggaPDF_mul hγ hp ha (ha.trans hθ) hu]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

/-- Rejection-envelope upper bound $f(u) \le V\,g_{\gamma,p,a^p}(u)$ for a GGSM density whose
mixing density $m$ is supported on $[a, \infty)$ with finite $\gamma$-th moment. -/
theorem ggsmPDF_le_ggsmEnvelopeConst_mul_ggaPDF {γ p a : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ)
    (hp : 0 < p) (ha : 0 < a) (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_supp : ∀ θ < a, m θ = 0)
    (hm_int : IntegrableOn (fun θ ↦ θ ^ γ * m θ) (Ioi a)) (u : ℝ) :
    ggsmPDF γ p m u ≤ ggsmEnvelopeConst γ a m * ggaPDF γ p (a ^ p) u := by
  rcases le_or_gt u 0 with hu | hu
  · rw [ggsmPDF_of_nonpos m hu, ggaPDF_of_nonpos hu, mul_zero]
  · rw [ggsmPDF_eq_ggaPDF_mul_setIntegral hγ hp ha hm_supp hu, ggsmEnvelopeConst_apply]
    have hle : ∫ θ in Ioi a, Real.exp (-(u ^ p) * (θ ^ p - a ^ p)) * θ ^ γ * m θ ≤
        ∫ θ in Ioi a, θ ^ γ * m θ := by
      refine setIntegral_mono_on
        (integrableOn_exp_mul_rpow_mul hp ha (Real.rpow_nonneg hu.le p) hm_nonneg hm_int) hm_int
        measurableSet_Ioi fun θ hθ ↦ ?_
      have hdiff : 0 ≤ θ ^ p - a ^ p := sub_nonneg.mpr (Real.rpow_le_rpow ha.le hθ.le hp.le)
      have hexp_le : Real.exp (-(u ^ p) * (θ ^ p - a ^ p)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg hu.le p])
      rw [mul_assoc]
      exact mul_le_of_le_one_left
        (mul_nonneg (Real.rpow_nonneg (ha.trans hθ).le _) (hm_nonneg θ)) hexp_le
    calc ggaPDF γ p (a ^ p) u * a ^ (-γ) *
          ∫ θ in Ioi a, Real.exp (-(u ^ p) * (θ ^ p - a ^ p)) * θ ^ γ * m θ
        ≤ ggaPDF γ p (a ^ p) u * a ^ (-γ) * ∫ θ in Ioi a, θ ^ γ * m θ :=
          mul_le_mul_of_nonneg_left hle
            (mul_nonneg (ggaPDF_nonneg _ _ _ _) (Real.rpow_nonneg ha.le _))
      _ = a ^ (-γ) * (∫ θ in Ioi a, θ ^ γ * m θ) * ggaPDF γ p (a ^ p) u := by ring

private theorem rpow_le_setIntegral_rpow_mul {γ a : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_int : IntegrableOn (fun θ ↦ θ ^ γ * m θ) (Ioi a))
    (hm_mass : ∫ θ in Ioi a, m θ = 1) :
    a ^ γ ≤ ∫ θ in Ioi a, θ ^ γ * m θ := by
  have hm_int0 := integrableOn_of_setIntegral_eq_one hm_mass
  calc a ^ γ = a ^ γ * ∫ θ in Ioi a, m θ := by rw [hm_mass, mul_one]
    _ = ∫ θ in Ioi a, a ^ γ * m θ := (integral_const_mul _ _).symm
    _ ≤ ∫ θ in Ioi a, θ ^ γ * m θ :=
        setIntegral_mono_on (hm_int0.const_mul _) hm_int measurableSet_Ioi fun θ hθ ↦
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le hθ.le hγ.le) (hm_nonneg θ)

/-- When $\int_a^\infty m(\theta)\,d\theta = 1$, the GGSM envelope constant satisfies $1 \le V$. -/
theorem one_le_ggsmEnvelopeConst {γ a : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_int : IntegrableOn (fun θ ↦ θ ^ γ * m θ) (Ioi a))
    (hm_mass : ∫ θ in Ioi a, m θ = 1) :
    1 ≤ ggsmEnvelopeConst γ a m := by
  rw [ggsmEnvelopeConst_apply]
  calc (1 : ℝ) = a ^ (-γ) * a ^ γ := by rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    _ ≤ a ^ (-γ) * ∫ θ in Ioi a, θ ^ γ * m θ :=
        mul_le_mul_of_nonneg_left
          (rpow_le_setIntegral_rpow_mul hγ ha hm_nonneg hm_int hm_mass)
          (Real.rpow_nonneg ha.le _)

/-- Nonnegativity of `ggsmAcceptRatio` when $a > 0$ and $m \ge 0$. -/
theorem ggsmAcceptRatio_nonneg {γ p a : ℝ} {m : ℝ → ℝ} (ha : 0 < a) (hm_nonneg : ∀ θ, 0 ≤ m θ)
    (u : ℝ) : 0 ≤ ggsmAcceptRatio γ p a m u := by
  rw [ggsmAcceptRatio_apply]
  exact div_nonneg
    (setIntegral_nonneg measurableSet_Ioi fun θ hθ ↦
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (ha.trans hθ).le _))
        (hm_nonneg θ))
    (setIntegral_nonneg measurableSet_Ioi fun θ hθ ↦
      mul_nonneg (Real.rpow_nonneg (ha.trans hθ).le _) (hm_nonneg θ))

/-- Upper bound `ggsmAcceptRatio γ p a m u ≤ 1` for $u \ge 0$. -/
theorem ggsmAcceptRatio_le_one {γ p a : ℝ} {m : ℝ → ℝ} (hp : 0 < p) (ha : 0 < a)
    (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_int : IntegrableOn (fun θ ↦ θ ^ γ * m θ) (Ioi a))
    {u : ℝ} (hu : 0 ≤ u) :
    ggsmAcceptRatio γ p a m u ≤ 1 := by
  rw [ggsmAcceptRatio_apply]
  have hden_nonneg : 0 ≤ ∫ θ in Ioi a, θ ^ γ * m θ :=
    setIntegral_nonneg measurableSet_Ioi fun θ hθ ↦
      mul_nonneg (Real.rpow_nonneg (ha.trans hθ).le _) (hm_nonneg θ)
  rcases eq_or_lt_of_le hden_nonneg with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    refine setIntegral_mono_on (integrableOn_exp_mul_rpow_mul hp ha hu hm_nonneg hm_int)
      hm_int measurableSet_Ioi fun θ hθ ↦ ?_
    have hdiff : 0 ≤ θ ^ p - a ^ p := sub_nonneg.mpr (Real.rpow_le_rpow ha.le hθ.le hp.le)
    have hexp_le : Real.exp (-u * (θ ^ p - a ^ p)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [mul_assoc]
    exact mul_le_of_le_one_left
      (mul_nonneg (Real.rpow_nonneg (ha.trans hθ).le _) (hm_nonneg θ)) hexp_le

/-- Measurability of `ggsmAcceptRatio γ p a m` when `m` is measurable. -/
theorem measurable_ggsmAcceptRatio {γ p a : ℝ} {m : ℝ → ℝ} (hm : Measurable m) :
    Measurable (ggsmAcceptRatio γ p a m) := by
  rw [ggsmAcceptRatio_def]
  have hker : Measurable (Function.uncurry fun u θ : ℝ ↦
      Real.exp (-u * (θ ^ p - a ^ p)) * θ ^ γ * m θ) :=
    (by fun_prop : Measurable fun q : ℝ × ℝ ↦
      Real.exp (-q.1 * (q.2 ^ p - a ^ p)) * q.2 ^ γ).mul (hm.comp measurable_snd)
  exact ((StronglyMeasurable.integral_prod_right hker.stronglyMeasurable).measurable).div_const _

/-- Exact density factorization $V\,g_{\gamma,p,a^p}(u)\,\varphi(u^p) = f(u)$ for $u > 0$. -/
theorem ggsmEnvelopeConst_mul_ggaPDF_mul_ggsmAcceptRatio {γ p a : ℝ} {m : ℝ → ℝ}
    (hγ : 0 < γ) (hp : 0 < p) (ha : 0 < a) (hm_supp : ∀ θ < a, m θ = 0)
    (hpos : 0 < ∫ θ in Ioi a, θ ^ γ * m θ) {u : ℝ} (hu : 0 < u) :
    ggsmEnvelopeConst γ a m * ggaPDF γ p (a ^ p) u * ggsmAcceptRatio γ p a m (u ^ p) =
      ggsmPDF γ p m u := by
  rw [ggsmPDF_eq_ggaPDF_mul_setIntegral hγ hp ha hm_supp hu, ggsmEnvelopeConst_apply,
    ggsmAcceptRatio_apply]
  field_simp [hpos.ne']

private theorem prod_ggsmAccept_inter_preimage {γ p a : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ)
    (hp : 0 < p) (ha : 0 < a) (hm : Measurable m) (hm_nonneg : ∀ θ, 0 ≤ m θ)
    (hm_supp : ∀ θ < a, m θ = 0) (hm_int : IntegrableOn (fun θ ↦ θ ^ γ * m θ) (Ioi a))
    (hm_mass : ∫ θ in Ioi a, m θ = 1) {s : Set ℝ} (hs : MeasurableSet s) :
    ((ProbabilityTheory.gammaMeasure (γ / p) 1).prod (TauCeti.Probability.uniformMeasure 0 1))
        ({q : ℝ × ℝ | q.2 ≤ ggsmAcceptRatio γ p a m (q.1 / a ^ p)} ∩
          (fun q : ℝ × ℝ ↦ q.1 ^ (1 / p) / a) ⁻¹' s) =
      ENNReal.ofReal (1 / ggsmEnvelopeConst γ a m) * ggsmMeasure γ p m s := by
  set ν := ProbabilityTheory.gammaMeasure (γ / p) 1
  set μU := TauCeti.Probability.uniformMeasure 0 1
  set φ : ℝ → ℝ := fun y ↦ ggsmAcceptRatio γ p a m (y / a ^ p)
  set T : ℝ → ℝ := fun y ↦ y ^ (1 / p) / a
  have hφ : Measurable φ := (measurable_ggsmAcceptRatio hm).comp (measurable_id.div_const _)
  have hT : Measurable T := by fun_prop
  have hA : MeasurableSet {q : ℝ × ℝ | q.2 ≤ φ q.1} :=
    measurableSet_le measurable_snd (hφ.comp measurable_fst)
  have hpre : (fun q : ℝ × ℝ ↦ T q.1) ⁻¹' s = Prod.fst ⁻¹' (T ⁻¹' s) := rfl
  rw [hpre, Measure.prod_apply (hA.inter ((hT hs).preimage measurable_fst))]
  have hslice_ind : (fun y ↦ μU (Prod.mk y ⁻¹' ({q | q.2 ≤ φ q.1} ∩ Prod.fst ⁻¹' (T ⁻¹' s)))) =
      (T ⁻¹' s).indicator fun y ↦ μU {u | u ≤ φ y} := by
    ext y
    by_cases hy : y ∈ T ⁻¹' s
    · rw [indicator_of_mem hy]; congr 1; ext u; simp [hy]
    · have hemp : Prod.mk y ⁻¹' ({q | q.2 ≤ φ q.1} ∩ Prod.fst ⁻¹' (T ⁻¹' s)) = ∅ := by
        ext u; simp [hy]
      rw [indicator_of_notMem hy, hemp, measure_empty]
  rw [hslice_ind, lintegral_indicator (hT hs)]
  have hae_slice : ∀ᵐ y ∂ν.restrict (T ⁻¹' s), μU {u | u ≤ φ y} = ENNReal.ofReal (φ y) := by
    filter_upwards [ae_restrict_of_ae (TauCeti.Probability.ae_pos_gammaMeasure (γ / p) 1)] with y hy
    have hφ0 : 0 ≤ φ y := ggsmAcceptRatio_nonneg ha hm_nonneg (y / a ^ p)
    have hφ1 : |φ y| ≤ 1 := by
      rw [abs_of_nonneg hφ0]
      exact ggsmAcceptRatio_le_one hp ha hm_nonneg hm_int
        (div_nonneg hy.le (Real.rpow_nonneg ha.le p))
    have hae_ev : ({u : ℝ | u ≤ φ y} : Set ℝ) =ᵐ[μU]
        {u : ℝ | (y, u) ∈ ProbabilityTheory.normRejectionAcceptEvent φ 1} := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with u hu
      simp only [ProbabilityTheory.mem_normRejectionAcceptEvent, one_mul,
        abs_of_nonneg hφ0, hu.1.le, hu.2, true_and]
    rw [measure_congr hae_ev,
      ProbabilityTheory.uniformMeasure_normRejectionAcceptEvent_slice one_pos hφ1,
      div_one, abs_of_nonneg hφ0]
  rw [lintegral_congr_ae hae_slice]
  have ha_pos_int : 0 < ∫ θ in Ioi a, θ ^ γ * m θ :=
    (Real.rpow_pos_of_pos ha γ).trans_le
      (rpow_le_setIntegral_rpow_mul hγ ha hm_nonneg hm_int hm_mass)
  have hVpos : 0 < ggsmEnvelopeConst γ a m :=
    zero_lt_one.trans_le (one_le_ggsmEnvelopeConst hγ ha hm_nonneg hm_int hm_mass)
  have hlawT : ν.map T = ggaMeasure γ p (a ^ p) := by
    refine HasLaw.map_eq (HasLaw.congr (hasLaw_ggaMeasure_of_gammaMeasure hγ hp
      (Real.rpow_pos_of_pos ha p) HasLaw.id) ?_)
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (γ / p) 1] with y hy
    dsimp only [T, id_eq]
    rw [Real.div_rpow hy.le (Real.rpow_nonneg ha.le p), ← Real.rpow_mul ha.le,
      mul_one_div_cancel hp.ne', Real.rpow_one]
  have hae_comp : ∀ᵐ y ∂ν.restrict (T ⁻¹' s),
      ENNReal.ofReal (φ y) = ENNReal.ofReal (ggsmAcceptRatio γ p a m ((T y) ^ p)) := by
    filter_upwards [ae_restrict_of_ae (TauCeti.Probability.ae_pos_gammaMeasure (γ / p) 1)] with y hy
    congr 2; dsimp [T]
    rw [Real.div_rpow (Real.rpow_nonneg hy.le _) ha.le, ← Real.rpow_mul hy.le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have hg_meas : Measurable fun u : ℝ ↦ ENNReal.ofReal (ggsmAcceptRatio γ p a m (u ^ p)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_ggsmAcceptRatio hm).comp (by fun_prop : Measurable fun u : ℝ ↦ u ^ p))
  have hgga_meas : Measurable fun u : ℝ ↦ ENNReal.ofReal (ggaPDF γ p (a ^ p) u) :=
    ENNReal.measurable_ofReal.comp (measurable_ggaPDF _ _ _)
  have hggsm_meas : Measurable fun u : ℝ ↦ ENNReal.ofReal (ggsmPDF γ p m u) :=
    ENNReal.measurable_ofReal.comp (measurable_ggsmPDF hm)
  rw [lintegral_congr_ae hae_comp, ← setLIntegral_map hs hg_meas hT, hlawT,
    ggaMeasure_eq_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hgga_meas hg_meas hs,
    ggsmMeasure_def, withDensity_apply _ hs, ← lintegral_const_mul _ hggsm_meas]
  refine setLIntegral_congr_fun hs fun u _ ↦ ?_
  dsimp only [Pi.mul_apply]
  rcases le_or_gt u 0 with hu | hu
  · rw [ggaPDF_of_nonpos hu, ggsmPDF_of_nonpos m hu]; simp
  · rw [← ENNReal.ofReal_mul (ggaPDF_nonneg _ _ _ _),
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one hVpos.le)]
    congr 1
    rw [← ggsmEnvelopeConst_mul_ggaPDF_mul_ggsmAcceptRatio hγ hp ha hm_supp ha_pos_int hu]
    field_simp [hVpos.ne']

/-- Exact single-iteration acceptance probability $1 / V$ in GGSM rejection sampling. -/
theorem ggsmAcceptProb_eq {γ p a : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ) (hp : 0 < p) (ha : 0 < a)
    (hm : Measurable m) (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_supp : ∀ θ < a, m θ = 0)
    (hm_int : IntegrableOn (fun θ ↦ θ ^ γ * m θ) (Ioi a)) (hm_mass : ∫ θ in Ioi a, m θ = 1) :
    ((ProbabilityTheory.gammaMeasure (γ / p) 1).prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {q | q.2 ≤ ggsmAcceptRatio γ p a m (q.1 / a ^ p)} =
      1 / ggsmEnvelopeConst γ a m := by
  have hm_mass0 : ∫ θ in Ioi (0 : ℝ), m θ = 1 := by
    rwa [setIntegral_Ioi_zero_eq_Ioi_of_supp ha hm_supp]
  have _ := isProbabilityMeasure_ggsmMeasure hγ hp hm hm_nonneg hm_mass0
  have hVpos : 0 < ggsmEnvelopeConst γ a m :=
    zero_lt_one.trans_le (one_le_ggsmEnvelopeConst hγ ha hm_nonneg hm_int hm_mass)
  have hprod := prod_ggsmAccept_inter_preimage hγ hp ha hm hm_nonneg hm_supp hm_int hm_mass
    MeasurableSet.univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at hprod
  rw [Measure.real, hprod, ENNReal.toReal_ofReal (div_nonneg zero_le_one hVpos.le)]

/-- Exact single-iteration rejection probability $1 - 1 / V$ in GGSM rejection sampling. -/
theorem ggsmRejectProb_eq {γ p a : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ) (hp : 0 < p) (ha : 0 < a)
    (hm : Measurable m) (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_supp : ∀ θ < a, m θ = 0)
    (hm_int : IntegrableOn (fun θ ↦ θ ^ γ * m θ) (Ioi a)) (hm_mass : ∫ θ in Ioi a, m θ = 1) :
    ((ProbabilityTheory.gammaMeasure (γ / p) 1).prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {q | ggsmAcceptRatio γ p a m (q.1 / a ^ p) < q.2} =
      1 - 1 / ggsmEnvelopeConst γ a m := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (γ / p) 1) :=
    isProbabilityMeasure_gammaMeasure (div_pos hγ hp) one_pos
  have hA : MeasurableSet {q : ℝ × ℝ | q.2 ≤ ggsmAcceptRatio γ p a m (q.1 / a ^ p)} :=
    measurableSet_le measurable_snd
      (((measurable_ggsmAcceptRatio hm).comp (measurable_id.div_const _)).comp measurable_fst)
  have hcompl : {q : ℝ × ℝ | ggsmAcceptRatio γ p a m (q.1 / a ^ p) < q.2} =
      {q : ℝ × ℝ | q.2 ≤ ggsmAcceptRatio γ p a m (q.1 / a ^ p)}ᶜ := by ext q; simp [not_le]
  rw [hcompl, measureReal_compl hA, probReal_univ,
    ggsmAcceptProb_eq hγ hp ha hm hm_nonneg hm_supp hm_int hm_mass]

/-- Exact conditional law of the accepted draw $Y^{1/p} / a$ given acceptance in GGSM rejection
sampling. -/
theorem ggsmAcceptedCondLaw_eq {γ p a : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ) (hp : 0 < p) (ha : 0 < a)
    (hm : Measurable m) (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_supp : ∀ θ < a, m θ = 0)
    (hm_int : IntegrableOn (fun θ ↦ θ ^ γ * m θ) (Ioi a)) (hm_mass : ∫ θ in Ioi a, m θ = 1) :
    (((ProbabilityTheory.gammaMeasure (γ / p) 1).prod
        (TauCeti.Probability.uniformMeasure 0 1))[|
          {q | q.2 ≤ ggsmAcceptRatio γ p a m (q.1 / a ^ p)}]).map
        (fun q ↦ (q.1) ^ (1 / p) / a) =
      ggsmMeasure γ p m := by
  have hm_mass0 : ∫ θ in Ioi (0 : ℝ), m θ = 1 := by
    rwa [setIntegral_Ioi_zero_eq_Ioi_of_supp ha hm_supp]
  have _ := isProbabilityMeasure_ggsmMeasure hγ hp hm hm_nonneg hm_mass0
  have hVpos : 0 < ggsmEnvelopeConst γ a m :=
    zero_lt_one.trans_le (one_le_ggsmEnvelopeConst hγ ha hm_nonneg hm_int hm_mass)
  have hc0 : ENNReal.ofReal (1 / ggsmEnvelopeConst γ a m) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hVpos)).ne'
  have hT : Measurable fun q : ℝ × ℝ ↦ (q.1) ^ (1 / p) / a := by fun_prop
  have huniv := prod_ggsmAccept_inter_preimage hγ hp ha hm hm_nonneg hm_supp hm_int hm_mass
    MeasurableSet.univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at huniv
  ext s hs
  rw [Measure.map_apply hT hs, cond_apply' (hT hs), huniv,
    prod_ggsmAccept_inter_preimage hγ hp ha hm hm_nonneg hm_supp hm_int hm_mass hs,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

/-- Random-variable formulation of GGSM rejection sampling for independent $(Y, U)$. -/
theorem hasLaw_cond_ggsmAccept {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y U : Ω → ℝ}
    {γ p a : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ) (hp : 0 < p) (ha : 0 < a) (hm : Measurable m)
    (hm_nonneg : ∀ θ, 0 ≤ m θ) (hm_supp : ∀ θ < a, m θ = 0)
    (hm_int : IntegrableOn (fun θ ↦ θ ^ γ * m θ) (Ioi a)) (hm_mass : ∫ θ in Ioi a, m θ = 1)
    (hYU : IndepFun Y U P) (hY : HasLaw Y (ProbabilityTheory.gammaMeasure (γ / p) 1) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ (Y ω) ^ (1 / p) / a) (ggsmMeasure γ p m)
      (P[|{ω | U ω ≤ ggsmAcceptRatio γ p a m (Y ω / a ^ p)}]) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (γ / p) 1) :=
    isProbabilityMeasure_gammaMeasure (div_pos hγ hp) one_pos
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hprod := hYU.hasLaw_prod hY hU
  have hA : MeasurableSet {q : ℝ × ℝ | q.2 ≤ ggsmAcceptRatio γ p a m (q.1 / a ^ p)} :=
    measurableSet_le measurable_snd
      (((measurable_ggsmAcceptRatio hm).comp (measurable_id.div_const _)).comp measurable_fst)
  have hT : Measurable fun q : ℝ × ℝ ↦ (q.1) ^ (1 / p) / a := by fun_prop
  have hae : AEMeasurable (fun ω ↦ (Y ω) ^ (1 / p) / a)
      (P[|{ω | U ω ≤ ggsmAcceptRatio γ p a m (Y ω / a ^ p)}]) :=
    (hT.comp_aemeasurable hprod.aemeasurable).mono_ac cond_absolutelyContinuous
  refine ⟨hae, ?_⟩
  ext s hs
  have hevA : {ω | U ω ≤ ggsmAcceptRatio γ p a m (Y ω / a ^ p)} =
      (fun ω ↦ (Y ω, U ω)) ⁻¹' {q : ℝ × ℝ | q.2 ≤ ggsmAcceptRatio γ p a m (q.1 / a ^ p)} := rfl
  have hevInter : (fun ω ↦ (Y ω) ^ (1 / p) / a) ⁻¹' s ∩
        ((fun ω ↦ (Y ω, U ω)) ⁻¹' {q : ℝ × ℝ | q.2 ≤ ggsmAcceptRatio γ p a m (q.1 / a ^ p)}) =
      (fun ω ↦ (Y ω, U ω)) ⁻¹'
        ({q : ℝ × ℝ | q.2 ≤ ggsmAcceptRatio γ p a m (q.1 / a ^ p)} ∩
          (fun q : ℝ × ℝ ↦ (q.1) ^ (1 / p) / a) ⁻¹' s) := by ext ω; simp [and_comm]
  rw [Measure.map_apply_of_aemeasurable hae hs, ProbabilityTheory.cond, smul_apply,
    smul_eq_mul, hevA, Measure.restrict_apply₀' (hprod.aemeasurable.nullMeasurable hA),
    hevInter, ← Measure.map_apply_of_aemeasurable hprod.aemeasurable hA,
    ← Measure.map_apply_of_aemeasurable hprod.aemeasurable (hA.inter (hT hs)),
    hprod.map_eq, ← cond_apply' (hT hs), ← Measure.map_apply hT hs,
    ggsmAcceptedCondLaw_eq hγ hp ha hm hm_nonneg hm_supp hm_int hm_mass]

/-! ### Section 3: Power-Law Proposal Family $\ell_{\delta,\eta}$ -/

/-- Strict positivity of `rpowQuot η r` for all $r \in \mathbb{R}$ when $\eta > 1$. -/
theorem rpowQuot_pos {η : ℝ} (hη : 1 < η) (r : ℝ) : 0 < rpowQuot η r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [rpowQuot_of_ne_zero η hr.ne]
    exact div_pos_of_neg_of_neg
      (sub_neg.mpr (by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hr)) hr
  · rw [rpowQuot_zero]; exact Real.log_pos hη
  · rw [rpowQuot_of_ne_zero η hr.ne']
    exact div_pos (sub_pos.mpr (by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hr)) hr

/-- Continuity at $0$ of `rpowQuot η` for $\eta > 0$:
$\lim_{r \to 0} \mathrm{rpowQuot}(\eta, r) = \log \eta$. -/
theorem tendsto_rpowQuot_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (rpowQuot η) (𝓝 0) (𝓝 (Real.log η)) := by
  have hderiv : HasDerivAt (fun r : ℝ ↦ η ^ r) (Real.log η) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_rpow hη
  have hwithin : ContinuousWithinAt (rpowQuot η) {0}ᶜ 0 := by
    rw [ContinuousWithinAt, rpowQuot_zero]
    refine hderiv.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [mem_compl_singleton_iff] at hr
    simp [rpowQuot_of_ne_zero η hr, smul_eq_mul, div_eq_inv_mul]
  simpa [ContinuousAt, rpowQuot_zero] using continuousWithinAt_compl_self.mp hwithin

/-- Closed-form integral $\int_1^\eta \theta^\delta\,d\theta = \mathrm{rpowQuot}(\eta, \delta + 1)$
for $\eta > 1$ and all $\delta \in \mathbb{R}$. -/
theorem setIntegral_rpow_Ioo_one {η : ℝ} (hη : 1 < η) (δ : ℝ) :
    ∫ θ in Ioo (1 : ℝ) η, θ ^ δ = rpowQuot η (δ + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη.le]
  by_cases hδ : δ + 1 = 0
  · obtain rfl : δ = -1 := by linarith
    rw [neg_add_cancel, rpowQuot_zero,
      intervalIntegral.integral_congr fun θ _ ↦ Real.rpow_neg_one θ,
      integral_inv_of_pos one_pos (zero_lt_one.trans hη), div_one]
  · have hδ_ne : δ ≠ -1 := fun h ↦ hδ (by linarith)
    have h0 : (0 : ℝ) ∉ uIcc 1 η := by rw [uIcc_of_le hη.le, mem_Icc]; intro h; linarith [h.1]
    rw [integral_rpow (Or.inr ⟨hδ_ne, h0⟩), Real.one_rpow, rpowQuot_of_ne_zero η hδ]

/-- Pointwise nonnegativity of `powerMixPDF δ η θ`. -/
theorem powerMixPDF_nonneg (δ η θ : ℝ) : 0 ≤ powerMixPDF δ η θ := by
  rw [powerMixPDF_apply]; split_ifs with h
  · exact div_nonneg (Real.rpow_nonneg (zero_lt_one.trans h.2.1).le _) (rpowQuot_pos h.1 _).le
  · exact le_rfl

/-- Measurability of `powerMixPDF δ η`. -/
theorem measurable_powerMixPDF (δ η : ℝ) : Measurable (powerMixPDF δ η) := by
  rw [powerMixPDF_def]
  by_cases hη : 1 < η
  · have heq : (fun θ ↦ if 1 < η ∧ 1 < θ ∧ θ < η then θ ^ δ / rpowQuot η (δ + 1) else 0) =
        (Ioo 1 η).indicator fun θ ↦ θ ^ δ / rpowQuot η (δ + 1) := by
      ext θ; simp [indicator, mem_Ioo, hη]
    rw [heq]
    exact (by fun_prop : Measurable fun θ : ℝ ↦ θ ^ δ / rpowQuot η (δ + 1)).indicator
      measurableSet_Ioo
  · have heq : (fun θ : ℝ ↦ if 1 < η ∧ 1 < θ ∧ θ < η then θ ^ δ / rpowQuot η (δ + 1) else 0) =
        0 := by ext θ; simp [hη]
    rw [heq]; exact measurable_const

/-- The power-law density `powerMixPDF δ η` integrates to `1` over `ℝ` when $\eta > 1$. -/
theorem integral_powerMixPDF_eq_one {η : ℝ} (δ : ℝ) (hη : 1 < η) :
    ∫ θ, powerMixPDF δ η θ = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 1 η) fun θ hθ ↦ by
    rw [powerMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, h1, h2⟩; exact (hθ ⟨h1, h2⟩).elim]
  have hcongr : ∀ θ ∈ Ioo (1 : ℝ) η, powerMixPDF δ η θ = θ ^ δ / rpowQuot η (δ + 1) :=
    fun θ hθ ↦ by simp [powerMixPDF_apply, hη, hθ.1, hθ.2]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_div, setIntegral_rpow_Ioo_one hη δ,
    div_self (rpowQuot_pos hη (δ + 1)).ne']

/-- Set integral of `powerMixPDF δ η` on `(1, ∞)` equals `1` when $\eta > 1$. -/
theorem setIntegral_powerMixPDF_Ioi_one_eq_one {η : ℝ} (δ : ℝ) (hη : 1 < η) :
    ∫ θ in Ioi (1 : ℝ), powerMixPDF δ η θ = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
    rw [powerMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, h1, _⟩; exact (hθ h1).elim]
  exact integral_powerMixPDF_eq_one δ hη

/-- Set integral of `powerMixPDF δ η` on `(0, ∞)` equals `1` when $\eta > 1$. -/
theorem setIntegral_powerMixPDF_Ioi_zero_eq_one {η : ℝ} (δ : ℝ) (hη : 1 < η) :
    ∫ θ in Ioi (0 : ℝ), powerMixPDF δ η θ = 1 := by
  rw [setIntegral_Ioi_zero_eq_Ioi_of_supp one_pos fun θ hθ ↦ by
    rw [powerMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, h1, _⟩; linarith]
  exact setIntegral_powerMixPDF_Ioi_one_eq_one δ hη

/-- When $\eta > 1$, `powerMixMeasure δ η` is a probability measure for all $\delta \in \mathbb{R}$.
-/
theorem isProbabilityMeasure_powerMixMeasure {η : ℝ} (δ : ℝ) (hη : 1 < η) :
    IsProbabilityMeasure (powerMixMeasure δ η) := by
  have hint : Integrable (powerMixPDF δ η) volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Ioo 1 η) ?_).mp ?_
    · intro θ hθ
      rw [Function.mem_support, powerMixPDF_apply] at hθ
      split_ifs at hθ with h
      · exact ⟨h.2.1, h.2.2⟩
      · exact (hθ rfl).elim
    · have hcongr : ∀ θ ∈ Ioo (1 : ℝ) η, powerMixPDF δ η θ = θ ^ δ / rpowQuot η (δ + 1) :=
        fun θ hθ ↦ by simp [powerMixPDF_apply, hη, hθ.1, hθ.2]
      refine IntegrableOn.congr_fun ?_ (fun θ hθ ↦ (hcongr θ hθ).symm) measurableSet_Ioo
      have hii : IntervalIntegrable (fun θ : ℝ ↦ θ ^ δ) volume 1 η := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hη.le]
        exact ContinuousOn.rpow_const continuousOn_id fun θ (hθ : θ ∈ Icc 1 η) ↦
          Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hθ.1))
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hη.le).mp hii).div_const _
  refine ⟨?_⟩
  rw [powerMixMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (powerMixPDF_nonneg δ η)),
    integral_powerMixPDF_eq_one δ hη, ENNReal.ofReal_one]

/-- Counterexample to the prose slip claiming single-iteration rejection probability equals $1/V$:
for $a = 1$, $\gamma = 1$, $p = 1$, and $m = \ell_{-1, e}$, the envelope constant is $V = e - 1$,
while the single-iteration rejection probability is $1 - 1/(e - 1) \ne 1/(e - 1)$. -/
theorem ggsmRejectProb_ne_inv_envelopeConst_example :
    ggsmEnvelopeConst 1 1 (powerMixPDF (-1) (Real.exp 1)) = Real.exp 1 - 1 ∧
      ((ProbabilityTheory.gammaMeasure (1 / 1) 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)).real
          {q | ggsmAcceptRatio 1 1 1 (powerMixPDF (-1) (Real.exp 1))
            (q.1 / 1 ^ (1 : ℝ)) < q.2} =
        1 - 1 / (Real.exp 1 - 1) ∧
      ((ProbabilityTheory.gammaMeasure (1 / 1) 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)).real
          {q | ggsmAcceptRatio 1 1 1 (powerMixPDF (-1) (Real.exp 1))
            (q.1 / 1 ^ (1 : ℝ)) < q.2} ≠
        1 / ggsmEnvelopeConst 1 1 (powerMixPDF (-1) (Real.exp 1)) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hsupp : ∀ θ < 1, powerMixPDF (-1) (Real.exp 1) θ = 0 := fun θ hθ ↦ by
    rw [powerMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, h1, _⟩; linarith
  have hcongr_env : (fun θ : ℝ ↦ θ ^ (1 : ℝ) * powerMixPDF (-1) (Real.exp 1) θ) =
      (Ioo 1 (Real.exp 1)).indicator fun _ ↦ (1 : ℝ) := by
    ext θ
    by_cases hθ : θ ∈ Ioo 1 (Real.exp 1)
    · have hθpos : 0 < θ := zero_lt_one.trans hθ.1
      rw [indicator_of_mem hθ, powerMixPDF_apply,
        ite_eq_left_iff.mpr fun hn ↦ (hn ⟨he1, hθ.1, hθ.2⟩).elim, neg_add_cancel, rpowQuot_zero,
        Real.log_exp, div_one, ← Real.rpow_add hθpos, add_neg_cancel, Real.rpow_zero]
    · rw [indicator_of_notMem hθ, powerMixPDF_apply,
        ite_eq_right_iff.mpr fun h ↦ (hθ ⟨h.2.1, h.2.2⟩).elim, mul_zero]
  have hint_env : IntegrableOn
      (fun θ ↦ θ ^ (1 : ℝ) * powerMixPDF (-1) (Real.exp 1) θ) (Ioi 1) := by
    rw [hcongr_env, IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    simp only [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    exact integrableOn_const measure_Ioo_lt_top.ne
  have hV : ggsmEnvelopeConst 1 1 (powerMixPDF (-1) (Real.exp 1)) = Real.exp 1 - 1 := by
    rw [ggsmEnvelopeConst_apply, Real.one_rpow, one_mul, hcongr_env,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right Ioo_subset_Ioi_self, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr he1.le)]
  have hrej := ggsmRejectProb_eq one_pos one_pos one_pos
    (measurable_powerMixPDF (-1) (Real.exp 1)) (powerMixPDF_nonneg (-1) (Real.exp 1))
    hsupp hint_env (setIntegral_powerMixPDF_Ioi_one_eq_one (-1) he1)
  refine ⟨hV, hV ▸ hrej, ?_⟩
  rw [hrej, hV]
  intro heq
  have hpos : 0 < Real.exp 1 - 1 := sub_pos.mpr he1
  have hmul := congrArg (· * (Real.exp 1 - 1)) heq
  simp only [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne'] at hmul
  linarith [Real.exp_one_lt_three]

private theorem powerMixSampler_le_iff_of_pos {δ η u y : ℝ} (hη : 1 < η) (hu0 : 0 < u)
    (hu1 : u ≤ 1) (hy : 0 < y) :
    powerMixSampler δ η u ≤ y ↔ u ≤ rpowQuot y (δ + 1) / rpowQuot η (δ + 1) := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  rw [powerMixSampler_apply]
  split_ifs with hδ
  · subst hδ
    rw [neg_add_cancel, rpowQuot_zero, rpowQuot_zero,
      ← Real.log_le_log_iff (Real.rpow_pos_of_pos hη0 u) hy, Real.log_rpow hη0,
      le_div_iff₀ (Real.log_pos hη)]
  · set r := δ + 1
    have hr : r ≠ 0 := fun h ↦ hδ (by linarith)
    have hy_eq : (y ^ r) ^ (1 / r) = y := by
      rw [← Real.rpow_mul hy.le, mul_one_div_cancel hr, Real.rpow_one]
    rw [rpowQuot_of_ne_zero y hr, rpowQuot_of_ne_zero η hr, div_div_div_cancel_right₀ hr]
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · have hηr_pos : 0 < η ^ r := Real.rpow_pos_of_pos hη0 r
      have hηr_lt : η ^ r < 1 := by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hr_neg
      have hbase_pos : 0 < 1 + u * (η ^ r - 1) := by nlinarith
      have h1r_neg : 1 / r < 0 := one_div_neg.mpr hr_neg
      have hiff_pow : (1 + u * (η ^ r - 1)) ^ (1 / r) ≤ y ↔ y ^ r ≤ 1 + u * (η ^ r - 1) := by
        conv_lhs => rw [← hy_eq]
        exact ⟨fun h ↦ by
            by_contra hlt; push Not at hlt
            exact not_lt_of_ge h (Real.rpow_lt_rpow_of_neg hbase_pos hlt h1r_neg),
          fun h ↦ Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hy r) h h1r_neg.le⟩
      have hdiv_eq : (y ^ r - 1) / (η ^ r - 1) = (1 - y ^ r) / (1 - η ^ r) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hiff_pow, hdiv_eq, le_div_iff₀ (sub_pos.mpr hηr_lt)]
      constructor <;> intro h <;> linarith
    · have hηr_gt : 1 < η ^ r := by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hr_pos
      have hbase_pos : 0 < 1 + u * (η ^ r - 1) := by nlinarith
      have h1r_pos : 0 < 1 / r := one_div_pos.mpr hr_pos
      have hiff_pow : (1 + u * (η ^ r - 1)) ^ (1 / r) ≤ y ↔ 1 + u * (η ^ r - 1) ≤ y ^ r := by
        conv_lhs => rw [← hy_eq]
        exact ⟨fun h ↦ by
            by_contra hlt; push Not at hlt
            exact not_lt_of_ge h (Real.rpow_lt_rpow (Real.rpow_nonneg hy.le r) hlt h1r_pos),
          fun h ↦ Real.rpow_le_rpow hbase_pos.le h h1r_pos.le⟩
      rw [hiff_pow, le_div_iff₀ (sub_pos.mpr hηr_gt)]
      constructor <;> intro h <;> linarith

/-- Inverse-transform simulation for the power-law proposal family $\ell_{\delta,\eta}$: if
$U \sim U(0, 1)$ and $\eta > 1$, then `powerMixSampler δ η (U ω)` has law `powerMixMeasure δ η`
for every $\delta \in \mathbb{R}$. -/
theorem hasLaw_powerMixSampler {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {η : ℝ} (δ : ℝ) (hη : 1 < η)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ powerMixSampler δ η (U ω)) (powerMixMeasure δ η) P := by
  have hS_meas : Measurable (powerMixSampler δ η) := by
    rw [powerMixSampler_def]
    by_cases hδ : δ = -1 <;> simp only [hδ, ↓reduceIte] <;> fun_prop
  have _ : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map
      (powerMixSampler δ η)) :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (powerMixMeasure δ η) := isProbabilityMeasure_powerMixMeasure δ hη
  have hint₂ := TauCeti.Probability.integrable_of_eq_withDensity (powerMixMeasure_def δ η)
    (measurable_powerMixPDF δ η).aemeasurable (ae_of_all _ (powerMixPDF_nonneg δ η))
  have hq_one : rpowQuot 1 (δ + 1) = 0 := by rw [rpowQuot_def]; split_ifs <;> simp
  have hmap_eq : (TauCeti.Probability.uniformMeasure 0 1).map (powerMixSampler δ η) =
      powerMixMeasure δ η := by
    refine Measure.eq_of_cdf _ _ ?_
    ext x
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hS_meas measurableSet_Iic,
      powerMixMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ (powerMixPDF_nonneg δ η)) measurableSet_Iic hint₂.integrableOn.aemeasurable]
    rcases le_or_gt x 1 with hx1 | hx1
    · have hemp : powerMixSampler δ η ⁻¹' Iic x ∩ Ioc 0 1 = ∅ := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
        rintro ⟨hux, hu0, hu1⟩
        have hle1 := (powerMixSampler_le_iff_of_pos hη hu0 hu1 one_pos).mp (hux.trans hx1)
        rw [hq_one, zero_div] at hle1; linarith
      have hzero_int : ∫ θ in Iic x, powerMixPDF δ η θ = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ by
          rw [powerMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, h1, _⟩; linarith [mem_Iic.mp hθ]
      rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hemp, measure_empty, mul_zero,
        ENNReal.toReal_zero, hzero_int]
    · rcases le_or_gt η x with hxη | hxη
      · have hfull : powerMixSampler δ η ⁻¹' Iic x ∩ Ioc 0 1 = Ioc 0 1 := by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, and_iff_right_iff_imp]
          rintro ⟨hu0, hu1⟩
          have hleη : powerMixSampler δ η u ≤ η :=
            (powerMixSampler_le_iff_of_pos hη hu0 hu1 (zero_lt_one.trans hη)).mpr
              (by rw [div_self (rpowQuot_pos hη _).ne']; exact hu1)
          exact hleη.trans hxη
        have hone_int : ∫ θ in Iic x, powerMixPDF δ η θ = 1 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
            rw [powerMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, h2⟩
            exact (hθ (mem_Iic.mpr (h2.le.trans hxη))).elim]
          exact integral_powerMixPDF_eq_one δ hη
        rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one,
          inv_one, one_mul, hfull, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
          ENNReal.toReal_one, hone_int]
      · set q := rpowQuot x (δ + 1) / rpowQuot η (δ + 1)
        have hint_x : ∫ θ in Iic x, powerMixPDF δ η θ = q := by
          rw [← Iic_union_Ioc_eq_Iic hx1.le,
            setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              hint₂.integrableOn hint₂.integrableOn,
            setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ by
              rw [powerMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, h1, _⟩
              linarith [mem_Iic.mp hθ],
            zero_add, integral_Ioc_eq_integral_Ioo]
          have hcongr : ∀ θ ∈ Ioo 1 x, powerMixPDF δ η θ = θ ^ δ / rpowQuot η (δ + 1) :=
            fun θ hθ ↦ by simp [powerMixPDF_apply, hη, hθ.1, hθ.2.trans hxη]
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_div,
            setIntegral_rpow_Ioo_one hx1 δ]
        have hq0 : 0 ≤ q := by rw [← hint_x]; exact integral_nonneg (powerMixPDF_nonneg δ η)
        have hq1 : q ≤ 1 := by
          rw [← hint_x, ← integral_powerMixPDF_eq_one δ hη]
          exact setIntegral_le_integral hint₂ (ae_of_all _ (powerMixPDF_nonneg δ η))
        have hset_q : powerMixSampler δ η ⁻¹' Iic x ∩ Ioc 0 1 = Ioc 0 q := by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨hux, hu0, hu1⟩ ↦
              ⟨hu0, (powerMixSampler_le_iff_of_pos hη hu0 hu1 (zero_lt_one.trans hx1)).mp hux⟩,
            fun ⟨hu0, huq⟩ ↦
              ⟨(powerMixSampler_le_iff_of_pos hη hu0 (huq.trans hq1)
                  (zero_lt_one.trans hx1)).mpr huq, hu0, huq.trans hq1⟩⟩
        rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one,
          inv_one, one_mul, hset_q, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hq0, hint_x]
  rw [← hmap_eq]
  exact (hasLaw_map hS_meas.aemeasurable).fun_comp hU

/-! ### Section 4: Difference Generalized Gamma (`DGGa`) Distribution -/

/-- Pointwise nonnegativity of `diffScalePDF (cdf μ) η x`. -/
theorem diffScalePDF_cdf_nonneg (μ : Measure ℝ) (η x : ℝ) :
    0 ≤ diffScalePDF (ProbabilityTheory.cdf μ) η x := by
  rw [diffScalePDF_apply]; split_ifs with h
  · exact div_nonneg
      (sub_nonneg.mpr (monotone_cdf μ (le_mul_of_one_le_left h.2.le h.1.le)))
      (mul_pos h.2 (Real.log_pos h.1)).le
  · exact le_rfl

/-- Measurability of `diffScalePDF (cdf μ) η`. -/
theorem measurable_diffScalePDF_cdf (μ : Measure ℝ) (η : ℝ) :
    Measurable (diffScalePDF (ProbabilityTheory.cdf μ) η) := by
  rw [diffScalePDF_def]
  have hcdf : Measurable (ProbabilityTheory.cdf μ) := (monotone_cdf μ).measurable
  by_cases hη : 1 < η
  · have heq : (fun x ↦ if 1 < η ∧ 0 < x then
          (ProbabilityTheory.cdf μ (η * x) - ProbabilityTheory.cdf μ x) / (x * Real.log η)
        else 0) =
        (Ioi 0).indicator fun x ↦
          (ProbabilityTheory.cdf μ (η * x) - ProbabilityTheory.cdf μ x) / (x * Real.log η) := by
      ext x; simp [indicator, hη]
    rw [heq]
    exact (((hcdf.comp (measurable_const.mul measurable_id)).sub hcdf).div
      (measurable_id.mul measurable_const)).indicator measurableSet_Ioi
  · have heq : (fun x ↦ if 1 < η ∧ 0 < x then
          (ProbabilityTheory.cdf μ (η * x) - ProbabilityTheory.cdf μ x) / (x * Real.log η)
        else 0) = 0 := by ext x; simp [hη]
    rw [heq]; exact measurable_const

/-- Interval-mass representation of `diffScalePDF (cdf μ) η x` for $x > 0$ and $\eta > 1$. -/
theorem diffScalePDF_cdf_eq_measureReal_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {η x : ℝ} (hη : 1 < η) (hx : 0 < x) :
    diffScalePDF (ProbabilityTheory.cdf μ) η x =
      (x * Real.log η)⁻¹ * μ.real (Ioc x (η * x)) := by
  have hdiff_set : Iic (η * x) \ Iic x = Ioc x (η * x) := by ext y; simp [and_comm]
  rw [diffScalePDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hη, hx⟩).elim, cdf_eq_real,
    cdf_eq_real, ← measureReal_sdiff (Iic_subset_Iic.mpr (le_mul_of_one_le_left hx.le hη.le))
      measurableSet_Iic, hdiff_set, div_eq_inv_mul]

private theorem lintegral_ofReal_diffScalePDF_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {η : ℝ} (hμ : μ (Iic 0) = 0) (hη : 1 < η) :
    ∫⁻ x, ENNReal.ofReal (diffScalePDF (ProbabilityTheory.cdf μ) η x) = 1 := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  have hlog : 0 < Real.log η := Real.log_pos hη
  have hcompl : ∫⁻ x in (Ioi (0 : ℝ))ᶜ,
      ENNReal.ofReal (diffScalePDF (ProbabilityTheory.cdf μ) η x) = 0 :=
    (setLIntegral_eq_zero_iff measurableSet_Ioi.compl
      (ENNReal.measurable_ofReal.comp (measurable_diffScalePDF_cdf μ η))).mpr <|
      ae_of_all _ fun x hx ↦ by rw [mem_compl_iff, mem_Ioi] at hx; simp [diffScalePDF_apply, hx]
  rw [← lintegral_add_compl _ measurableSet_Ioi, hcompl, add_zero]
  set S : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ q.2 ≤ η * q.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.mul measurable_fst))
  have hstep1 : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (diffScalePDF (ProbabilityTheory.cdf μ) η x) =
        ∫⁻ v, S.indicator (fun q ↦ ENNReal.ofReal ((q.1 * Real.log η)⁻¹)) (x, v) ∂μ := by
    intro x hx
    rw [diffScalePDF_cdf_eq_measureReal_Ioc hη hx,
      ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hx hlog).le),
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have hind : (fun v ↦ S.indicator (fun q ↦ ENNReal.ofReal ((q.1 * Real.log η)⁻¹)) (x, v)) =
        (Ioc x (η * x)).indicator fun _ ↦ ENNReal.ofReal ((x * Real.log η)⁻¹) := by
      ext v; by_cases hv : x < v ∧ v ≤ η * x
      · rw [indicator_of_mem hv, indicator_of_mem hv]
      · rw [indicator_of_notMem hv, indicator_of_notMem hv]
    rw [hind, lintegral_indicator measurableSet_Ioc, setLIntegral_const, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep1]
  have hker : AEMeasurable
      (Function.uncurry fun x v : ℝ ↦
        S.indicator (fun q ↦ ENNReal.ofReal ((q.1 * Real.log η)⁻¹)) (x, v))
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
    (((ENNReal.measurable_ofReal.comp ((measurable_fst.mul measurable_const).inv)).indicator hS)
      ).aemeasurable
  rw [lintegral_lintegral_swap hker]
  have hae_pos : ∀ᵐ v ∂μ, 0 < v := by
    have hset : {v : ℝ | ¬ 0 < v} = Iic 0 := by ext v; simp
    rw [ae_iff, hset]; exact hμ
  have dinner : ∀ᵐ v ∂μ,
      (∫⁻ x in Ioi (0 : ℝ),
        S.indicator (fun q ↦ ENNReal.ofReal ((q.1 * Real.log η)⁻¹)) (x, v)) = 1 := by
    filter_upwards [hae_pos] with v hv
    have hslice : (fun x : ℝ ↦
          S.indicator (fun q ↦ ENNReal.ofReal ((q.1 * Real.log η)⁻¹)) (x, v)) =
        (Ico (v / η) v).indicator fun x ↦ ENNReal.ofReal ((x * Real.log η)⁻¹) := by
      ext x
      have hiff : (x, v) ∈ S ↔ x ∈ Ico (v / η) v := by
        simp only [S, mem_ofPred_eq, mem_Ico, div_le_iff₀' hη0]; exact and_comm
      by_cases hx : x ∈ Ico (v / η) v
      · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (mt hiff.mp hx), indicator_of_notMem hx]
    have hvη : 0 < v / η := div_pos hv hη0
    have hvle : v / η ≤ v := div_le_self hv.le hη.le
    have hsub : Ico (v / η) v ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hvη.trans_le hx.1
    rw [hslice, lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      inter_eq_self_of_subset_left hsub]
    have hii : IntervalIntegrable (fun x : ℝ ↦ (x * Real.log η)⁻¹) volume (v / η) v := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hvle]
      exact (continuousOn_id.mul continuousOn_const).inv₀ fun x hx ↦
        (mul_pos (lt_of_lt_of_le hvη (mem_Icc.mp hx).1) hlog).ne'
    have hint_inv := (intervalIntegrable_iff_integrableOn_Ioc_of_le hvle).mp hii
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (v / η) v)] fun x : ℝ ↦ (x * Real.log η)⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact inv_nonneg.mpr (mul_pos (hvη.trans hx.1) hlog).le
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_inv hnn, ← intervalIntegral.integral_of_le hvle]
    have hpull : (fun x : ℝ ↦ (x * Real.log η)⁻¹) = fun x : ℝ ↦ (Real.log η)⁻¹ * x⁻¹ := by
      ext x; rw [mul_inv_rev]
    rw [hpull, intervalIntegral.integral_const_mul, integral_inv_of_pos hvη hv,
      div_div_cancel₀ hv.ne', inv_mul_cancel₀ hlog.ne', ENNReal.ofReal_one]
  rw [lintegral_congr_ae dinner, lintegral_one, measure_univ]

/-- For any probability measure $\mu$ on $\mathbb{R}$ with $\mu((-\infty, 0]) = 0$ and $\eta > 1$,
the log-scale difference density `diffScalePDF (cdf μ) η` integrates to `1` over $\mathbb{R}$. -/
theorem integral_diffScalePDF_cdf_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {η : ℝ}
    (hμ : μ (Iic 0) = 0) (hη : 1 < η) :
    ∫ x, diffScalePDF (ProbabilityTheory.cdf μ) η x = 1 := by
  have hlin := lintegral_ofReal_diffScalePDF_cdf hμ hη
  set ν : Measure ℝ :=
    volume.withDensity fun x ↦ ENNReal.ofReal (diffScalePDF (ProbabilityTheory.cdf μ) η x)
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hlin]⟩
  have hint := TauCeti.Probability.integrable_of_eq_withDensity (ν := ν) (μ := volume) rfl
    (measurable_diffScalePDF_cdf μ η).aemeasurable (ae_of_all _ (diffScalePDF_cdf_nonneg μ η))
  have hreal : ν.real univ = 1 := probReal_univ
  rwa [TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (diffScalePDF_cdf_nonneg μ η)) MeasurableSet.univ hint.integrableOn.aemeasurable,
    Measure.restrict_univ] at hreal

/-- Identity `dggaPDF γ p η x = diffScalePDF (cdf (ggaMeasure γ p 1)) η x` for $\gamma, p > 0$. -/
theorem dggaPDF_eq_diffScalePDF {γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (x : ℝ) :
    dggaPDF γ p η x = diffScalePDF (ProbabilityTheory.cdf (ggaMeasure γ p 1)) η x := by
  by_cases h : 1 < η ∧ 0 < x
  · obtain ⟨hη, hx⟩ := h
    have _ := isProbabilityMeasure_ggaMeasure hγ hp one_pos
    have hint := TauCeti.Probability.integrable_of_eq_withDensity (ggaMeasure_eq_withDensity γ p 1)
      (measurable_ggaPDF γ p 1).aemeasurable (ae_of_all _ (ggaPDF_nonneg γ p 1))
    rw [dggaPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hx⟩).elim,
      diffScalePDF_cdf_eq_measureReal_Ioc hη hx]
    congr 1
    rw [ggaMeasure_eq_withDensity, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (ggaPDF_nonneg γ p 1)) measurableSet_Ioc hint.integrableOn.aemeasurable,
      mul_comm η x, integral_Ioc_eq_integral_Ioo]
  · simp [dggaPDF_apply, diffScalePDF_apply, h]

/-- Change-of-variables representation
$h_{\gamma,p,\eta}(x) = (\log \eta)^{-1} \int_1^\eta g_{\gamma,p,1}(\theta x)\,d\theta$. -/
theorem dggaPDF_eq_setIntegral_Ioo {γ p η x : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hx : 0 < x) :
    dggaPDF γ p η x = (Real.log η)⁻¹ * ∫ θ in Ioo (1 : ℝ) η, ggaPDF γ p 1 (θ * x) := by
  rw [dggaPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hx⟩).elim]
  have hsub := intervalIntegral.integral_comp_mul_right (f := ggaPDF γ p 1) (a := 1) (b := η) hx.ne'
  rw [one_mul, mul_comm η x, intervalIntegral.integral_of_le hη.le,
    intervalIntegral.integral_of_le (le_mul_of_one_le_right hx.le hη.le),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, smul_eq_mul] at hsub
  rw [hsub, ← mul_assoc, mul_inv_rev, mul_comm (Real.log η)⁻¹ x⁻¹]

/-- Evaluation $K^*_{0,1,1,\eta} = \log \eta$ for $\eta > 1$. -/
theorem igaConstKStar_zero_one_one {η : ℝ} (hη : 1 < η) :
    igaConstKStar 0 1 1 η = Real.log η := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  rw [igaConstKStar_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (div_le_one_of_le₀ hη.le hη0.le),
    intervalIntegral.integral_congr (g := fun x : ℝ ↦ x⁻¹)
      (fun x _ ↦ by norm_num [Real.rpow_neg_one]),
    integral_inv_of_pos (one_div_pos.mpr hη0) one_pos, one_div_one_div]

/-- Coincidence $m_{0,1,1,\eta} = \ell_{-1,\eta}$ of the special `IGa` mixing density with the
reciprocal power-law density. -/
theorem igaMixPDF_zero_one_one (η : ℝ) :
    igaMixPDF 0 1 1 η = powerMixPDF (-1) η := by
  ext θ
  rw [igaMixPDF_apply, powerMixPDF_apply]
  by_cases h : 1 < η ∧ 1 < θ ∧ θ < η
  · obtain ⟨hη, h1, h2⟩ := h
    have hcond : 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 1 < η ∧ (0 : ℝ) < 1 * 1 ∧ 1 < θ ∧
        θ < η ^ (1 / (1 : ℝ)) := ⟨one_pos, one_pos, hη, by norm_num, h1, by simpa using h2⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hη, h1, h2⟩).elim,
      igaConstKStar_zero_one_one hη, neg_add_cancel, rpowQuot_zero]
    norm_num; ring
  · have hcond : ¬ (0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 1 < η ∧ (0 : ℝ) < 1 * 1 ∧ 1 < θ ∧
        θ < η ^ (1 / (1 : ℝ))) := fun ⟨_, _, hη, _, h1, h2⟩ ↦
      h ⟨hη, h1, by simpa using h2⟩
    rw [ite_eq_right_iff.mpr fun hp ↦ (hcond hp).elim,
      ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]

/-- GGSM representation $h_{\gamma,p,\eta}(x) = \mathrm{ggsmPDF}\;\gamma\;p\;\ell_{-1,\eta}(x)$
of the difference generalized gamma density. -/
theorem dggaPDF_eq_ggsmPDF {γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) (x : ℝ) :
    dggaPDF γ p η x = ggsmPDF γ p (powerMixPDF (-1) η) x := by
  rcases le_or_gt x 0 with hx | hx
  · have hd : ¬ (0 < γ ∧ 0 < p ∧ 1 < η ∧ 0 < x) := fun ⟨_, _, _, hx'⟩ ↦ not_lt_of_ge hx hx'
    rw [dggaPDF_apply, ite_eq_right_iff.mpr fun hp ↦ (hd hp).elim, ggsmPDF_of_nonpos _ hx]
  · rw [dggaPDF_eq_setIntegral_Ioo hγ hp hη hx, ggsmPDF_apply, ← integral_const_mul]
    have hsupp : ∀ θ,
        (Ioi (0 : ℝ)).indicator (fun θ ↦ ggaPDF γ p (θ ^ p) x * powerMixPDF (-1) η θ) θ =
        (Ioo 1 η).indicator (fun θ ↦ (Real.log η)⁻¹ * ggaPDF γ p 1 (θ * x)) θ := by
      intro θ
      by_cases hθ : θ ∈ Ioo 1 η
      · have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
        rw [indicator_of_mem hθ0, indicator_of_mem hθ, powerMixPDF_apply,
          ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hη, hθ.1, hθ.2⟩).elim, neg_add_cancel, rpowQuot_zero,
          ggaPDF_of_pos hγ hp (Real.rpow_pos_of_pos hθ0 p) hx,
          ggaPDF_of_pos hγ hp one_pos (mul_pos hθ0 hx), Real.one_rpow,
          ← Real.rpow_mul hθ0.le, mul_div_cancel₀ _ hp.ne', Real.mul_rpow hθ0.le hx.le,
          Real.mul_rpow hθ0.le hx.le, mul_comm (θ ^ p) (x ^ p), Real.rpow_neg_one]
        simp only [mul_one]
        have hθcomb : θ ^ γ * θ⁻¹ = θ ^ (γ - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hθ0]; congr 1
        calc p * θ ^ γ / Real.Gamma (γ / p) * x ^ (γ - 1) * Real.exp (-(x ^ p * θ ^ p)) *
              (θ⁻¹ / Real.log η)
            = (Real.log η)⁻¹ * (p / Real.Gamma (γ / p) * ((θ ^ γ * θ⁻¹) * x ^ (γ - 1)) *
                Real.exp (-(x ^ p * θ ^ p))) := by ring
          _ = (Real.log η)⁻¹ * (p / Real.Gamma (γ / p) * (θ ^ (γ - 1) * x ^ (γ - 1)) *
                Real.exp (-(x ^ p * θ ^ p))) := by rw [hθcomb]
      · rw [indicator_of_notMem hθ]
        by_cases hθ0 : 0 < θ
        · rw [indicator_of_mem hθ0, powerMixPDF_apply,
            ite_eq_right_iff.mpr fun h ↦ (hθ ⟨h.2.1, h.2.2⟩).elim, mul_zero]
        · rw [indicator_of_notMem hθ0]
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ (hsupp θ).symm)

/-- Measure-level GGSM identity `dggaMeasure γ p η = ggsmMeasure γ p (powerMixPDF (-1) η)`. -/
theorem dggaMeasure_eq_ggsmMeasure {γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) :
    dggaMeasure γ p η = ggsmMeasure γ p (powerMixPDF (-1) η) := by
  rw [dggaMeasure_def, ggsmMeasure_def]; congr 1; ext x; rw [dggaPDF_eq_ggsmPDF hγ hp hη x]

/-- Pointwise nonnegativity of `dggaPDF γ p η x`. -/
theorem dggaPDF_nonneg (γ p η x : ℝ) : 0 ≤ dggaPDF γ p η x := by
  rw [dggaPDF_apply]; split_ifs with h
  · exact mul_nonneg (inv_nonneg.mpr (mul_pos h.2.2.2 (Real.log_pos h.2.2.1)).le)
      (integral_nonneg fun u ↦ ggaPDF_nonneg γ p 1 u)
  · exact le_rfl

/-- Measurability of `dggaPDF γ p η`. -/
theorem measurable_dggaPDF (γ p η : ℝ) : Measurable (dggaPDF γ p η) := by
  by_cases h : 0 < γ ∧ 0 < p
  · have heq : dggaPDF γ p η = diffScalePDF (ProbabilityTheory.cdf (ggaMeasure γ p 1)) η := by
      ext x; exact dggaPDF_eq_diffScalePDF h.1 h.2 x
    rw [heq]; exact measurable_diffScalePDF_cdf (ggaMeasure γ p 1) η
  · have heq : dggaPDF γ p η = 0 := by
      ext x; simp only [Pi.zero_apply, dggaPDF_apply]
      exact ite_eq_right_iff.mpr fun hh ↦ (h ⟨hh.1, hh.2.1⟩).elim
    rw [heq]; exact measurable_const

/-- For $\gamma, p > 0$ and $\eta > 1$, `dggaMeasure γ p η` is a probability measure. -/
theorem isProbabilityMeasure_dggaMeasure {γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) :
    IsProbabilityMeasure (dggaMeasure γ p η) := by
  rw [dggaMeasure_eq_ggsmMeasure hγ hp hη]
  exact isProbabilityMeasure_ggsmMeasure hγ hp (measurable_powerMixPDF (-1) η)
    (powerMixPDF_nonneg (-1) η) (setIntegral_powerMixPDF_Ioi_zero_eq_one (-1) hη)

/-- The density `dggaPDF γ p η` integrates to `1` over `ℝ` when $\gamma, p > 0$ and $\eta > 1$. -/
theorem integral_dggaPDF_eq_one {γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) :
    ∫ x, dggaPDF γ p η x = 1 := by
  simp_rw [dggaPDF_eq_ggsmPDF hγ hp hη]
  exact integral_ggsmPDF_eq_one hγ hp (measurable_powerMixPDF (-1) η)
    (powerMixPDF_nonneg (-1) η) (setIntegral_powerMixPDF_Ioi_zero_eq_one (-1) hη)

/-- Exact simulation of $\mathrm{DGGa}(\gamma, p, \eta)$: if $Y \sim \mathrm{Ga}(\gamma/p, 1)$ and
$U \sim U(0, 1)$ are independent, then $Y^{1/p} / \eta^U \sim \mathrm{DGGa}(\gamma, p, \eta)$. -/
theorem hasLaw_dggaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y U : Ω → ℝ}
    {γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) (hYU : IndepFun Y U P)
    (hY : HasLaw Y (ProbabilityTheory.gammaMeasure (γ / p) 1) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ (Y ω) ^ (1 / p) / η ^ (U ω)) (dggaMeasure γ p η) P := by
  rw [dggaMeasure_eq_ggsmMeasure hγ hp hη]
  have hZ : HasLaw (fun ω ↦ η ^ (U ω)) (powerMixMeasure (-1) η) P := by
    simpa [powerMixSampler_apply] using hasLaw_powerMixSampler (-1) hη hU
  rw [powerMixMeasure_def] at hZ
  have hYZ : IndepFun Y (fun ω ↦ η ^ (U ω)) P :=
    hYU.comp measurable_id (by fun_prop : Measurable fun u : ℝ ↦ η ^ u)
  have hm_nonpos : ∀ θ ≤ 0, powerMixPDF (-1) η θ = 0 := fun θ hθ ↦ by
    rw [powerMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, h1, _⟩; linarith
  exact hasLaw_ggsmMeasure hγ hp (measurable_powerMixPDF (-1) η)
    (powerMixPDF_nonneg (-1) η) hm_nonpos (setIntegral_powerMixPDF_Ioi_zero_eq_one (-1) hη)
    hYZ hY hZ

end Papers.arxiv_2203_00635
