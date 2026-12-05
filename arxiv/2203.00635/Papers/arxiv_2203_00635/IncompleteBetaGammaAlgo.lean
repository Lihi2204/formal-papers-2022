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

public import Papers.arxiv_2203_00635.IncompleteBetaGammaMix

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments

/-!
# Incomplete Beta Gamma Mixture (`IBGM`) Moments and Simulation Algorithms

Complete formalization under standard Lean axioms of Proposition 2.3 (real-power moments of
$\mathrm{IBGM}(\beta, \gamma, p, \eta)$), Algorithm IBGM1, Algorithm IBGM2, the limiting behavior
$V_2 \to 1$ as $\eta \downarrow 1$, and the rejection-probability erratum at L391 from Section 2.2
and Section 6 of `arXiv:2203.00635v1`.

## Main declarations

- **Proposition 2.3 (real-power moments of $\mathrm{IBGM}$)**:
  `Papers.arxiv_2203_00635.integrable_rpow_ibgmMeasure_of_pos`,
  `Papers.arxiv_2203_00635.integrable_rpow_ibgmMeasure`,
  `Papers.arxiv_2203_00635.integral_rpow_ibgmMeasure`,
  `Papers.arxiv_2203_00635.integral_rpow_hasLaw_ibgmMeasure`.
- **Algorithm IBGM1**:
  `Papers.arxiv_2203_00635.hasLaw_ibgm1`.
- **Algorithm IBGM2, $V_2 \to 1$, and L391 erratum**:
  `Papers.arxiv_2203_00635.ibgmAcceptPhi2D`, `Papers.arxiv_2203_00635.ibgmAcceptPhi2D_def`,
  `Papers.arxiv_2203_00635.ibgmAcceptPhi2D_apply`,
  `Papers.arxiv_2203_00635.ibgmAcceptPhi2N`, `Papers.arxiv_2203_00635.ibgmAcceptPhi2N_def`,
  `Papers.arxiv_2203_00635.ibgmAcceptPhi2N_apply`,
  `Papers.arxiv_2203_00635.ibgmAcceptPhi2`, `Papers.arxiv_2203_00635.ibgmAcceptPhi2_def`,
  `Papers.arxiv_2203_00635.ibgmAcceptPhi2_apply`,
  `Papers.arxiv_2203_00635.ibgmEnvelopeV2`, `Papers.arxiv_2203_00635.ibgmEnvelopeV2_def`,
  `Papers.arxiv_2203_00635.ibgmEnvelopeV2_apply`,
  `Papers.arxiv_2203_00635.ibgmEnvelopeV2_eq_ratio`,
  `Papers.arxiv_2203_00635.ibgmEnvelopeV2_nat_eq`,
  `Papers.arxiv_2203_00635.ibgmAcceptPhi2_eq_ggsmAcceptRatio`,
  `Papers.arxiv_2203_00635.ibgm2AcceptProb_eq`,
  `Papers.arxiv_2203_00635.ibgm2RejectProb_eq`,
  `Papers.arxiv_2203_00635.hasLaw_ibgm2`,
  `Papers.arxiv_2203_00635.tendsto_ibgmEnvelopeV2_one`,
  `Papers.arxiv_2203_00635.ibgmRejectProb_ne_inv_V2_example`.

## Source correspondence

- `Grabchak_Sabino_PTSOUPTSArxiv.tex` (`arXiv:2203.00635v1`), §2.2
  (Proposition 2.3 , L351–358; Algorithm IBGM1, L362–364;
  Algorithm IBGM2 and $V_2 \to 1$, L366–395) and §6 (, L1016–1036).

## Formalization Notes

- In §2.2 following Algorithm IBGM2 (L391 of `arXiv:2203.00635v1`), the prose states that "the
  probability of rejection is $1/V_2$"; in fact $1/V_2$ is the single-iteration *acceptance*
  probability (`ibgm2AcceptProb_eq`), whereas the single-iteration *rejection* probability is
  $1 - 1/V_2$ (`ibgm2RejectProb_eq`), verified on $\beta = 0, \gamma = 1, p = 1, \eta = e^2$
  with $V_2 = (e^2 + 1)/2$ in `ibgmRejectProb_ne_inv_V2_example`.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Private integration, support, and change-of-variables helpers -/

private theorem rpow_mul_inv {θ : ℝ} (hθ : 0 < θ) (a : ℝ) : θ ^ a * θ⁻¹ = θ ^ (a - 1) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add hθ, sub_eq_add_neg]

private theorem ibgmMixPDF_eq_zero_of_le_one {β γ p η θ : ℝ} (hθ : θ ≤ 1) :
    ibgmMixPDF β γ p η θ = 0 := by
  rw [ibgmMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, h1, _⟩; linarith

private theorem rpow_mem_Icc_min_max {η θ : ℝ} (hθ : θ ∈ Ioo 1 η) (r : ℝ) :
    min 1 (η ^ r) ≤ θ ^ r ∧ θ ^ r ≤ max 1 (η ^ r) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  rcases le_or_gt 0 r with hr | hr
  · exact ⟨(min_le_left _ _).trans ((Real.one_rpow r).symm.trans_le
        (Real.rpow_le_rpow zero_le_one hθ.1.le hr)),
      (Real.rpow_le_rpow hθ0.le hθ.2.le hr).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hθ0 hθ.2.le hr.le),
      ((Real.rpow_le_rpow_of_nonpos zero_lt_one hθ.1.le hr.le).trans_eq
        (Real.one_rpow _)).trans (le_max_left _ _)⟩

private theorem continuousOn_rpow_Icc (r η : ℝ) : ContinuousOn (fun θ : ℝ ↦ θ ^ r) (Icc 1 η) :=
  ContinuousOn.rpow_const continuousOn_id fun θ (hθ : θ ∈ Icc 1 η) ↦
    Or.inl (zero_lt_one.trans_le hθ.1).ne'

private theorem integrableOn_rpow_Ioo_one (r : ℝ) {η : ℝ} (hη : 1 < η) :
    IntegrableOn (fun θ : ℝ ↦ θ ^ r) (Ioo 1 η) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hη.le).mp
    ((continuousOn_rpow_Icc r η).mono (uIcc_of_le hη.le).subset).intervalIntegrable

private theorem integrableOn_mul_rpowQuot {η s c : ℝ} (hη : 1 < η) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 1 η)) :
    IntegrableOn (fun θ : ℝ ↦ c * (f θ * rpowQuot θ s)) (Ioo 1 η) := by
  have hcont : ContinuousOn (fun θ : ℝ ↦ f θ * rpowQuot θ s) (uIcc 1 η) := by
    rw [uIcc_of_le hη.le]
    by_cases hs : s = 0
    · simp only [hs, rpowQuot_zero]
      exact hf.mul (Real.continuousOn_log.mono fun θ (hθ : θ ∈ Icc 1 η) ↦
        (zero_lt_one.trans_le hθ.1).ne')
    · simp only [rpowQuot_of_ne_zero _ hs]
      exact hf.mul (((continuousOn_rpow_Icc s η).sub continuousOn_const).div_const _)
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hη.le).mp
    hcont.intervalIntegrable).const_mul c

private theorem ibgm_rpow_mul_rpowQuot {p β θ : ℝ} {γ : ℕ} (hθ : 0 < θ) (k : ℕ)
    (hpk : p * (k : ℝ) - β ≠ 0) :
    θ ^ (p * (γ : ℝ) - β - 1) * rpowQuot θ (β - p * k) =
      (p * k - β)⁻¹ * (θ ^ (p * (γ : ℝ) - β - 1) - θ ^ (p * ((γ : ℝ) - k) - 1)) := by
  have hβpk : β - p * (k : ℝ) ≠ 0 := fun h ↦ hpk (by linarith)
  have hpow : θ ^ (p * (γ : ℝ) - β - 1) * θ ^ (β - p * k) = θ ^ (p * ((γ : ℝ) - k) - 1) := by
    rw [← Real.rpow_add hθ]; congr 1; ring
  rw [rpowQuot_of_ne_zero θ hβpk]
  calc θ ^ (p * (γ : ℝ) - β - 1) * ((θ ^ (β - p * k) - 1) / (β - p * k))
      = (p * k - β)⁻¹ *
          (θ ^ (p * (γ : ℝ) - β - 1) - θ ^ (p * (γ : ℝ) - β - 1) * θ ^ (β - p * k)) := by
        field_simp [hpk, hβpk]; ring
    _ = (p * k - β)⁻¹ * (θ ^ (p * (γ : ℝ) - β - 1) - θ ^ (p * ((γ : ℝ) - k) - 1)) := by
        rw [hpow]

private theorem setIntegral_rpow_sub_one_mul_log {η a : ℝ} (hη : 1 < η) (ha : a ≠ 0) :
    ∫ θ in Ioo 1 η, θ ^ (a - 1) * Real.log θ = (η ^ a * (a * Real.log η - 1) + 1) / a ^ 2 := by
  have hderiv : ∀ θ ∈ uIcc 1 η,
      HasDerivAt (fun x : ℝ ↦ x ^ a * (a * Real.log x - 1) / a ^ 2)
        (θ ^ (a - 1) * Real.log θ) θ := by
    intro θ hθ
    rw [uIcc_of_le hη.le] at hθ
    have hθ0 : 0 < θ := zero_lt_one.trans_le hθ.1
    refine (((Real.hasDerivAt_rpow_const (p := a) (Or.inl hθ0.ne')).mul
      (((Real.hasDerivAt_log hθ0.ne').const_mul a).sub_const 1)).div_const (a ^ 2)).congr_deriv
      ?_
    have hcomb := rpow_mul_inv hθ0 a
    calc (a * θ ^ (a - 1) * (a * Real.log θ - 1) + θ ^ a * (a * θ⁻¹)) / a ^ 2
        = (a ^ 2 * (θ ^ (a - 1) * Real.log θ) - a * θ ^ (a - 1) +
            a * (θ ^ a * θ⁻¹)) / a ^ 2 := by ring
      _ = (a ^ 2 * (θ ^ (a - 1) * Real.log θ)) / a ^ 2 := by rw [hcomb]; ring
      _ = θ ^ (a - 1) * Real.log θ := by field_simp [ha]
  have hcont : ContinuousOn (fun θ : ℝ ↦ θ ^ (a - 1) * Real.log θ) (uIcc 1 η) := by
    rw [uIcc_of_le hη.le]
    exact (continuousOn_rpow_Icc (a - 1) η).mul
      (Real.continuousOn_log.mono fun θ (hθ : θ ∈ Icc 1 η) ↦ (zero_lt_one.trans_le hθ.1).ne')
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [Real.one_rpow, Real.log_one, mul_zero, zero_sub, one_mul]; ring

private theorem setIntegral_inv_mul_log {η : ℝ} (hη : 1 < η) :
    ∫ θ in Ioo 1 η, θ⁻¹ * Real.log θ = (Real.log η) ^ 2 / 2 := by
  have hderiv : ∀ θ ∈ uIcc 1 η,
      HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 / 2) (θ⁻¹ * Real.log θ) θ := fun θ hθ ↦ by
    rw [uIcc_of_le hη.le] at hθ
    exact (((Real.hasDerivAt_log (zero_lt_one.trans_le hθ.1).ne').pow 2).div_const 2).congr_deriv
      (by ring)
  have hcont : ContinuousOn (fun θ : ℝ ↦ θ⁻¹ * Real.log θ) (uIcc 1 η) := by
    rw [uIcc_of_le hη.le]
    exact (continuousOn_inv₀.mono fun θ (hθ : θ ∈ Icc 1 η) ↦
      (zero_lt_one.trans_le hθ.1).ne').mul
      (Real.continuousOn_log.mono fun θ (hθ : θ ∈ Icc 1 η) ↦ (zero_lt_one.trans_le hθ.1).ne')
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; simp

private theorem setIntegral_rpow_mul_rpowQuot {η : ℝ} (hη : 1 < η) (s ξ : ℝ) :
    ∫ θ in Ioo 1 η, θ ^ (-ξ - 1) * rpowQuot θ (-s) = ibgmMomentTerm η s ξ := by
  by_cases hs : s = 0
  · subst hs; simp only [neg_zero, rpowQuot_zero, ibgmMomentTerm_zero_left]
    by_cases hξ : ξ = 0
    · subst hξ; simp only [↓reduceIte, neg_zero, zero_sub, ← setIntegral_inv_mul_log hη]
      exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by rw [Real.rpow_neg_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hξ h).elim,
        setIntegral_rpow_sub_one_mul_log hη (neg_ne_zero.mpr hξ)]; ring
  · rw [ibgmMomentTerm_def, ite_eq_right_iff.mpr fun h ↦ (hs h).elim]
    have hcongr : ∀ θ ∈ Ioo 1 η,
        θ ^ (-ξ - 1) * rpowQuot θ (-s) = s⁻¹ * (θ ^ (-ξ - 1) - θ ^ (-s - ξ - 1)) := by
      intro θ hθ
      have hsplit : θ ^ (-ξ - 1) * θ ^ (-s) = θ ^ (-s - ξ - 1) := by
        rw [← Real.rpow_add (zero_lt_one.trans hθ.1)]; congr 1; ring
      rw [rpowQuot_of_ne_zero θ (neg_ne_zero.mpr hs)]
      calc θ ^ (-ξ - 1) * ((θ ^ (-s) - 1) / (-s))
          = s⁻¹ * (θ ^ (-ξ - 1) - θ ^ (-ξ - 1) * θ ^ (-s)) := by field_simp [hs]; ring
        _ = s⁻¹ * (θ ^ (-ξ - 1) - θ ^ (-s - ξ - 1)) := by rw [hsplit]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_sub (integrableOn_rpow_Ioo_one _ hη) (integrableOn_rpow_Ioo_one _ hη),
      setIntegral_rpow_Ioo_one hη (-ξ - 1), setIntegral_rpow_Ioo_one hη (-s - ξ - 1),
      show -ξ - 1 + 1 = -ξ by ring, show -s - ξ - 1 + 1 = -s - ξ by ring, div_eq_inv_mul]

private theorem mul_rpow_image_Ioo {p u η : ℝ} (hp : 0 < p) (hu : 0 < u) (hη : 1 < η) :
    (fun θ : ℝ ↦ u * θ ^ p) '' Ioo 1 η = Ioo u (u * η ^ p) := by
  ext ϑ; constructor
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simpa using mul_lt_mul_of_pos_left (Real.rpow_lt_rpow zero_le_one h1 hp) hu,
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (zero_lt_one.trans h1).le h2 hp) hu⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(ϑ / u) ^ (1 / p), ⟨by
        simpa using Real.rpow_lt_rpow zero_le_one ((one_lt_div hu).mpr h1) (one_div_pos.mpr hp),
      ?_⟩, ?_⟩
    · rw [show η = (η ^ p) ^ (1 / p) by
        rw [← Real.rpow_mul (zero_lt_one.trans hη).le, mul_one_div_cancel hp.ne', Real.rpow_one]]
      exact Real.rpow_lt_rpow (div_pos (hu.trans h1) hu).le ((div_lt_iff₀' hu).mpr h2)
        (one_div_pos.mpr hp)
    · change u * ((ϑ / u) ^ (1 / p)) ^ p = ϑ
      rw [← Real.rpow_mul (div_pos (hu.trans h1) hu).le, one_div_mul_cancel hp.ne',
        Real.rpow_one, mul_div_cancel₀ _ hu.ne']

private theorem setIntegral_mul_rpow_change_var {p u η : ℝ} (hp : 0 < p) (hu : 0 < u)
    (hη : 1 < η) (g : ℝ → ℝ) :
    ∫ ϑ in Ioo u (u * η ^ p), g ϑ = ∫ θ in Ioo 1 η, (u * p * θ ^ (p - 1)) * g (u * θ ^ p) := by
  have hinj : InjOn (fun θ : ℝ ↦ u * θ ^ p) (Ioo 1 η) := fun θ₁ hθ₁ θ₂ hθ₂ h ↦ by
    dsimp only at h
    have := congrArg (fun x : ℝ ↦ x ^ (1 / p)) (mul_left_cancel₀ hu.ne' h)
    rwa [← Real.rpow_mul (zero_lt_one.trans hθ₁.1).le,
      ← Real.rpow_mul (zero_lt_one.trans hθ₂.1).le, mul_one_div_cancel hp.ne',
      Real.rpow_one, Real.rpow_one] at this
  have hderiv : ∀ θ ∈ Ioo 1 η,
      HasDerivWithinAt (fun x : ℝ ↦ u * x ^ p) (u * p * θ ^ (p - 1)) (Ioo 1 η) θ := fun θ hθ ↦
    (((Real.hasDerivAt_rpow_const (p := p)
      (Or.inl (zero_lt_one.trans hθ.1).ne')).const_mul u).congr_deriv (by ring)).hasDerivWithinAt
  rw [← mul_rpow_image_Ioo hp hu hη,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hu.le hp.le)
    (Real.rpow_nonneg (zero_lt_one.trans hθ.1).le _)), smul_eq_mul]

/-! ### Section 1: Proposition 2.3 — Real-Power Moments of $\mathrm{IBGM}$ -/

private theorem ae_mem_Ioo_ibgmMixMeasure (β γ p η : ℝ) :
    ∀ᵐ θ ∂ibgmMixMeasure β γ p η, θ ∈ Ioo 1 η := by
  have hcompl : {θ : ℝ | θ ∉ Ioo 1 η} = (Ioo 1 η)ᶜ := rfl
  rw [ae_iff, hcompl, ibgmMixMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  refine (setLIntegral_eq_zero_iff measurableSet_Ioo.compl
    (ENNReal.measurable_ofReal.comp (measurable_ibgmMixPDF β γ p η))).mpr ?_
  filter_upwards with θ hθ
  rw [Function.comp_apply, ibgmMixPDF_apply,
    ite_eq_right_iff.mpr fun h ↦ (hθ ⟨h.2.2.2.1, h.2.2.2.2⟩).elim, ENNReal.ofReal_zero]

private theorem integrable_rpow_ibgmMixMeasure {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (r : ℝ) : Integrable (fun θ : ℝ ↦ θ ^ r) (ibgmMixMeasure β γ p η) := by
  have _ := isProbabilityMeasure_ibgmMixMeasure (β := β) hγ hp hη
  refine (integrable_const (max 1 (η ^ r))).mono'
    (by fun_prop : Measurable fun θ : ℝ ↦ θ ^ r).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Ioo_ibgmMixMeasure β γ p η] with θ hθ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hθ.1).le _)]
  exact (rpow_mem_Icc_min_max hθ r).2

private theorem integral_rpow_ibgmMixMeasure (β γ p η r : ℝ) :
    ∫ θ, θ ^ r ∂ibgmMixMeasure β γ p η = ∫ θ in Ioo 1 η, θ ^ r * ibgmMixPDF β γ p η θ := by
  rw [ibgmMixMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_ibgmMixPDF β γ p η).aemeasurable (ae_of_all _ (ibgmMixPDF_nonneg β γ p η))]
  simp only [smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 1 η) fun θ hθ ↦ by
    rw [ibgmMixPDF_apply, ite_eq_right_iff.mpr fun h ↦ (hθ ⟨h.2.2.2.1, h.2.2.2.2⟩).elim,
      zero_mul]]
  exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ mul_comm _ _

private theorem prod_ibgm_hasLaw {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    HasLaw (fun q : ℝ × ℝ ↦ q.1 ^ (1 / p) / q.2) (ibgmMeasure β γ p η)
      ((ProbabilityTheory.gammaMeasure ((p * γ - β) / p) 1).prod (ibgmMixMeasure β γ p η)) := by
  have hα : 0 < p * γ - β := sub_pos.mpr hβ
  set μ := ProbabilityTheory.gammaMeasure ((p * γ - β) / p) 1
  set ν := ibgmMixMeasure β γ p η
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (div_pos hα hp) one_pos
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_ibgmMixMeasure hγ hp hη
  have hfst : HasLaw Prod.fst μ (μ.prod ν) := ⟨measurable_fst.aemeasurable, by simp⟩
  have hsnd : HasLaw Prod.snd ν (μ.prod ν) := ⟨measurable_snd.aemeasurable, by simp⟩
  rw [ibgmMeasure_eq_ggsmMeasure hγ hp hη hβ]
  refine hasLaw_ggsmMeasure hα hp (measurable_ibgmMixPDF β γ p η) (ibgmMixPDF_nonneg β γ p η)
    (fun θ hθ ↦ ibgmMixPDF_eq_zero_of_le_one (hθ.trans zero_le_one))
    (setIntegral_ibgmMixPDF_Ioi_zero_eq_one hγ hp hη)
    ((indepFun_iff_hasLaw_prodMk_prod hfst hsnd).2 HasLaw.id) hfst ?_
  simpa [ν, ibgmMixMeasure_def] using hsnd

private theorem ae_pos_fst_prod {μ ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 < x) : ∀ᵐ q : ℝ × ℝ ∂μ.prod ν, 0 < q.1 := by
  have hμ0 : μ (Iic 0) = 0 := by rwa [← show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp, ← ae_iff]
  rw [ae_iff, show {q : ℝ × ℝ | ¬ 0 < q.1} = Iic 0 ×ˢ univ by ext q; simp,
    Measure.prod_prod, hμ0, zero_mul]

private theorem ae_pos_snd_prod {μ ν : Measure ℝ} [SFinite ν] (hν : ∀ᵐ y ∂ν, 0 < y) :
    ∀ᵐ q : ℝ × ℝ ∂μ.prod ν, 0 < q.2 := by
  have hν0 : ν (Iic 0) = 0 := by rwa [← show {y : ℝ | ¬ 0 < y} = Iic 0 by ext y; simp, ← ae_iff]
  rw [ae_iff, show {q : ℝ × ℝ | ¬ 0 < q.2} = univ ×ˢ Iic 0 by ext q; simp,
    Measure.prod_prod, hν0, mul_zero]

private theorem ae_rpow_div_prod {α β γ p ξ : ℝ} (hp : 0 < p) (hγ : 0 < γ) {η : ℝ} (hη : 1 < η) :
    (fun q : ℝ × ℝ ↦ (q.1 ^ (1 / p)) ^ ξ * q.2 ^ (-ξ)) =ᵐ[
        (ProbabilityTheory.gammaMeasure (α / p) 1).prod (ibgmMixMeasure β γ p η)]
      (fun q : ℝ × ℝ ↦ (q.1 ^ (1 / p) / q.2) ^ ξ) := by
  have _ : IsProbabilityMeasure (ibgmMixMeasure β γ p η) :=
    isProbabilityMeasure_ibgmMixMeasure hγ hp hη
  have hq1 : ∀ᵐ q : ℝ × ℝ ∂(ProbabilityTheory.gammaMeasure (α / p) 1).prod
      (ibgmMixMeasure β γ p η), 0 < q.1 :=
    ae_pos_fst_prod (TauCeti.Probability.ae_pos_gammaMeasure _ 1)
  have hq2 : ∀ᵐ q : ℝ × ℝ ∂(ProbabilityTheory.gammaMeasure (α / p) 1).prod
      (ibgmMixMeasure β γ p η), 0 < q.2 := ae_pos_snd_prod <| by
    filter_upwards [ae_mem_Ioo_ibgmMixMeasure β γ p η] with θ hθ
    exact zero_lt_one.trans hθ.1
  filter_upwards [hq1, hq2] with q h1 h2
  rw [Real.div_rpow (Real.rpow_nonneg h1.le _) h2.le, Real.rpow_neg h2.le, ← div_eq_mul_inv]

/-- Integrability of real-power moments $u \mapsto u^\xi$ under `ibgmMeasure β γ p η` for all
real $\gamma > 0$, $p > 0$, $\eta > 1$, $\beta < p\gamma$, and $\xi > \beta - p\gamma$. -/
theorem integrable_rpow_ibgmMeasure_of_pos {β γ p η ξ : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * γ) (hξ : β - p * γ < ξ) :
    Integrable (fun u : ℝ ↦ u ^ ξ) (ibgmMeasure β γ p η) := by
  have hα : 0 < p * γ - β := sub_pos.mpr hβ
  set μ := ProbabilityTheory.gammaMeasure ((p * γ - β) / p) 1
  set ν := ibgmMixMeasure β γ p η
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (div_pos hα hp) one_pos
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_ibgmMixMeasure hγ hp hη
  rw [← (prod_ibgm_hasLaw hγ hp hη hβ).map_eq, integrable_map_measure
    (by fun_prop : Measurable fun u : ℝ ↦ u ^ ξ).aestronglyMeasurable
    (by fun_prop : Measurable fun q : ℝ × ℝ ↦ q.1 ^ (1 / p) / q.2).aemeasurable]
  have hY := hasLaw_ggaMeasure_of_gammaMeasure hα hp one_pos (HasLaw.id (μ := μ))
  have hint_y : Integrable (fun y : ℝ ↦ (y ^ (1 / p)) ^ ξ) μ := by
    simpa [Function.comp_def, id_eq, div_one] using hY.integrable_comp
      ((integrable_rpow_ggaMeasure_iff hα hp one_pos ξ).mpr (by linarith))
  exact (hint_y.mul_prod (integrable_rpow_ibgmMixMeasure (β := β) hγ hp hη (-ξ))).congr
    (ae_rpow_div_prod hp hγ hη)

/-- Integrability of $u \mapsto u^\xi$ under `ibgmMeasure β (γ : ℝ) p η` for integer
$\gamma \ge 1$ and $\xi > \beta - p\gamma$ (Proposition 2.3). -/
theorem integrable_rpow_ibgmMeasure {β p η ξ : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * (γ : ℝ)) (hξ : β - p * (γ : ℝ) < ξ) :
    Integrable (fun u : ℝ ↦ u ^ ξ) (ibgmMeasure β (γ : ℝ) p η) :=
  integrable_rpow_ibgmMeasure_of_pos (Nat.cast_pos.mpr (by omega)) hp hη hβ hξ

/-- Proposition 2.3: closed-form real-power moment formula
for `ibgmMeasure β (γ : ℝ) p η` with integer $\gamma \ge 1$ and $\xi > \beta - p\gamma$,
covering all cases including $\beta = pk$, $\xi = 0$, and $\beta - pk - \xi = 0$. -/
theorem integral_rpow_ibgmMeasure {β p η ξ : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * (γ : ℝ)) (hξ : β - p * (γ : ℝ) < ξ) :
    ∫ u, u ^ ξ ∂ibgmMeasure β (γ : ℝ) p η =
      Real.Gamma ((γ : ℝ) + (ξ - β) / p) /
          (Real.Gamma ((γ : ℝ) - β / p) * ibgmConstCStar β (γ : ℝ) p η) *
        ∑ k ∈ Finset.range γ,
          (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * ibgmMomentTerm η (p * k - β) ξ := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : 0 < p * (γ : ℝ) - β := sub_pos.mpr hβ
  set μ := ProbabilityTheory.gammaMeasure ((p * (γ : ℝ) - β) / p) 1
  set ν := ibgmMixMeasure β (γ : ℝ) p η
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (div_pos hα hp) one_pos
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_ibgmMixMeasure hγpos hp hη
  have hprod_eq : ∫ u, u ^ ξ ∂ibgmMeasure β (γ : ℝ) p η =
      (∫ y, (y ^ (1 / p)) ^ ξ ∂μ) * ∫ θ, θ ^ (-ξ) ∂ν := by
    rw [← (prod_ibgm_hasLaw hγpos hp hη hβ).integral_comp
        (by fun_prop : Measurable fun u : ℝ ↦ u ^ ξ).aestronglyMeasurable,
      ← integral_prod_mul (μ := μ) (ν := ν)
        (fun y : ℝ ↦ (y ^ (1 / p)) ^ ξ) (fun θ : ℝ ↦ θ ^ (-ξ))]
    dsimp only [Function.comp_def]
    exact integral_congr_ae (ae_rpow_div_prod (α := p * (γ : ℝ) - β) hp hγpos hη).symm
  have hint1 : ∫ y, (y ^ (1 / p)) ^ ξ ∂μ =
      Real.Gamma ((γ : ℝ) + (ξ - β) / p) / Real.Gamma ((γ : ℝ) - β / p) := by
    have hY := hasLaw_ggaMeasure_of_gammaMeasure hα hp one_pos (HasLaw.id (μ := μ))
    have hcomp := hY.integral_comp
      (by fun_prop : Measurable fun u : ℝ ↦ u ^ ξ).aestronglyMeasurable
    simp only [Function.comp_def, id_eq, div_one] at hcomp
    rw [hcomp, integral_rpow_ggaMeasure hα hp one_pos (by linarith), Real.one_rpow, mul_one,
      show (p * (γ : ℝ) - β + ξ) / p = (γ : ℝ) + (ξ - β) / p by field_simp [hp.ne']; ring,
      show (p * (γ : ℝ) - β) / p = (γ : ℝ) - β / p by field_simp [hp.ne']]
  have hint2 : ∫ θ, θ ^ (-ξ) ∂ν = (ibgmConstCStar β (γ : ℝ) p η)⁻¹ *
      ∑ k ∈ Finset.range γ,
        (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * ibgmMomentTerm η (p * k - β) ξ := by
    rw [integral_rpow_ibgmMixMeasure]
    have hcongr : ∀ θ ∈ Ioo 1 η, θ ^ (-ξ) * ibgmMixPDF β (γ : ℝ) p η θ =
        (ibgmConstCStar β (γ : ℝ) p η)⁻¹ * ∑ k ∈ Finset.range γ,
          ((Nat.choose (γ - 1) k : ℝ) * (-1) ^ k) *
            (θ ^ (-ξ - 1) * rpowQuot θ (-(p * k - β))) := by
      intro θ hθ
      rw [ibgmMixPDF_nat_eq hγ hp hη hθ.1 hθ.2, mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show -(p * (k : ℝ) - β) = β - p * k by ring,
        ← rpow_mul_inv (zero_lt_one.trans hθ.1) (-ξ)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, setIntegral_rpow_mul_rpowQuot hη (p * k - β) ξ]
    · exact fun k _ ↦ integrableOn_mul_rpowQuot hη (continuousOn_rpow_Icc (-ξ - 1) η)
  rw [hprod_eq, hint1, hint2]; ring

/-- Random-variable expectation version of Proposition 2.3 for $W \sim \mathrm{IBGM}(\beta, \gamma,
p, \eta)$ with integer $\gamma \ge 1$ and $\xi > \beta - p\gamma$. -/
theorem integral_rpow_hasLaw_ibgmMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} {β p η ξ : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * (γ : ℝ)) (hξ : β - p * (γ : ℝ) < ξ)
    (hW : HasLaw W (ibgmMeasure β (γ : ℝ) p η) P) :
    ∫ ω, (W ω) ^ ξ ∂P =
      Real.Gamma ((γ : ℝ) + (ξ - β) / p) /
          (Real.Gamma ((γ : ℝ) - β / p) * ibgmConstCStar β (γ : ℝ) p η) *
        ∑ k ∈ Finset.range γ,
          (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * ibgmMomentTerm η (p * k - β) ξ :=
  (hW.integral_comp (by fun_prop : Measurable fun u : ℝ ↦ u ^ ξ).aestronglyMeasurable).trans
    (integral_rpow_ibgmMeasure hγ hp hη hβ hξ)

/-! ### Section 2: Algorithm IBGM1 -/

/-- Exactness of Algorithm IBGM1 (L362–364): if $Y \sim \mathrm{Ga}(\gamma - \beta/p, 1)$ and
$Z \sim m^\sharp_{\beta/p, \gamma, 1, \eta^p}$ are independent, then $(Y / Z)^{1/p}$ has law
$\mathrm{IBGM}(\beta, \gamma, p, \eta)$. -/
theorem hasLaw_ibgm1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ℝ}
    {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) (hβ : β < p * γ)
    (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (ProbabilityTheory.gammaMeasure (γ - β / p) 1) P)
    (hZ : HasLaw Z (ibgmMixMeasure (β / p) γ 1 (η ^ p)) P) :
    HasLaw (fun ω ↦ (Y ω / Z ω) ^ (1 / p)) (ibgmMeasure β γ p η) P := by
  have hηp : 1 < η ^ p := by simpa using Real.rpow_lt_rpow zero_le_one hη hp
  have hdiv : (p * γ - β) / p = γ - β / p := by field_simp [hp.ne']
  have hggsm : HasLaw (fun ω ↦ (Y ω) ^ (1 / p) / (Z ω) ^ (1 / p)) (ibgmMeasure β γ p η) P := by
    rw [ibgmMeasure_eq_ggsmMeasure hγ hp hη hβ]
    refine hasLaw_ggsmMeasure (sub_pos.mpr hβ) hp (measurable_ibgmMixPDF β γ p η)
      (ibgmMixPDF_nonneg β γ p η)
      (fun θ hθ ↦ ibgmMixPDF_eq_zero_of_le_one (hθ.trans zero_le_one))
      (setIntegral_ibgmMixPDF_Ioi_zero_eq_one hγ hp hη)
      (hYZ.comp measurable_id (by fun_prop : Measurable fun z : ℝ ↦ z ^ (1 / p))) (hdiv ▸ hY) ?_
    simpa [ibgmMixMeasure_def] using hasLaw_ibgmMixMeasure_rpow hγ hp hη hZ
  refine hggsm.congr ?_
  have hYpos : ∀ᵐ ω ∂P, 0 < Y ω :=
    (ae_map_iff hY.aemeasurable measurableSet_Ioi).mp
      (hY.map_eq.symm ▸ TauCeti.Probability.ae_pos_gammaMeasure _ 1)
  have hZmem : ∀ᵐ ω ∂P, Z ω ∈ Ioo 1 (η ^ p) :=
    (ae_map_iff hZ.aemeasurable measurableSet_Ioo).mp
      (hZ.map_eq.symm ▸ ae_mem_Ioo_ibgmMixMeasure (β / p) γ 1 (η ^ p))
  filter_upwards [hYpos, hZmem] with ω h1 h2
  exact Real.div_rpow h1.le (zero_lt_one.trans h2.1).le (1 / p)

/-! ### Section 3: Algorithm IBGM2, $V_2 \to 1$, and L391 Erratum -/

/-- Denominator constant $\varphi_{2,d}$ of the Algorithm IBGM2 acceptance probability (L373–374,
with the $k = \beta / p$ limit at L383). -/
def ibgmAcceptPhi2D (β : ℝ) (γ : ℕ) (p η : ℝ) : ℝ :=
  ∑ k ∈ Finset.range γ,
    if (k : ℝ) = β / p then
      (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k *
        (η ^ (p * (γ : ℝ) - β) * ((p * (γ : ℝ) - β) * Real.log η - 1) + 1) /
          (p * (γ : ℝ) - β) ^ 2
    else
      (Nat.choose (γ - 1) k : ℝ) * ((-1) ^ k / (p * k - β)) *
        ((η ^ (p * (γ : ℝ) - β) - 1) / (p * (γ : ℝ) - β) -
          (η ^ (p * ((γ : ℝ) - k)) - 1) / (p * ((γ : ℝ) - k)))

theorem ibgmAcceptPhi2D_def (β : ℝ) (γ : ℕ) (p η : ℝ) :
    ibgmAcceptPhi2D β γ p η =
      ∑ k ∈ Finset.range γ,
        if (k : ℝ) = β / p then
          (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k *
            (η ^ (p * (γ : ℝ) - β) * ((p * (γ : ℝ) - β) * Real.log η - 1) + 1) /
              (p * (γ : ℝ) - β) ^ 2
        else
          (Nat.choose (γ - 1) k : ℝ) * ((-1) ^ k / (p * k - β)) *
            ((η ^ (p * (γ : ℝ) - β) - 1) / (p * (γ : ℝ) - β) -
              (η ^ (p * ((γ : ℝ) - k)) - 1) / (p * ((γ : ℝ) - k))) := by rfl

@[simp, grind =]
theorem ibgmAcceptPhi2D_apply (β : ℝ) (γ : ℕ) (p η : ℝ) :
    ibgmAcceptPhi2D β γ p η =
      ∑ k ∈ Finset.range γ,
        if (k : ℝ) = β / p then
          (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k *
            (η ^ (p * (γ : ℝ) - β) * ((p * (γ : ℝ) - β) * Real.log η - 1) + 1) /
              (p * (γ : ℝ) - β) ^ 2
        else
          (Nat.choose (γ - 1) k : ℝ) * ((-1) ^ k / (p * k - β)) *
            ((η ^ (p * (γ : ℝ) - β) - 1) / (p * (γ : ℝ) - β) -
              (η ^ (p * ((γ : ℝ) - k)) - 1) / (p * ((γ : ℝ) - k))) := by rfl

/-- Numerator function $\varphi_{2,n}(u)$ of the Algorithm IBGM2 acceptance probability (L368–370,
with the $k = \beta / p$ limit at L378–380 and continuous extension $p\,\varphi_{2,d}$ at $u = 0$).
-/
def ibgmAcceptPhi2N (β : ℝ) (γ : ℕ) (p η u : ℝ) : ℝ :=
  if u = 0 then p * ibgmAcceptPhi2D β γ p η
  else
    ∑ k ∈ Finset.range γ,
      if (k : ℝ) = β / p then
        p⁻¹ * (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k *
          ∫ θ in Ioo 1 (η ^ p),
            Real.exp (-(u * θ)) * θ ^ ((γ : ℝ) - β / p - 1) * Real.log θ
      else
        (Nat.choose (γ - 1) k : ℝ) * ((-1) ^ k / (p * k - β)) * u ^ (β / p - (γ : ℝ)) *
          ∫ θ in Ioo u (u * η ^ p), Real.exp (-θ) *
            (θ ^ ((γ : ℝ) - β / p - 1) - θ ^ ((γ : ℝ) - k - 1) * u ^ ((k : ℝ) - β / p))

theorem ibgmAcceptPhi2N_def (β : ℝ) (γ : ℕ) (p η : ℝ) :
    ibgmAcceptPhi2N β γ p η = fun u ↦
      if u = 0 then p * ibgmAcceptPhi2D β γ p η
      else
        ∑ k ∈ Finset.range γ,
          if (k : ℝ) = β / p then
            p⁻¹ * (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k *
              ∫ θ in Ioo 1 (η ^ p),
                Real.exp (-(u * θ)) * θ ^ ((γ : ℝ) - β / p - 1) * Real.log θ
          else
            (Nat.choose (γ - 1) k : ℝ) * ((-1) ^ k / (p * k - β)) * u ^ (β / p - (γ : ℝ)) *
              ∫ θ in Ioo u (u * η ^ p), Real.exp (-θ) *
                (θ ^ ((γ : ℝ) - β / p - 1) - θ ^ ((γ : ℝ) - k - 1) * u ^ ((k : ℝ) - β / p)) := by
  rfl

@[simp, grind =]
theorem ibgmAcceptPhi2N_apply (β : ℝ) (γ : ℕ) (p η u : ℝ) :
    ibgmAcceptPhi2N β γ p η u =
      if u = 0 then p * ibgmAcceptPhi2D β γ p η
      else
        ∑ k ∈ Finset.range γ,
          if (k : ℝ) = β / p then
            p⁻¹ * (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k *
              ∫ θ in Ioo 1 (η ^ p),
                Real.exp (-(u * θ)) * θ ^ ((γ : ℝ) - β / p - 1) * Real.log θ
          else
            (Nat.choose (γ - 1) k : ℝ) * ((-1) ^ k / (p * k - β)) * u ^ (β / p - (γ : ℝ)) *
              ∫ θ in Ioo u (u * η ^ p), Real.exp (-θ) *
                (θ ^ ((γ : ℝ) - β / p - 1) - θ ^ ((γ : ℝ) - k - 1) * u ^ ((k : ℝ) - β / p)) := by
  rfl

/-- Acceptance probability $\varphi_2(u) = p^{-1} e^u \varphi_{2,n}(u) / \varphi_{2,d}$ for
Algorithm IBGM2 (L366). -/
def ibgmAcceptPhi2 (β : ℝ) (γ : ℕ) (p η u : ℝ) : ℝ :=
  p⁻¹ * Real.exp u * ibgmAcceptPhi2N β γ p η u / ibgmAcceptPhi2D β γ p η

theorem ibgmAcceptPhi2_def (β : ℝ) (γ : ℕ) (p η : ℝ) :
    ibgmAcceptPhi2 β γ p η = fun u ↦
      p⁻¹ * Real.exp u * ibgmAcceptPhi2N β γ p η u / ibgmAcceptPhi2D β γ p η := by rfl

@[simp, grind =]
theorem ibgmAcceptPhi2_apply (β : ℝ) (γ : ℕ) (p η u : ℝ) :
    ibgmAcceptPhi2 β γ p η u =
      p⁻¹ * Real.exp u * ibgmAcceptPhi2N β γ p η u / ibgmAcceptPhi2D β γ p η := by rfl

/-- Rejection-envelope ratio $V_2$ for Algorithm IBGM2 (L393). -/
def ibgmEnvelopeV2 (β γ p η : ℝ) : ℝ :=
  (∫ θ in Ioo 1 η, θ ^ (p * γ - β - 1) *
    ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) /
  (∫ θ in Ioo 1 η, θ⁻¹ *
    ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))

theorem ibgmEnvelopeV2_def (β γ p η : ℝ) :
    ibgmEnvelopeV2 β γ p η =
      (∫ θ in Ioo 1 η, θ ^ (p * γ - β - 1) *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) /
      (∫ θ in Ioo 1 η, θ⁻¹ *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by rfl

@[simp, grind =]
theorem ibgmEnvelopeV2_apply (β γ p η : ℝ) :
    ibgmEnvelopeV2 β γ p η =
      (∫ θ in Ioo 1 η, θ ^ (p * γ - β - 1) *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) /
      (∫ θ in Ioo 1 η, θ⁻¹ *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) := by rfl

private theorem ibgmInner_nonneg' {p : ℝ} (hp : 0 < p) (β γ θ : ℝ) (hθ : 1 < θ) :
    0 ≤ ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
  have ha0 : 0 < 1 / θ := one_div_pos.mpr (zero_lt_one.trans hθ)
  refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := ha0.trans hu.1
  have hup : u ^ p ≤ 1 := by simpa using Real.rpow_le_rpow hu0.le hu.2.le hp.le
  exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hup) _) (Real.rpow_nonneg hu0.le _)

private theorem ibgmInner_nat_rpow {β p η θ : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p)
    (hη : 1 < η) (h1θ : 1 < θ) (hθη : θ < η) :
    θ ^ (p * (γ : ℝ) - β - 1) *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β) =
      ∑ k ∈ Finset.range γ,
        (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k *
          (θ ^ (p * (γ : ℝ) - β - 1) * rpowQuot θ (β - p * k)) := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCne : ibgmConstCStar β (γ : ℝ) p η ≠ 0 := (ibgmConstCStar_pos hγpos hp hη).ne'
  have h1 := ibgmMixPDF_nat_eq (β := β) hγ hp hη h1θ hθη
  rw [ibgmMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγpos, hp, hη, h1θ, hθη⟩).elim,
    mul_assoc] at h1
  have h2 := congrArg (θ ^ (p * (γ : ℝ) - β) * ·) (mul_left_cancel₀ (inv_ne_zero hCne) h1)
  have hpow := rpow_mul_inv (zero_lt_one.trans h1θ) (p * (γ : ℝ) - β)
  rw [← mul_assoc, hpow, Finset.mul_sum] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc θ ^ (p * (γ : ℝ) - β) *
        ((Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * θ⁻¹ * rpowQuot θ (β - p * k))
      = (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k *
          ((θ ^ (p * (γ : ℝ) - β) * θ⁻¹) * rpowQuot θ (β - p * k)) := by ring
    _ = (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k *
          (θ ^ (p * (γ : ℝ) - β - 1) * rpowQuot θ (β - p * k)) := by rw [hpow]

private theorem setIntegral_Ioi_ibgmMixPDF_rpow_mul {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (g : ℝ → ℝ) :
    ∫ θ in Ioi (1 : ℝ), g θ * θ ^ (p * γ - β) * ibgmMixPDF β γ p η θ =
      (ibgmConstCStar β γ p η)⁻¹ * ∫ θ in Ioo 1 η, g θ * θ ^ (p * γ - β - 1) *
        ∫ v in Ioo (1 / θ) 1, (1 - v ^ p) ^ (γ - 1) * v ^ (-1 - β) := by
  have hcongr : ∀ θ ∈ Ioi (1 : ℝ), g θ * θ ^ (p * γ - β) * ibgmMixPDF β γ p η θ =
      (Ioo 1 η).indicator (fun θ : ℝ ↦ (ibgmConstCStar β γ p η)⁻¹ *
        (g θ * θ ^ (p * γ - β - 1) *
          ∫ v in Ioo (1 / θ) 1, (1 - v ^ p) ^ (γ - 1) * v ^ (-1 - β))) θ := by
    intro θ hθ
    by_cases hθη : θ < η
    · have hpow := rpow_mul_inv (zero_lt_one.trans hθ) (p * γ - β)
      rw [indicator_of_mem (⟨hθ, hθη⟩ : θ ∈ Ioo 1 η), ibgmMixPDF_apply,
        ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hθ, hθη⟩).elim]
      calc g θ * θ ^ (p * γ - β) * ((ibgmConstCStar β γ p η)⁻¹ * θ⁻¹ *
            ∫ v in Ioo (1 / θ) 1, (1 - v ^ p) ^ (γ - 1) * v ^ (-1 - β))
          = (ibgmConstCStar β γ p η)⁻¹ * (g θ * (θ ^ (p * γ - β) * θ⁻¹) *
              ∫ v in Ioo (1 / θ) 1, (1 - v ^ p) ^ (γ - 1) * v ^ (-1 - β)) := by ring
        _ = (ibgmConstCStar β γ p η)⁻¹ * (g θ * θ ^ (p * γ - β - 1) *
              ∫ v in Ioo (1 / θ) 1, (1 - v ^ p) ^ (γ - 1) * v ^ (-1 - β)) := by rw [hpow]
    · rw [indicator_of_notMem (fun (h : θ ∈ Ioo 1 η) ↦ hθη h.2), ibgmMixPDF_apply,
        ite_eq_right_iff.mpr fun h ↦ (hθη h.2.2.2.2).elim, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self, integral_const_mul]

/-- Relationship between `ibgmEnvelopeV2` (L393) and `ggsmEnvelopeConst` for $\mathrm{IBGM}$. -/
theorem ibgmEnvelopeV2_eq_ratio {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) :
    ibgmEnvelopeV2 β γ p η = ggsmEnvelopeConst (p * γ - β) 1 (ibgmMixPDF β γ p η) := by
  have h := setIntegral_Ioi_ibgmMixPDF_rpow_mul (β := β) hγ hp hη (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [ggsmEnvelopeConst_apply, Real.one_rpow, one_mul, h, ibgmEnvelopeV2_apply,
    ← ibgmConstCStar_def, inv_mul_eq_div]

private theorem integrableOn_rpow_mul_ibgmMixPDF {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * γ) :
    IntegrableOn (fun θ : ℝ ↦ θ ^ (p * γ - β) * ibgmMixPDF β γ p η θ) (Ioi 1) := by
  have hm_int : IntegrableOn (ibgmMixPDF β γ p η) (Ioi 1) := by
    by_contra hni
    have h1 := setIntegral_ibgmMixPDF_Ioi_one_eq_one (β := β) hγ hp hη
    rw [integral_undef hni] at h1; exact zero_ne_one h1
  refine (hm_int.const_mul (η ^ (p * γ - β))).mono'
    (((by fun_prop : Measurable fun θ : ℝ ↦ θ ^ (p * γ - β)).mul
      (measurable_ibgmMixPDF β γ p η)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hθ0.le _) (ibgmMixPDF_nonneg _ _ _ _ _))]
  by_cases hθη : θ < η
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hθ0.le hθη.le (sub_pos.mpr hβ).le) (ibgmMixPDF_nonneg _ _ _ _ _)
  · simp [ibgmMixPDF_apply, hθη]

private theorem ibgmAcceptPhi2D_eq {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * (γ : ℝ)) :
    ibgmAcceptPhi2D β γ p η =
      ∫ θ in Ioo 1 η, θ ^ (p * (γ : ℝ) - β - 1) *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β) := by
  have hα : 0 < p * (γ : ℝ) - β := sub_pos.mpr hβ
  rw [setIntegral_congr_fun measurableSet_Ioo (fun θ hθ ↦
      ibgmInner_nat_rpow hγ hp hη hθ.1 hθ.2), integral_finsetSum]
  · rw [ibgmAcceptPhi2D_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkγ : k < γ := Finset.mem_range.mp hk
    rw [integral_const_mul]
    by_cases hkeq : (k : ℝ) = β / p
    · have hβk : β - p * (k : ℝ) = 0 := by rw [hkeq]; field_simp [hp.ne']; ring
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hkeq).elim, hβk]
      simp_rw [rpowQuot_zero]
      rw [setIntegral_rpow_sub_one_mul_log hη hα.ne']; ring
    · have hpkne : p * (k : ℝ) - β ≠ 0 := fun h ↦ hkeq (by rw [eq_div_iff hp.ne']; linarith)
      have hpgkne : p * ((γ : ℝ) - k) ≠ 0 :=
        mul_ne_zero hp.ne' (sub_ne_zero.mpr (Nat.cast_lt.mpr hkγ).ne')
      rw [ite_eq_right_iff.mpr fun h ↦ (hkeq h).elim,
        setIntegral_congr_fun measurableSet_Ioo (fun θ hθ ↦
          ibgm_rpow_mul_rpowQuot (zero_lt_one.trans hθ.1) k hpkne), integral_const_mul,
        integral_sub (integrableOn_rpow_Ioo_one _ hη) (integrableOn_rpow_Ioo_one _ hη),
        setIntegral_rpow_Ioo_one hη (p * (γ : ℝ) - β - 1),
        setIntegral_rpow_Ioo_one hη (p * ((γ : ℝ) - k) - 1), sub_add_cancel, sub_add_cancel,
        rpowQuot_of_ne_zero η hα.ne', rpowQuot_of_ne_zero η hpgkne]
      ring
  · exact fun k _ ↦ integrableOn_mul_rpowQuot hη (continuousOn_rpow_Icc _ η)

private theorem ibgmAcceptPhi2D_pos {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * (γ : ℝ)) : 0 < ibgmAcceptPhi2D β γ p η := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV := one_le_ggsmEnvelopeConst (sub_pos.mpr hβ) one_pos
    (ibgmMixPDF_nonneg β (γ : ℝ) p η) (integrableOn_rpow_mul_ibgmMixPDF hγpos hp hη hβ)
    (setIntegral_ibgmMixPDF_Ioi_one_eq_one hγpos hp hη)
  rw [← ibgmEnvelopeV2_eq_ratio hγpos hp hη, ibgmEnvelopeV2_apply, ← ibgmConstCStar_def,
    ← ibgmAcceptPhi2D_eq hγ hp hη hβ] at hV
  exact (mul_pos (zero_lt_one.trans_le hV) (ibgmConstCStar_pos hγpos hp hη)).trans_eq
    (div_mul_cancel₀ _ (ibgmConstCStar_pos hγpos hp hη).ne')

/-- Closed-form ratio formula for $V_2$ in terms of $\varphi_{2,d}$ and $C^*$ when
$\gamma \in \{1, 2, \dots\}$. -/
theorem ibgmEnvelopeV2_nat_eq {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * (γ : ℝ)) :
    ibgmEnvelopeV2 β (γ : ℝ) p η = ibgmAcceptPhi2D β γ p η / ibgmConstCStar β (γ : ℝ) p η := by
  rw [ibgmEnvelopeV2_apply, ← ibgmConstCStar_def, ibgmAcceptPhi2D_eq hγ hp hη hβ]

private theorem ibgmAcceptPhi2N_eq {β p η u : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p)
    (hη : 1 < η) (hu : 0 < u) :
    p⁻¹ * ibgmAcceptPhi2N β γ p η u =
      ∫ θ in Ioo 1 η, Real.exp (-(u * θ ^ p)) * θ ^ (p * (γ : ℝ) - β - 1) *
        ∫ v in Ioo (1 / θ) 1, (1 - v ^ p) ^ ((γ : ℝ) - 1) * v ^ (-1 - β) := by
  have hcongr : ∀ θ ∈ Ioo 1 η,
      Real.exp (-(u * θ ^ p)) * θ ^ (p * (γ : ℝ) - β - 1) *
          ∫ v in Ioo (1 / θ) 1, (1 - v ^ p) ^ ((γ : ℝ) - 1) * v ^ (-1 - β) =
        ∑ k ∈ Finset.range γ, (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k *
          (Real.exp (-(u * θ ^ p)) * θ ^ (p * (γ : ℝ) - β - 1) * rpowQuot θ (β - p * k)) := by
    intro θ hθ
    rw [mul_assoc, ibgmInner_nat_rpow hγ hp hη hθ.1 hθ.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_finsetSum]
  · rw [ibgmAcceptPhi2N_apply, ite_eq_right_iff.mpr fun h ↦ (hu.ne' h).elim, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    by_cases hkeq : (k : ℝ) = β / p
    · have hβk : β - p * (k : ℝ) = 0 := by rw [hkeq]; field_simp [hp.ne']; ring
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hkeq).elim, hβk]
      simp_rw [rpowQuot_zero]
      have hsub := setIntegral_mul_rpow_change_var hp one_pos hη
        (fun ϑ : ℝ ↦ Real.exp (-(u * ϑ)) * ϑ ^ ((γ : ℝ) - β / p - 1) * Real.log ϑ)
      simp only [one_mul] at hsub
      have hcongr_k : ∀ θ ∈ Ioo 1 η,
          (p * θ ^ (p - 1)) * (Real.exp (-(u * θ ^ p)) *
              (θ ^ p) ^ ((γ : ℝ) - β / p - 1) * Real.log (θ ^ p)) =
            p ^ 2 * (Real.exp (-(u * θ ^ p)) * θ ^ (p * (γ : ℝ) - β - 1) * Real.log θ) := by
        intro θ hθ
        have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
        have hpow : θ ^ (p - 1) * θ ^ (p * ((γ : ℝ) - β / p - 1)) =
            θ ^ (p * (γ : ℝ) - β - 1) := by
          rw [← Real.rpow_add hθ0]; congr 1; field_simp [hp.ne']; ring
        rw [Real.log_rpow hθ0, ← Real.rpow_mul hθ0.le]
        linear_combination (p ^ 2 * Real.exp (-(u * θ ^ p)) * Real.log θ) * hpow
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_k, integral_const_mul] at hsub
      have hval : ∫ θ in Ioo 1 η, Real.exp (-(u * θ ^ p)) *
            θ ^ (p * (γ : ℝ) - β - 1) * Real.log θ =
          p⁻¹ * p⁻¹ * ∫ ϑ in Ioo 1 (η ^ p),
            Real.exp (-(u * ϑ)) * ϑ ^ ((γ : ℝ) - β / p - 1) * Real.log ϑ := by
        rw [hsub]; field_simp [hp.ne']
      rw [hval]; ring
    · have hpkne : p * (k : ℝ) - β ≠ 0 := fun h ↦ hkeq (by rw [eq_div_iff hp.ne']; linarith)
      rw [ite_eq_right_iff.mpr fun h ↦ (hkeq h).elim]
      have hsub := setIntegral_mul_rpow_change_var hp hu hη
        (fun ϑ : ℝ ↦ Real.exp (-ϑ) *
          (ϑ ^ ((γ : ℝ) - β / p - 1) - ϑ ^ ((γ : ℝ) - k - 1) * u ^ ((k : ℝ) - β / p)))
      have hcongr_sub : ∀ θ ∈ Ioo 1 η,
          (u * p * θ ^ (p - 1)) * (Real.exp (-(u * θ ^ p)) *
              ((u * θ ^ p) ^ ((γ : ℝ) - β / p - 1) -
                (u * θ ^ p) ^ ((γ : ℝ) - k - 1) * u ^ ((k : ℝ) - β / p))) =
            p * u ^ ((γ : ℝ) - β / p) * (Real.exp (-(u * θ ^ p)) *
              (θ ^ (p * (γ : ℝ) - β - 1) - θ ^ (p * ((γ : ℝ) - k) - 1))) := by
        intro θ hθ
        have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
        have hu1 : u * u ^ ((γ : ℝ) - β / p - 1) = u ^ ((γ : ℝ) - β / p) := by
          simpa [Real.rpow_one] using
            (Real.rpow_add hu 1 ((γ : ℝ) - β / p - 1)).symm.trans (by congr 1; ring)
        have hu2 : u * (u ^ ((γ : ℝ) - k - 1) * u ^ ((k : ℝ) - β / p)) =
            u ^ ((γ : ℝ) - β / p) := by
          have ha : u ^ ((γ : ℝ) - k - 1) * u ^ ((k : ℝ) - β / p) =
              u ^ ((γ : ℝ) - β / p - 1) := by
            rw [← Real.rpow_add hu]; congr 1; ring
          rw [ha, hu1]
        have ht1 : θ ^ (p - 1) * θ ^ (p * ((γ : ℝ) - β / p - 1)) =
            θ ^ (p * (γ : ℝ) - β - 1) := by
          rw [← Real.rpow_add hθ0]; congr 1; field_simp [hp.ne']; ring
        have ht2 : θ ^ (p - 1) * θ ^ (p * ((γ : ℝ) - k - 1)) =
            θ ^ (p * ((γ : ℝ) - k) - 1) := by
          rw [← Real.rpow_add hθ0]; congr 1; ring
        rw [Real.mul_rpow hu.le (Real.rpow_nonneg hθ0.le p),
          Real.mul_rpow hu.le (Real.rpow_nonneg hθ0.le p),
          ← Real.rpow_mul hθ0.le, ← Real.rpow_mul hθ0.le]
        linear_combination (p * Real.exp (-(u * θ ^ p))) *
          (θ ^ (p * (γ : ℝ) - β - 1) * hu1 - θ ^ (p * ((γ : ℝ) - k) - 1) * hu2 +
            (u * u ^ ((γ : ℝ) - β / p - 1)) * ht1 -
            (u * (u ^ ((γ : ℝ) - k - 1) * u ^ ((k : ℝ) - β / p))) * ht2)
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_sub, integral_const_mul] at hsub
      have hcongr_lhs : ∀ θ ∈ Ioo 1 η,
          Real.exp (-(u * θ ^ p)) * θ ^ (p * (γ : ℝ) - β - 1) * rpowQuot θ (β - p * k) =
            (p * k - β)⁻¹ * (Real.exp (-(u * θ ^ p)) *
              (θ ^ (p * (γ : ℝ) - β - 1) - θ ^ (p * ((γ : ℝ) - k) - 1))) := fun θ hθ ↦ by
        rw [mul_assoc, ibgm_rpow_mul_rpowQuot (zero_lt_one.trans hθ.1) k hpkne]; ring
      have hpu_ne : p * u ^ ((γ : ℝ) - β / p) ≠ 0 :=
        mul_ne_zero hp.ne' (Real.rpow_pos_of_pos hu _).ne'
      have hu_inv : u ^ (β / p - (γ : ℝ)) = (u ^ ((γ : ℝ) - β / p))⁻¹ := by
        rw [← Real.rpow_neg hu.le]; congr 1; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_lhs, integral_const_mul,
        show ∫ θ in Ioo 1 η, Real.exp (-(u * θ ^ p)) *
            (θ ^ (p * (γ : ℝ) - β - 1) - θ ^ (p * ((γ : ℝ) - k) - 1)) =
          (p * u ^ ((γ : ℝ) - β / p))⁻¹ * ∫ ϑ in Ioo u (u * η ^ p), Real.exp (-ϑ) *
            (ϑ ^ ((γ : ℝ) - β / p - 1) - ϑ ^ ((γ : ℝ) - k - 1) * u ^ ((k : ℝ) - β / p)) from
          by rw [hsub, inv_mul_cancel_left₀ hpu_ne], hu_inv]
      ring
  · intro k _
    have hexp : ContinuousOn (fun θ : ℝ ↦ Real.exp (-(u * θ ^ p))) (Icc 1 η) :=
      Real.continuous_exp.continuousOn.comp
        (continuousOn_const.mul (continuousOn_rpow_Icc p η)).neg (mapsTo_univ _ _)
    have hmul : ContinuousOn (fun θ : ℝ ↦ Real.exp (-(u * θ ^ p)) * θ ^ (p * (γ : ℝ) - β - 1))
        (Icc 1 η) := hexp.mul (continuousOn_rpow_Icc (p * (γ : ℝ) - β - 1) η)
    have hint := (integrableOn_mul_rpowQuot (c := (-1 : ℝ) ^ k) (s := β - p * k) hη hmul).const_mul
      (Nat.choose (γ - 1) k : ℝ)
    simpa only [mul_assoc] using hint

/-- Equality between the closed-form Algorithm IBGM2 acceptance function `ibgmAcceptPhi2` and
`ggsmAcceptRatio (p * γ - β) p 1 (ibgmMixPDF β γ p η)` for all $u \ge 0$ and integer
$\gamma \ge 1$. -/
theorem ibgmAcceptPhi2_eq_ggsmAcceptRatio {β p η u : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * (γ : ℝ)) (hu : 0 ≤ u) :
    ibgmAcceptPhi2 β γ p η u =
      ggsmAcceptRatio (p * (γ : ℝ) - β) p 1 (ibgmMixPDF β (γ : ℝ) p η) u := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCpos : 0 < ibgmConstCStar β (γ : ℝ) p η := ibgmConstCStar_pos hγpos hp hη
  have hDpos : 0 < ibgmAcceptPhi2D β γ p η := ibgmAcceptPhi2D_pos hγ hp hη hβ
  have hden : ∫ θ in Ioi (1 : ℝ), θ ^ (p * (γ : ℝ) - β) * ibgmMixPDF β (γ : ℝ) p η θ =
      (ibgmConstCStar β (γ : ℝ) p η)⁻¹ * ibgmAcceptPhi2D β γ p η := by
    have h1 := setIntegral_Ioi_ibgmMixPDF_rpow_mul (β := β) hγpos hp hη (fun _ ↦ 1)
    simp only [one_mul] at h1
    rwa [ibgmAcceptPhi2D_eq hγ hp hη hβ]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [ibgmAcceptPhi2_apply, ibgmAcceptPhi2N_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      Real.exp_zero, mul_one, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul, div_self hDpos.ne',
      ggsmAcceptRatio_apply]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
    rw [hden, div_self (mul_ne_zero (inv_ne_zero hCpos.ne') hDpos.ne')]
  · have hnum : ∫ θ in Ioi (1 : ℝ),
        Real.exp (-u * (θ ^ p - 1 ^ p)) * θ ^ (p * (γ : ℝ) - β) * ibgmMixPDF β (γ : ℝ) p η θ =
        (ibgmConstCStar β (γ : ℝ) p η)⁻¹ * Real.exp u * (p⁻¹ * ibgmAcceptPhi2N β γ p η u) := by
      have h1 := setIntegral_Ioi_ibgmMixPDF_rpow_mul (β := β) hγpos hp hη
        (fun θ ↦ Real.exp (-u * (θ ^ p - 1 ^ p)))
      have hcongr_in : ∀ θ ∈ Ioo 1 η,
          Real.exp (-u * (θ ^ p - 1 ^ p)) * θ ^ (p * (γ : ℝ) - β - 1) *
              ∫ v in Ioo (1 / θ) 1, (1 - v ^ p) ^ ((γ : ℝ) - 1) * v ^ (-1 - β) =
            Real.exp u * (Real.exp (-(u * θ ^ p)) * θ ^ (p * (γ : ℝ) - β - 1) *
              ∫ v in Ioo (1 / θ) 1, (1 - v ^ p) ^ ((γ : ℝ) - 1) * v ^ (-1 - β)) := by
        intro θ _
        have hexp : Real.exp (-u * (θ ^ p - 1 ^ p)) = Real.exp u * Real.exp (-(u * θ ^ p)) := by
          rw [Real.one_rpow, ← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_in, integral_const_mul,
        ← ibgmAcceptPhi2N_eq hγ hp hη hu_pos] at h1
      rw [h1]; ring
    rw [ggsmAcceptRatio_apply, hnum, hden, ibgmAcceptPhi2_apply]
    field_simp [hCpos.ne', hDpos.ne', hp.ne']

private theorem ibgm2_accept_ae_eq {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * (γ : ℝ)) :
    ∀ᵐ q : ℝ × ℝ ∂(ProbabilityTheory.gammaMeasure ((γ : ℝ) - β / p) 1).prod
        (TauCeti.Probability.uniformMeasure 0 1),
      ibgmAcceptPhi2 β γ p η q.1 =
        ggsmAcceptRatio (p * (γ : ℝ) - β) p 1 (ibgmMixPDF β (γ : ℝ) p η) (q.1 / 1 ^ p) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) := inferInstance
  filter_upwards [ae_pos_fst_prod (ν := TauCeti.Probability.uniformMeasure 0 1)
    (TauCeti.Probability.ae_pos_gammaMeasure ((γ : ℝ) - β / p) 1)] with q h1
  simp only [Real.one_rpow, div_one, ibgmAcceptPhi2_eq_ggsmAcceptRatio hγ hp hη hβ h1.le]

/-- Single-iteration acceptance probability $1 / V_2$ for Algorithm IBGM2. -/
theorem ibgm2AcceptProb_eq {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * (γ : ℝ)) :
    ((ProbabilityTheory.gammaMeasure ((γ : ℝ) - β / p) 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).real
        {q | q.2 ≤ ibgmAcceptPhi2 β γ p η q.1} =
      1 / ibgmEnvelopeV2 β (γ : ℝ) p η := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (p * (γ : ℝ) - β) / p = (γ : ℝ) - β / p := by field_simp [hp.ne']
  have hae : {q : ℝ × ℝ | q.2 ≤ ibgmAcceptPhi2 β γ p η q.1} =ᵐ[
      (ProbabilityTheory.gammaMeasure ((γ : ℝ) - β / p) 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)]
      {q : ℝ × ℝ | q.2 ≤ ggsmAcceptRatio (p * (γ : ℝ) - β) p 1
        (ibgmMixPDF β (γ : ℝ) p η) (q.1 / 1 ^ p)} := by
    filter_upwards [ibgm2_accept_ae_eq hγ hp hη hβ] with q hq; rw [hq]
  rw [measureReal_congr hae, ← hdiv,
    ggsmAcceptProb_eq (sub_pos.mpr hβ) hp one_pos (measurable_ibgmMixPDF β (γ : ℝ) p η)
      (ibgmMixPDF_nonneg β (γ : ℝ) p η) (fun θ hθ ↦ ibgmMixPDF_eq_zero_of_le_one hθ.le)
      (integrableOn_rpow_mul_ibgmMixPDF hγpos hp hη hβ)
      (setIntegral_ibgmMixPDF_Ioi_one_eq_one hγpos hp hη), ibgmEnvelopeV2_eq_ratio hγpos hp hη]

/-- Exact single-iteration rejection probability $1 - 1 / V_2$ for Algorithm IBGM2 (correcting
the prose slip at L391 of `arXiv:2203.00635v1`). -/
theorem ibgm2RejectProb_eq {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * (γ : ℝ)) :
    ((ProbabilityTheory.gammaMeasure ((γ : ℝ) - β / p) 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).real
        {q | ibgmAcceptPhi2 β γ p η q.1 < q.2} =
      1 - 1 / ibgmEnvelopeV2 β (γ : ℝ) p η := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (p * (γ : ℝ) - β) / p = (γ : ℝ) - β / p := by field_simp [hp.ne']
  have hae : {q : ℝ × ℝ | ibgmAcceptPhi2 β γ p η q.1 < q.2} =ᵐ[
      (ProbabilityTheory.gammaMeasure ((γ : ℝ) - β / p) 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)]
      {q : ℝ × ℝ | ggsmAcceptRatio (p * (γ : ℝ) - β) p 1
        (ibgmMixPDF β (γ : ℝ) p η) (q.1 / 1 ^ p) < q.2} := by
    filter_upwards [ibgm2_accept_ae_eq hγ hp hη hβ] with q hq; rw [hq]
  rw [measureReal_congr hae, ← hdiv,
    ggsmRejectProb_eq (sub_pos.mpr hβ) hp one_pos (measurable_ibgmMixPDF β (γ : ℝ) p η)
      (ibgmMixPDF_nonneg β (γ : ℝ) p η) (fun θ hθ ↦ ibgmMixPDF_eq_zero_of_le_one hθ.le)
      (integrableOn_rpow_mul_ibgmMixPDF hγpos hp hη hβ)
      (setIntegral_ibgmMixPDF_Ioi_one_eq_one hγpos hp hη), ibgmEnvelopeV2_eq_ratio hγpos hp hη]

/-- Exactness of Algorithm IBGM2 (L387–389): conditioned on acceptance $U \le \varphi_2(Y)$, the
returned variable $Y^{1/p}$ has law $\mathrm{IBGM}(\beta, \gamma, p, \eta)$. -/
theorem hasLaw_ibgm2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y U : Ω → ℝ}
    {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η) (hβ : β < p * (γ : ℝ))
    (hYU : IndepFun Y U P)
    (hY : HasLaw Y (ProbabilityTheory.gammaMeasure ((γ : ℝ) - β / p) 1) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ (Y ω) ^ (1 / p)) (ibgmMeasure β (γ : ℝ) p η)
      (P[|{ω | U ω ≤ ibgmAcceptPhi2 β γ p η (Y ω)}]) := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (p * (γ : ℝ) - β) / p = (γ : ℝ) - β / p := by field_simp [hp.ne']
  have hae_ev : {ω | U ω ≤ ibgmAcceptPhi2 β γ p η (Y ω)} =ᵐ[P]
      {ω | U ω ≤ ggsmAcceptRatio (p * (γ : ℝ) - β) p 1
        (ibgmMixPDF β (γ : ℝ) p η) (Y ω / 1 ^ p)} := by
    have hYpos : ∀ᵐ ω ∂P, 0 < Y ω := (ae_map_iff hY.aemeasurable measurableSet_Ioi).mp
      (hY.map_eq.symm ▸ TauCeti.Probability.ae_pos_gammaMeasure _ 1)
    filter_upwards [hYpos] with ω hω
    simp only [Real.one_rpow, div_one, ibgmAcceptPhi2_eq_ggsmAcceptRatio hγ hp hη hβ hω.le]
  have hcond_eq : P[|{ω | U ω ≤ ibgmAcceptPhi2 β γ p η (Y ω)}] =
      P[|{ω | U ω ≤ ggsmAcceptRatio (p * (γ : ℝ) - β) p 1
        (ibgmMixPDF β (γ : ℝ) p η) (Y ω / 1 ^ p)}] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond,
      measure_congr hae_ev, Measure.restrict_congr_set hae_ev]
  rw [hcond_eq, ibgmMeasure_eq_ggsmMeasure hγpos hp hη hβ]
  simpa only [div_one] using hasLaw_cond_ggsmAccept (sub_pos.mpr hβ) hp one_pos
    (measurable_ibgmMixPDF β (γ : ℝ) p η) (ibgmMixPDF_nonneg β (γ : ℝ) p η)
    (fun θ hθ ↦ ibgmMixPDF_eq_zero_of_le_one hθ.le)
    (integrableOn_rpow_mul_ibgmMixPDF hγpos hp hη hβ)
    (setIntegral_ibgmMixPDF_Ioi_one_eq_one hγpos hp hη) hYU (hdiv ▸ hY) hU

/-- Asymptotic optimality of Algorithm IBGM2 as $\eta \downarrow 1$: $V_2(\eta) \to 1$ (L395). -/
theorem tendsto_ibgmEnvelopeV2_one {β γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p) :
    Tendsto (fun η ↦ ibgmEnvelopeV2 β γ p η) (𝓝[>] 1) (𝓝 1) := by
  set r := p * γ - β
  have hrpow : Tendsto (fun η : ℝ ↦ η ^ r) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hbounds : ∀ {η : ℝ}, 1 < η →
      min (1 : ℝ) (η ^ r) ≤ ibgmEnvelopeV2 β γ p η ∧
        ibgmEnvelopeV2 β γ p η ≤ max (1 : ℝ) (η ^ r) := by
    intro η hη
    have hCpos : 0 < ibgmConstCStar β γ p η := ibgmConstCStar_pos hγ hp hη
    have hint_den : IntegrableOn (fun θ : ℝ ↦ θ⁻¹ *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) (Ioo 1 η) := by
      by_contra hni; have hpos := hCpos
      rw [ibgmConstCStar_def, integral_undef hni] at hpos; exact lt_irrefl 0 hpos
    have hden_nn : ∀ {θ : ℝ}, 1 < θ → 0 ≤ θ⁻¹ *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := fun {θ} hθ ↦
      mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hθ).le) (ibgmInner_nonneg' hp β γ θ hθ)
    have hmeas_num : AEStronglyMeasurable (fun θ : ℝ ↦ θ ^ (r - 1) *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))
        (volume.restrict (Ioo 1 η)) := by
      refine ((by fun_prop : Measurable fun θ : ℝ ↦ θ ^ r).aestronglyMeasurable.mul
        hint_den.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      rw [Pi.mul_apply, ← mul_assoc, rpow_mul_inv (zero_lt_one.trans hθ.1) r]
    have hint_num : IntegrableOn (fun θ : ℝ ↦ θ ^ (r - 1) *
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) (Ioo 1 η) := by
      refine (hint_den.const_mul (max 1 (η ^ r))).mono' hmeas_num ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      rw [← rpow_mul_inv (zero_lt_one.trans hθ.1) r, mul_assoc, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hθ.1).le _) (hden_nn hθ.1))]
      exact mul_le_mul_of_nonneg_right (rpow_mem_Icc_min_max hθ r).2 (hden_nn hθ.1)
    rw [ibgmEnvelopeV2_apply, ← ibgmConstCStar_def]
    refine ⟨(le_div_iff₀ hCpos).mpr ?_, (div_le_iff₀ hCpos).mpr ?_⟩
    · rw [ibgmConstCStar_def, ← integral_const_mul]
      refine setIntegral_mono_on (hint_den.const_mul _) hint_num measurableSet_Ioo fun θ hθ ↦ ?_
      rw [← rpow_mul_inv (zero_lt_one.trans hθ.1) r, mul_assoc]
      exact mul_le_mul_of_nonneg_right (rpow_mem_Icc_min_max hθ r).1 (hden_nn hθ.1)
    · rw [ibgmConstCStar_def, ← integral_const_mul]
      refine setIntegral_mono_on hint_num (hint_den.const_mul _) measurableSet_Ioo fun θ hθ ↦ ?_
      rw [← rpow_mul_inv (zero_lt_one.trans hθ.1) r, mul_assoc]
      exact mul_le_mul_of_nonneg_right (rpow_mem_Icc_min_max hθ r).2 (hden_nn hθ.1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hrpow)
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hrpow)
    (by filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η); exact (hbounds hη).1)
    (by filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η); exact (hbounds hη).2)

/-- Counterexample refuting the prose slip at L391 of `arXiv:2203.00635v1` claiming the
single-iteration rejection probability of Algorithm IBGM2 equals $1/V_2$: for
$\beta = 0, \gamma = 1, p = 1, \eta = e^2$, we have $V_2 = (e^2 + 1)/2$ while the rejection
probability is $1 - 1/V_2 \neq 1/V_2$. -/
theorem ibgmRejectProb_ne_inv_V2_example :
    ibgmEnvelopeV2 0 1 1 (Real.exp 2) = (Real.exp 2 + 1) / 2 ∧
      ((ProbabilityTheory.gammaMeasure 1 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)).real
          {q | ibgmAcceptPhi2 0 1 1 (Real.exp 2) q.1 < q.2} =
        1 - 1 / ((Real.exp 2 + 1) / 2) ∧
      ((ProbabilityTheory.gammaMeasure 1 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)).real
          {q | ibgmAcceptPhi2 0 1 1 (Real.exp 2) q.1 < q.2} ≠
        1 / ibgmEnvelopeV2 0 1 1 (Real.exp 2) := by
  have he2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr two_pos
  have hβ : (0 : ℝ) < 1 * ((1 : ℕ) : ℝ) := by norm_num
  have hC : ibgmConstCStar 0 ((1 : ℕ) : ℝ) 1 (Real.exp 2) = 2 := by
    rw [ibgmConstCStar_nat_eq le_rfl one_pos he2]; norm_num [ibgmLogTerm_zero, Real.log_exp]
  have hD : ibgmAcceptPhi2D 0 1 1 (Real.exp 2) = Real.exp 2 + 1 := by
    rw [ibgmAcceptPhi2D_apply]; norm_num [Real.log_exp]
  have hV : ibgmEnvelopeV2 0 1 1 (Real.exp 2) = (Real.exp 2 + 1) / 2 := by
    simpa using (ibgmEnvelopeV2_nat_eq (β := 0) (p := 1) (η := Real.exp 2) (γ := 1)
      le_rfl one_pos he2 hβ).trans (by rw [hC, hD])
  have hrej := ibgm2RejectProb_eq (β := 0) (p := 1) (η := Real.exp 2) (γ := 1) le_rfl one_pos he2 hβ
  have h1 : ((1 : ℕ) : ℝ) - 0 / 1 = 1 := by norm_num
  have h1' : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1, h1'] at hrej
  refine ⟨hV, hV ▸ hrej, ?_⟩
  rw [hrej, hV]; intro heq
  have he1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have he2_gt : 4 < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hpos : 0 < (Real.exp 2 + 1) / 2 := by linarith
  have hmul := congrArg (· * ((Real.exp 2 + 1) / 2)) heq
  simp only [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne'] at hmul
  linarith

end Papers.arxiv_2203_00635
