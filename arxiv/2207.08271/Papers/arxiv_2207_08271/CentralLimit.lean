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

public import PaperLib.Probability.Moments.IntegerVariance
public import Papers.arxiv_2207_08271.CentralLimit.Coupling

import PaperLib.Probability.CentralLimitTheorem.RandomIndexMartingale
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Central Limit Theorem and Variance Minimization for the Importance Markov Chain

Formalization of Sections 4.5–4.6 and Appendix A.3 of Charly Andral, Randal Douc, Hugo Marival,
and Christian P. Robert, *The Importance Markov Chain*
(`arxiv2_main.tex`, lines 720–827 and 1382–1627):
1. Centered observable `Papers.«arxiv-2207.08271».imcCenteredObs`, repaired Poisson-equation and
   replica-moment hypothesis `Papers.«arxiv-2207.08271».HasImcPoissonHypothesis` (with
   literal-statement
   bridge `Papers.«arxiv-2207.08271».hasImcPoissonHypothesis_of_literal`), instrumental asymptotic
   variance
   `Papers.«arxiv-2207.08271».imcInstAsympVar`, nonnegativity, and universal/stationary instrumental
   CLTs.
2. Lifted Poisson solution `Papers.«arxiv-2207.08271».imcPoissonLift`, square-integrability and
  Poisson
   equation under `Papers.«arxiv-2207.08271».imcInstAugKernel`, replica variance functional
   `Papers.«arxiv-2207.08271».imcRepVarFunctional`, total asymptotic variance
   `Papers.«arxiv-2207.08271».imcAsympVar` (nonnegativity and positivity characterization), and the
   central
   limit theorem for `Papers.«arxiv-2207.08271».imcKernel` in both `Finset.range n` and `Finset.Icc
   1 n`
   indexing.
3. Optimal shifted-Bernoulli replica kernel `Papers.«arxiv-2207.08271».imcOptRepKernel`, exact
  shifted
   remaining-replica kernel formulas `Papers.«arxiv-2207.08271».remRepKernel_imcOptRepKernel`,
   asymptotic
   variance minimization over unbiased `L²` replica kernels, optimal scaling factor
   `Papers.«arxiv-2207.08271».imcOptKappa` with the product-root upper bound, and `[Nontrivial]`
   positive
   and negative witnesses on `Bool`.

## Main declarations

* `Papers.«arxiv-2207.08271».imcCenteredObs`,
  `Papers.«arxiv-2207.08271».integral_imcWeight_mul_imcCenteredObs`,
  `Papers.«arxiv-2207.08271».HasImcPoissonHypothesis`,
  `Papers.«arxiv-2207.08271».hasImcPoissonHypothesis_of_literal`,
  `Papers.«arxiv-2207.08271».imcInstAsympVar`, `Papers.«arxiv-2207.08271».imcInstAsympVar_nonneg`,
  `Papers.«arxiv-2207.08271».tendstoInDistribution_imcInst_range`,
  `Papers.«arxiv-2207.08271».tendstoInDistribution_imcInst_Icc`,
  `Papers.«arxiv-2207.08271».tendstoInDistribution_imcInst_stationary`.
* `Papers.«arxiv-2207.08271».imcPoissonLift`, `Papers.«arxiv-2207.08271».memLp_two_imcPoissonLift`,
  `Papers.«arxiv-2207.08271».ae_imcPoissonLift_sub_integral_eq`,
  `Papers.«arxiv-2207.08271».integral_condVar_imcPoissonLift`,
  `Papers.«arxiv-2207.08271».imcRepVarFunctional`,
  `Papers.«arxiv-2207.08271».imcAsympVar`, `Papers.«arxiv-2207.08271».imcAsympVar_nonneg`,
  `Papers.«arxiv-2207.08271».imcAsympVar_pos_iff`,
  `Papers.«arxiv-2207.08271».tendstoInDistribution_imc_range`,
  `Papers.«arxiv-2207.08271».tendstoInDistribution_imc_Icc`.
* `Papers.«arxiv-2207.08271».imcOptRepKernel`,
  `Papers.«arxiv-2207.08271».isUnbiasedRepKernel_imcOptRepKernel`,
  `Papers.«arxiv-2207.08271».HasImcPoissonHypothesis.imcOptRepKernel`,
  `Papers.«arxiv-2207.08271».remRepKernel_imcOptRepKernel`,
  `Papers.«arxiv-2207.08271».remRepKernel_imcOptRepKernel_of_lt_one`,
  `Papers.«arxiv-2207.08271».remRepKernel_imcOptRepKernel_of_one_le`,
  `Papers.«arxiv-2207.08271».imcRepVarFunctional_imcOptRepKernel_le`,
  `Papers.«arxiv-2207.08271».imcAsympVar_imcOptRepKernel_le`,
  `Papers.«arxiv-2207.08271».imcOptKappa`,
  `Papers.«arxiv-2207.08271».imcAsympVar_imcOptKappa_le`,
  `Papers.«arxiv-2207.08271».exists_nontrivial_imcClt_bool`,
  `Papers.«arxiv-2207.08271».exists_not_hasImcPoissonHypothesis_bool`.

## Source correspondence

* `arxiv2_main.tex`:
  * `\label{eq:h_0}`, `\label{hyp:CLT}`, `\label{eq:CLTstationary}`:
    `imcCenteredObs`, `integral_imcWeight_mul_imcCenteredObs`, `HasImcPoissonHypothesis`,
    `hasImcPoissonHypothesis_of_literal`, `imcInstAsympVar`, `imcInstAsympVar_nonneg`,
    `tendstoInDistribution_imcInst_range`, `tendstoInDistribution_imcInst_Icc`,
    `tendstoInDistribution_imcInst_stationary`.
  * `\label{eq:Poisson:F}`, `\label{clt:eq:Mn}`, `\label{eq:clt:var}`,
    `\label{eq:sigmah:expression}`, `\label{eq:CLT:var:2}`, `\label{thm:CLT}`,
    `\label{rmk:choice of R}`:
    `imcPoissonLift`, `memLp_two_imcPoissonLift`, `ae_imcPoissonLift_sub_integral_eq`,
    `integral_condVar_imcPoissonLift`, `imcRepVarFunctional`, `imcAsympVar`, `imcAsympVar_nonneg`,
    `imcAsympVar_pos_iff`, `tendstoInDistribution_imc_range`, `tendstoInDistribution_imc_Icc`.
  * `\label{lem:var:min:int:RV}`, `\label{eq:optimal:tildeR}`, `\label{eq:kappa:opt}`:
    `imcOptRepKernel`, `isUnbiasedRepKernel_imcOptRepKernel`,
    `HasImcPoissonHypothesis.imcOptRepKernel`, `remRepKernel_imcOptRepKernel`,
    `remRepKernel_imcOptRepKernel_of_lt_one`, `remRepKernel_imcOptRepKernel_of_one_le`,
    `imcRepVarFunctional_imcOptRepKernel_le`, `imcAsympVar_imcOptRepKernel_le`,
    `imcOptKappa`, `imcAsympVar_imcOptKappa_le`.

## Formalization notes

1. Line 730 (`\label{hyp:CLT}`) writes `∫ n^2 h(x)^2 dπ̃ dR̃ < ∞` with uncentered `h(x)^2`, whereas
   Appendix A.3 (lines 1563, 1586–1588) requires `π̂ f^2 < ∞` for `f(x, n) = n h_0(x)`
   (`exists_not_hasImcPoissonHypothesis_bool`). Repaired in `HasImcPoissonHypothesis` using
   `imcCenteredObs π h`, with bridge `hasImcPoissonHypothesis_of_literal`.
2. Line 744 (`\label{thm:CLT}`) writes `σ^2(h) > 0` instead of `σ^2(h) ≥ 0` (degenerate `0` for
   constant `h`, `imcAsympVar_const_zero`). We prove `0 ≤ imcAsympVar ...` (`imcAsympVar_nonneg`),
   characterize `0 < imcAsympVar ...` (`imcAsympVar_pos_iff`), and establish the CLT for all `≥ 0`.
3. Line 811 writes `R_opt(x, ·) = (1 - {ϱ_κ(x)}) δ_{⌊ϱ_κ(x)⌋} + {ϱ_κ(x)} δ_{(⌊ϱ_κ(x)⌋ - 1)^+}`,
   swapping the two Dirac locations for `ϱ_κ(x) ≥ 1`; repaired in `remRepKernel_imcOptRepKernel`,
   `remRepKernel_imcOptRepKernel_of_lt_one`, and `remRepKernel_imcOptRepKernel_of_one_le`.
-/

public section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

/-! ### 1. Centered Observable, Poisson Hypothesis, and Instrumental CLT -/

section CenteredObsAndInstrumentalCLT

variable {X : Type*} [MeasurableSpace X]

/-- Centered observable `h₀(x) = h(x) - ∫ y, h y ∂π` with respect to a target measure `π`. -/
noncomputable def imcCenteredObs (π : Measure X) (h : X → ℝ) (x : X) : ℝ := h x - ∫ y, h y ∂π

theorem imcCenteredObs_def (π : Measure X) (h : X → ℝ) (x : X) :
    imcCenteredObs π h x = h x - ∫ y, h y ∂π := by rfl

@[simp, grind =]
theorem imcCenteredObs_apply (π : Measure X) (h : X → ℝ) (x : X) :
    imcCenteredObs π h x = h x - ∫ y, h y ∂π := by rfl

theorem measurable_imcCenteredObs (π : Measure X) {h : X → ℝ} (hh : Measurable h) :
    Measurable (imcCenteredObs π h) := hh.sub measurable_const

theorem integrable_imcCenteredObs {π : Measure X} [IsFiniteMeasure π] {h : X → ℝ}
    (hint : Integrable h π) : Integrable (imcCenteredObs π h) π := hint.sub (integrable_const _)

/-- Every `π`-integrable observable centered by `imcCenteredObs` has mean `0` under `π`. -/
theorem integral_imcCenteredObs {π : Measure X} [IsProbabilityMeasure π] {h : X → ℝ}
    (hint : Integrable h π) : ∫ x, imcCenteredObs π h x ∂π = 0 := by
  simp_rw [imcCenteredObs_apply]
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Centering a constant observable under a probability measure `π` yields identically `0`. -/
theorem imcCenteredObs_const (π : Measure X) [IsProbabilityMeasure π] (c : ℝ) (x : X) :
    imcCenteredObs π (fun _ ↦ c) x = 0 := by
  rw [imcCenteredObs_apply, integral_const, probReal_univ, one_smul, sub_self]

/-- Importance-weighted centering identity `∫ x, imcWeight π π₀ κ x * imcCenteredObs π h x ∂π₀ = 0`
when `π ≪ π₀`. -/
theorem integral_imcWeight_mul_imcCenteredObs {π π₀ : Measure X} [IsProbabilityMeasure π]
    [SigmaFinite π₀] (habs : π ≪ π₀) (κ : ℝ) {h : X → ℝ} (hint : Integrable h π) :
    ∫ x, imcWeight π π₀ κ x * imcCenteredObs π h x ∂π₀ = 0 := by
  have hm_w : Measurable fun x ↦ ENNReal.ofReal (imcWeight π π₀ 1 x) :=
    ENNReal.measurable_ofReal.comp (measurable_imcWeight π π₀ 1)
  have hwd1 : π₀.withDensity (fun x ↦ ENNReal.ofReal (imcWeight π π₀ 1 x)) = π := by
    simpa using withDensity_imcWeight_eq habs zero_le_one
  have h1 := integral_withDensity_eq_integral_toReal_smul hm_w
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (imcCenteredObs π h) (μ := π₀)
  rw [hwd1, integral_imcCenteredObs hint] at h1
  have hscale : (fun x ↦ imcWeight π π₀ κ x * imcCenteredObs π h x) =
      fun x ↦ κ * ((ENNReal.ofReal (imcWeight π π₀ 1 x)).toReal • imcCenteredObs π h x) := by
    ext x
    rw [ENNReal.toReal_ofReal (imcWeight_nonneg π π₀ zero_le_one x), smul_eq_mul,
      imcWeight_apply, imcWeight_one, mul_assoc]
  rw [hscale, integral_const_mul, ← h1, mul_zero]

/-- Poisson-equation and replica second-moment hypothesis `(H_Poiss)` for the Importance Markov
Chain: `h` is measurable and `π`-integrable, `H ∈ L²(π₀)` is measurable and `Q x`-integrable at
every `x : X`, `H(x) - (QH)(x) = ϱ₁(x) h₀(x)` everywhere on `X`, and `(x, n) ↦ n h₀(x)` has finite
second moment under `imcInstAugMeasure π₀ R₀`. -/
def HasImcPoissonHypothesis (Q : Kernel X X) (R₀ : Kernel X ℕ) (π π₀ : Measure X)
    (h H : X → ℝ) : Prop :=
  Measurable h ∧ Integrable h π ∧ Measurable H ∧ MemLp H 2 π₀ ∧ (∀ x, Integrable H (Q x)) ∧
    (∀ x, H x - ∫ y, H y ∂(Q x) = imcWeight π π₀ 1 x * imcCenteredObs π h x) ∧
    ∫⁻ p : X × ℕ,
      ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (imcCenteredObs π h p.1) ^ 2) ∂(imcInstAugMeasure π₀ R₀) < ⊤

theorem hasImcPoissonHypothesis_def (Q : Kernel X X) (R₀ : Kernel X ℕ) (π π₀ : Measure X)
    (h H : X → ℝ) :
    HasImcPoissonHypothesis Q R₀ π π₀ h H =
      (Measurable h ∧ Integrable h π ∧ Measurable H ∧ MemLp H 2 π₀ ∧ (∀ x, Integrable H (Q x)) ∧
        (∀ x, H x - ∫ y, H y ∂(Q x) = imcWeight π π₀ 1 x * imcCenteredObs π h x) ∧
        ∫⁻ p : X × ℕ, ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (imcCenteredObs π h p.1) ^ 2)
          ∂(imcInstAugMeasure π₀ R₀) < ⊤) := by rfl

@[simp, grind =]
theorem hasImcPoissonHypothesis_iff {Q : Kernel X X} {R₀ : Kernel X ℕ} {π π₀ : Measure X}
    {h H : X → ℝ} :
    HasImcPoissonHypothesis Q R₀ π π₀ h H ↔
      Measurable h ∧ Integrable h π ∧ Measurable H ∧ MemLp H 2 π₀ ∧ (∀ x, Integrable H (Q x)) ∧
        (∀ x, H x - ∫ y, H y ∂(Q x) = imcWeight π π₀ 1 x * imcCenteredObs π h x) ∧
        ∫⁻ p : X × ℕ, ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (imcCenteredObs π h p.1) ^ 2)
          ∂(imcInstAugMeasure π₀ R₀) < ⊤ := by rfl

/-- Bridge from the literal uncentered second-moment bound
`∫⁻ p, ENNReal.ofReal ((p.2 : ℝ) ^ 2 * h p.1 ^ 2) ∂(imcInstAugMeasure π₀ R₀) < ⊤` to
`HasImcPoissonHypothesis` whenever `∫ y, h y ∂π = 0` or `imcInstAugMeasure π₀ R₀` has finite second
replica moment. -/
theorem hasImcPoissonHypothesis_of_literal {Q : Kernel X X} {R₀ : Kernel X ℕ}
    {π π₀ : Measure X} {h H : X → ℝ} (hh : Measurable h) (hint : Integrable h π)
    (hH : Measurable H) (hH_lp : MemLp H 2 π₀) (hH_int : ∀ x, Integrable H (Q x))
    (hpoiss : ∀ x, H x - ∫ y, H y ∂(Q x) = imcWeight π π₀ 1 x * imcCenteredObs π h x)
    (hlit : ∫⁻ p : X × ℕ, ENNReal.ofReal ((p.2 : ℝ) ^ 2 * h p.1 ^ 2)
      ∂(imcInstAugMeasure π₀ R₀) < ⊤)
    (hguard : (∫ y, h y ∂π = 0) ∨
      ∫⁻ p : X × ℕ, ((p.2 : ℝ≥0∞) ^ 2) ∂(imcInstAugMeasure π₀ R₀) < ⊤) :
    HasImcPoissonHypothesis Q R₀ π π₀ h H := by
  refine ⟨hh, hint, hH, hH_lp, hH_int, hpoiss, ?_⟩
  rcases hguard with h0 | hn2
  · convert hlit using 2 with p; simp [imcCenteredObs_apply, h0]
  · let c : ℝ := ∫ y, h y ∂π
    have hm1 : Measurable fun p : X × ℕ ↦ ENNReal.ofReal ((p.2 : ℝ) ^ 2 * h p.1 ^ 2) :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp measurable_snd).pow_const 2).mul
          ((hh.comp measurable_fst).pow_const 2))
    have hle : ∀ p : X × ℕ, ENNReal.ofReal ((p.2 : ℝ) ^ 2 * (imcCenteredObs π h p.1) ^ 2) ≤
        2 * ENNReal.ofReal ((p.2 : ℝ) ^ 2 * h p.1 ^ 2) +
          ENNReal.ofReal (2 * c ^ 2) * ((p.2 : ℝ≥0∞) ^ 2) := fun p ↦ by
      have hmul : (p.2 : ℝ) ^ 2 * (imcCenteredObs π h p.1) ^ 2 ≤
          2 * ((p.2 : ℝ) ^ 2 * h p.1 ^ 2) + (2 * c ^ 2) * (p.2 : ℝ) ^ 2 := by
        rw [imcCenteredObs_apply]; nlinarith [sq_nonneg (p.2 : ℝ), sq_nonneg (h p.1 + c)]
      have hn_cast : ENNReal.ofReal ((p.2 : ℝ) ^ 2) = (p.2 : ℝ≥0∞) ^ 2 := by
        rw [sq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← sq]
      refine (ENNReal.ofReal_le_ofReal hmul).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (p := 2) (by positivity), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul (p := 2 * c ^ 2) (by positivity), hn_cast]
    have hm_lhs : Measurable fun p : X × ℕ ↦
        2 * ENNReal.ofReal ((p.2 : ℝ) ^ 2 * h p.1 ^ 2) := measurable_const.mul hm1
    have hm_snd2 : Measurable fun p : X × ℕ ↦ (p.2 : ℝ≥0∞) ^ 2 :=
      ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp measurable_snd).pow_const 2
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_add_left hm_lhs, lintegral_const_mul _ hm1, lintegral_const_mul _ hm_snd2]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hlit,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn2⟩

/-- Instrumental asymptotic variance
`σ̃²(ϱ h₀) = 2 * ∫ (ϱ₁ * h₀) * H ∂π₀ - ∫ (ϱ₁ * h₀)² ∂π₀` associated with a Poisson solution `H`. -/
noncomputable def imcInstAsympVar (π π₀ : Measure X) (h H : X → ℝ) : ℝ :=
  2 * ∫ x, (imcWeight π π₀ 1 x * imcCenteredObs π h x) * H x ∂π₀ -
    ∫ x, (imcWeight π π₀ 1 x * imcCenteredObs π h x) ^ 2 ∂π₀

theorem imcInstAsympVar_def (π π₀ : Measure X) (h H : X → ℝ) :
    imcInstAsympVar π π₀ h H =
      2 * ∫ x, (imcWeight π π₀ 1 x * imcCenteredObs π h x) * H x ∂π₀ -
        ∫ x, (imcWeight π π₀ 1 x * imcCenteredObs π h x) ^ 2 ∂π₀ := by rfl

/-- Identification of `imcInstAsympVar` with the stationary one-step conditional variance of `H`. -/
theorem integral_condVar_eq_imcInstAsympVar {Q : Kernel X X} [IsMarkovKernel Q]
    {π π₀ : Measure X} (hQ : Q.Invariant π₀) {h H : X → ℝ} (hH : Measurable H)
    (hH_lp : MemLp H 2 π₀)
    (hpoiss : ∀ᵐ x ∂π₀, H x - ∫ y, H y ∂(Q x) = imcWeight π π₀ 1 x * imcCenteredObs π h x) :
    ∫ x, (∫ y, (H y - ∫ y', H y' ∂(Q x)) ^ 2 ∂(Q x)) ∂π₀ = imcInstAsympVar π π₀ h H :=
  hQ.integral_condVar_eq_two_mul_sub hH hH_lp hpoiss

/-- Nonnegativity `0 ≤ imcInstAsympVar π π₀ h H` for any `L²(π₀)` solution of the `Q`-Poisson
equation. -/
theorem imcInstAsympVar_nonneg {Q : Kernel X X} [IsMarkovKernel Q] {π π₀ : Measure X}
    (hQ : Q.Invariant π₀) {h H : X → ℝ} (hH : Measurable H) (hH_lp : MemLp H 2 π₀)
    (hpoiss : ∀ᵐ x ∂π₀, H x - ∫ y, H y ∂(Q x) = imcWeight π π₀ 1 x * imcCenteredObs π h x) :
    0 ≤ imcInstAsympVar π π₀ h H :=
  hQ.two_mul_integral_mul_sub_sq_nonneg hH hH_lp hpoiss

private lemma integral_poisson_rhs_eq_zero {Q : Kernel X X} [IsMarkovKernel Q]
    {π π₀ : Measure X} [IsProbabilityMeasure π₀] (hQ : Q.Invariant π₀) {h H : X → ℝ}
    (hH : Measurable H) (hH_lp : MemLp H 2 π₀)
    (hpoiss : ∀ᵐ x ∂π₀, H x - ∫ y, H y ∂(Q x) = imcWeight π π₀ 1 x * imcCenteredObs π h x) :
    ∫ z, imcWeight π π₀ 1 z * imcCenteredObs π h z ∂π₀ = 0 := by
  have hH_int : Integrable H π₀ := hH_lp.integrable one_le_two
  have hm_int : Integrable (fun x ↦ ∫ y, H y ∂(Q x)) π₀ :=
    (hQ.memLp_two_integral_kernel hH hH_lp).integrable one_le_two
  have hb := Measure.integral_bind (μ := π₀) (K := Q) Q.aemeasurable
    (by rwa [hQ.def] : Integrable H (π₀.bind Q))
  rw [hQ.def] at hb
  rw [← integral_congr_ae hpoiss, integral_sub hH_int hm_int, ← hb, sub_self]

/-- Universal 0-indexed central limit theorem for `x ↦ imcWeight π π₀ 1 x * imcCenteredObs π h x`
along `Q`. -/
theorem tendstoInDistribution_imcInst_range {Q : Kernel X X} [IsMarkovKernel Q]
    {R₀ : Kernel X ℕ} {π π₀ : Measure X} [IsProbabilityMeasure π₀] (hQ : Q.Invariant π₀)
    (hlln : Q.HasUniversalSLLN π₀) {h H : X → ℝ}
    (hpoiss : HasImcPoissonHypothesis Q R₀ π π₀ h H) (ξ : Measure X) [IsProbabilityMeasure ξ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (imcInstAsympVar π π₀ h H).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → X) ↦
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, imcWeight π π₀ 1 (ω i) * imcCenteredObs π h (ω i))
      atTop Z (fun _ ↦ markovChainLaw ξ Q) P' := by
  have hj : Measurable fun x ↦ imcWeight π π₀ 1 x * imcCenteredObs π h x :=
    (measurable_imcWeight π π₀ 1).mul (measurable_imcCenteredObs π hpoiss.1)
  have hmean0 := integral_poisson_rhs_eq_zero hQ hpoiss.2.2.1 hpoiss.2.2.2.1
    (ae_of_all _ hpoiss.2.2.2.2.2.1)
  have hvar := integral_condVar_eq_imcInstAsympVar hQ hpoiss.2.2.1 hpoiss.2.2.2.1
    (ae_of_all _ hpoiss.2.2.2.2.2.1)
  simpa only [hmean0, sub_zero] using hlln.tendstoInDistribution_poisson hQ hpoiss.2.2.1
    hpoiss.2.2.2.1 hj (fun x ↦ by rw [hmean0, sub_zero]; exact hpoiss.2.2.2.2.2.1 x) ξ
    (hvar.symm ▸ hZ)

/-- Universal 1-indexed central limit theorem (`Finset.Icc 1 n`) along `Q` from any initial
probability measure `ξ`. -/
theorem tendstoInDistribution_imcInst_Icc {Q : Kernel X X} [IsMarkovKernel Q]
    {R₀ : Kernel X ℕ} {π π₀ : Measure X} [IsProbabilityMeasure π₀] (hQ : Q.Invariant π₀)
    (hlln : Q.HasUniversalSLLN π₀) {h H : X → ℝ}
    (hpoiss : HasImcPoissonHypothesis Q R₀ π π₀ h H) (ξ : Measure X) [IsProbabilityMeasure ξ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (imcInstAsympVar π π₀ h H).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → X) ↦
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, imcWeight π π₀ 1 (ω i) * imcCenteredObs π h (ω i))
      atTop Z (fun _ ↦ markovChainLaw ξ Q) P' := by
  have hj : Measurable fun x ↦ imcWeight π π₀ 1 x * imcCenteredObs π h x :=
    (measurable_imcWeight π π₀ 1).mul (measurable_imcCenteredObs π hpoiss.1)
  have hmean0 := integral_poisson_rhs_eq_zero hQ hpoiss.2.2.1 hpoiss.2.2.2.1
    (ae_of_all _ hpoiss.2.2.2.2.2.1)
  have hvar := integral_condVar_eq_imcInstAsympVar hQ hpoiss.2.2.1 hpoiss.2.2.2.1
    (ae_of_all _ hpoiss.2.2.2.2.2.1)
  simpa only [hmean0, sub_zero] using hlln.tendstoInDistribution_poisson_Icc hQ hpoiss.2.2.1
    hpoiss.2.2.2.1 hj (ae_of_all _ fun x ↦ by rw [hmean0, sub_zero]; exact hpoiss.2.2.2.2.2.1 x) ξ
    (hvar.symm ▸ hZ)

/-- Stationary 1-indexed central limit theorem for the instrumental Markov chain `Q` started from
`π₀`. -/
theorem tendstoInDistribution_imcInst_stationary {Q : Kernel X X} [IsMarkovKernel Q]
    {R₀ : Kernel X ℕ} {π π₀ : Measure X} [IsProbabilityMeasure π₀] (hQ : Q.Invariant π₀)
    (hlln : Q.HasUniversalSLLN π₀) {h H : X → ℝ}
    (hpoiss : HasImcPoissonHypothesis Q R₀ π π₀ h H)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (imcInstAsympVar π π₀ h H).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → X) ↦
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, imcWeight π π₀ 1 (ω i) * imcCenteredObs π h (ω i))
      atTop Z (fun _ ↦ markovChainLaw π₀ Q) P' :=
  tendstoInDistribution_imcInst_Icc hQ hlln hpoiss π₀ hZ

end CenteredObsAndInstrumentalCLT

/-! ### 2. Lifted Poisson Equation, Asymptotic Variance, and IMC Central Limit Theorem -/

section LiftedPoissonAndImcCLT

variable {X : Type*} [MeasurableSpace X]

/-- Lifted Poisson solution `F(x, m) = κ * H(x) + (m - ϱ_κ(x)) * h₀(x)` on `X × ℕ`. -/
noncomputable def imcPoissonLift (π π₀ : Measure X) (κ : ℝ) (h H : X → ℝ) (p : X × ℕ) : ℝ :=
  κ * H p.1 + ((p.2 : ℝ) - imcWeight π π₀ κ p.1) * imcCenteredObs π h p.1

theorem imcPoissonLift_def (π π₀ : Measure X) (κ : ℝ) (h H : X → ℝ) (p : X × ℕ) :
    imcPoissonLift π π₀ κ h H p =
      κ * H p.1 + ((p.2 : ℝ) - imcWeight π π₀ κ p.1) * imcCenteredObs π h p.1 := by rfl

@[simp, grind =]
theorem imcPoissonLift_apply (π π₀ : Measure X) (κ : ℝ) (h H : X → ℝ) (p : X × ℕ) :
    imcPoissonLift π π₀ κ h H p =
      κ * H p.1 + ((p.2 : ℝ) - imcWeight π π₀ κ p.1) * imcCenteredObs π h p.1 := by rfl

theorem measurable_imcPoissonLift (π π₀ : Measure X) (κ : ℝ) {h H : X → ℝ}
    (hh : Measurable h) (hH : Measurable H) :
    Measurable (imcPoissonLift π π₀ κ h H) :=
  (measurable_const.mul (hH.comp measurable_fst)).add
    ((((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp measurable_snd).sub
      ((measurable_imcWeight π π₀ κ).comp measurable_fst)).mul
      ((measurable_imcCenteredObs π hh).comp measurable_fst))

/-- Conditional replica-variance functional `∫ x, g x ^ 2 * Var[N | X = x] ∂π₀`. -/
noncomputable def imcRepVarFunctional (π₀ : Measure X) (R₀ : Kernel X ℕ) (g : X → ℝ) : ℝ :=
  ∫ x, g x ^ 2 * variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x) ∂π₀

theorem imcRepVarFunctional_def (π₀ : Measure X) (R₀ : Kernel X ℕ) (g : X → ℝ) :
    imcRepVarFunctional π₀ R₀ g = ∫ x, g x ^ 2 * variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x) ∂π₀ := by rfl

theorem imcRepVarFunctional_nonneg (π₀ : Measure X) (R₀ : Kernel X ℕ) (g : X → ℝ) :
    0 ≤ imcRepVarFunctional π₀ R₀ g :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg (g x)) (variance_nonneg _ (R₀ x))

/-- Total asymptotic variance `σ²(h) = κ * σ̃²(ϱ h₀) + κ⁻¹ * σ̂²(h₀, κ)` for the IMC CLT. -/
noncomputable def imcAsympVar (π π₀ : Measure X) (R₀ : Kernel X ℕ) (κ : ℝ) (h H : X → ℝ) : ℝ :=
  κ * imcInstAsympVar π π₀ h H + κ⁻¹ * imcRepVarFunctional π₀ R₀ (imcCenteredObs π h)

theorem imcAsympVar_def (π π₀ : Measure X) (R₀ : Kernel X ℕ) (κ : ℝ) (h H : X → ℝ) :
    imcAsympVar π π₀ R₀ κ h H =
      κ * imcInstAsympVar π π₀ h H + κ⁻¹ * imcRepVarFunctional π₀ R₀ (imcCenteredObs π h) := by rfl

/-- Nonnegativity `0 ≤ imcAsympVar π π₀ R₀ κ h H` for `0 ≤ κ` and any `L²(π₀)` solution `H`. -/
theorem imcAsympVar_nonneg {Q : Kernel X X} [IsMarkovKernel Q] {π π₀ : Measure X}
    (hQ : Q.Invariant π₀) (R₀ : Kernel X ℕ) {κ : ℝ} (hκ : 0 ≤ κ) {h H : X → ℝ}
    (hH : Measurable H) (hH_lp : MemLp H 2 π₀)
    (hpoiss : ∀ᵐ x ∂π₀, H x - ∫ y, H y ∂(Q x) = imcWeight π π₀ 1 x * imcCenteredObs π h x) :
    0 ≤ imcAsympVar π π₀ R₀ κ h H :=
  add_nonneg (mul_nonneg hκ (imcInstAsympVar_nonneg hQ hH hH_lp hpoiss))
    (mul_nonneg (inv_nonneg.mpr hκ) (imcRepVarFunctional_nonneg π₀ R₀ _))

/-- Positivity characterization `0 < imcAsympVar π π₀ R₀ κ h H` for `0 < κ`. -/
theorem imcAsympVar_pos_iff {Q : Kernel X X} [IsMarkovKernel Q] {π π₀ : Measure X}
    (hQ : Q.Invariant π₀) (R₀ : Kernel X ℕ) {κ : ℝ} (hκ : 0 < κ) {h H : X → ℝ}
    (hH : Measurable H) (hH_lp : MemLp H 2 π₀)
    (hpoiss : ∀ᵐ x ∂π₀, H x - ∫ y, H y ∂(Q x) = imcWeight π π₀ 1 x * imcCenteredObs π h x) :
    0 < imcAsympVar π π₀ R₀ κ h H ↔
      0 < imcInstAsympVar π π₀ h H ∨ 0 < imcRepVarFunctional π₀ R₀ (imcCenteredObs π h) := by
  have hi := imcInstAsympVar_nonneg hQ hH hH_lp hpoiss
  have hr := imcRepVarFunctional_nonneg π₀ R₀ (imcCenteredObs π h)
  have hki := mul_nonneg hκ.le hi
  have hkr := mul_nonneg (inv_nonneg.mpr hκ.le) hr
  rw [imcAsympVar_def]
  refine ⟨fun hpos ↦ ?_, fun h ↦ h.elim
    (fun h1 ↦ add_pos_of_pos_of_nonneg (mul_pos hκ h1) hkr)
    (fun h2 ↦ add_pos_of_nonneg_of_pos hki (mul_pos (inv_pos.mpr hκ) h2))⟩
  by_contra! hall
  have h01 : κ * imcInstAsympVar π π₀ h H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le hall.1
  have h02 : κ⁻¹ * imcRepVarFunctional π₀ R₀ (imcCenteredObs π h) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hκ.le) hall.2
  linarith

@[simp]
theorem imcAsympVar_const_zero (π π₀ : Measure X) [IsProbabilityMeasure π] (R₀ : Kernel X ℕ)
    (κ c : ℝ) : imcAsympVar π π₀ R₀ κ (fun _ ↦ c) 0 = 0 := by
  simp [imcAsympVar_def, imcInstAsympVar_def, imcRepVarFunctional_def]

private lemma integrable_and_integral_natCast_unbiased {R₀ : Kernel X ℕ} {ϱ : X → ℝ}
    (hunb : IsUnbiasedRepKernel R₀ ϱ) (x : X) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (R₀ x) ∧ ∫ n, (n : ℝ) ∂(R₀ x) = ϱ x := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  have hm : Measurable fun n : ℕ ↦ (n : ℝ) := measurable_of_countable _
  have hlin := hunb.lintegral_eq x
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_def]
    have heq : (fun n : ℕ ↦ ‖(n : ℝ)‖ₑ) = fun n : ℕ ↦ (n : ℝ≥0∞) :=
      funext fun n ↦ by rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [heq, hlin]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ Nat.cast_nonneg) hm.aestronglyMeasurable]
    have heq : (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)) = fun n : ℕ ↦ (n : ℝ≥0∞) :=
      funext ENNReal.ofReal_natCast
    rw [heq, hlin, ENNReal.toReal_ofReal (hunb.nonneg x)]

private lemma memLp_two_snd_mul_and_weight {Q : Kernel X X} {R₀ : Kernel X ℕ} {π π₀ : Measure X}
    [IsProbabilityMeasure π₀] {κ : ℝ} {ϱ : X → ℝ} (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ)
    (hunb : IsUnbiasedRepKernel R₀ ϱ) {h H : X → ℝ}
    (hpoiss : HasImcPoissonHypothesis Q R₀ π π₀ h H) :
    let _ : IsMarkovKernel R₀ := hunb.isMarkovKernel
    MemLp (fun p : X × ℕ ↦ (p.2 : ℝ) * imcCenteredObs π h p.1) 2 (imcInstAugMeasure π₀ R₀) ∧
      MemLp (fun p : X × ℕ ↦ (p.2 : ℝ) * |imcCenteredObs π h p.1|) 2 (imcInstAugMeasure π₀ R₀) ∧
      MemLp (fun x : X ↦ imcWeight π π₀ κ x * imcCenteredObs π h x) 2 π₀ ∧
      Integrable (fun x : X ↦ imcCenteredObs π h x ^ 2 *
        variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x)) π₀ ∧
      (∀ᵐ x ∂π₀, imcCenteredObs π h x ≠ 0 → MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (R₀ x)) := by
  intro
  let h₀ := imcCenteredObs π h
  have hh₀ : Measurable h₀ := measurable_imcCenteredObs π hpoiss.1
  have hm_n : Measurable fun n : ℕ ↦ (n : ℝ) := measurable_of_countable _
  have hm_f : Measurable fun p : X × ℕ ↦ (p.2 : ℝ) * h₀ p.1 :=
    (hm_n.comp measurable_snd).mul (hh₀.comp measurable_fst)
  have hm_fabs : Measurable fun p : X × ℕ ↦ (p.2 : ℝ) * |h₀ p.1| :=
    (hm_n.comp measurable_snd).mul (hh₀.norm.comp measurable_fst)
  have hint_sq : Integrable (fun p : X × ℕ ↦ ((p.2 : ℝ) * h₀ p.1) ^ 2)
      (imcInstAugMeasure π₀ R₀) := ⟨(hm_f.pow_const 2).aestronglyMeasurable, by
    rw [hasFiniteIntegral_def]
    exact (lintegral_congr fun p ↦ by
      rw [Real.eNorm_of_nonneg (sq_nonneg _), mul_pow]).trans_lt hpoiss.2.2.2.2.2.2⟩
  have hf_lp := (memLp_two_iff_integrable_sq hm_f.aestronglyMeasurable).mpr hint_sq
  have hfabs_lp := (memLp_two_iff_integrable_sq hm_fabs.aestronglyMeasurable).mpr
    (hint_sq.congr (ae_of_all _ fun p ↦ by simp [mul_pow]))
  rw [imcInstAugMeasure_def] at hint_sq
  obtain ⟨hae_R, hint_dom⟩ := (Measure.integrable_compProd_iff
    (hm_f.pow_const 2).aestronglyMeasurable).mp hint_sq
  have hae_lp : ∀ᵐ x ∂π₀, h₀ x ≠ 0 → MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (R₀ x) :=
    hae_R.mono fun x hx hne ↦ (memLp_two_iff_integrable_sq hm_n.aestronglyMeasurable).mpr <| by
      have h1 := hx.const_mul (h₀ x ^ 2)⁻¹
      exact h1.congr (ae_of_all _ fun n ↦ by dsimp only; field_simp [hne])
  have hm_var : Measurable fun x : X ↦ variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x) := by
    have heq : (fun x ↦ variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x)) =
        fun x ↦ (∫⁻ n, ‖(n : ℝ) - ϱ x‖ₑ ^ 2 ∂(R₀ x)).toReal := funext fun x ↦ by
      rw [variance, evariance, (integrable_and_integral_natCast_unbiased hunb x).2]
    rw [heq]
    have hm_in : Measurable fun p : X × ℕ ↦ ‖(p.2 : ℝ) - ϱ p.1‖ₑ ^ 2 :=
      (((hm_n.comp measurable_snd).sub
        (hunb.measurable_weight.comp measurable_fst)).eNorm).pow_const 2
    exact (hm_in.lintegral_kernel_prod_right').ennreal_toReal
  have hdom_bounds : ∀ᵐ x ∂π₀,
      ‖(imcWeight π π₀ κ x * h₀ x) ^ 2‖ ≤ ∫ n, ‖((n : ℝ) * h₀ x) ^ 2‖ ∂(R₀ x) ∧
        ‖h₀ x ^ 2 * variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x)‖ ≤
          ∫ n, ‖((n : ℝ) * h₀ x) ^ 2‖ ∂(R₀ x) := by
    filter_upwards [hϱ, hae_lp] with x hx_ϱ hx_lp
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (variance_nonneg _ _))]
    by_cases h0 : h₀ x = 0
    · simp [h0]
    · have hlp := hx_lp h0
      have hmean := (integrable_and_integral_natCast_unbiased hunb x).2
      have hvar_eq := variance_eq_sub hlp
      change variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x) =
        (∫ n, (n : ℝ) ^ 2 ∂(R₀ x)) - (∫ n, (n : ℝ) ∂(R₀ x)) ^ 2 at hvar_eq
      rw [hmean] at hvar_eq
      have hv_nn := variance_nonneg (fun n : ℕ ↦ (n : ℝ)) (R₀ x)
      have hrhs : (∫ n, ‖((n : ℝ) * h₀ x) ^ 2‖ ∂(R₀ x)) =
          h₀ x ^ 2 * ∫ n, (n : ℝ) ^ 2 ∂(R₀ x) := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]; ring
      rw [hrhs, ← hx_ϱ]
      exact ⟨by nlinarith [sq_nonneg (h₀ x)], by nlinarith [sq_nonneg (ϱ x), sq_nonneg (h₀ x)]⟩
  have hw_sq_int : Integrable (fun x ↦ (imcWeight π π₀ κ x * h₀ x) ^ 2) π₀ :=
    Integrable.mono' hint_dom
      (((measurable_imcWeight π π₀ κ).mul hh₀).pow_const 2).aestronglyMeasurable
      (hdom_bounds.mono fun _ h ↦ h.1)
  have hvar_int : Integrable (fun x ↦ h₀ x ^ 2 * variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x)) π₀ :=
    Integrable.mono' hint_dom ((hh₀.pow_const 2).mul hm_var).aestronglyMeasurable
      (hdom_bounds.mono fun _ h ↦ h.2)
  exact ⟨hf_lp, hfabs_lp,
    (memLp_two_iff_integrable_sq ((measurable_imcWeight π π₀ κ).mul hh₀).aestronglyMeasurable).mpr
      hw_sq_int, hvar_int, hae_lp⟩

/-- Square-integrability `MemLp (imcPoissonLift π π₀ κ h H) 2 (imcInstAugMeasure π₀ R₀)`. -/
theorem memLp_two_imcPoissonLift {Q : Kernel X X} {R₀ : Kernel X ℕ} {π π₀ : Measure X}
    [IsProbabilityMeasure π₀] {κ : ℝ} {ϱ : X → ℝ} (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ)
    (hunb : IsUnbiasedRepKernel R₀ ϱ) {h H : X → ℝ}
    (hpoiss : HasImcPoissonHypothesis Q R₀ π π₀ h H) :
    MemLp (imcPoissonLift π π₀ κ h H) 2 (imcInstAugMeasure π₀ R₀) := by
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  obtain ⟨hf_lp, _, hw_lp, _, _⟩ := memLp_two_snd_mul_and_weight hϱ hunb hpoiss
  have hfst : (imcInstAugMeasure π₀ R₀).map Prod.fst = π₀ := by
    rw [imcInstAugMeasure_def]; exact Measure.fst_compProd π₀ R₀
  have hH_lift : MemLp (fun p : X × ℕ ↦ H p.1) 2 (imcInstAugMeasure π₀ R₀) := by
    have hmap : MemLp H 2 ((imcInstAugMeasure π₀ R₀).map Prod.fst) := by
      rw [hfst]; exact hpoiss.2.2.2.1
    exact (memLp_map_measure_iff hmap.aestronglyMeasurable measurable_fst.aemeasurable).mp hmap
  have hw_lift : MemLp (fun p : X × ℕ ↦ imcWeight π π₀ κ p.1 * imcCenteredObs π h p.1) 2
      (imcInstAugMeasure π₀ R₀) := by
    have hmap : MemLp (fun x ↦ imcWeight π π₀ κ x * imcCenteredObs π h x) 2
        ((imcInstAugMeasure π₀ R₀).map Prod.fst) := by
      rw [hfst]; exact hw_lp
    exact (memLp_map_measure_iff hmap.aestronglyMeasurable measurable_fst.aemeasurable).mp hmap
  exact (((hH_lift.const_mul κ).add hf_lp).sub hw_lift).ae_eq (ae_of_all _ fun p ↦ by
    dsimp only [Pi.sub_apply, Pi.add_apply]; rw [imcPoissonLift_apply]; ring)

/-- Lifted Poisson equation for `imcPoissonLift`: `imcInstAugMeasure π₀ R₀`-almost everywhere,
`∫ q, F q ∂(Q̄ p) = κ * ∫ y, H y ∂(Q p.1)` and `F p - ∫ q, F q ∂(Q̄ p) = p.2 * h₀(p.1)`. -/
theorem ae_imcPoissonLift_sub_integral_eq {Q : Kernel X X} [IsMarkovKernel Q] {R₀ : Kernel X ℕ}
    {π π₀ : Measure X} [IsProbabilityMeasure π₀] (hQ : Q.Invariant π₀) {κ : ℝ} {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) (hunb : IsUnbiasedRepKernel R₀ ϱ) {h H : X → ℝ}
    (hpoiss : HasImcPoissonHypothesis Q R₀ π π₀ h H) :
    let _ : IsMarkovKernel R₀ := hunb.isMarkovKernel
    ∀ᵐ p ∂imcInstAugMeasure π₀ R₀,
      (∫ q, imcPoissonLift π π₀ κ h H q ∂(imcInstAugKernel Q R₀ p)) =
          κ * ∫ y, H y ∂(Q p.1) ∧
        imcPoissonLift π π₀ κ h H p -
            ∫ q, imcPoissonLift π π₀ κ h H q ∂(imcInstAugKernel Q R₀ p) =
          (p.2 : ℝ) * imcCenteredObs π h p.1 := by
  intro
  let F := imcPoissonLift π π₀ κ h H
  have hF_lp := memLp_two_imcPoissonLift hϱ hunb hpoiss
  let Bad : Set X := {x' | ϱ x' ≠ imcWeight π π₀ κ x'}
  have hBad_m : MeasurableSet Bad :=
    (measurableSet_eq_fun hunb.measurable_weight (measurable_imcWeight π π₀ κ)).compl
  have hBad_0 : π₀ Bad = 0 := ae_iff.mp hϱ
  have hQ_bad : ∀ᵐ x ∂π₀, Q x Bad = 0 := by
    have hb : ∫⁻ x, Q x Bad ∂π₀ = 0 := by
      rw [← Measure.bind_apply hBad_m Q.aemeasurable, hQ.def]; exact hBad_0
    exact (lintegral_eq_zero_iff (Q.measurable_coe hBad_m)).mp hb
  have hfst : (imcInstAugMeasure π₀ R₀).map Prod.fst = π₀ := by
    rw [imcInstAugMeasure_def]; exact Measure.fst_compProd π₀ R₀
  have hQ_bad_lift : ∀ᵐ p ∂imcInstAugMeasure π₀ R₀, Q p.1 Bad = 0 := by
    rw [ae_iff]; change (imcInstAugMeasure π₀ R₀) (Prod.fst ⁻¹' {x | Q x Bad ≠ 0}) = 0
    have hm_set : MeasurableSet {x | Q x Bad ≠ 0} :=
      (measurableSet_singleton 0).compl.preimage (Q.measurable_coe hBad_m)
    rw [← Measure.map_apply measurable_fst hm_set, hfst]
    exact ae_iff.mp hQ_bad
  filter_upwards [(invariant_imcInstAugKernel R₀ hQ).ae_memLp_two_kernel hF_lp, hQ_bad_lift]
    with p hp_lp hp_bad
  have hint_F : Integrable F ((Q p.1).compProd R₀) := by
    have := hp_lp.integrable one_le_two; rwa [imcInstAugKernel_apply] at this
  have hQF : (∫ q, F q ∂(imcInstAugKernel Q R₀ p)) = κ * ∫ y, H y ∂(Q p.1) := by
    rw [imcInstAugKernel_apply, Measure.integral_compProd hint_F]
    have hae_x' : ∀ᵐ x' ∂(Q p.1), (∫ n', F (x', n') ∂(R₀ x')) = κ * H x' := by
      have hx_ae : ∀ᵐ x' ∂(Q p.1), x' ∉ Bad := ae_iff.mpr (by simpa using hp_bad)
      filter_upwards [hx_ae] with x' hx'
      have hϱ_eq : ϱ x' = imcWeight π π₀ κ x' := by simpa [Bad] using hx'
      obtain ⟨hint_n, hmean_n⟩ := integrable_and_integral_natCast_unbiased hunb x'
      have hint_lin : Integrable (fun n' : ℕ ↦ ((n' : ℝ) - ϱ x') * imcCenteredObs π h x')
          (R₀ x') := (hint_n.sub (integrable_const (ϱ x'))).mul_const (imcCenteredObs π h x')
      have hf_eq : (fun n' : ℕ ↦ F (x', n')) =
          fun n' : ℕ ↦ κ * H x' + ((n' : ℝ) - ϱ x') * imcCenteredObs π h x' :=
        funext fun n' ↦ by simp [F, imcPoissonLift_apply, hϱ_eq]
      rw [hf_eq, integral_add (integrable_const (κ * H x')) hint_lin,
        integral_const, probReal_univ, one_smul, integral_mul_const,
        integral_sub hint_n (integrable_const (ϱ x')), hmean_n,
        integral_const, probReal_univ, one_smul, sub_self, zero_mul, add_zero]
    rw [integral_congr_ae hae_x', integral_const_mul]
  refine ⟨hQF, ?_⟩
  rw [hQF, imcPoissonLift_apply]
  have hp_H := hpoiss.2.2.2.2.2.1 p.1
  have hw_κ : imcWeight π π₀ κ p.1 = κ * imcWeight π π₀ 1 p.1 := by
    rw [imcWeight_apply, imcWeight_one]
  rw [hw_κ]; linear_combination κ * hp_H

/-- Stationary one-step conditional variance of `imcPoissonLift` under `imcInstAugKernel Q R₀`:
equals `κ ^ 2 * imcInstAsympVar π π₀ h H + imcRepVarFunctional π₀ R₀ (imcCenteredObs π h)`. -/
theorem integral_condVar_imcPoissonLift {Q : Kernel X X} [IsMarkovKernel Q] {R₀ : Kernel X ℕ}
    {π π₀ : Measure X} [IsProbabilityMeasure π₀] (hQ : Q.Invariant π₀) {κ : ℝ} {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) (hunb : IsUnbiasedRepKernel R₀ ϱ) {h H : X → ℝ}
    (hpoiss : HasImcPoissonHypothesis Q R₀ π π₀ h H) :
    let _ : IsMarkovKernel R₀ := hunb.isMarkovKernel
    ∫ p, (∫ q, (imcPoissonLift π π₀ κ h H q -
        ∫ q', imcPoissonLift π π₀ κ h H q' ∂(imcInstAugKernel Q R₀ p)) ^ 2
        ∂(imcInstAugKernel Q R₀ p)) ∂(imcInstAugMeasure π₀ R₀) =
      κ ^ 2 * imcInstAsympVar π π₀ h H + imcRepVarFunctional π₀ R₀ (imcCenteredObs π h) := by
  intro
  let F := imcPoissonLift π π₀ κ h H
  let h₀ := imcCenteredObs π h
  let f : X × ℕ → ℝ := fun p ↦ (p.2 : ℝ) * h₀ p.1
  have hF_m := measurable_imcPoissonLift π π₀ κ hpoiss.1 hpoiss.2.2.1
  have hF_lp := memLp_two_imcPoissonLift hϱ hunb hpoiss
  obtain ⟨hf_lp, _, _, hvar_int, hae_lp⟩ := memLp_two_snd_mul_and_weight hϱ hunb hpoiss
  have hpoiss_F := (ae_imcPoissonLift_sub_integral_eq hQ hϱ hunb hpoiss).mono fun _ hp ↦ hp.2
  have hint_fF : Integrable (fun p : X × ℕ ↦ f p * F p) (imcInstAugMeasure π₀ R₀) :=
    hf_lp.integrable_mul hF_lp
  have hint_f2 : Integrable (fun p : X × ℕ ↦ f p ^ 2) (imcInstAugMeasure π₀ R₀) :=
    hf_lp.integrable_sq
  rw [(invariant_imcInstAugKernel R₀ hQ).integral_condVar_eq_two_mul_sub hF_m hF_lp hpoiss_F]
  change 2 * (∫ p, f p * F p ∂(imcInstAugMeasure π₀ R₀)) -
      ∫ p, f p ^ 2 ∂(imcInstAugMeasure π₀ R₀) = _
  rw [← integral_const_mul 2, ← integral_sub (hint_fF.const_mul 2) hint_f2]
  have hint_comb : Integrable (fun p : X × ℕ ↦ 2 * (f p * F p) - f p ^ 2) (π₀.compProd R₀) := by
    rw [← imcInstAugMeasure_def]; exact (hint_fF.const_mul 2).sub hint_f2
  rw [imcInstAugMeasure_def, Measure.integral_compProd hint_comb]
  have hae_slice : ∀ᵐ x ∂π₀, (∫ n, 2 * (f (x, n) * F (x, n)) - f (x, n) ^ 2 ∂(R₀ x)) =
      κ ^ 2 * (2 * ((imcWeight π π₀ 1 x * h₀ x) * H x) - (imcWeight π π₀ 1 x * h₀ x) ^ 2) +
        h₀ x ^ 2 * variance (fun n : ℕ ↦ (n : ℝ)) (R₀ x) := by
    filter_upwards [hϱ, hae_lp] with x hx_ϱ hx_lp
    obtain ⟨hint_n, hmean_n⟩ := integrable_and_integral_natCast_unbiased hunb x
    have hw_κ : imcWeight π π₀ κ x = κ * imcWeight π π₀ 1 x := by
      rw [imcWeight_apply, imcWeight_one]
    by_cases h0 : h₀ x = 0
    · dsimp only [f, F]
      simp_rw [imcPoissonLift_apply, show imcCenteredObs π h x = h₀ x from rfl, h0]
      simp
    · have hlp_n := hx_lp h0
      have hid : (fun n : ℕ ↦ 2 * (f (x, n) * F (x, n)) - f (x, n) ^ 2) =
          fun n : ℕ ↦ (2 * κ * h₀ x * H x) * (n : ℝ) - (ϱ x * h₀ x) ^ 2 +
            h₀ x ^ 2 * ((n : ℝ) - ϱ x) ^ 2 := funext fun n ↦ by
        dsimp only [f, F]
        rw [imcPoissonLift_apply, show imcCenteredObs π h x = h₀ x from rfl, ← hx_ϱ]; ring
      have hsub_sq : Integrable (fun n : ℕ ↦ ((n : ℝ) - ϱ x) ^ 2) (R₀ x) :=
        (hlp_n.sub (memLp_const (ϱ x))).integrable_sq
      have hint1 : Integrable (fun n : ℕ ↦ (2 * κ * h₀ x * H x) * (n : ℝ)) (R₀ x) :=
        hint_n.const_mul (2 * κ * h₀ x * H x)
      have hint2 : Integrable (fun n : ℕ ↦ h₀ x ^ 2 * ((n : ℝ) - ϱ x) ^ 2) (R₀ x) :=
        hsub_sq.const_mul (h₀ x ^ 2)
      have hint1_sub : Integrable (fun n : ℕ ↦ (2 * κ * h₀ x * H x) * (n : ℝ) - (ϱ x * h₀ x) ^ 2)
          (R₀ x) := hint1.sub (integrable_const ((ϱ x * h₀ x) ^ 2))
      rw [hid, integral_add hint1_sub hint2,
        integral_sub hint1 (integrable_const ((ϱ x * h₀ x) ^ 2)), integral_const_mul, hmean_n,
        integral_const, probReal_univ, one_smul, integral_const_mul,
        ← hmean_n, ← variance_eq_integral hint_n.1.aemeasurable, hmean_n, hx_ϱ, hw_κ]
      ring
  have hw1_lp : MemLp (fun x ↦ imcWeight π π₀ 1 x * h₀ x) 2 π₀ :=
    (hpoiss.2.2.2.1.sub (hQ.memLp_two_integral_kernel hpoiss.2.2.1 hpoiss.2.2.2.1)).ae_eq
      (ae_of_all _ fun x ↦ hpoiss.2.2.2.2.2.1 x)
  have hint_prod : Integrable (fun x ↦ (imcWeight π π₀ 1 x * h₀ x) * H x) π₀ :=
    hw1_lp.integrable_mul hpoiss.2.2.2.1
  have hint_sq1 : Integrable (fun x ↦ (imcWeight π π₀ 1 x * h₀ x) ^ 2) π₀ :=
    hw1_lp.integrable_sq
  have hint_inst : Integrable (fun x ↦
      κ ^ 2 * (2 * ((imcWeight π π₀ 1 x * h₀ x) * H x) - (imcWeight π π₀ 1 x * h₀ x) ^ 2)) π₀ :=
    ((hint_prod.const_mul 2).sub hint_sq1).const_mul _
  rw [integral_congr_ae hae_slice, integral_add hint_inst hvar_int, integral_const_mul,
    integral_sub (hint_prod.const_mul 2) hint_sq1, integral_const_mul,
    ← imcInstAsympVar_def, ← imcRepVarFunctional_def]

private lemma sum_Icc_sub_eq_sum_range {E : Type*} [MeasurableSpace E]
    (Qbar : Kernel E E) (F : E → ℝ) (m : ℕ) (ω : ℕ → E) :
    ∑ i ∈ Finset.Icc 1 m, (F (ω i) - ∫ q, F q ∂(Qbar (ω (i - 1)))) =
      ∑ j ∈ Finset.range m, (F (ω (j + 1)) - ∫ q, F q ∂(Qbar (ω j))) := by
  symm
  exact Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ by
      simp only [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ by simp)

private lemma isLocallySqIntegrableMartingaleDiff_markovChainLaw {E : Type*} [MeasurableSpace E]
    (Qbar : Kernel E E) [IsMarkovKernel Qbar] (ζ : Measure E) [IsProbabilityMeasure ζ]
    {F : E → ℝ} (hF : Measurable F) :
    let m : E → ℝ := fun p ↦ ∫ q, F q ∂(Qbar p)
    let σ2 : E → ℝ := fun p ↦ ∫ q, (F q - m p) ^ 2 ∂(Qbar p)
    let Lset : Set E := {p | MemLp F 2 (Qbar p)}
    IsLocallySqIntegrableMartingaleDiff
      (fun j (ω : ℕ → E) ↦ Lset.indicator 1 (ω j) * (F (ω (j + 1)) - m (ω j)))
      (fun j (ω : ℕ → E) ↦ Lset.indicator σ2 (ω j))
      Filtration.piLE (markovChainLaw ζ Qbar) := by
  intro m σ2 Lset
  let Law := markovChainLaw ζ Qbar
  have hm_meas : Measurable m := hF.stronglyMeasurable.integral_kernel.measurable
  have hσ2_meas : Measurable σ2 := by
    have hsm := (((hF.comp measurable_snd).sub
      (hm_meas.comp measurable_fst)).pow_const 2).stronglyMeasurable
    exact hsm.integral_kernel_prod_right'.measurable
  have hL_meas : MeasurableSet Lset := by
    have hL_eq : Lset = {p | Integrable (fun q ↦ ‖F q‖ ^ 2) (Qbar p)} := by
      ext p; simp [Lset, memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable]
    exact hL_eq ▸
      ProbabilityTheory.measurableSet_integrable (hF.norm.pow_const 2).stronglyMeasurable
  let Φ : E × E → ℝ := fun pq ↦ Lset.indicator 1 pq.1 * (F pq.2 - m pq.1)
  have hΦ_meas : Measurable Φ :=
    ((measurable_const.indicator hL_meas).comp measurable_fst).mul
      ((hF.comp measurable_snd).sub (hm_meas.comp measurable_fst))
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ω ↦ ?_, fun j G K hG hGK ↦ ?_⟩
  · have hj_le : Measurable[Filtration.piLE (j + 1)] (fun ω : ℕ → E ↦ ω j) :=
      (Filtration.adapted_piLE j).mono (Filtration.piLE.mono (Nat.le_succ j)) le_rfl
    exact (@Measurable.comp _ _ _ (Filtration.piLE (j + 1)) _ _ _ _ hΦ_meas
      (hj_le.prodMk (Filtration.adapted_piLE (j + 1)))).stronglyMeasurable
  · exact (@Measurable.comp _ _ _ (Filtration.piLE j) _ _ _ _
      (hσ2_meas.indicator hL_meas) (Filtration.adapted_piLE j)).stronglyMeasurable
  · dsimp only
    by_cases hx : ω j ∈ Lset
    · rw [indicator_of_mem hx]; exact integral_nonneg fun _ ↦ sq_nonneg _
    · simp [hx]
  · rw [Filtration.piLE_eq_comap_prefix] at hG
    obtain ⟨A, hA, rfl⟩ := hG
    let pre : (ℕ → E) → (Fin (j + 1) → E) := fun ω i ↦ ω i.1
    have hpre : Measurable pre := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let lastEval : (Fin (j + 1) → E) → E := fun w ↦ w (Fin.last j)
    have hlast : Measurable lastEval := measurable_pi_apply (Fin.last j)
    let K_pre : Kernel (Fin (j + 1) → E) E := Qbar.comap lastEval hlast
    let pairMap : (ℕ → E) → (Fin (j + 1) → E) × E := fun ω ↦ (pre ω, ω (j + 1))
    have hpair : Measurable pairMap := hpre.prodMk (measurable_pi_apply (j + 1))
    let Ψ : (Fin (j + 1) → E) × E → ℝ := fun wy ↦ A.indicator 1 wy.1 * Φ (lastEval wy.1, wy.2)
    have hΨ_meas : Measurable Ψ := ((measurable_const.indicator hA).comp measurable_fst).mul
      (hΦ_meas.comp ((hlast.comp measurable_fst).prodMk measurable_snd))
    have hjoint := markovChainLaw_map_prefix_succ_eq_compProd ζ Qbar j
    have hGK_w : ∀ w ∈ A, lastEval w ∈ Lset → σ2 (lastEval w) ≤ K := fun w hw hL ↦ by
      let ω₀ : ℕ → E := fun i ↦ if hi : i < j + 1 then w ⟨i, hi⟩ else w (Fin.last j)
      have hpre_ω₀ : pre ω₀ = w := funext fun i ↦ dite_eq_left i.2
      have hω₀_j : ω₀ j = lastEval w := by
        dsimp only [ω₀, lastEval]; rw [dite_eq_left (Nat.lt_succ_self j)]; rfl
      have hbound := hGK ω₀ (by change pre ω₀ ∈ A; rw [hpre_ω₀]; exact hw)
      dsimp only at hbound; rw [hω₀_j, indicator_of_mem hL] at hbound; exact hbound
    have hΨ_sq_cp : Integrable (fun wy ↦ (Ψ wy) ^ 2) ((Law.map pre) ⊗ₘ K_pre) := by
      refine (Measure.integrable_compProd_iff
        (hΨ_meas.pow_const 2).aestronglyMeasurable).mpr ⟨.of_forall fun w ↦ ?_, ?_⟩
      · by_cases hwA : w ∈ A
        · by_cases hwL : lastEval w ∈ Lset
          · rw [Kernel.comap_apply]
            exact ((hwL.sub (memLp_const (m (lastEval w)))).integrable_sq).congr
              (ae_of_all _ fun y ↦ by simp [Ψ, Φ, hwA, hwL])
          · simp [Ψ, Φ, hwL]
        · simp [Ψ, hwA]
      · refine Integrable.of_bound
          ((hΨ_meas.pow_const 2).norm.stronglyMeasurable.integral_kernel_prod_right'
            (κ := K_pre)).aestronglyMeasurable (max K 0) (ae_of_all _ fun w ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Kernel.comap_apply]
        by_cases hwA : w ∈ A
        · by_cases hwL : lastEval w ∈ Lset
          · have heq : (fun y ↦ ‖(Ψ (w, y)) ^ 2‖) = fun y ↦ (F y - m (lastEval w)) ^ 2 :=
              funext fun y ↦ by
                simp only [Ψ, Φ, hwA, hwL, indicator_of_mem, Pi.one_apply, one_mul]
                exact Real.norm_of_nonneg (sq_nonneg _)
            rw [heq]; exact (hGK_w w hwA hwL).trans (le_max_left K 0)
          · simp [Ψ, Φ, hwL]
        · simp [Ψ, hwA]
    have hΨ_lp_map : MemLp Ψ 2 (Law.map pairMap) := by
      rw [hjoint]; exact (memLp_two_iff_integrable_sq hΨ_meas.aestronglyMeasurable).mpr hΨ_sq_cp
    have hξ_eq : (pre ⁻¹' A).indicator (fun ω : ℕ → E ↦ Lset.indicator 1 (ω j) *
        (F (ω (j + 1)) - m (ω j))) = fun ω ↦ Ψ (pairMap ω) := funext fun ω ↦ by
      by_cases hω : pre ω ∈ A <;> simp [Ψ, Φ, pairMap, pre, lastEval, hω]
    have hξ_lp : MemLp ((pre ⁻¹' A).indicator (fun ω : ℕ → E ↦ Lset.indicator 1 (ω j) *
        (F (ω (j + 1)) - m (ω j)))) 2 Law := by
      rw [hξ_eq]
      exact (memLp_map_measure_iff hΨ_lp_map.aestronglyMeasurable hpair.aemeasurable).mp hΨ_lp_map
    refine ⟨hξ_lp, ?_, ?_⟩
    · refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.le _ j)
        (hξ_lp.integrable one_le_two) (fun _ _ _ ↦ integrable_zero _ _ _) ?_
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      intro s hs _
      rw [Filtration.piLE_eq_comap_prefix] at hs; obtain ⟨B, hB, rfl⟩ := hs
      have hfib : pairMap ⁻¹' (B ×ˢ Set.univ) = pre ⁻¹' B := by ext ω; simp [pairMap]
      rw [hξ_eq, ← hfib]
      simp only [Pi.zero_apply, integral_zero]
      rw [← setIntegral_map (hB.prod .univ) (hΨ_lp_map.integrable one_le_two).1 hpair.aemeasurable,
        hjoint, Measure.setIntegral_compProd hB .univ
          (by rw [← hjoint]; exact (hΨ_lp_map.integrable one_le_two).integrableOn)]
      have h0 : ∀ w : Fin (j + 1) → E, ∫ y, Ψ (w, y) ∂Qbar (w (Fin.last j)) = 0 := fun w ↦ by
        by_cases hwA : w ∈ A
        · by_cases hwL : lastEval w ∈ Lset
          · have heq : (fun y ↦ Ψ (w, y)) = fun y ↦ F y - m (lastEval w) :=
              funext fun y ↦ by simp [Ψ, Φ, hwA, hwL]
            change ∫ y, Ψ (w, y) ∂Qbar (lastEval w) = 0
            rw [heq, integral_sub (hwL.integrable one_le_two) (integrable_const _),
              integral_const, probReal_univ, one_smul]; dsimp only [m]; exact sub_self _
          · simp [Ψ, Φ, lastEval, hwL]
        · simp [Ψ, hwA]
      simp [Measure.restrict_univ, Kernel.comap_apply, h0]
    · let v_fn : (Fin (j + 1) → E) → ℝ := fun w ↦ A.indicator 1 w * Lset.indicator σ2 (lastEval w)
      have hv_meas : Measurable v_fn := (measurable_const.indicator hA).mul
        ((hσ2_meas.indicator hL_meas).comp hlast)
      have hv_eq : (pre ⁻¹' A).indicator (fun ω : ℕ → E ↦ Lset.indicator σ2 (ω j)) =
          fun ω ↦ v_fn (pre ω) := funext fun ω ↦ by
        by_cases hω : pre ω ∈ A <;> simp [v_fn, pre, lastEval, hω]
      have hv_int : Integrable (fun ω ↦ v_fn (pre ω)) Law := Integrable.of_bound
        (hv_meas.comp hpre).aestronglyMeasurable (max K 0) (ae_of_all _ fun ω ↦ by
          by_cases hωA : pre ω ∈ A
          · by_cases hωL : ω j ∈ Lset
            · have hnn : 0 ≤ σ2 (ω j) := integral_nonneg fun _ ↦ sq_nonneg _
              have heq_v : v_fn (pre ω) = σ2 (ω j) := by simp [v_fn, hωA, lastEval, pre, hωL]
              rw [heq_v, Real.norm_of_nonneg hnn]
              exact (hGK_w (pre ω) hωA hωL).trans (le_max_left K 0)
            · simp [v_fn, hωA, lastEval, pre, hωL]
          · simp [v_fn, hωA])
      have hpre_piLE : Measurable[Filtration.piLE j] pre :=
        @measurable_pi_iff _ _ _ (Filtration.piLE j) _ |>.mpr fun i ↦
          (Filtration.adapted_piLE i.1).mono (Filtration.piLE.mono (Nat.lt_succ_iff.mp i.2)) le_rfl
      rw [hv_eq]
      refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.le _ j)
        hξ_lp.integrable_sq (fun _ _ _ ↦ hv_int.integrableOn) ?_
        (@Measurable.comp _ _ _ (Filtration.piLE j) _ _ _ _ hv_meas
          hpre_piLE).stronglyMeasurable.aestronglyMeasurable).symm
      intro s hs _
      rw [Filtration.piLE_eq_comap_prefix] at hs; obtain ⟨B, hB, rfl⟩ := hs
      have hfib : pairMap ⁻¹' (B ×ˢ Set.univ) = pre ⁻¹' B := by ext ω; simp [pairMap]
      have hsq_eq : (fun ω ↦ ((pre ⁻¹' A).indicator (fun ω' : ℕ → E ↦ Lset.indicator 1 (ω' j) *
          (F (ω' (j + 1)) - m (ω' j))) ω) ^ 2) = fun ω ↦ (Ψ (pairMap ω)) ^ 2 :=
        funext fun ω ↦ by rw [hξ_eq]
      rw [hsq_eq, ← setIntegral_map hB (integrable_map_measure hv_meas.aestronglyMeasurable
          hpre.aemeasurable |>.mpr hv_int).1 hpre.aemeasurable, ← hfib]
      change ∫ w in B, v_fn w ∂(Law.map pre) =
        ∫ ω in pairMap ⁻¹' (B ×ˢ Set.univ), (Ψ (pairMap ω)) ^ 2 ∂Law
      rw [← setIntegral_map (hB.prod .univ) (hΨ_lp_map.integrable_sq).1 hpair.aemeasurable,
        hjoint, Measure.setIntegral_compProd hB .univ hΨ_sq_cp.integrableOn]
      refine setIntegral_congr_fun hB fun w _ ↦ ?_
      rw [Measure.restrict_univ, Kernel.comap_apply]
      by_cases hwA : w ∈ A
      · by_cases hwL : lastEval w ∈ Lset
        · have heq : (fun y ↦ (Ψ (w, y)) ^ 2) = fun y ↦ (F y - m (lastEval w)) ^ 2 :=
            funext fun y ↦ by simp [Ψ, Φ, hwA, hwL]
          rw [heq]; simp [v_fn, hwA, hwL, σ2]
        · simp [Ψ, Φ, v_fn, hwL]
      · simp [Ψ, v_fn, hwA]

/-- **Central Limit Theorem for the Importance Markov Chain (`Finset.range n` indexing)**: under
`π ≪ π₀`, `κ > 0`, `ϱ =ᵐ[π₀] imcWeight π π₀ κ`, `IsUnbiasedRepKernel R₀ ϱ`, `Q.Invariant π₀`,
`Q.HasUniversalSLLN π₀`, and `HasImcPoissonHypothesis Q R₀ π π₀ h H`, for any initial probability
measure `ξ` on `X`, the normalized extended-chain partial sums
`(√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h (ω i).1 - ∫ y, h y ∂π)` under
`markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀)` converge in distribution to
`gaussianReal 0 (imcAsympVar π π₀ R₀ κ h H).toNNReal`. -/
theorem tendstoInDistribution_imc_range {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q] (hQ : Q.Invariant π₀) (hlln : Q.HasUniversalSLLN π₀)
    {h H : X → ℝ} (hpoiss : HasImcPoissonHypothesis Q R₀ π π₀ h H)
    (ξ : Measure X) [IsProbabilityMeasure ξ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (imcAsympVar π π₀ R₀ κ h H).toNNReal) P') :
    let _ : IsMarkovKernel (imcKernel Q R₀) :=
      isMarkovKernel_imcKernel_of_hasUniversalSLLN habs hκ hϱ hunb hlln
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → X × ℕ) ↦
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h (ω i).1 - ∫ y, h y ∂π))
      atTop Z (fun _ ↦ markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀)) P' := by
  intro
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  let ζ : Measure (X × ℕ) := ξ.prod (Measure.dirac 0)
  let Qbar := imcInstAugKernel Q R₀
  let πbar := imcInstAugMeasure π₀ R₀
  let Law := markovChainLaw ζ Qbar
  have hπbar : Qbar.Invariant πbar := invariant_imcInstAugKernel R₀ hQ
  have hlln_bar : Qbar.HasUniversalSLLN πbar := hasUniversalSLLN_imcInstAugKernel R₀ hQ hlln
  let h₀ := imcCenteredObs π h
  have hh₀ : Measurable h₀ := measurable_imcCenteredObs π hpoiss.1
  let f : X × ℕ → ℝ := fun p ↦ (p.2 : ℝ) * h₀ p.1
  let fabs : X × ℕ → ℝ := fun p ↦ (p.2 : ℝ) * |h₀ p.1|
  have hm_n : Measurable fun n : ℕ ↦ (n : ℝ) := measurable_of_countable _
  have hf_m : Measurable f := (hm_n.comp measurable_snd).mul (hh₀.comp measurable_fst)
  have hfabs_m : Measurable fabs := (hm_n.comp measurable_snd).mul (hh₀.norm.comp measurable_fst)
  let F := imcPoissonLift π π₀ κ h H
  have hF_m : Measurable F := measurable_imcPoissonLift π π₀ κ hpoiss.1 hpoiss.2.2.1
  have hF_lp : MemLp F 2 πbar := memLp_two_imcPoissonLift hϱ hunb hpoiss
  obtain ⟨hf_lp, hfabs_lp, _, _, _⟩ := memLp_two_snd_mul_and_weight hϱ hunb hpoiss
  have hpoiss_F := (ae_imcPoissonLift_sub_integral_eq hQ hϱ hunb hpoiss).mono fun _ hp ↦ hp.2
  let mF : X × ℕ → ℝ := fun p ↦ ∫ q, F q ∂(Qbar p)
  have hmF_m : Measurable mF := hF_m.stronglyMeasurable.integral_kernel.measurable
  let σ2F : X × ℕ → ℝ := fun p ↦ ∫ q, (F q - mF p) ^ 2 ∂(Qbar p)
  have hσ2F_m : Measurable σ2F := by
    have hsm := (((hF_m.comp measurable_snd).sub
      (hmF_m.comp measurable_fst)).pow_const 2).stronglyMeasurable
    exact hsm.integral_kernel_prod_right'.measurable
  let Lset : Set (X × ℕ) := {p | MemLp F 2 (Qbar p)}
  have hL_m : MeasurableSet Lset := by
    have hL_eq : Lset = {p | Integrable (fun q ↦ ‖F q‖ ^ 2) (Qbar p)} := by
      ext p; simp [Lset, memLp_two_iff_integrable_sq_norm hF_m.aestronglyMeasurable]
    exact hL_eq ▸
      ProbabilityTheory.measurableSet_integrable (hF_m.norm.pow_const 2).stronglyMeasurable
  have hLc_null : πbar Lsetᶜ = 0 := ae_iff.mp (hπbar.ae_memLp_two_kernel hF_lp)
  let d : ℕ → (ℕ → X × ℕ) → ℝ := fun j ω ↦ Lset.indicator 1 (ω j) * (F (ω (j + 1)) - mF (ω j))
  let v_step : ℕ → (ℕ → X × ℕ) → ℝ := fun j ω ↦ Lset.indicator σ2F (ω j)
  have hdv : IsLocallySqIntegrableMartingaleDiff d v_step Filtration.piLE Law :=
    isLocallySqIntegrableMartingaleDiff_markovChainLaw Qbar ζ hF_m
  let vbar : ℝ := ∫ p, σ2F p ∂πbar
  have hvbar_eq : vbar = κ ^ 2 * imcInstAsympVar π π₀ h H + imcRepVarFunctional π₀ R₀ h₀ :=
    integral_condVar_imcPoissonLift hQ hϱ hunb hpoiss
  have hvbar_nn : 0 ≤ vbar := Qbar.integral_condVar_nonneg πbar F
  let W_lim : ℝ → ℝ := id
  let PW : Measure ℝ := gaussianReal 0 vbar.toNNReal
  have hW_law : HasLaw W_lim (gaussianReal 0 vbar.toNNReal) PW := HasLaw.id
  have hclt_full := hlln_bar.tendstoInDistribution_martingale_Icc hπbar hF_m hF_lp ζ hW_law
  have hd_meas (j : ℕ) : Measurable (d j) :=
    ((measurable_const.indicator hL_m).comp (measurable_pi_apply j)).mul
      ((hF_m.comp (measurable_pi_apply (j + 1))).sub (hmF_m.comp (measurable_pi_apply j)))
  have hMZ : TendstoInDistribution (fun (m : ℕ) ω ↦ (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, d j ω)
      atTop W_lim (fun _ ↦ Law) PW := by
    have hdiff_ae : ∀ᵐ ω ∂Law, Tendsto (fun m : ℕ ↦
        (√(m : ℝ))⁻¹ * (∑ j ∈ Finset.range m, d j ω) -
          (√(m : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 m, (F (ω i) - mF (ω (i - 1)))) atTop (𝓝 0) := by
      filter_upwards [hlln_bar.ae_eventually_notMem_of_measure_eq_zero hπbar hL_m.compl hLc_null ζ]
        with ω hωL
      obtain ⟨K, hK⟩ := eventually_atTop.mp hωL
      let C_ω : ℝ := ∑ j ∈ Finset.range K, (d j ω - (F (ω (j + 1)) - mF (ω j)))
      have hC_lim : Tendsto (fun m : ℕ ↦ (√(m : ℝ))⁻¹ * C_ω) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const C_ω
      refine hC_lim.congr' ((eventually_ge_atTop K).mono fun m hm ↦ ?_)
      dsimp only [mF]
      rw [sum_Icc_sub_eq_sum_range Qbar F m ω, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; symm
      conv_lhs => rw [show m = K + (m - K) by omega]
      rw [Finset.sum_range_add]
      have htail : ∑ r ∈ Finset.range (m - K),
          (d (K + r) ω - (F (ω (K + r + 1)) - mF (ω (K + r)))) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          have hjL : ω (K + r) ∈ Lset := not_not.mp (hK (K + r) (Nat.le_add_right K r))
          simp [d, hjL]
      rw [htail, add_zero]
    have hdiff_prob := tendstoInMeasure_of_tendsto_ae
      (fun m ↦ (((Finset.measurable_sum _ fun j _ ↦ hd_meas j).const_mul _).sub
        ((Finset.measurable_sum _ fun i _ ↦ (hF_m.comp (measurable_pi_apply i)).sub
          (hmF_m.comp (measurable_pi_apply (i - 1)))).const_mul _)).aestronglyMeasurable) hdiff_ae
    exact tendstoInDistribution_of_tendstoInMeasure_sub _ W_lim hclt_full hdiff_prob
      fun m ↦ ((Finset.measurable_sum _ fun j _ ↦ hd_meas j).const_mul _).aemeasurable
  have hv_int : Integrable (Lset.indicator σ2F) πbar :=
    (hπbar.integrable_condVar hF_m hF_lp).congr
      ((hπbar.ae_memLp_two_kernel hF_lp).mono fun p hp ↦ (indicator_of_mem hp σ2F).symm)
  have hv_mean : ∫ p, Lset.indicator σ2F p ∂πbar = vbar :=
    integral_congr_ae ((hπbar.ae_memLp_two_kernel hF_lp).mono fun p hp ↦ indicator_of_mem hp σ2F)
  have hv_prob : TendstoInMeasure Law
      (fun (m : ℕ) ω ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, v_step j ω) atTop (fun _ ↦ vbar) :=
    tendstoInMeasure_of_tendsto_ae
      (fun m ↦ ((Finset.measurable_sum _ fun j _ ↦ (hσ2F_m.indicator hL_m).comp
        (measurable_pi_apply j)).const_mul _).aestronglyMeasurable)
      (hv_mean ▸ hlln_bar.ae_tendsto_cesaro ζ (hσ2F_m.indicator hL_m) hv_int)
  have hτ_aem (n : ℕ) : AEMeasurable (fun ω ↦ imcLastBlockIndex ω n) Law :=
    (measurable_imcLastBlockIndex n).aemeasurable
  have hτ_prob : TendstoInMeasure Law
      (fun n ω ↦ (imcLastBlockIndex ω n : ℝ) / (n : ℝ)) atTop (fun _ ↦ κ⁻¹) :=
    tendstoInMeasure_imcLastBlockIndex_div habs hκ hϱ hunb hQ hlln ζ
  have hM_stop := tendstoInDistribution_inv_sqrt_mul_stopped_martingaleDiff
    hdv hMZ hv_prob (inv_pos.mpr hκ) hτ_aem hτ_prob
  have hc_pos : 0 < √κ := Real.sqrt_pos.mpr hκ
  let M_scaled : ℕ → (ℕ → X × ℕ) → ℝ := fun n ω ↦
    (√((n : ℝ) * κ⁻¹))⁻¹ * ∑ j ∈ Finset.range (imcLastBlockIndex ω n), d j ω
  let S_rep : ℕ → (ℕ → X × ℕ) → ℝ := fun n ω ↦
    (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, h₀ (imcReplicatePath ω i).1
  have hS_meas (n : ℕ) : Measurable (S_rep n) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      hh₀.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_imcReplicatePath)))
  let Rem : ℕ → (ℕ → X × ℕ) → ℝ := fun n ω ↦ √κ * S_rep n ω - M_scaled n ω
  have hRem_aem (n : ℕ) : AEMeasurable (Rem n) Law :=
    ((hS_meas n).const_mul _).aemeasurable.sub (hM_stop.forall_aemeasurable n)
  have hRem_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ Law.real {ω | ε ≤ |Rem n ω|}) atTop (𝓝 0) := by
    let Np : Set (X × ℕ) := {p | F p - mF p ≠ f p}
    have hNp_m : MeasurableSet Np := (measurableSet_eq_fun (hF_m.sub hmF_m) hf_m).compl
    have hNp_0 : πbar Np = 0 := ae_iff.mp hpoiss_F
    let Bad : Set (X × ℕ) := Lsetᶜ ∪ Np
    have hBad_m : MeasurableSet Bad := hL_m.compl.union hNp_m
    have hBad_0 : πbar Bad = 0 := measure_union_null hLc_null hNp_0
    have hτ1_aem (n : ℕ) : AEMeasurable (fun ω ↦ imcLastBlockIndex ω n + 1) Law :=
      ((measurable_imcLastBlockIndex n).add_const 1).aemeasurable
    have hτ1_prob : TendstoInMeasure Law
        (fun n ω ↦ ((imcLastBlockIndex ω n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (fun _ ↦ κ⁻¹) := by
      rw [tendstoInMeasure_iff_norm]; intro ε hε
      have hhalf := (tendstoInMeasure_iff_norm.mp hτ_prob) (ε / 2) (half_pos hε)
      have h10 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) < ε / 2 :=
        tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
        (Eventually.of_forall fun _ ↦ bot_le) (h10.mono fun n hn ↦ measure_mono fun ω hω ↦ ?_)
      simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      have hsplit : ((imcLastBlockIndex ω n + 1 : ℕ) : ℝ) / (n : ℝ) - κ⁻¹ =
          ((imcLastBlockIndex ω n : ℝ) / (n : ℝ) - κ⁻¹) + 1 / (n : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]; ring
      rw [hsplit] at hω
      have habs := abs_add_le ((imcLastBlockIndex ω n : ℝ) / (n : ℝ) - κ⁻¹) (1 / (n : ℝ))
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))] at habs
      linarith
    have hmF_kn_0 := tendstoInMeasure_eval_randomIndex_div_sqrt_imcInstAugKernel
      hQ hlln (ζ := ζ) hκ hmF_m (hπbar.memLp_two_integral_kernel hF_m hF_lp) hτ_aem hτ_prob
    have hfabs_kn1_0 := tendstoInMeasure_eval_randomIndex_div_sqrt_imcInstAugKernel
      hQ hlln (ζ := ζ) hκ hfabs_m hfabs_lp hτ1_aem hτ1_prob
    have hae_fin : ∀ᵐ ω ∂Law, (∃ K : ℕ, ∀ j ≥ K, ω j ∉ Bad) ∧
        (∀ n : ℕ, ∃ m : ℕ, n < imcCumRep ω m) ∧
        Tendsto (fun n : ℕ ↦ imcLastBlockIndex ω n) atTop atTop := by
      filter_upwards [hlln_bar.ae_eventually_notMem_of_measure_eq_zero hπbar hBad_m hBad_0 ζ,
        ae_tendsto_imcLastBlockIndex_div habs hκ hϱ hunb hQ hlln ζ] with ω hωB hωS
      exact ⟨eventually_atTop.mp hωB,
        fun n ↦ (hωS.1.eventually (eventually_gt_atTop n)).exists, hωS.2.1⟩
    let E_ae : ℕ → (ℕ → X × ℕ) → ℝ := fun n ω ↦
      |Rem n ω| - √κ * (|mF (ω (imcLastBlockIndex ω n))| / √(n : ℝ) +
        fabs (ω (imcLastBlockIndex ω n + 1)) / √(n : ℝ))
    have hE_aem (n : ℕ) : AEMeasurable (E_ae n) Law :=
      hRem_aem n |>.norm |>.sub <| ((((aemeasurable_eval_randomIndex
        (fun m ↦ (hmF_m.norm.comp (measurable_pi_apply m)).aemeasurable)
          (hτ_aem n)).div_const _).add
        ((aemeasurable_eval_randomIndex
          (fun m ↦ (hfabs_m.comp (measurable_pi_apply m)).aemeasurable)
            (hτ1_aem n)).div_const _)).const_mul _)
    have hE_pos_lim : ∀ᵐ ω ∂Law, Tendsto (fun n ↦ max (E_ae n ω) 0) atTop (𝓝 0) := by
      filter_upwards [hae_fin] with ω ⟨⟨K, hK⟩, hex, hk_top⟩
      let C₁ : ℝ := |mF (ω 0)| +
        ∑ j ∈ Finset.Icc 1 K, |f (ω j) - (F (ω j) - mF (ω j))| +
        ∑ j ∈ Finset.range K, |(F (ω (j + 1)) - mF (ω j)) - d j ω|
      have hC_zero : Tendsto (fun n : ℕ ↦ √κ * ((√(n : ℝ))⁻¹ * C₁)) atTop (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const C₁).const_mul √κ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_zero
        (Eventually.of_forall fun _ ↦ le_max_right _ _) ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ),
        hk_top.eventually (eventually_ge_atTop K)] with n hn1 hknK
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      refine max_le ?_ (by positivity)
      let k := imcLastBlockIndex ω n
      have hkK : K ≤ k := hknK
      have hrep_sum := sum_range_imcReplicatePath_eq (hex n) h₀
      have hrem_blk : |(n - imcCumRep ω k : ℕ) * h₀ (ω (k + 1)).1| ≤ fabs (ω (k + 1)) := by
        have hle1 : n - imcCumRep ω k ≤ (ω (k + 1)).2 := by
          have hlt := lt_imcCumRep_imcLastBlockIndex_succ (hex n)
          change n < imcCumRep ω (k + 1) at hlt
          rw [imcCumRep_succ] at hlt; omega
        rw [abs_mul, Nat.abs_cast]; dsimp only [fabs]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle1) (abs_nonneg _)
      have hscale_M : M_scaled n ω = √κ * ((√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range k, d j ω) := by
        dsimp only [M_scaled]
        rw [Real.sqrt_mul hn_pos.le, Real.sqrt_inv, mul_inv_rev, inv_inv, mul_assoc]
      have htele : ∑ j ∈ Finset.Icc 1 k, (F (ω j) - mF (ω j)) -
          ∑ j ∈ Finset.range k, (F (ω (j + 1)) - mF (ω j)) =
            (if k = 0 then 0 else mF (ω 0) - mF (ω k)) := by
        clear hE_aem hRem_aem
        induction k with
        | zero => simp
        | succ m ih =>
          have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp), Finset.sum_range_succ]
          rcases m with _ | m
          · simp
          · simp at ih ⊢; linarith
      have htele_abs : |if k = 0 then (0 : ℝ) else mF (ω 0) - mF (ω k)| ≤
          |mF (ω 0)| + |mF (ω k)| := by
        by_cases hk0 : k = 0
        · rw [ite_eq_left hk0, abs_zero]; positivity
        · rw [ite_eq_right hk0]; exact abs_sub _ _
      have hIcc_err : |(∑ j ∈ Finset.Icc 1 k, f (ω j)) -
          ∑ j ∈ Finset.Icc 1 k, (F (ω j) - mF (ω j))| ≤
            ∑ j ∈ Finset.Icc 1 K, |f (ω j) - (F (ω j) - mF (ω j))| := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hkK) fun j hj hjK ↦ ?_).symm
        simp only [Finset.mem_Icc] at hj hjK
        have hj_gt : K < j := by omega
        have hj_not_Np : ω j ∉ Np := fun hnp ↦ hK j hj_gt.le (Or.inr hnp)
        have heq_f : F (ω j) - mF (ω j) = f (ω j) := not_ne_iff.mp hj_not_Np
        simp [heq_f]
      have hrange_err : |(∑ j ∈ Finset.range k, (F (ω (j + 1)) - mF (ω j))) -
          ∑ j ∈ Finset.range k, d j ω| ≤
            ∑ j ∈ Finset.range K, |(F (ω (j + 1)) - mF (ω j)) - d j ω| := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine (Finset.sum_subset (Finset.range_mono hkK) fun j hj hjK ↦ ?_).symm
        have hj_ge : K ≤ j := not_lt.mp (fun hlt ↦ hjK (Finset.mem_range.mpr hlt))
        have hjL : ω j ∈ Lset := not_not.mp fun hnl ↦ hK j hj_ge (Or.inl hnl)
        simp [d, hjL]
      have hcore_bound : |(∑ i ∈ Finset.range n, h₀ (imcReplicatePath ω i).1) -
          ∑ j ∈ Finset.range k, d j ω| ≤
            C₁ + |mF (ω k)| + fabs (ω (k + 1)) := by
        rw [hrep_sum]
        change |((∑ j ∈ Finset.Icc 1 k, f (ω j)) +
            ((n - imcCumRep ω k : ℕ) : ℝ) * h₀ (ω (k + 1)).1) -
              ∑ j ∈ Finset.range k, d j ω| ≤ _
        have hsplit : ((∑ j ∈ Finset.Icc 1 k, f (ω j)) +
            ((n - imcCumRep ω k : ℕ) : ℝ) * h₀ (ω (k + 1)).1) -
              ∑ j ∈ Finset.range k, d j ω =
            ((∑ j ∈ Finset.Icc 1 k, f (ω j)) - ∑ j ∈ Finset.Icc 1 k, (F (ω j) - mF (ω j))) +
              (if k = 0 then 0 else mF (ω 0) - mF (ω k)) +
              ((∑ j ∈ Finset.range k, (F (ω (j + 1)) - mF (ω j))) -
                ∑ j ∈ Finset.range k, d j ω) +
              ((n - imcCumRep ω k : ℕ) : ℝ) * h₀ (ω (k + 1)).1 := by linarith [htele]
        rw [hsplit]
        have habs1 := abs_add_le
          (((∑ j ∈ Finset.Icc 1 k, f (ω j)) - ∑ j ∈ Finset.Icc 1 k, (F (ω j) - mF (ω j))) +
            (if k = 0 then 0 else mF (ω 0) - mF (ω k)) +
            ((∑ j ∈ Finset.range k, (F (ω (j + 1)) - mF (ω j))) -
              ∑ j ∈ Finset.range k, d j ω))
          (((n - imcCumRep ω k : ℕ) : ℝ) * h₀ (ω (k + 1)).1)
        have habs2 := abs_add_le
          (((∑ j ∈ Finset.Icc 1 k, f (ω j)) - ∑ j ∈ Finset.Icc 1 k, (F (ω j) - mF (ω j))) +
            (if k = 0 then 0 else mF (ω 0) - mF (ω k)))
          ((∑ j ∈ Finset.range k, (F (ω (j + 1)) - mF (ω j))) -
            ∑ j ∈ Finset.range k, d j ω)
        have habs3 := abs_add_le
          ((∑ j ∈ Finset.Icc 1 k, f (ω j)) - ∑ j ∈ Finset.Icc 1 k, (F (ω j) - mF (ω j)))
          (if k = 0 then 0 else mF (ω 0) - mF (ω k))
        dsimp only [C₁]; linarith
      have hRem_le : |Rem n ω| ≤ √κ * ((√(n : ℝ))⁻¹ * C₁) +
          √κ * (|mF (ω k)| / √(n : ℝ) + fabs (ω (k + 1)) / √(n : ℝ)) := by
        dsimp only [Rem, S_rep]
        rw [hscale_M, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hc_pos,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos))]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcore_bound
          (inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ)))) hc_pos.le
        linarith [show √κ * ((√(n : ℝ))⁻¹ * (C₁ + |mF (ω k)| + fabs (ω (k + 1)))) =
          √κ * ((√(n : ℝ))⁻¹ * C₁) +
            √κ * (|mF (ω k)| / √(n : ℝ) + fabs (ω (k + 1)) / √(n : ℝ)) by
              simp only [div_eq_inv_mul]; ring]
      dsimp only [E_ae]; linarith
    have hE_prob := tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((hE_aem n).max aemeasurable_const).aestronglyMeasurable) hE_pos_lim
    intro ε hε
    have hreal1 := (tendstoInMeasure_iff_measureReal_norm.mp hE_prob) (ε / 3) (by positivity)
    have hreal2 := (tendstoInMeasure_iff_measureReal_norm.mp hmF_kn_0)
      (ε / (3 * √κ)) (by positivity)
    have hreal3 := (tendstoInMeasure_iff_measureReal_norm.mp hfabs_kn1_0)
      (ε / (3 * √κ)) (by positivity)
    have hsum3 : Tendsto (fun n ↦
        Law.real {ω | ε / 3 ≤ ‖max (E_ae n ω) 0 - 0‖} +
          (Law.real {ω | ε / (3 * √κ) ≤ ‖mF (ω (imcLastBlockIndex ω n)) / √(n : ℝ) - 0‖} +
            Law.real {ω | ε / (3 * √κ) ≤ ‖fabs (ω (imcLastBlockIndex ω n + 1)) / √(n : ℝ) - 0‖}))
        atTop (𝓝 0) := by simpa using hreal1.add (hreal2.add hreal3)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum3
    have hsub3 : {ω : ℕ → X × ℕ | ε ≤ |Rem n ω|} ⊆
        {ω | ε / 3 ≤ ‖max (E_ae n ω) 0 - 0‖} ∪
          ({ω | ε / (3 * √κ) ≤ ‖mF (ω (imcLastBlockIndex ω n)) / √(n : ℝ) - 0‖} ∪
            {ω | ε / (3 * √κ) ≤ ‖fabs (ω (imcLastBlockIndex ω n + 1)) / √(n : ℝ) - 0‖}) := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω
      simp only [mem_union, mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      by_contra hnot; push Not at hnot
      obtain ⟨h1, h2, h3⟩ := hnot
      have hmax_nn : 0 ≤ max (E_ae n ω) 0 := le_max_right _ _
      rw [abs_of_nonneg hmax_nn] at h1
      have h4 : |fabs (ω (imcLastBlockIndex ω n + 1))| = fabs (ω (imcLastBlockIndex ω n + 1)) :=
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      rw [h4] at h3
      have hm2 : √κ * (|mF (ω (imcLastBlockIndex ω n))| / √(n : ℝ)) < ε / 3 := by
        rw [div_mul_eq_div_div] at h2; exact (lt_div_iff₀' hc_pos).mp h2
      have hm3 : √κ * (fabs (ω (imcLastBlockIndex ω n + 1)) / √(n : ℝ)) < ε / 3 := by
        rw [div_mul_eq_div_div] at h3; exact (lt_div_iff₀' hc_pos).mp h3
      have hle_E : E_ae n ω ≤ max (E_ae n ω) 0 := le_max_left _ _
      have htot : √κ * (|mF (ω (imcLastBlockIndex ω n))| / √(n : ℝ) +
          fabs (ω (imcLastBlockIndex ω n + 1)) / √(n : ℝ)) < 2 * (ε / 3) := by linarith
      dsimp only [E_ae] at hle_E; linarith
    exact (measureReal_mono hsub3).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))
  have hD_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun (_ : ℕ) ↦ Law.real {ω : ℕ → X × ℕ | ε ≤ |√κ - √κ|}) atTop (𝓝 0) :=
    fun ε hε ↦ by simp [not_le_of_gt hε]
  have hv_div : vbar.toNNReal / NNReal.mk (√κ ^ 2) (sq_nonneg √κ) =
      (imcAsympVar π π₀ R₀ κ h H).toNNReal := by
    ext; rw [NNReal.coe_div, NNReal.coe_mk, Real.coe_toNNReal vbar hvbar_nn, Real.sq_sqrt hκ.le,
      hvbar_eq, Real.coe_toNNReal _ (imcAsympVar_nonneg hQ R₀ hκ.le hpoiss.2.2.1 hpoiss.2.2.2.1
        (ae_of_all _ hpoiss.2.2.2.2.2.1)), imcAsympVar_def]
    dsimp only [h₀]; field_simp [hκ.ne']
  have hS_clt : TendstoInDistribution S_rep atTop Z (fun _ ↦ Law) P' := by
    have hdiv := TendstoInDistribution.add_div_gaussianReal_of_tendstoInMeasure hM_stop hW_law
      hc_pos.ne' hRem_aem hRem_prob (fun _ ↦ aemeasurable_const) hD_prob (hv_div.symm ▸ hZ)
    refine TendstoInDistribution.congr ?_ EventuallyEq.rfl hdiv
    intro n; refine ae_of_all _ fun ω ↦ ?_
    dsimp only; rw [show M_scaled n ω + Rem n ω = √κ * S_rep n ω by dsimp [Rem]; ring,
      mul_div_cancel_left₀ _ hc_pos.ne']
  have hmap_law := map_imcReplicatePath_markovChainLaw (ξ := ξ) (μ := Measure.dirac 0) Q R₀
  let S_ext : ℕ → (ℕ → X × ℕ) → ℝ := fun n ω ↦
    (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h (ω i).1 - ∫ y, h y ∂π)
  have hSext_meas (n : ℕ) : Measurable (S_ext n) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hpoiss.1.sub measurable_const).comp (measurable_fst.comp (measurable_pi_apply i)))
  refine ⟨fun n ↦ (hSext_meas n).aemeasurable, hZ.aemeasurable, ?_⟩
  refine hS_clt.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change Law.map (S_rep n) =
    (markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀)).map (S_ext n)
  rw [← hmap_law, Measure.map_map (hSext_meas n) measurable_imcReplicatePath]
  rfl

/-- **Central Limit Theorem for the Importance Markov Chain (`Finset.Icc 1 n` indexing)**:
1-indexed counterpart of `tendstoInDistribution_imc_range` (matching `∑_{k=1}^n` in the paper). -/
theorem tendstoInDistribution_imc_Icc {π π₀ : Measure X} [IsProbabilityMeasure π]
    [IsProbabilityMeasure π₀] (habs : π ≪ π₀) {κ : ℝ} (hκ : 0 < κ) {ϱ : X → ℝ}
    (hϱ : ϱ =ᵐ[π₀] imcWeight π π₀ κ) {R₀ : Kernel X ℕ} (hunb : IsUnbiasedRepKernel R₀ ϱ)
    {Q : Kernel X X} [IsMarkovKernel Q] (hQ : Q.Invariant π₀) (hlln : Q.HasUniversalSLLN π₀)
    {h H : X → ℝ} (hpoiss : HasImcPoissonHypothesis Q R₀ π π₀ h H)
    (ξ : Measure X) [IsProbabilityMeasure ξ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (imcAsympVar π π₀ R₀ κ h H).toNNReal) P') :
    let _ : IsMarkovKernel (imcKernel Q R₀) :=
      isMarkovKernel_imcKernel_of_hasUniversalSLLN habs hκ hϱ hunb hlln
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → X × ℕ) ↦
        (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (h (ω i).1 - ∫ y, h y ∂π))
      atTop Z (fun _ ↦ markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀)) P' := by
  intro
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  let ζ : Measure (X × ℕ) := ξ.prod (Measure.dirac 0)
  let Qbar := imcInstAugKernel Q R₀
  let Law := markovChainLaw ζ Qbar
  let LawP := markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀)
  have hrange := tendstoInDistribution_imc_range habs hκ hϱ hunb hQ hlln hpoiss ξ hZ
  have hmap_law := map_imcReplicatePath_markovChainLaw (ξ := ξ) (μ := Measure.dirac 0) Q R₀
  let h₀ := imcCenteredObs π h
  have hh₀ : Measurable h₀ := measurable_imcCenteredObs π hpoiss.1
  let g_n : ℕ → (ℕ → X × ℕ) → ℝ := fun n ω ↦ (√(n : ℝ))⁻¹ * (h₀ (ω n).1 - h₀ (ω 0).1)
  have hgn_m (n : ℕ) : Measurable (g_n n) :=
    measurable_const.mul ((hh₀.comp (measurable_fst.comp (measurable_pi_apply n))).sub
      (hh₀.comp (measurable_fst.comp (measurable_pi_apply 0))))
  have hgn_prob : TendstoInMeasure LawP g_n atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
    let g_pull : ℕ → (ℕ → X × ℕ) → ℝ := fun n ω ↦ g_n n (imcReplicatePath ω)
    have hpull_eq (n : ℕ) : LawP.real {ω | ε ≤ ‖g_n n ω - 0‖} =
        Law.real {ω | ε ≤ ‖g_pull n ω - 0‖} := by
      simp only [measureReal_def]
      congr 1
      change (markovChainLaw (imcCltInitMeasure ξ Q R₀) (imcKernel Q R₀)) _ =
        (markovChainLaw (ξ.prod (Measure.dirac 0)) (imcInstAugKernel Q R₀)) _
      rw [← hmap_law]
      exact Measure.map_apply measurable_imcReplicatePath
        (measurableSet_le measurable_const ((hgn_m n).sub measurable_const).norm)
    refine Tendsto.congr (fun n ↦ (hpull_eq n).symm) ?_
    let fabs1 : X × ℕ → ℝ := fun p ↦ (p.2 : ℝ) * |h₀ p.1|
    have hfabs1_m : Measurable fabs1 :=
      ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp measurable_snd).mul
        (hh₀.norm.comp measurable_fst)
    obtain ⟨_, hfabs_lp, _, _, _⟩ := memLp_two_snd_mul_and_weight hϱ hunb hpoiss
    have hτ1_aem (n : ℕ) : AEMeasurable (fun ω ↦ imcLastBlockIndex ω n + 1) Law :=
      ((measurable_imcLastBlockIndex n).add_const 1).aemeasurable
    have hτ_prob := tendstoInMeasure_imcLastBlockIndex_div habs hκ hϱ hunb hQ hlln ζ
    have hτ1_prob : TendstoInMeasure Law
        (fun n ω ↦ ((imcLastBlockIndex ω n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (fun _ ↦ κ⁻¹) := by
      rw [tendstoInMeasure_iff_norm]; intro δ hδ
      have hhalf := (tendstoInMeasure_iff_norm.mp hτ_prob) (δ / 2) (half_pos hδ)
      have h10 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) < δ / 2 :=
        tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hδ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
        (Eventually.of_forall fun _ ↦ bot_le) (h10.mono fun n hn ↦ measure_mono fun ω hω ↦ ?_)
      simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      have hsplit : ((imcLastBlockIndex ω n + 1 : ℕ) : ℝ) / (n : ℝ) - κ⁻¹ =
          ((imcLastBlockIndex ω n : ℝ) / (n : ℝ) - κ⁻¹) + 1 / (n : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]; ring
      rw [hsplit] at hω
      have habs := abs_add_le ((imcLastBlockIndex ω n : ℝ) / (n : ℝ) - κ⁻¹) (1 / (n : ℝ))
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))] at habs
      linarith
    have hf1_0 := tendstoInMeasure_eval_randomIndex_div_sqrt_imcInstAugKernel
      hQ hlln (ζ := ζ) hκ hfabs1_m hfabs_lp hτ1_aem hτ1_prob
    have h0_prob : TendstoInMeasure Law
        (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * |h₀ (imcReplicatePath ω 0).1|) atTop 0 :=
      tendstoInMeasure_of_tendsto_ae
        (fun n ↦ (measurable_const.mul (hh₀.norm.comp (measurable_fst.comp
          ((measurable_pi_apply 0).comp measurable_imcReplicatePath)))).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          simpa using (tendsto_inv_atTop_zero.comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const
            |h₀ (imcReplicatePath ω 0).1|)
    have hr1 := (tendstoInMeasure_iff_measureReal_norm.mp hf1_0) (ε / 2) (half_pos hε)
    have hr2 := (tendstoInMeasure_iff_measureReal_norm.mp h0_prob) (ε / 2) (half_pos hε)
    have hsum_r : Tendsto (fun n ↦
        Law.real {ω | ε / 2 ≤ ‖fabs1 (ω (imcLastBlockIndex ω n + 1)) / √(n : ℝ) - 0‖} +
          Law.real {ω | ε / 2 ≤ ‖(√(n : ℝ))⁻¹ * |h₀ (imcReplicatePath ω 0).1| - 0‖})
        atTop (𝓝 0) := by simpa using hr1.add hr2
    have hae_le : ∀ᶠ n in atTop, ∀ᵐ ω ∂Law, ‖g_pull n ω - 0‖ ≤
        fabs1 (ω (imcLastBlockIndex ω n + 1)) / √(n : ℝ) +
          (√(n : ℝ))⁻¹ * |h₀ (imcReplicatePath ω 0).1| := by
      refine (eventually_ge_atTop (1 : ℕ)).mono fun n _ ↦ ?_
      filter_upwards [ae_tendsto_imcLastBlockIndex_div habs hκ hϱ hunb hQ hlln ζ] with ω hω
      have hex : ∃ m : ℕ, n < imcCumRep ω m :=
        (hω.1.eventually (eventually_gt_atTop n)).exists
      let k := imcLastBlockIndex ω n
      have hrep_n : (imcReplicatePath ω n).1 = (ω (k + 1)).1 := by
        rw [imcReplicatePath_eq_of_find (lt_imcCumRep_imcLastBlockIndex_succ hex)
          fun m hm ↦ (monotone_imcCumRep ω (Nat.lt_succ_iff.mp hm)).trans
            (imcCumRep_imcLastBlockIndex_le ω n)]
      have hk1_pos : 1 ≤ (ω (k + 1)).2 := by
        have hlt := lt_imcCumRep_imcLastBlockIndex_succ hex
        have hle := imcCumRep_imcLastBlockIndex_le ω n
        change n < imcCumRep ω (k + 1) at hlt
        change imcCumRep ω k ≤ n at hle
        rw [imcCumRep_succ] at hlt; omega
      have hle_fabs : |h₀ (imcReplicatePath ω n).1| ≤ fabs1 (ω (k + 1)) := by
        rw [hrep_n]; dsimp only [fabs1]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hk1_pos) (abs_nonneg (h₀ (ω (k + 1)).1))
      dsimp only [g_pull, g_n]
      rw [sub_zero, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_inv_mul]
      have := mul_le_mul_of_nonneg_left
        ((abs_sub (h₀ (imcReplicatePath ω n).1) (h₀ (imcReplicatePath ω 0).1)).trans
          (add_le_add hle_fabs le_rfl)) (inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ)))
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_r
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hae_le.mono fun n hn ↦ ?_)
    have hsub_ae : ({ω | ε ≤ ‖g_pull n ω - 0‖} : Set (ℕ → X × ℕ)) ≤ᵐ[Law]
        ({ω | ε / 2 ≤ ‖fabs1 (ω (imcLastBlockIndex ω n + 1)) / √(n : ℝ) - 0‖} ∪
          {ω | ε / 2 ≤ ‖(√(n : ℝ))⁻¹ * |h₀ (imcReplicatePath ω 0).1| - 0‖}) :=
      hn.mono fun ω hle hge ↦ by
        simp only [mem_union, mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hle hge ⊢
        by_contra hnot; push Not at hnot
        have h1 := le_abs_self (fabs1 (ω (imcLastBlockIndex ω n + 1)) / √(n : ℝ))
        have h2 := le_abs_self ((√(n : ℝ))⁻¹ * |h₀ (imcReplicatePath ω 0).1|)
        linarith
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
      (measureReal_union_le _ _)
  have hY_meas (n : ℕ) : Measurable (fun ω : ℕ → X × ℕ ↦
      (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 n, (h (ω i).1 - ∫ y, h y ∂π)) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hpoiss.1.sub measurable_const).comp (measurable_fst.comp (measurable_pi_apply i)))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z hrange ?_
    fun n ↦ (hY_meas n).aemeasurable
  refine hgn_prob.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦ ae_of_all _ fun ω ↦ ?_)
    EventuallyEq.rfl
  dsimp only [Pi.sub_apply, g_n, h₀]
  rw [imcCenteredObs_apply, imcCenteredObs_apply]
  have hsum_diff : (∑ i ∈ Finset.Icc 1 n, (h (ω i).1 - ∫ y, h y ∂π)) -
      (∑ i ∈ Finset.range n, (h (ω i).1 - ∫ y, h y ∂π)) =
      (h (ω n).1 - ∫ y, h y ∂π) - (h (ω 0).1 - ∫ y, h y ∂π) := by
    clear hY_meas hgn_prob
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 := Finset.sum_range_succ (fun i ↦ h (ω i).1 - ∫ y, h y ∂π) (m + 1)
    rw [h1, Finset.sum_insert (by simp)] at h2; linarith
  rw [← hsum_diff, mul_sub]

end LiftedPoissonAndImcCLT

end Papers.arxiv_2207_08271
