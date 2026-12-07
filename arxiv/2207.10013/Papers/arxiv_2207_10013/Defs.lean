module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Tallman, Mike West, "On Entropic
   Tilting and Predictive Conditioning", arXiv:2207.10013 (v2),
   https://arxiv.org/abs/2207.10013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.Probability.Moments.Tilted

/-!
# Entropic Tilting: Core Definitions, KL Divergence, Bayes' Factors, and Importance Sampling

This module establishes the foundational definitions and Section 1 identities of Tallman and West,
*On Entropic Tilting and Predictive Conditioning* (`arXiv:2207.10013v2`), on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Main declarations

- `scoreTiltedMeasure`: exponentially tilted measure $p.\mathrm{tilted}(\langle \tau, s(\cdot)
  \rangle)$ (`ET.tex` §1.2, eq. `eq:fETpdf`).
- `tiltedIntegrableExpSet`: natural parameter domain $\{\tau \mid \int \exp\langle \tau, s(y)
  \rangle \, dp(y) < \infty\}$.
- `scoreCumulant`, `tiltedNormalizingConst`: cumulant generating function $c(\tau) = \log \int
  \exp\langle \tau, s(y)\rangle \, dp(y) = -\log k_\tau$ (`eq:fETEXPF`).
- `scoreMean`: expected score vector $E_{f_\tau}[s(y)]$.
- `klDiv_scoreTiltedMeasure`, `toReal_klDiv_scoreTiltedMeasure`: Kullback–Leibler divergence
  $\mathrm{KL}_{p \mid f_\tau} = \langle \tau, s \rangle - c(\tau)$ (`eq:KLpfs`).
- `tiltedIntegrableExpSet_eq_univ_of_bounded`, `tiltedIntegrableExpSet_cauchyMeasure`:
  universal existence for bounded scores and Cauchy non-existence (`ET.tex` §1.2).
- `llr_scoreTiltedMeasure`, `integral_llr_scoreTiltedMeasure`, `posteriorProb5050`: log Bayes'
  factor representation and 50:50 prior posterior probability calibration (`ET.tex` §1.4).
- `etMomentEq`, `etMomentEq_eq_zero_iff`: estimating equation $\phi(\tau) = 0$ (`eq:ETtau`, §1.5).
- `tiltedISWeights`, `one_le_effectiveSampleSize_tiltedISWeights`,
  `effectiveSampleSize_tiltedISWeights_le_card`: Monte Carlo importance sampling weights and
  effective sample size bounds (`ET.tex` §1.6).

## Source correspondence

- `ET.tex` §1.1–§1.6 (lines 58–136).

## Formalization notes

- Section 1.3 (`ET.tex:106`) writes $\kappa(\mathbf{0}) = 0$ for the baseline KL minimum
  $\kappa(\mathbf{s}_{\mathbf{0}}) = 0$; `scoreMean_zero` and `klDiv_scoreTiltedMeasure_zero`
  prove the exact identity at $\mathbf{s}_{\mathbf{0}} = E_p[s(y)]$.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2207_10013

section CoreDefs

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- Exponentially tilted measure $f_\tau$ with baseline $p$, score vector $s$, and tilting
parameter $\tau$: $f_\tau(dy) \propto p(dy) \exp\langle \tau, s(y)\rangle$ (`eq:fETpdf`). -/
noncomputable def scoreTiltedMeasure (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) : Measure Ω :=
  p.tilted (fun y ↦ ⟪τ, score y⟫_ℝ)

/-- Definitional expansion of `scoreTiltedMeasure`. -/
lemma scoreTiltedMeasure_def (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) :
    scoreTiltedMeasure p score τ = p.tilted (fun y ↦ ⟪τ, score y⟫_ℝ) := by
  rfl

/-- Natural parameter domain of tilting parameters $\tau$ for which
$\exp\langle \tau, s(y) \rangle$ is $p$-integrable. -/
def tiltedIntegrableExpSet (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι) :=
  {τ | Integrable (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ) p}

/-- Membership characterization for `tiltedIntegrableExpSet`. -/
@[simp]
lemma mem_tiltedIntegrableExpSet_iff (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) :
    τ ∈ tiltedIntegrableExpSet p score ↔ Integrable (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ) p := by
  rfl

/-- Cumulant generating function $c(\tau) = \log \int \exp\langle \tau, s(y) \rangle \, dp(y)$
(`eq:fETEXPF`). -/
noncomputable def scoreCumulant (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p)

/-- Definitional expansion of `scoreCumulant`. -/
lemma scoreCumulant_def (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) :
    scoreCumulant p score τ = Real.log (∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p) := by
  rfl

/-- Normalizing constant $k_\tau = \left(\int \exp\langle \tau, s(y) \rangle \, dp(y)\right)^{-1}$
in `eq:fETpdf`. -/
noncomputable def tiltedNormalizingConst (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) : ℝ :=
  (∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p)⁻¹

/-- Definitional expansion of `tiltedNormalizingConst`. -/
lemma tiltedNormalizingConst_def (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) :
    tiltedNormalizingConst p score τ = (∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p)⁻¹ := by
  rfl

/-- Expected score vector $E_{f_\tau}[s(y)]$ under the exponentially tilted measure. -/
noncomputable def scoreMean (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∫ y, score y ∂(scoreTiltedMeasure p score τ)

/-- Definitional expansion of `scoreMean`. -/
lemma scoreMean_def (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) :
    scoreMean p score τ = ∫ y, score y ∂(scoreTiltedMeasure p score τ) := by
  rfl

/-- Entropic tilting estimating function
$\phi(\tau) = \int \exp\langle \tau, s(y) \rangle (s(y) - s) \, dp(y)$ (`eq:ETtau`). -/
noncomputable def etMomentEq (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (s τ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∫ y, Real.exp ⟪τ, score y⟫_ℝ • (score y - s) ∂p

/-- Definitional expansion of `etMomentEq`. -/
lemma etMomentEq_def (p : Measure Ω) (score : Ω → EuclideanSpace ℝ ι)
    (s τ : EuclideanSpace ℝ ι) :
    etMomentEq p score s τ = ∫ y, Real.exp ⟪τ, score y⟫_ℝ • (score y - s) ∂p := by
  rfl

end CoreDefs

section BasicTiltingProperties

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
variable {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}

/-- Zero belongs to `tiltedIntegrableExpSet p score` for every finite measure $p$. -/
lemma zero_mem_tiltedIntegrableExpSet [IsFiniteMeasure p] :
    (0 : EuclideanSpace ℝ ι) ∈ tiltedIntegrableExpSet p score := by
  simp

/-- Tilting by $\tau = 0$ leaves a probability measure unchanged. -/
@[simp]
lemma scoreTiltedMeasure_zero [IsProbabilityMeasure p] :
    scoreTiltedMeasure p score 0 = p := by
  simp [scoreTiltedMeasure_def]

/-- For a probability measure $p$, $c(0) = 0$. -/
@[simp]
lemma scoreCumulant_zero [IsProbabilityMeasure p] :
    scoreCumulant p score 0 = 0 := by
  simp [scoreCumulant_def]

/-- For a probability measure $p$, $k_0 = 1$. -/
@[simp]
lemma tiltedNormalizingConst_zero [IsProbabilityMeasure p] :
    tiltedNormalizingConst p score 0 = 1 := by
  simp [tiltedNormalizingConst_def]

/-- At $\tau = 0$, the tilted expected score equals the baseline expected score
$s_0 = E_p[s(y)]$. -/
lemma scoreMean_zero [IsProbabilityMeasure p] :
    scoreMean p score 0 = ∫ y, score y ∂p := by
  rw [scoreMean_def, scoreTiltedMeasure_zero]

/-- Relation between the cumulant function and normalizing constant: $c(\tau) = -\log k_\tau$. -/
theorem scoreCumulant_eq_neg_log_tiltedNormalizingConst :
    scoreCumulant p score τ = -Real.log (tiltedNormalizingConst p score τ) := by
  rw [scoreCumulant_def, tiltedNormalizingConst_def, Real.log_inv, neg_neg]

/-- Exponentiating $c(\tau)$ recovers $\int \exp\langle \tau, s(y) \rangle \, dp(y)$ whenever
$p \ne 0$ and $\tau \in \mathrm{tiltedIntegrableExpSet}(p, s)$. -/
theorem exp_scoreCumulant [NeZero p] (hτ : τ ∈ tiltedIntegrableExpSet p score) :
    Real.exp (scoreCumulant p score τ) = ∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p :=
  Real.exp_log (integral_exp_pos ((mem_tiltedIntegrableExpSet_iff p score τ).1 hτ))

/-- Relation $k_\tau = \exp(-c(\tau))$ whenever $p \ne 0$ and $\tau$ is in the domain. -/
theorem tiltedNormalizingConst_eq_exp_neg_scoreCumulant [NeZero p]
    (hτ : τ ∈ tiltedIntegrableExpSet p score) :
    tiltedNormalizingConst p score τ = Real.exp (-scoreCumulant p score τ) := by
  rw [tiltedNormalizingConst_def, Real.exp_neg, exp_scoreCumulant hτ]

/-- For $p \ne 0$ and $\tau \in \mathrm{tiltedIntegrableExpSet}(p, s)$, `scoreTiltedMeasure` is
a probability measure. -/
theorem isProbabilityMeasure_scoreTiltedMeasure [NeZero p]
    (hτ : τ ∈ tiltedIntegrableExpSet p score) :
    IsProbabilityMeasure (scoreTiltedMeasure p score τ) := by
  rw [scoreTiltedMeasure_def]
  exact isProbabilityMeasure_tilted ((mem_tiltedIntegrableExpSet_iff p score τ).1 hτ)

/-- The tilted measure and baseline are mutually absolutely continuous whenever
$\tau \in \mathrm{tiltedIntegrableExpSet}(p, s)$. -/
theorem scoreTiltedMeasure_ac_and_symm (hτ : τ ∈ tiltedIntegrableExpSet p score) :
    scoreTiltedMeasure p score τ ≪ p ∧ p ≪ scoreTiltedMeasure p score τ := by
  rw [scoreTiltedMeasure_def]
  exact ⟨tilted_absolutelyContinuous p _,
    absolutelyContinuous_tilted ((mem_tiltedIntegrableExpSet_iff p score τ).1 hτ)⟩

/-- Exponential family density representation (`eq:fETEXPF`): the Radon–Nikodym derivative of
$f_\tau$ with respect to $p$ is $\exp(\langle \tau, s(y) \rangle - c(\tau))$ almost surely. -/
theorem rnDeriv_scoreTiltedMeasure [NeZero p] [SigmaFinite p]
    (hτ : τ ∈ tiltedIntegrableExpSet p score) :
    (scoreTiltedMeasure p score τ).rnDeriv p =ᵐ[p]
      fun y ↦ ENNReal.ofReal (Real.exp (⟪τ, score y⟫_ℝ - scoreCumulant p score τ)) := by
  have hτ' : Integrable (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p score τ).1 hτ
  have hmeas : AEMeasurable (fun y ↦ ⟪τ, score y⟫_ℝ) p := by
    simpa [Real.log_exp] using hτ'.1.aemeasurable.log
  filter_upwards [rnDeriv_tilted_left_self (μ := p) hmeas] with y hy
  rw [scoreTiltedMeasure_def, hy, Real.exp_sub, exp_scoreCumulant hτ]

/-- Pushforward relation connecting `scoreTiltedMeasure` on $\Omega$ to `mvTilt` on
$\mathbb{R}^d$. -/
theorem map_score_scoreTiltedMeasure [IsFiniteMeasure p] {d : ℕ}
    {score' : Ω → EuclideanSpace ℝ (Fin d)} {τ' : EuclideanSpace ℝ (Fin d)}
    (hmeas : AEMeasurable score' p) :
    (scoreTiltedMeasure p score' τ').map score' = mvTilt (p.map score') τ' := by
  have hmk := hmeas.measurable_mk
  have hae : score' =ᵐ[p] hmeas.mk score' := hmeas.ae_eq_mk
  have htilt : scoreTiltedMeasure p score' τ' = scoreTiltedMeasure p (hmeas.mk score') τ' := by
    rw [scoreTiltedMeasure_def, scoreTiltedMeasure_def]
    exact tilted_congr (hae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hmap_tilted : (scoreTiltedMeasure p (hmeas.mk score') τ').map score' =
      (scoreTiltedMeasure p (hmeas.mk score') τ').map (hmeas.mk score') :=
    Measure.map_congr ((tilted_absolutelyContinuous p _).ae_le hae)
  rw [htilt, hmap_tilted, Measure.map_congr hae, scoreTiltedMeasure_def, mvTilt_def]
  ext s hs
  rw [Measure.map_apply hmk hs, tilted_apply, tilted_apply,
    setLIntegral_map hs (by fun_prop) hmk]
  congr 1 with y
  have hinner : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp ⟪τ', x⟫_ℝ) :=
    ((innerSL ℝ τ').continuous.measurable.exp)
  rw [integral_map hmk.aemeasurable hinner.aestronglyMeasurable]

/-- If the score vector is bounded, then every $\tau \in \mathbb{R}^\iota$ belongs to
`tiltedIntegrableExpSet p score` (`ET.tex` §1.2). -/
theorem tiltedIntegrableExpSet_eq_univ_of_bounded [IsFiniteMeasure p] {M : ℝ}
    (hmeas : AEMeasurable score p) (hbdd : ∀ᵐ y ∂p, ‖score y‖ ≤ M) :
    tiltedIntegrableExpSet p score = Set.univ := by
  ext τ
  simp only [mem_tiltedIntegrableExpSet_iff, Set.mem_univ, iff_true]
  refine Integrable.of_mem_Icc (0 : ℝ) (Real.exp (‖τ‖ * M)) ?_ ?_
  · have hcomp : (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ) =
        (fun x ↦ Real.exp (innerSL ℝ τ x)) ∘ score := rfl
    rw [hcomp]
    exact ((innerSL ℝ τ).continuous.measurable.exp).comp_aemeasurable hmeas
  · filter_upwards [hbdd] with y hy
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩
    exact (le_abs_self _).trans ((abs_real_inner_le_norm τ (score y)).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg τ)))

/-- Non-existence witness for unbounded scores (`ET.tex` §1.2): for a Cauchy baseline
`cauchyMeasure x₀ γ` ($\gamma > 0$) and identity score, only $\tau = 0$ makes
$\exp\langle \tau, s(y) \rangle$ integrable, so no nontrivial tilting exists. -/
theorem tiltedIntegrableExpSet_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    tiltedIntegrableExpSet (cauchyMeasure x₀ γ)
      (fun x : ℝ ↦ (euclideanFinOneEquiv x : EuclideanSpace ℝ (Fin 1))) = {0} := by
  ext τ
  rw [mem_tiltedIntegrableExpSet_iff, Set.mem_singleton_iff]
  have hinner : ∀ x : ℝ, ⟪τ, euclideanFinOneEquiv x⟫_ℝ = τ 0 * x := fun x ↦ by
    rw [← euclideanFinOneEquiv.apply_symm_apply τ,
      LinearIsometryEquiv.inner_map_map, euclideanFinOneEquiv_symm_apply]
    simp [mul_comm]
  simp_rw [hinner]
  rw [TauCeti.Probability.integrable_exp_mul_id_cauchyMeasure_iff x₀ γ (τ 0),
    or_iff_right hγ]
  constructor
  · intro h0
    ext i
    rw [Fin.fin_one_eq_zero i, h0]
    rfl
  · intro hτ
    simp [hτ]

end BasicTiltingProperties

section KLAndBayesFactor

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
variable {p : Measure Ω} {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}

/-- Log Bayes' factor (log-likelihood ratio) in favour of $f_\tau$ over $p$ equals
$\langle \tau, s(y) \rangle - c(\tau)$ (`ET.tex` §1.4). -/
theorem llr_scoreTiltedMeasure [IsFiniteMeasure p]
    (hτ : τ ∈ tiltedIntegrableExpSet p score) :
    llr (scoreTiltedMeasure p score τ) p =ᵐ[p]
      fun y ↦ ⟪τ, score y⟫_ℝ - scoreCumulant p score τ := by
  have hτ' : Integrable (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p score τ).1 hτ
  have hmeas : AEMeasurable (fun y ↦ ⟪τ, score y⟫_ℝ) p := by
    simpa [Real.log_exp] using hτ'.1.aemeasurable.log
  filter_upwards [llr_tilted_left (Measure.AbsolutelyContinuous.rfl (μ := p)) hτ' hmeas,
    llr_self p] with y hy hself
  rw [scoreTiltedMeasure_def, hy, hself, Pi.zero_apply, add_zero, scoreCumulant_def]

/-- The log Bayes' factor identity also holds $f_\tau$-almost surely. -/
theorem llr_scoreTiltedMeasure_ae_tilted [IsFiniteMeasure p]
    (hτ : τ ∈ tiltedIntegrableExpSet p score) :
    llr (scoreTiltedMeasure p score τ) p =ᵐ[scoreTiltedMeasure p score τ]
      fun y ↦ ⟪τ, score y⟫_ℝ - scoreCumulant p score τ :=
  (scoreTiltedMeasure_ac_and_symm hτ).1.ae_le (llr_scoreTiltedMeasure hτ)

/-- Expected log Bayes' factor under $f_\tau$ (`ET.tex` §1.4). -/
theorem integral_llr_scoreTiltedMeasure [IsProbabilityMeasure p]
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint : Integrable score (scoreTiltedMeasure p score τ)) :
    ∫ y, llr (scoreTiltedMeasure p score τ) p y ∂(scoreTiltedMeasure p score τ) =
      ⟪τ, scoreMean p score τ⟫_ℝ - scoreCumulant p score τ := by
  have : IsProbabilityMeasure (scoreTiltedMeasure p score τ) :=
    isProbabilityMeasure_scoreTiltedMeasure hτ
  have hinner : Integrable (fun y ↦ ⟪τ, score y⟫_ℝ) (scoreTiltedMeasure p score τ) :=
    (innerSL ℝ τ).integrable_comp hint
  rw [integral_congr_ae (llr_scoreTiltedMeasure_ae_tilted hτ),
    integral_sub hinner (integrable_const _), integral_const, probReal_univ, one_smul]
  have hcomp : ∫ y, ⟪τ, score y⟫_ℝ ∂(scoreTiltedMeasure p score τ) =
      ⟪τ, scoreMean p score τ⟫_ℝ := by
    simpa [scoreMean_def] using (innerSL ℝ τ).integral_comp_comm hint
  rw [hcomp]

/-- Minimized KL divergence (`eq:KLpfs`):
$\mathrm{KL}_{p \mid f_\tau} = \langle \tau, E_{f_\tau}[s(y)] \rangle - c(\tau)$ (`ℝ` form). -/
theorem toReal_klDiv_scoreTiltedMeasure [IsProbabilityMeasure p]
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint : Integrable score (scoreTiltedMeasure p score τ)) :
    (klDiv (scoreTiltedMeasure p score τ) p).toReal =
      ⟪τ, scoreMean p score τ⟫_ℝ - scoreCumulant p score τ := by
  have : IsProbabilityMeasure (scoreTiltedMeasure p score τ) :=
    isProbabilityMeasure_scoreTiltedMeasure hτ
  have hinner : Integrable (fun y ↦ ⟪τ, score y⟫_ℝ) (scoreTiltedMeasure p score τ) :=
    (innerSL ℝ τ).integrable_comp hint
  have hllr_int : Integrable (llr (scoreTiltedMeasure p score τ) p)
      (scoreTiltedMeasure p score τ) :=
    (integrable_congr (llr_scoreTiltedMeasure_ae_tilted hτ)).2
      (hinner.sub (integrable_const _))
  rw [toReal_klDiv (scoreTiltedMeasure_ac_and_symm hτ).1 hllr_int,
    probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_llr_scoreTiltedMeasure hτ hint]

/-- Minimized KL divergence (`eq:KLpfs`, `ℝ≥0∞` form). -/
theorem klDiv_scoreTiltedMeasure [IsProbabilityMeasure p]
    (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hint : Integrable score (scoreTiltedMeasure p score τ)) :
    klDiv (scoreTiltedMeasure p score τ) p =
      ENNReal.ofReal (⟪τ, scoreMean p score τ⟫_ℝ - scoreCumulant p score τ) := by
  have : IsProbabilityMeasure (scoreTiltedMeasure p score τ) :=
    isProbabilityMeasure_scoreTiltedMeasure hτ
  have hinner : Integrable (fun y ↦ ⟪τ, score y⟫_ℝ) (scoreTiltedMeasure p score τ) :=
    (innerSL ℝ τ).integrable_comp hint
  have hllr_int : Integrable (llr (scoreTiltedMeasure p score τ) p)
      (scoreTiltedMeasure p score τ) :=
    (integrable_congr (llr_scoreTiltedMeasure_ae_tilted hτ)).2
      (hinner.sub (integrable_const _))
  rw [klDiv_of_ac_of_integrable (scoreTiltedMeasure_ac_and_symm hτ).1 hllr_int,
    probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_llr_scoreTiltedMeasure hτ hint]

/-- At the baseline $\tau = 0$ (target $s_0 = E_p[s(y)]$), the KL divergence vanishes. -/
theorem klDiv_scoreTiltedMeasure_zero [IsProbabilityMeasure p] :
    klDiv (scoreTiltedMeasure p score 0) p = 0 := by
  simp [klDiv_self]

/-- Posterior probability of $f$ given observed log Bayes' factor `logBF` under a 50:50 prior
(`ET.tex` §1.4): $\exp(\log\mathrm{BF}) / (1 + \exp(\log\mathrm{BF}))$. -/
noncomputable def posteriorProb5050 (logBF : ℝ) : ℝ :=
  Real.exp logBF / (1 + Real.exp logBF)

/-- Definitional expansion of `posteriorProb5050`. -/
lemma posteriorProb5050_def (logBF : ℝ) :
    posteriorProb5050 logBF = Real.exp logBF / (1 + Real.exp logBF) := by
  rfl

/-- Logistic representation `posteriorProb5050 logBF = (1 + exp (-logBF))⁻¹`. -/
theorem posteriorProb5050_eq_inv_one_add_exp_neg (logBF : ℝ) :
    posteriorProb5050 logBF = (1 + Real.exp (-logBF))⁻¹ := by
  rw [posteriorProb5050_def, Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp logBF := Real.exp_pos logBF
  field_simp [hpos.ne']
  ring

/-- The 50:50 prior posterior probability lies strictly in $(0, 1)$. -/
theorem posteriorProb5050_mem_Ioo (logBF : ℝ) :
    posteriorProb5050 logBF ∈ Set.Ioo 0 1 := by
  rw [posteriorProb5050_def]
  have he : 0 < Real.exp logBF := Real.exp_pos logBF
  exact ⟨div_pos he (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩

/-- Posterior probability exceeds $1/2$ if and only if the log Bayes' factor is positive. -/
theorem posteriorProb5050_gt_half_iff (logBF : ℝ) :
    (1 / 2 : ℝ) < posteriorProb5050 logBF ↔ 0 < logBF := by
  rw [posteriorProb5050_def, lt_div_iff₀ (by positivity)]
  constructor <;> intro h
  · exact Real.one_lt_exp_iff.1 (by linarith)
  · linarith [Real.one_lt_exp_iff.2 h]

end KLAndBayesFactor

section EstimatingEq

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- Equivalence between the ET estimating equation $\phi(\tau) = 0$ (`eq:ETtau`) and the moment
constraint $E_{f_\tau}[s(y)] = s$ (`ET.tex` §1.5). -/
theorem etMomentEq_eq_zero_iff {p : Measure Ω} [NeZero p] {score : Ω → EuclideanSpace ℝ ι}
    {s τ : EuclideanSpace ℝ ι} (hτ : τ ∈ tiltedIntegrableExpSet p score)
    (hscore : Integrable (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ • score y) p) :
    etMomentEq p score s τ = 0 ↔ scoreMean p score τ = s := by
  have hτ' : Integrable (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p score τ).1 hτ
  have hZ : 0 < ∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p := integral_exp_pos hτ'
  have hs : Integrable (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ • s) p := hτ'.smul_const s
  have hsub : (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ • (score y - s)) =
      (fun y ↦ Real.exp ⟪τ, score y⟫_ℝ • score y - Real.exp ⟪τ, score y⟫_ℝ • s) := by
    ext y; simp [smul_sub]
  rw [etMomentEq_def, hsub, integral_sub hscore hs, sub_eq_zero,
    scoreMean_def, scoreTiltedMeasure_def, integral_tilted]
  have hdiv : ∫ y, (Real.exp ⟪τ, score y⟫_ℝ / ∫ z, Real.exp ⟪τ, score z⟫_ℝ ∂p) • score y ∂p =
      (∫ z, Real.exp ⟪τ, score z⟫_ℝ ∂p)⁻¹ • ∫ y, Real.exp ⟪τ, score y⟫_ℝ • score y ∂p := by
    rw [← integral_smul]
    congr 1 with y
    rw [div_eq_inv_mul, mul_smul]
  rw [hdiv, integral_smul_const, inv_smul_eq_iff₀ hZ.ne']

end EstimatingEq

section ImportanceSampling

variable {Ω : Type*} {ι : Type*} [Fintype ι]

/-- Normalized importance sampling weights $w_i \propto \exp\langle \tau, s(y_i) \rangle$ on a
Monte Carlo sample $\{y_1, \dots, y_I\}$ (`ET.tex` §1.6). -/
noncomputable def tiltedISWeights {I : ℕ} (score : Ω → EuclideanSpace ℝ ι)
    (samples : Fin I → Ω) (τ : EuclideanSpace ℝ ι) : Fin I → ℝ :=
  normalizeWeights (fun i ↦ Real.exp ⟪τ, score (samples i)⟫_ℝ)

/-- Definitional expansion of `tiltedISWeights`. -/
lemma tiltedISWeights_def {I : ℕ} (score : Ω → EuclideanSpace ℝ ι)
    (samples : Fin I → Ω) (τ : EuclideanSpace ℝ ι) :
    tiltedISWeights score samples τ =
      normalizeWeights (fun i ↦ Real.exp ⟪τ, score (samples i)⟫_ℝ) := by
  rfl

/-- Evaluation of `tiltedISWeights` at sample index `i`. -/
@[simp]
lemma tiltedISWeights_apply {I : ℕ} (score : Ω → EuclideanSpace ℝ ι)
    (samples : Fin I → Ω) (τ : EuclideanSpace ℝ ι) (i : Fin I) :
    tiltedISWeights score samples τ i =
      Real.exp ⟪τ, score (samples i)⟫_ℝ /
        ∑ l : Fin I, Real.exp ⟪τ, score (samples l)⟫_ℝ := by
  rw [tiltedISWeights_def, normalizeWeights_apply]

/-- Every importance sampling weight is strictly positive. -/
theorem tiltedISWeights_pos {I : ℕ} (score : Ω → EuclideanSpace ℝ ι)
    (samples : Fin I → Ω) (τ : EuclideanSpace ℝ ι) (i : Fin I) :
    0 < tiltedISWeights score samples τ i := by
  rw [tiltedISWeights_def]
  exact normalizeWeights_pos (fun _ ↦ Real.exp_pos _) i

/-- Importance sampling weights sum to $1$ whenever the sample size $I$ is positive. -/
theorem sum_tiltedISWeights_eq_one {I : ℕ} [NeZero I] (score : Ω → EuclideanSpace ℝ ι)
    (samples : Fin I → Ω) (τ : EuclideanSpace ℝ ι) :
    ∑ i : Fin I, tiltedISWeights score samples τ i = 1 := by
  rw [tiltedISWeights_def]
  exact sum_normalizeWeights_eq_one
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Lower bound on the effective sample size: $1 \le \mathrm{ESS}$ (`ET.tex` §1.6). -/
theorem one_le_effectiveSampleSize_tiltedISWeights {I : ℕ} [NeZero I]
    (score : Ω → EuclideanSpace ℝ ι) (samples : Fin I → Ω) (τ : EuclideanSpace ℝ ι) :
    1 ≤ effectiveSampleSize (tiltedISWeights score samples τ) := by
  rw [tiltedISWeights_def]
  exact one_le_effectiveSampleSize_normalizeWeights (κ := Fin I)
    (fun _ ↦ (Real.exp_pos _).le) ⟨0, Real.exp_pos _⟩

/-- Upper bound on the effective sample size: $\mathrm{ESS} \le I$ (`ET.tex` §1.6). -/
theorem effectiveSampleSize_tiltedISWeights_le_card {I : ℕ} [NeZero I]
    (score : Ω → EuclideanSpace ℝ ι) (samples : Fin I → Ω) (τ : EuclideanSpace ℝ ι) :
    effectiveSampleSize (tiltedISWeights score samples τ) ≤ (I : ℝ) := by
  rw [tiltedISWeights_def]
  simpa using effectiveSampleSize_normalizeWeights_le_card (κ := Fin I)
    (fun _ ↦ (Real.exp_pos _).le) ⟨0, Real.exp_pos _⟩

/-- Effective sample size attains $I$ when $\tau = 0$ (all importance weights are equal to
$1/I$). -/
theorem effectiveSampleSize_tiltedISWeights_zero {I : ℕ} [NeZero I]
    (score : Ω → EuclideanSpace ℝ ι) (samples : Fin I → Ω) :
    effectiveSampleSize (tiltedISWeights score samples 0) = (I : ℝ) := by
  rw [effectiveSampleSize_apply]
  have hI : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne I)
  have hsum : ∑ i : Fin I, tiltedISWeights score samples 0 i ^ 2 = (I : ℝ)⁻¹ := by
    simp [tiltedISWeights_apply]
    field_simp [hI]
  rw [hsum, inv_inv]

end ImportanceSampling

end Papers.arxiv_2207_10013
