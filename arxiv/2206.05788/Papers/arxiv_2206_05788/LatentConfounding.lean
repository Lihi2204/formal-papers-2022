module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audrey Renson, Michael Hudgens, Alexander
   Keil, Paul Zivich, Allison Aiello, "Identifying and estimating effects of sustained
   interventions under parallel trends assumptions", arXiv:2206.05788 (v1),
   https://arxiv.org/abs/2206.05788, DOI: https://doi.org/10.1111/biom.13862. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05788.Defs
public import Papers.arxiv_2206_05788.Identification
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Parallel Trends Under Time-Invariant Unmeasured Confounding

Formalization of Appendix B and the Section 5.1 linear
unmeasured confounding model of Renson et al. (`arXiv:2206.05788v1`), showing that conditional
parallel trends (`SatisfiesParallelTrends`) follows from additive equi-confounding, latent
ignorability, and conditional independence between measured time-varying covariates and the
unmeasured baseline confounder $U_0$.

## Main declarations

- `Papers.arxiv_2206_05788.SatisfiesAdditiveEquiConfounding`: Additive equi-confounding
  assumption (, Assumption 7).
- `Papers.arxiv_2206_05788.satisfiesAdditiveEquiConfounding_of_additive_u0`: Time-invariant
  additive unmeasured confounding $\theta U_0$ cancels in $Y_t(\overline{a}^*) -
  Y_{t-1}(\overline{a}^*)$ to yield additive equi-confounding.
- `Papers.arxiv_2206_05788.SatisfiesLatentIgnorability`: Latent sequential ignorability given
  $(\overline{W}_k, U_0)$ (, Assumption 8).
- `Papers.arxiv_2206_05788.SatisfiesCovariateIndepUnmeasured`: Conditional independence
  $W_s \perp\!\!\!\perp U_0 \mid \overline{W}_{s-1}, \overline{A}_{s-1} = \overline{a}_{s-1}^*$
  (, Assumption 9).
- `Papers.arxiv_2206_05788.condExp_diff_succ_ae_eq_of_latentIgnorability` and
  `Papers.arxiv_2206_05788.condExp_sup_u0_ae_eq_of_covIndep`: Conditional expectation
  invariance lemmas derived from `ProbabilityTheory.CondIndepFun`.
- `satisfiesParallelTrends_of_latentConfounding`: Lemma 3, deriving `SatisfiesParallelTrends`
  via two-sided backward
  induction.
- `Papers.arxiv_2206_05788.satisfiesParallelTrends_of_linear_unmeasured_confounding` and
  `Papers.arxiv_2206_05788.ptGFormulaParam_eq_causalMean_of_linear_unmeasured_confounding`:
  Section 5.1 linear unmeasured confounding corollaries.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.05788v1`):
-  (Appendix B, Assumption 7): `SatisfiesAdditiveEquiConfounding`.
-  (Appendix B, Assumption 8): `SatisfiesLatentIgnorability`.
-  (Appendix B, Assumption 9): `SatisfiesCovariateIndepUnmeasured`.
-  (Appendix B, Lemma 3): `satisfiesParallelTrends_of_latentConfounding`.
-  (Section 5.1 & Appendix B):
  `satisfiesParallelTrends_of_linear_unmeasured_confounding`.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace Papers.arxiv_2206_05788

public section

section LatentConfoundingAssumptions

variable {Ω 𝒲 𝒜 𝒰 : Type*}

/-- **Additive equi-confounding** (Appendix B, Assumption 7, ): for every
$t \in \{1, \dots, \tau\}$, conditional on $\overline{W}_t$ and $\overline{A}_t = \overline{a}_t^*$,
the conditional expectation of the potential outcome increment $Y_t(\overline{a}^*) -
Y_{t-1}(\overline{a}^*)$ is invariant to further conditioning on the unmeasured baseline
confounder $U_0$. -/
@[expose] def SatisfiesAdditiveEquiConfounding [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒰] (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (U₀ : Ω → 𝒰) (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ τ →
    (P[|staticRegimeEvent A a t])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω |
      histSigma W t ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
      =ᵐ[P[|staticRegimeEvent A a t]]
    (P[|staticRegimeEvent A a t])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W t]

/-- Definitional equation for `SatisfiesAdditiveEquiConfounding`. -/
theorem satisfiesAdditiveEquiConfounding_def [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒰] (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (U₀ : Ω → 𝒰) (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesAdditiveEquiConfounding P W A a U₀ Y_pot τ =
      (∀ t, 1 ≤ t → t ≤ τ →
        (P[|staticRegimeEvent A a t])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω |
          histSigma W t ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
          =ᵐ[P[|staticRegimeEvent A a t]]
        (P[|staticRegimeEvent A a t])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W t]) := rfl

/-- Characterization of `SatisfiesAdditiveEquiConfounding`. -/
@[simp] theorem satisfiesAdditiveEquiConfounding_iff [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒰] (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (U₀ : Ω → 𝒰) (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesAdditiveEquiConfounding P W A a U₀ Y_pot τ ↔
      ∀ t, 1 ≤ t → t ≤ τ →
        (P[|staticRegimeEvent A a t])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω |
          histSigma W t ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
          =ᵐ[P[|staticRegimeEvent A a t]]
        (P[|staticRegimeEvent A a t])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω |
          histSigma W t] := Iff.rfl

/-- Extract the conditional expectation invariance from `SatisfiesAdditiveEquiConfounding`. -/
theorem SatisfiesAdditiveEquiConfounding.ae_eq [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒰] {P : Measure Ω} {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜}
    {a : ℕ → 𝒜} {U₀ : Ω → 𝒰} {Y_pot : ℕ → Ω → ℝ} {τ t : ℕ}
    (haec : SatisfiesAdditiveEquiConfounding P W A a U₀ Y_pot τ) (ht1 : 1 ≤ t) (ht2 : t ≤ τ) :
    (P[|staticRegimeEvent A a t])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω |
      histSigma W t ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
      =ᵐ[P[|staticRegimeEvent A a t]]
    (P[|staticRegimeEvent A a t])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W t] :=
  haec t ht1 ht2

/-- If $Y_t(\overline{a}^*)(\omega) = f_t(\omega) + \theta U_0(\omega)$ with time-invariant
$\theta \in \mathbb{R}$ and $f_t - f_{t-1}$ satisfies additive equi-confounding, then the
time-invariant $\theta U_0$ term cancels in $Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*)$ and
`SatisfiesAdditiveEquiConfounding` holds for $Y(\overline{a}^*)$. -/
theorem satisfiesAdditiveEquiConfounding_of_additive_u0 [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    {P : Measure Ω} {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    {U₀ : Ω → ℝ} {f Y_pot : ℕ → Ω → ℝ} (θ : ℝ) {τ : ℕ}
    (hY : ∀ s ≤ τ, ∀ ω, Y_pot s ω = f s ω + θ * U₀ ω)
    (hf : SatisfiesAdditiveEquiConfounding P W A a U₀ f τ) :
    SatisfiesAdditiveEquiConfounding P W A a U₀ Y_pot τ := by
  rw [satisfiesAdditiveEquiConfounding_iff]
  intro t ht1 ht2
  have hdiff : (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) = fun ω ↦ f t ω - f (t - 1) ω := by
    ext ω; rw [hY t ht2 ω, hY (t - 1) (le_trans (Nat.sub_le t 1) ht2) ω]; ring
  rw [hdiff]; exact hf.ae_eq ht1 ht2

/-- **Latent ignorability** (Appendix B, Assumption 8, ): for all
$1 \le k \le t \le \tau$, given $(\overline{W}_k, U_0)$ and prior adherence
$\overline{A}_{k-1} = \overline{a}_{k-1}^*$, the pair $(Y_t(\overline{a}^*),
Y_{t-1}(\overline{a}^*))$ is conditionally independent of $A_k$. -/
@[expose] def SatisfiesLatentIgnorability [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒲] [MeasurableSpace 𝒜] [MeasurableSpace 𝒰]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (hW : ∀ s, Measurable (W s))
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (U₀ : Ω → 𝒰) (hU₀ : Measurable U₀)
    (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ τ → ∀ k, 1 ≤ k → k ≤ t →
    CondIndepFun (histSigma W k ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›)
      (sup_le (histSigma_le hW k) hU₀.comap_le)
      (fun ω ↦ (Y_pot t ω, Y_pot (t - 1) ω)) (A k) (μ := P[|staticRegimeEvent A a (k - 1)])

/-- Definitional equation for `SatisfiesLatentIgnorability`. -/
theorem satisfiesLatentIgnorability_def [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒲] [MeasurableSpace 𝒜] [MeasurableSpace 𝒰]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (hW : ∀ s, Measurable (W s))
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (U₀ : Ω → 𝒰) (hU₀ : Measurable U₀)
    (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesLatentIgnorability P W hW A a U₀ hU₀ Y_pot τ =
      (∀ t, 1 ≤ t → t ≤ τ → ∀ k, 1 ≤ k → k ≤ t →
        CondIndepFun (histSigma W k ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›)
          (sup_le (histSigma_le hW k) hU₀.comap_le)
          (fun ω ↦ (Y_pot t ω, Y_pot (t - 1) ω)) (A k)
          (μ := P[|staticRegimeEvent A a (k - 1)])) := rfl

/-- Characterization of `SatisfiesLatentIgnorability`. -/
@[simp] theorem satisfiesLatentIgnorability_iff [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒲] [MeasurableSpace 𝒜] [MeasurableSpace 𝒰]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (hW : ∀ s, Measurable (W s))
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (U₀ : Ω → 𝒰) (hU₀ : Measurable U₀)
    (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesLatentIgnorability P W hW A a U₀ hU₀ Y_pot τ ↔
      ∀ t, 1 ≤ t → t ≤ τ → ∀ k, 1 ≤ k → k ≤ t →
        CondIndepFun (histSigma W k ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›)
          (sup_le (histSigma_le hW k) hU₀.comap_le)
          (fun ω ↦ (Y_pot t ω, Y_pot (t - 1) ω)) (A k)
          (μ := P[|staticRegimeEvent A a (k - 1)]) := Iff.rfl

/-- **Measured covariates conditionally independent of unmeasured baseline confounder**
(Appendix B, Assumption 9, ): for all $1 \le s \le \tau$, given
$\overline{W}_{s-1}$ and $\overline{A}_{s-1} = \overline{a}_{s-1}^*$, the covariate $W_s$ is
conditionally independent of $U_0$. -/
@[expose] def SatisfiesCovariateIndepUnmeasured [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒲] [MeasurableSpace 𝒰]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (hW : ∀ s, Measurable (W s))
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (U₀ : Ω → 𝒰) (τ : ℕ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ τ →
    CondIndepFun (histSigma W (s - 1)) (histSigma_le hW (s - 1))
      (W s) U₀ (μ := P[|staticRegimeEvent A a (s - 1)])

/-- Definitional equation for `SatisfiesCovariateIndepUnmeasured`. -/
theorem satisfiesCovariateIndepUnmeasured_def [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒲] [MeasurableSpace 𝒰]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (hW : ∀ s, Measurable (W s))
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (U₀ : Ω → 𝒰) (τ : ℕ) :
    SatisfiesCovariateIndepUnmeasured P W hW A a U₀ τ =
      (∀ s, 1 ≤ s → s ≤ τ →
        CondIndepFun (histSigma W (s - 1)) (histSigma_le hW (s - 1))
          (W s) U₀ (μ := P[|staticRegimeEvent A a (s - 1)])) := rfl

/-- Characterization of `SatisfiesCovariateIndepUnmeasured`. -/
@[simp] theorem satisfiesCovariateIndepUnmeasured_iff [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒲] [MeasurableSpace 𝒰]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (hW : ∀ s, Measurable (W s))
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (U₀ : Ω → 𝒰) (τ : ℕ) :
    SatisfiesCovariateIndepUnmeasured P W hW A a U₀ τ ↔
      ∀ s, 1 ≤ s → s ≤ τ →
        CondIndepFun (histSigma W (s - 1)) (histSigma_le hW (s - 1))
          (W s) U₀ (μ := P[|staticRegimeEvent A a (s - 1)]) := Iff.rfl

end LatentConfoundingAssumptions

section CondIndepExpectationLemmas

variable {Ω : Type*} {m' m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω]

private theorem setIntegral_indicator_condExp_eq_of_condIndepFun
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (hm' : m' ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g)
    (h_indep : CondIndepFun m' hm' f g (μ := μ))
    {T : Set γ} (hT : MeasurableSet T) {s : Set Ω} (hms : MeasurableSet[m'] s)
    {φ : β → ℝ} (hφ : Measurable φ) (hint : Integrable (φ ∘ f) μ) :
    ∫ ω in s, (g ⁻¹' T).indicator (μ[φ ∘ f | m']) ω ∂μ =
      ∫ ω in s, (g ⁻¹' T).indicator (φ ∘ f) ω ∂μ := by
  have hE : MeasurableSet (g ⁻¹' T) := hg hT
  have hs : MeasurableSet s := hm' s hms
  have hsm : StronglyMeasurable[MeasurableSpace.comap f inferInstance] (φ ∘ f) :=
    (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  rw [← memLp_one_iff_integrable] at hint
  refine MemLp.induction_stronglyMeasurable hf.comap_le ENNReal.one_ne_top
    (fun u : Ω → ℝ ↦
      ∫ ω in s, (g ⁻¹' T).indicator (μ[u | m']) ω ∂μ = ∫ ω in s, (g ⁻¹' T).indicator u ω ∂μ)
    ?_ ?_ ?_ ?_ hint ⟨φ ∘ f, hsm, Filter.EventuallyEq.rfl⟩
  · intro c t hmt _
    rcases hmt with ⟨B, hB, rfl⟩
    have hfB : MeasurableSet (f ⁻¹' B) := hf hB
    have hint_B : Integrable ((f ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_indicator_iff hfB).2 (integrableOn_const (measure_ne_top μ _))
    have hint_E : Integrable ((g ⁻¹' T).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_indicator_iff hE).2 (integrableOn_const (measure_ne_top μ _))
    have hbdd_E : ∀ᵐ ω ∂μ, ‖(g ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 :=
      ae_of_all μ fun ω ↦ by by_cases hω : ω ∈ g ⁻¹' T <;> simp [hω]
    have hbdd_ceB : ∀ᵐ ω ∂μ, ‖(μ⟦f ⁻¹' B | m'⟧) ω‖ ≤ 1 := by
      have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ⟦f ⁻¹' B | m'⟧ :=
        condExp_nonneg (ae_of_all μ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have h1 : (μ⟦f ⁻¹' B | m'⟧) ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
        have hle := condExp_mono (m := m') hint_B (integrable_const (1 : ℝ))
          (ae_of_all μ fun ω ↦ by by_cases hω : ω ∈ f ⁻¹' B <;> simp [hω])
        rwa [condExp_const hm' (1 : ℝ)] at hle
      filter_upwards [h0, h1] with ω hω0 hω1
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by dsimp only [Pi.zero_apply] at hω0; linarith, hω1⟩
    have hce_c :
        μ[(f ⁻¹' B).indicator (fun _ ↦ c) | m'] =ᵐ[μ] fun ω ↦ c * (μ⟦f ⁻¹' B | m'⟧) ω := by
      have hsmul_fn :
          (f ⁻¹' B).indicator (fun _ ↦ c) = c • (f ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : ω ∈ f ⁻¹' B <;> simp [hω]
      rw [hsmul_fn]
      filter_upwards [condExp_smul c ((f ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) m'] with ω hω
      simpa only [Pi.smul_apply, smul_eq_mul] using hω
    have hpull_ind :
        μ[(μ⟦f ⁻¹' B | m'⟧) * (g ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
          (μ⟦f ⁻¹' B | m'⟧) * (μ⟦g ⁻¹' T | m'⟧) :=
      condExp_stronglyMeasurable_mul_of_bound hm' stronglyMeasurable_condExp hint_E 1 hbdd_ceB
    have hind_sets :
        (μ⟦f ⁻¹' B ∩ g ⁻¹' T | m'⟧) =ᵐ[μ] fun ω ↦ (μ⟦f ⁻¹' B | m'⟧) ω * (μ⟦g ⁻¹' T | m'⟧) ω :=
      (condIndepFun_iff_condExp_inter_preimage_eq_mul hf hg).mp h_indep B T hB hT
    have hstep1 :
        ∫ ω in s, (g ⁻¹' T).indicator (μ[(f ⁻¹' B).indicator (fun _ ↦ c) | m']) ω ∂μ =
          c * ∫ ω in s, (g ⁻¹' T).indicator (μ⟦f ⁻¹' B | m'⟧) ω ∂μ := by
      have hae_ind :
          (g ⁻¹' T).indicator (μ[(f ⁻¹' B).indicator (fun _ ↦ c) | m']) =ᵐ[μ]
            fun ω ↦ c * (g ⁻¹' T).indicator (μ⟦f ⁻¹' B | m'⟧) ω := by
        filter_upwards [hce_c] with ω hω
        by_cases hωE : ω ∈ g ⁻¹' T <;> simp [hωE, hω]
      rw [setIntegral_congr_ae hs (hae_ind.mono fun _ hx _ ↦ hx), integral_const_mul]
    have hstep2 :
        ∫ ω in s, (g ⁻¹' T).indicator (μ⟦f ⁻¹' B | m'⟧) ω ∂μ =
          ∫ ω in s, (μ⟦f ⁻¹' B ∩ g ⁻¹' T | m'⟧) ω ∂μ := by
      have hprod_eq :
          (g ⁻¹' T).indicator (μ⟦f ⁻¹' B | m'⟧) =
            (μ⟦f ⁻¹' B | m'⟧) * (g ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hωE : ω ∈ g ⁻¹' T <;> simp [hωE]
      have hce_step := setIntegral_condExp (f := (μ⟦f ⁻¹' B | m'⟧) *
        (g ⁻¹' T).indicator (fun _ ↦ (1 : ℝ))) hm' (integrable_condExp.mul_bdd hint_E.1 hbdd_E) hms
      rw [hprod_eq, ← hce_step,
        setIntegral_congr_ae hs ((hpull_ind.trans hind_sets.symm).mono fun _ hx _ ↦ hx)]
    have hstep3 :
        c * ∫ ω in s, (μ⟦f ⁻¹' B ∩ g ⁻¹' T | m'⟧) ω ∂μ =
          ∫ ω in s, (g ⁻¹' T).indicator ((f ⁻¹' B).indicator (fun _ ↦ c)) ω ∂μ := by
      have hint_inter : Integrable ((f ⁻¹' B ∩ g ⁻¹' T).indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_indicator_iff (hfB.inter hE)).2 (integrableOn_const (measure_ne_top μ _))
      rw [setIntegral_condExp hm' hint_inter hms, ← integral_const_mul]
      refine setIntegral_congr_ae hs (ae_of_all μ fun ω _ ↦ ?_)
      by_cases hωE : ω ∈ g ⁻¹' T <;> by_cases hωB : ω ∈ f ⁻¹' B <;> simp [hωE, hωB]
    rw [hstep1, hstep2, hstep3]
  · intro u v _ huint hvint hu hv hu_eq hv_eq
    rw [memLp_one_iff_integrable] at huint hvint
    have hae_add :
        (g ⁻¹' T).indicator (μ[u + v | m']) =ᵐ[μ]
          (g ⁻¹' T).indicator (μ[u | m']) + (g ⁻¹' T).indicator (μ[v | m']) := by
      filter_upwards [condExp_add huint hvint m'] with ω hω
      by_cases hωE : ω ∈ g ⁻¹' T <;> simp [hωE, hω]
    have h_ind_add :
        (g ⁻¹' T).indicator (u + v) = (g ⁻¹' T).indicator u + (g ⁻¹' T).indicator v := by
      ext ω; by_cases hωE : ω ∈ g ⁻¹' T <;> simp [hωE]
    rw [setIntegral_congr_ae hs (hae_add.mono fun _ hx _ ↦ hx),
      integral_add' (integrable_condExp.integrableOn.indicator hE)
        (integrable_condExp.integrableOn.indicator hE),
      hu_eq, hv_eq, h_ind_add,
      integral_add' (huint.integrableOn.indicator hE) (hvint.integrableOn.indicator hE)]
  · have h_lhs :
        Continuous fun u : lpMeas ℝ ℝ (MeasurableSpace.comap f inferInstance) 1 μ ↦
          ∫ ω in s, (g ⁻¹' T).indicator (μ[(u : Ω → ℝ) | m']) ω ∂μ := by
      have h_eq :
          (fun u : lpMeas ℝ ℝ (MeasurableSpace.comap f inferInstance) 1 μ ↦
            ∫ ω in s, (g ⁻¹' T).indicator (μ[(u : Ω → ℝ) | m']) ω ∂μ) =
          fun u : lpMeas ℝ ℝ (MeasurableSpace.comap f inferInstance) 1 μ ↦
            ∫ ω in s ∩ (g ⁻¹' T), (condExpL1CLM ℝ hm' μ (u : Lp ℝ 1 μ)) ω ∂μ := by
        ext u
        have hu_int : Integrable (u : Ω → ℝ) μ :=
          memLp_one_iff_integrable.mp (Lp.memLp (u : Lp ℝ 1 μ))
        have hu_l1 : hu_int.toL1 (u : Ω → ℝ) = (u : Lp ℝ 1 μ) :=
          Lp.ext (Integrable.coeFn_toL1 hu_int)
        rw [setIntegral_indicator hE,
          setIntegral_congr_ae (hs.inter hE)
            ((condExp_ae_eq_condExpL1CLM hm' hu_int).mono fun _ hx _ ↦ hx), hu_l1]
      rw [h_eq]
      exact (continuous_setIntegral (s ∩ (g ⁻¹' T))).comp
        ((condExpL1CLM ℝ hm' μ).continuous.comp
          (Submodule.subtypeL (lpMeas ℝ ℝ (MeasurableSpace.comap f inferInstance) 1 μ)).continuous)
    have h_rhs :
        Continuous fun u : lpMeas ℝ ℝ (MeasurableSpace.comap f inferInstance) 1 μ ↦
          ∫ ω in s, (g ⁻¹' T).indicator (u : Ω → ℝ) ω ∂μ := by
      have h_eq :
          (fun u : lpMeas ℝ ℝ (MeasurableSpace.comap f inferInstance) 1 μ ↦
            ∫ ω in s, (g ⁻¹' T).indicator (u : Ω → ℝ) ω ∂μ) =
          fun u : lpMeas ℝ ℝ (MeasurableSpace.comap f inferInstance) 1 μ ↦
            ∫ ω in s ∩ (g ⁻¹' T), (u : Ω → ℝ) ω ∂μ := by
        ext u; rw [setIntegral_indicator hE]
      rw [h_eq]
      exact (continuous_setIntegral (s ∩ (g ⁻¹' T))).comp
        (Submodule.subtypeL (lpMeas ℝ ℝ (MeasurableSpace.comap f inferInstance) 1 μ)).continuous
    exact isClosed_eq h_lhs h_rhs
  · intro u v huv _ hueq
    have hae1 : (g ⁻¹' T).indicator (μ[u | m']) =ᵐ[μ] (g ⁻¹' T).indicator (μ[v | m']) := by
      filter_upwards [condExp_congr_ae (m := m') huv] with ω hω
      by_cases hωE : ω ∈ g ⁻¹' T <;> simp [hωE, hω]
    have hae2 : (g ⁻¹' T).indicator u =ᵐ[μ] (g ⁻¹' T).indicator v := by
      filter_upwards [huv] with ω hω; by_cases hωE : ω ∈ g ⁻¹' T <;> simp [hωE, hω]
    rwa [← setIntegral_congr_ae hs (hae1.mono fun _ hx _ ↦ hx),
      ← setIntegral_congr_ae hs (hae2.mono fun _ hx _ ↦ hx)]

/-- If $f$ and $g$ are conditionally independent given $m'$ under $\mu$, then for any measurable
function $\varphi \circ f$ integrable under $\mu$ and any measurable event $E = g^{-1}(T)$ with
$\mu(E) \ne 0$, conditioning further on $E$ does not alter the $m'$-conditional expectation of
$\varphi \circ f$. -/
theorem condExp_cond_eq_of_condIndepFun
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (hm' : m' ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g)
    (h_indep : CondIndepFun m' hm' f g (μ := μ))
    {T : Set γ} (hT : MeasurableSet T) (hcE : μ (g ⁻¹' T) ≠ 0)
    {φ : β → ℝ} (hφ : Measurable φ) (hint : Integrable (φ ∘ f) μ) :
    (μ[|g ⁻¹' T])[φ ∘ f | m'] =ᵐ[μ[|g ⁻¹' T]] μ[φ ∘ f | m'] := by
  have hE : MeasurableSet (g ⁻¹' T) := hg hT
  have _ : IsProbabilityMeasure (μ[|g ⁻¹' T]) := cond_isProbabilityMeasure hcE
  have hint_cond : Integrable (φ ∘ f) (μ[|g ⁻¹' T]) := by
    rw [ProbabilityTheory.cond]; exact hint.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hcE)
  have hce_cond : Integrable (μ[φ ∘ f | m']) (μ[|g ⁻¹' T]) := by
    rw [ProbabilityTheory.cond]
    exact integrable_condExp.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hcE)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hint_cond
    (fun s _ _ ↦ hce_cond.integrableOn) (fun s hms _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have hs : MeasurableSet s := hm' s hms
  rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
    integral_smul_measure, Measure.restrict_restrict hs, ← setIntegral_indicator hE,
    ← setIntegral_indicator hE,
    setIntegral_indicator_condExp_eq_of_condIndepFun hm' hf hg h_indep hT hms hφ hint]

/-- Under `SatisfiesLatentIgnorability`, for $1 \le m \le t \le \tau$ and
$Z = Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*)$, conditioning further on $\{A_m = a_m^*\}$
leaves the conditional expectation given $(\overline{W}_m, U_0)$ unchanged. -/
theorem condExp_diff_succ_ae_eq_of_latentIgnorability
    {𝒲 𝒜 𝒰 : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] [MeasurableSpace 𝒰]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ s, Measurable (W s)} {A : ℕ → Ω → 𝒜} (hA : ∀ s, Measurable (A s))
    {a : ℕ → 𝒜} {U₀ : Ω → 𝒰} {hU₀ : Measurable U₀} {Y_pot : ℕ → Ω → ℝ} {τ t m : ℕ}
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hign : SatisfiesLatentIgnorability P W hW A a U₀ hU₀ Y_pot τ)
    (hY : ∀ s ≤ τ, Measurable (Y_pot s)) (hint : ∀ s ≤ τ, Integrable (Y_pot s) P)
    (hm1 : 1 ≤ m) (hmt : m ≤ t) (ht : t ≤ τ) :
    (P[|staticRegimeEvent A a m])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω |
      histSigma W m ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
      =ᵐ[P[|staticRegimeEvent A a m]]
    (P[|staticRegimeEvent A a (m - 1)])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω |
      histSigma W m ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›] := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hE_r : MeasurableSet (staticRegimeEvent A a r) := measurableSet_staticRegimeEvent hA a r
  have hA_r1 : MeasurableSet (A (r + 1) ⁻¹' {a (r + 1)}) :=
    (hA (r + 1)) (measurableSet_singleton (a (r + 1)))
  have hstep_event :
      staticRegimeEvent A a (r + 1) = staticRegimeEvent A a r ∩ (A (r + 1) ⁻¹' {a (r + 1)}) :=
    regimeEvent_succ_eq_inter W A (staticRegime (𝒲 := 𝒲) a) r
  have hc_inter : (P[|staticRegimeEvent A a r]) (A (r + 1) ⁻¹' {a (r + 1)}) ≠ 0 := by
    rw [cond_apply hE_r, ← hstep_event]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
      (hpos.event_ne_zero (le_trans hmt ht))
  have hcond_eq :
      P[|staticRegimeEvent A a (r + 1)] =
        (P[|staticRegimeEvent A a r])[|A (r + 1) ⁻¹' {a (r + 1)}] := by
    rw [cond_cond_eq_cond_inter hE_r hA_r1, ← hstep_event]
  have hdiff_int_P : Integrable (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) P :=
    (hint t ht).sub (hint (t - 1) (le_trans (Nat.sub_le t 1) ht))
  have hdiff_int_r :
      Integrable (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) (P[|staticRegimeEvent A a r]) := by
    rw [ProbabilityTheory.cond]
    exact hdiff_int_P.integrableOn.smul_measure
      (ENNReal.inv_ne_top.mpr (hpos.event_ne_zero (by omega)))
  have h_indep := hign t (by omega) ht (r + 1) (by omega) hmt
  simp only [Nat.add_sub_cancel] at h_indep
  rw [hcond_eq]
  exact condExp_cond_eq_of_condIndepFun (sup_le (histSigma_le hW (r + 1)) hU₀.comap_le)
    ((hY t ht).prodMk (hY (t - 1) (le_trans (Nat.sub_le t 1) ht)))
    (hA (r + 1)) h_indep (measurableSet_singleton (a (r + 1))) hc_inter
    (measurable_fst.sub measurable_snd) hdiff_int_r

omit mΩ [StandardBorelSpace Ω] in
private theorem generateFrom_sup_eq (m₁ m₂ : MeasurableSpace Ω) :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom
      { s : Set Ω | ∃ E₁ E₂, MeasurableSet[m₁] E₁ ∧ MeasurableSet[m₂] E₂ ∧ E₁ ∩ E₂ = s } := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · exact fun E₁ hE₁ ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨E₁, univ, hE₁, MeasurableSet.univ, Set.inter_univ E₁⟩
  · exact fun E₂ hE₂ ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨univ, E₂, MeasurableSet.univ, hE₂, Set.univ_inter E₂⟩
  · rintro _ ⟨E₁, E₂, hE₁, hE₂, rfl⟩
    exact ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) _ hE₁).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ hE₂)

omit mΩ [StandardBorelSpace Ω] in
private theorem isPiSystem_inter_sets (m₁ m₂ : MeasurableSpace Ω) :
    IsPiSystem
      { s : Set Ω | ∃ E₁ E₂, MeasurableSet[m₁] E₁ ∧ MeasurableSet[m₂] E₂ ∧ E₁ ∩ E₂ = s } := by
  rintro _ ⟨E₁, E₂, hE₁, hE₂, rfl⟩ _ ⟨F₁, F₂, hF₁, hF₂, rfl⟩ -
  exact ⟨E₁ ∩ F₁, E₂ ∩ F₂, hE₁.inter hF₁, hE₂.inter hF₂,
    by ext ω; simp only [Set.mem_inter_iff]; tauto⟩

omit [StandardBorelSpace Ω] in
private theorem norm_condExp_indicator_le_one
    (hm' : m' ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {E₂ : Set Ω} (hE₂ : MeasurableSet E₂) :
    ∀ᵐ ω ∂μ, ‖(μ⟦E₂ | m'⟧) ω‖ ≤ 1 := by
  have hint_E₂ : Integrable (E₂.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_indicator_iff hE₂).2 (integrableOn_const (measure_ne_top μ _))
  have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ⟦E₂ | m'⟧ :=
    condExp_nonneg (ae_of_all μ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have h1 : (μ⟦E₂ | m'⟧) ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    have hle := condExp_mono (m := m') hint_E₂ (integrable_const (1 : ℝ))
      (ae_of_all μ fun ω ↦ by by_cases hω : ω ∈ E₂ <;> simp [hω])
    rwa [condExp_const hm' (1 : ℝ)] at hle
  filter_upwards [h0, h1] with ω hω0 hω1
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by dsimp only [Pi.zero_apply] at hω0; linarith, hω1⟩

private theorem setIntegral_mul_condExp_indicator_eq_of_condIndep
    (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_indep : CondIndep m' m₁ m₂ hm' (μ := μ))
    {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet[m'] E₁) (hE₂ : MeasurableSet[m₂] E₂)
    {H : Ω → ℝ} (hH_sm : StronglyMeasurable[m₁] H) (hH_int : Integrable H μ) :
    ∫ ω in E₁, H ω * (μ⟦E₂ | m'⟧) ω ∂μ =
      ∫ ω in E₁, H ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  have hE₁_Ω : MeasurableSet E₁ := hm' E₁ hE₁
  have hE₂_Ω : MeasurableSet E₂ := hm₂ E₂ hE₂
  have hbdd_ce := norm_condExp_indicator_le_one hm' (μ := μ) hE₂_Ω
  have hint_E₂ : Integrable (E₂.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_indicator_iff hE₂_Ω).2 (integrableOn_const (measure_ne_top μ _))
  have hbdd_ind : ∀ᵐ ω ∂μ, ‖E₂.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 :=
    ae_of_all μ fun ω ↦ by by_cases hω : ω ∈ E₂ <;> simp [hω]
  rw [← memLp_one_iff_integrable] at hH_int
  refine MemLp.induction_stronglyMeasurable hm₁ ENNReal.one_ne_top
    (fun u : Ω → ℝ ↦
      ∫ ω in E₁, u ω * (μ⟦E₂ | m'⟧) ω ∂μ =
        ∫ ω in E₁, u ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ)
    ?_ ?_ ?_ ?_ hH_int ⟨H, hH_sm, Filter.EventuallyEq.rfl⟩
  · intro c B hB _
    have hB_Ω : MeasurableSet B := hm₁ B hB
    have hint_B : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_indicator_iff hB_Ω).2 (integrableOn_const (measure_ne_top μ _))
    have hind_B : (μ⟦B ∩ E₂ | m'⟧) =ᵐ[μ] (μ⟦B | m'⟧) * (μ⟦E₂ | m'⟧) :=
      (condIndep_iff m' m₁ m₂ hm' hm₁ hm₂ μ).mp h_indep B E₂ hB hE₂
    have hpull_B :
        μ[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) ω * (μ⟦E₂ | m'⟧) ω | m'] =ᵐ[μ]
          (μ⟦B | m'⟧) * (μ⟦E₂ | m'⟧) := by
      have hcomm :
          (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) ω * (μ⟦E₂ | m'⟧) ω) =
            (μ⟦E₂ | m'⟧) * B.indicator (fun _ ↦ (1 : ℝ)) := by ext ω; simp [mul_comm]
      rw [hcomm]
      exact (condExp_stronglyMeasurable_mul_of_bound hm' stronglyMeasurable_condExp hint_B 1
        hbdd_ce).trans (Filter.EventuallyEq.of_eq (mul_comm _ _))
    have hlhs_eq :
        ∫ ω in E₁, B.indicator (fun _ ↦ c) ω * (μ⟦E₂ | m'⟧) ω ∂μ =
          c * ∫ ω in E₁, (μ⟦B ∩ E₂ | m'⟧) ω ∂μ := by
      have hrewrite :
          (fun ω ↦ B.indicator (fun _ ↦ c) ω * (μ⟦E₂ | m'⟧) ω) =
            fun ω ↦ c * (B.indicator (fun _ ↦ (1 : ℝ)) ω * (μ⟦E₂ | m'⟧) ω) := by
        ext ω; by_cases hω : ω ∈ B <;> simp [hω]
      have hce_step := setIntegral_condExp hm' (hint_B.mul_bdd integrable_condExp.1 hbdd_ce) hE₁
      rw [hrewrite, integral_const_mul]; congr 1
      rw [← hce_step,
        setIntegral_congr_ae hE₁_Ω ((hpull_B.trans hind_B.symm).mono fun _ hx _ ↦ hx)]
    have hrhs_eq :
        ∫ ω in E₁, B.indicator (fun _ ↦ c) ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
          c * ∫ ω in E₁, (μ⟦B ∩ E₂ | m'⟧) ω ∂μ := by
      have hint_BE : Integrable ((B ∩ E₂).indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_indicator_iff (hB_Ω.inter hE₂_Ω)).2 (integrableOn_const (measure_ne_top μ _))
      rw [setIntegral_condExp hm' hint_BE hE₁, ← integral_const_mul]
      refine setIntegral_congr_ae hE₁_Ω (ae_of_all μ fun ω _ ↦ ?_)
      by_cases hωB : ω ∈ B <;> by_cases hωE : ω ∈ E₂ <;> simp [hωB, hωE]
    rw [hlhs_eq, hrhs_eq]
  · intro u v _ huint hvint hu hv hu_eq hv_eq
    rw [memLp_one_iff_integrable] at huint hvint
    have hadd1 :
        (fun ω ↦ (u + v) ω * (μ⟦E₂ | m'⟧) ω) =
          (fun ω ↦ u ω * (μ⟦E₂ | m'⟧) ω) + (fun ω ↦ v ω * (μ⟦E₂ | m'⟧) ω) := by
      ext ω; simp [add_mul]
    have hadd2 :
        (fun ω ↦ (u + v) ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω) =
          (fun ω ↦ u ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω) +
            (fun ω ↦ v ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω) := by
      ext ω; simp [add_mul]
    have h_int_add := integral_add' (μ := μ.restrict E₁)
      (huint.mul_bdd hint_E₂.1 hbdd_ind).integrableOn
      (hvint.mul_bdd hint_E₂.1 hbdd_ind).integrableOn
    rw [hadd1, integral_add' (huint.mul_bdd integrable_condExp.1 hbdd_ce).integrableOn
        (hvint.mul_bdd integrable_condExp.1 hbdd_ce).integrableOn,
      hu_eq, hv_eq, hadd2]
    exact h_int_add.symm
  · have h_lhs :
        Continuous fun u : lpMeas ℝ ℝ m₁ 1 μ ↦ ∫ ω in E₁, (u : Ω → ℝ) ω * (μ⟦E₂ | m'⟧) ω ∂μ := by
      refine continuous_iff_continuousAt.mpr fun u₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      refine ⟨ε, hε, fun {u} hdist ↦ ?_⟩
      have hu_int : Integrable (u : Ω → ℝ) μ :=
        memLp_one_iff_integrable.mp (Lp.memLp (u : Lp ℝ 1 μ))
      have hu0_int : Integrable (u₀ : Ω → ℝ) μ :=
        memLp_one_iff_integrable.mp (Lp.memLp (u₀ : Lp ℝ 1 μ))
      have h_le :
          dist (∫ ω in E₁, (u : Ω → ℝ) ω * (μ⟦E₂ | m'⟧) ω ∂μ)
            (∫ ω in E₁, (u₀ : Ω → ℝ) ω * (μ⟦E₂ | m'⟧) ω ∂μ) ≤ dist u u₀ := by
        rw [Real.dist_eq, dist_eq_norm, ← integral_sub
          (hu_int.mul_bdd integrable_condExp.1 hbdd_ce).integrableOn
          (hu0_int.mul_bdd integrable_condExp.1 hbdd_ce).integrableOn]
        calc ‖∫ ω in E₁, ((u : Ω → ℝ) ω * (μ⟦E₂ | m'⟧) ω -
              (u₀ : Ω → ℝ) ω * (μ⟦E₂ | m'⟧) ω) ∂μ‖
          _ ≤ ∫ ω in E₁, ‖((u : Ω → ℝ) ω - (u₀ : Ω → ℝ) ω) * (μ⟦E₂ | m'⟧) ω‖ ∂μ := by
              have hsub :
                  (fun ω ↦ (u : Ω → ℝ) ω * (μ⟦E₂ | m'⟧) ω - (u₀ : Ω → ℝ) ω * (μ⟦E₂ | m'⟧) ω) =
                  fun ω ↦ ((u : Ω → ℝ) ω - (u₀ : Ω → ℝ) ω) * (μ⟦E₂ | m'⟧) ω := by ext ω; ring
              rw [hsub]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ ω, ‖((u : Ω → ℝ) ω - (u₀ : Ω → ℝ) ω) * (μ⟦E₂ | m'⟧) ω‖ ∂μ :=
              setIntegral_le_integral
                ((hu_int.sub hu0_int).mul_bdd integrable_condExp.1 hbdd_ce).norm
                (ae_of_all μ fun _ ↦ norm_nonneg _)
          _ ≤ ∫ ω, ‖(u : Ω → ℝ) ω - (u₀ : Ω → ℝ) ω‖ ∂μ := by
              refine integral_mono_ae
                ((hu_int.sub hu0_int).mul_bdd integrable_condExp.1 hbdd_ce).norm
                (hu_int.sub hu0_int).norm ?_
              filter_upwards [hbdd_ce] with ω hω
              rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hω
          _ = ‖(u : Lp ℝ 1 μ) - (u₀ : Lp ℝ 1 μ)‖ := by
              rw [L1.norm_eq_integral_norm]
              exact integral_congr_ae
                ((Lp.coeFn_sub (u : Lp ℝ 1 μ) (u₀ : Lp ℝ 1 μ)).symm.mono fun _ h ↦
                  congrArg norm h)
      exact lt_of_le_of_lt h_le hdist
    have h_rhs :
        Continuous fun u : lpMeas ℝ ℝ m₁ 1 μ ↦
          ∫ ω in E₁, (u : Ω → ℝ) ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
      have heq :
          (fun u : lpMeas ℝ ℝ m₁ 1 μ ↦
            ∫ ω in E₁, (u : Ω → ℝ) ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
          fun u : lpMeas ℝ ℝ m₁ 1 μ ↦ ∫ ω in E₁ ∩ E₂, (u : Ω → ℝ) ω ∂μ := by
        ext u; rw [← setIntegral_indicator hE₂_Ω]
        refine setIntegral_congr_ae hE₁_Ω (ae_of_all μ fun ω _ ↦ ?_)
        by_cases hω : ω ∈ E₂ <;> simp [hω]
      rw [heq]
      exact (continuous_setIntegral (E₁ ∩ E₂)).comp
        (Submodule.subtypeL (lpMeas ℝ ℝ m₁ 1 μ)).continuous
    exact isClosed_eq h_lhs h_rhs
  · intro u v huv _ hueq
    have hae1 : (fun ω ↦ u ω * (μ⟦E₂ | m'⟧) ω) =ᵐ[μ] fun ω ↦ v ω * (μ⟦E₂ | m'⟧) ω :=
      huv.mono fun _ hω ↦ by simp [hω]
    have hae2 :
        (fun ω ↦ u ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω) =ᵐ[μ]
          fun ω ↦ v ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω :=
      huv.mono fun _ hω ↦ by simp [hω]
    rwa [← setIntegral_congr_ae hE₁_Ω (hae1.mono fun _ hx _ ↦ hx),
      ← setIntegral_congr_ae hE₁_Ω (hae2.mono fun _ hx _ ↦ hx)]

/-- If $m_1$ and $m_2$ are conditionally independent given $m'$ under $\mu$, then for any
integrable $m_1$-measurable function $H : \Omega \to \mathbb{R}$, conditioning on $m' \sqcup m_2$
gives the same conditional expectation as conditioning on $m'$ alone. -/
theorem condExp_sup_eq_of_condIndep
    (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_indep : CondIndep m' m₁ m₂ hm' (μ := μ))
    {H : Ω → ℝ} (hH_sm : StronglyMeasurable[m₁] H) (hH_int : Integrable H μ) :
    μ[H | m' ⊔ m₂] =ᵐ[μ] μ[H | m'] := by
  have hsup_le : m' ⊔ m₂ ≤ mΩ := sup_le hm' hm₂
  refine (ae_eq_condExp_of_forall_setIntegral_eq hsup_le hH_int
    (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp (m := m') (μ := μ) (f := H).mono
      (le_sup_left : m' ≤ m' ⊔ m₂)).aestronglyMeasurable).symm
  refine MeasurableSpace.induction_on_inter (m := m' ⊔ m₂)
    (C := fun s _ ↦ ∫ ω in s, μ[H | m'] ω ∂μ = ∫ ω in s, H ω ∂μ)
    (generateFrom_sup_eq m' m₂) (isPiSystem_inter_sets m' m₂) (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨E₁, E₂, hE₁, hE₂, rfl⟩
    have hE₁_Ω : MeasurableSet E₁ := hm' E₁ hE₁
    have hE₂_Ω : MeasurableSet E₂ := hm₂ E₂ hE₂
    have hbdd_ce := norm_condExp_indicator_le_one hm' (μ := μ) hE₂_Ω
    have hint_E₂ : Integrable (E₂.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_indicator_iff hE₂_Ω).2 (integrableOn_const (measure_ne_top μ _))
    have hbdd_E₂ : ∀ᵐ ω ∂μ, ‖E₂.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 :=
      ae_of_all μ fun ω ↦ by by_cases hω : ω ∈ E₂ <;> simp [hω]
    have hpull_H : μ[H * (μ⟦E₂ | m'⟧) | m'] =ᵐ[μ] μ[H | m'] * (μ⟦E₂ | m'⟧) := by
      have hcomm : H * (μ⟦E₂ | m'⟧) = (μ⟦E₂ | m'⟧) * H := mul_comm _ _
      rw [hcomm]
      exact (condExp_stronglyMeasurable_mul_of_bound hm' stronglyMeasurable_condExp
        hH_int 1 hbdd_ce).trans (Filter.EventuallyEq.of_eq (mul_comm _ _))
    have h_lhs :
        ∫ ω in E₁ ∩ E₂, μ[H | m'] ω ∂μ = ∫ ω in E₁, H ω * (μ⟦E₂ | m'⟧) ω ∂μ := by
      rw [← setIntegral_indicator hE₂_Ω]
      have hprod :
          E₂.indicator (μ[H | m']) = μ[H | m'] * E₂.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : ω ∈ E₂ <;> simp [hω]
      have hprod_int : Integrable (μ[H | m'] * E₂.indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_condExp (m := m') (μ := μ) (f := H)).mul_bdd hint_E₂.1 hbdd_E₂
      have hce_step := setIntegral_condExp hm' hprod_int hE₁
      rw [hprod, ← hce_step,
        setIntegral_congr_ae hE₁_Ω
          ((condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
            hprod_int hint_E₂).mono fun _ hx _ ↦ hx),
        ← setIntegral_congr_ae hE₁_Ω (hpull_H.mono fun _ hx _ ↦ hx),
        setIntegral_condExp (f := H * (μ⟦E₂ | m'⟧)) hm'
          (hH_int.mul_bdd integrable_condExp.1 hbdd_ce) hE₁]; rfl
    have h_rhs :
        ∫ ω in E₁ ∩ E₂, H ω ∂μ = ∫ ω in E₁, H ω * E₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
      rw [← setIntegral_indicator hE₂_Ω]
      refine setIntegral_congr_ae hE₁_Ω (ae_of_all μ fun ω _ ↦ ?_)
      by_cases hω : ω ∈ E₂ <;> simp [hω]
    rw [h_lhs, h_rhs,
      setIntegral_mul_condExp_indicator_eq_of_condIndep hm' hm₁ hm₂ h_indep hE₁ hE₂ hH_sm hH_int]
  · intro t htm iht
    have ht_Ω : MeasurableSet t := hsup_le t htm
    have h1 := integral_add_compl ht_Ω (integrable_condExp (m := m') (μ := μ) (f := H))
    have h2 := integral_add_compl ht_Ω hH_int
    have h3 : ∫ x, μ[H | m'] x ∂μ = ∫ x, H x ∂μ := integral_condExp hm'
    linarith
  · intro f hdisj hfm ihf
    have hf_Ω : ∀ i, MeasurableSet (f i) := fun i ↦ hsup_le (f i) (hfm i)
    rw [integral_iUnion hf_Ω hdisj integrable_condExp.integrableOn,
      integral_iUnion hf_Ω hdisj hH_int.integrableOn]
    exact tsum_congr ihf

private theorem condIndepFun_prodMk_of_measurable_left
    {β₀ β₁ γ : Type*} [MeasurableSpace β₀] [MeasurableSpace β₁] [MeasurableSpace γ]
    (hm' : m' ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {X₀ : Ω → β₀} {X₁ : Ω → β₁} {U : Ω → γ}
    (hX₀ : Measurable[m'] X₀) (hX₁ : Measurable X₁) (hU : Measurable U)
    (h_indep : CondIndepFun m' hm' X₁ U (μ := μ)) :
    CondIndepFun m' hm' (fun ω ↦ (X₀ ω, X₁ ω)) U (μ := μ) := by
  let p₁ : Set (Set Ω) :=
    { s | ∃ (A : Set β₀) (B : Set β₁), MeasurableSet A ∧ MeasurableSet B ∧
      (X₀ ⁻¹' A) ∩ (X₁ ⁻¹' B) = s }
  let p₂ : Set (Set Ω) := { s | ∃ C : Set γ, MeasurableSet C ∧ U ⁻¹' C = s }
  have hp₁_le : ∀ s ∈ p₁, MeasurableSet s := by
    rintro _ ⟨A, B, hA, hB, rfl⟩; exact (hX₀.mono hm' le_rfl hA).inter (hX₁ hB)
  have hp₂_le : ∀ s ∈ p₂, MeasurableSet s := by rintro _ ⟨C, hC, rfl⟩; exact hU hC
  have hp₁_pi : IsPiSystem p₁ := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ -
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂,
      by ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto⟩
  have hp₂_pi : IsPiSystem p₂ := by
    rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ -
    exact ⟨C₁ ∩ C₂, hC₁.inter hC₂, by ext ω; simp⟩
  have hgen₁ :
      MeasurableSpace.comap (fun ω ↦ (X₀ ω, X₁ ω)) inferInstance =
        MeasurableSpace.generateFrom p₁ := by
    rw [show (inferInstance : MeasurableSpace (β₀ × β₁)) = MeasurableSpace.prod _ _ from rfl,
      MeasurableSpace.comap_prodMk, generateFrom_sup_eq]
    congr 1; ext s
    simp only [p₁, MeasurableSpace.measurableSet_comap, mem_ofPred_eq]
    exact ⟨by rintro ⟨_, _, ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, rfl⟩; exact ⟨A, B, hA, hB, rfl⟩,
      by rintro ⟨A, B, hA, hB, rfl⟩; exact ⟨X₀ ⁻¹' A, X₁ ⁻¹' B, ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, rfl⟩⟩
  have hgen₂ : MeasurableSpace.comap U inferInstance = MeasurableSpace.generateFrom p₂ := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨C, hC, rfl⟩; exact MeasurableSpace.measurableSet_generateFrom ⟨C, hC, rfl⟩
    · rintro _ ⟨C, hC, rfl⟩; exact ⟨C, hC, rfl⟩
  rw [condIndepFun_iff_condIndep, hgen₁, hgen₂]
  refine CondIndepSets.condIndep' hp₁_le hp₂_le hp₁_pi hp₂_pi ?_
  rw [condIndepSets_iff m' hm' p₁ p₂ hp₁_le hp₂_le]
  rintro _ _ ⟨A, B, hA, hB, rfl⟩ ⟨C, hC, rfl⟩
  have hS₀ : MeasurableSet[m'] (X₀ ⁻¹' A) := hX₀ hA
  have hS₁_Ω : MeasurableSet (X₁ ⁻¹' B) := hX₁ hB
  have hS₂_Ω : MeasurableSet (U ⁻¹' C) := hU hC
  have hind_BC :
      (μ⟦X₁ ⁻¹' B ∩ U ⁻¹' C | m'⟧) =ᵐ[μ] fun ω ↦ (μ⟦X₁ ⁻¹' B | m'⟧) ω * (μ⟦U ⁻¹' C | m'⟧) ω :=
    (condIndepFun_iff_condExp_inter_preimage_eq_mul (hf := hX₁) (hg := hU)).mp h_indep B C hB hC
  have hpull1 :
      (μ⟦((X₀ ⁻¹' A) ∩ (X₁ ⁻¹' B)) ∩ (U ⁻¹' C) | m'⟧) =ᵐ[μ]
        (X₀ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) * (μ⟦X₁ ⁻¹' B ∩ U ⁻¹' C | m'⟧) := by
    have heq :
        (((X₀ ⁻¹' A) ∩ (X₁ ⁻¹' B)) ∩ (U ⁻¹' C)).indicator (fun _ ↦ (1 : ℝ)) =
          (X₀ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) *
            ((X₁ ⁻¹' B ∩ U ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))) := by
      ext ω; by_cases h0 : ω ∈ X₀ ⁻¹' A <;> by_cases h1 : ω ∈ X₁ ⁻¹' B <;>
        by_cases h2 : ω ∈ U ⁻¹' C <;> simp [h0, h1, h2]
    rw [heq]
    exact condExp_stronglyMeasurable_mul_of_bound hm' (stronglyMeasurable_const.indicator hS₀)
      ((integrable_indicator_iff (hS₁_Ω.inter hS₂_Ω)).2 (integrableOn_const (measure_ne_top μ _))) 1
      (ae_of_all μ fun ω ↦ by by_cases h0 : ω ∈ X₀ ⁻¹' A <;> simp [h0])
  have hpull2 :
      (μ⟦(X₀ ⁻¹' A) ∩ (X₁ ⁻¹' B) | m'⟧) =ᵐ[μ]
        (X₀ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) * (μ⟦X₁ ⁻¹' B | m'⟧) := by
    have heq :
        ((X₀ ⁻¹' A) ∩ (X₁ ⁻¹' B)).indicator (fun _ ↦ (1 : ℝ)) =
          (X₀ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) * (X₁ ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h0 : ω ∈ X₀ ⁻¹' A <;> by_cases h1 : ω ∈ X₁ ⁻¹' B <;> simp [h0, h1]
    rw [heq]
    exact condExp_stronglyMeasurable_mul_of_bound hm' (stronglyMeasurable_const.indicator hS₀)
      ((integrable_indicator_iff hS₁_Ω).2 (integrableOn_const (measure_ne_top μ _))) 1
      (ae_of_all μ fun ω ↦ by by_cases h0 : ω ∈ X₀ ⁻¹' A <;> simp [h0])
  filter_upwards [hpull1, hpull2, hind_BC] with ω h1 h2 h3
  simp only [Pi.mul_apply] at h1 h2 ⊢; rw [h1, h2, h3, mul_assoc]

/-- Under `SatisfiesCovariateIndepUnmeasured`, for $1 \le s \le \tau$ and any integrable
`histSigma W s`-measurable function $H : \Omega \to \mathbb{R}$, conditioning on
$(\overline{W}_{s-1}, U_0)$ under $\overline{A}_{s-1} = \overline{a}_{s-1}^*$ agrees with
conditioning on $\overline{W}_{s-1}$ alone. -/
theorem condExp_sup_u0_ae_eq_of_covIndep
    {𝒲 𝒜 𝒰 : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒰]
    {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {hW : ∀ r, Measurable (W r)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {U₀ : Ω → 𝒰} (hU₀ : Measurable U₀) {τ s : ℕ}
    (hcov : SatisfiesCovariateIndepUnmeasured P W hW A a U₀ τ) (hs1 : 1 ≤ s) (hs2 : s ≤ τ)
    {H : Ω → ℝ} (hH_sm : StronglyMeasurable[histSigma W s] H)
    (hH_int : Integrable H (P[|staticRegimeEvent A a (s - 1)])) :
    (P[|staticRegimeEvent A a (s - 1)])[H |
      histSigma W (s - 1) ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
      =ᵐ[P[|staticRegimeEvent A a (s - 1)]]
    (P[|staticRegimeEvent A a (s - 1)])[H | histSigma W (s - 1)] := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hH_int ⊢
  have h_indep_step := hcov (r + 1) (by omega) hs2
  simp only [Nat.add_sub_cancel] at h_indep_step
  have h_pair_indep :
      CondIndepFun (histSigma W r) (histSigma_le hW r)
        (fun ω ↦ (hist W r ω, W (r + 1) ω)) U₀ (μ := P[|staticRegimeEvent A a r]) :=
    condIndepFun_prodMk_of_measurable_left (histSigma_le hW r)
      (measurable_hist_histSigma W r) (hW (r + 1)) hU₀ h_indep_step
  have hsnoc_meas : Measurable (fun p : (Fin (r + 1) → 𝒲) × 𝒲 ↦ snocHist p.1 p.2) := by
    refine Measurable.of_eval fun ⟨i, hi⟩ ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have heq :
          (fun p : (Fin (r + 1) → 𝒲) × 𝒲 ↦ snocHist p.1 p.2 ⟨i, hi⟩) = fun p ↦ p.1 ⟨i, hlt⟩ := by
        ext p; simp [snocHist_def, Fin.snoc, hlt]
      rw [heq]; exact (measurable_pi_apply _).comp measurable_fst
    · have heq :
          (fun p : (Fin (r + 1) → 𝒲) × 𝒲 ↦ snocHist p.1 p.2 ⟨r + 1, hi⟩) = fun p ↦ p.2 := by
        ext p; exact snocHist_last p.1 p.2
      rw [heq]; exact measurable_snd
  have hcomp_eq :
      ((fun p : (Fin (r + 1) → 𝒲) × 𝒲 ↦ snocHist p.1 p.2) ∘
        fun ω ↦ (hist W r ω, W (r + 1) ω)) = hist W (r + 1) := by
    funext ω; exact snocHist_hist r ω
  have h_hist_indep :
      CondIndepFun (histSigma W r) (histSigma_le hW r)
        (hist W (r + 1)) U₀ (μ := P[|staticRegimeEvent A a r]) := by
    rw [← hcomp_eq]; exact h_pair_indep.comp hsnoc_meas measurable_id
  have h_sigma_indep :
      CondIndep (histSigma W r) (histSigma W (r + 1))
        (MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›)
        (histSigma_le hW r) (μ := P[|staticRegimeEvent A a r]) :=
    (condIndepFun_iff_condIndep (histSigma W r) (histSigma_le hW r)
      (hist W (r + 1)) U₀ (P[|staticRegimeEvent A a r])).mp h_hist_indep
  exact condExp_sup_eq_of_condIndep (histSigma_le hW r) (histSigma_le hW (r + 1))
    hU₀.comap_le h_sigma_indep hH_sm hH_int

end CondIndepExpectationLemmas

section AppendixBLemma3

variable {Ω 𝒲 𝒜 𝒰 : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace 𝒲] [MeasurableSpace 𝒜] [MeasurableSpace 𝒰]

omit [StandardBorelSpace Ω] [MeasurableSpace 𝒜] in
/-- Any measurable random variable bounded a.e. under $P$ has stagewise integrable backward
iterated conditional expectations under sequential positivity. -/
theorem isIterIntegrable_of_ae_abs_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ s, Measurable (W s)}
    {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜} {τ k : ℕ}
    (hk : k ≤ τ) (hpos : HasSequentialPositivityDyn P W hW A g τ)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) {C : ℝ} (hbdd : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    IsIterIntegrable P W A g k Z := by
  have hae_stage :
      ∀ m ≤ k, ∀ᵐ ω ∂(P[|regimeEvent W A g m]), |iterCondExp P W A g k (m + 1) Z ω| ≤ C := by
    intro m hmk
    obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
    induction d generalizing m with
    | zero =>
        simp only [Nat.add_zero] at hk ⊢
        rw [iterCondExp_succ_self, ProbabilityTheory.cond]
        exact Measure.ae_smul_measure (ae_restrict_of_ae hbdd) _
    | succ d ih =>
        have hm1_le_τ : m + 1 ≤ τ := by omega
        have hih_succ :
            ∀ᵐ ω ∂(P[|regimeEvent W A g (m + 1)]),
              |iterCondExp P W A g (m + (d + 1)) (m + 1 + 1) Z ω| ≤ C := by
          have hsub : m + (d + 1) = (m + 1) + d := by omega
          rw [hsub] at hk ⊢; exact ih (m + 1) hk (Nat.le_add_right (m + 1) d)
        have h_bdd_succ :
            ∀ᵐ ω ∂(P[|regimeEvent W A g (m + 1)]),
              |iterCondExp P W A g (m + (d + 1)) (m + 1) Z ω| ≤ C := by
          rw [iterCondExp_eq_condExp P W A g (by omega) Z]
          exact ae_bdd_abs_condExp_of_ae_bdd_abs hih_succ
        have h_set_meas :
            MeasurableSet[histSigma W (m + 1)]
              {ω | C < |iterCondExp P W A g (m + (d + 1)) (m + 1) Z ω|} :=
          (stronglyMeasurable_iterCondExp P W A g (by omega) Z).measurable
            (measurableSet_Ioi.preimage measurable_norm)
        have h_null_succ :
            ((P[|regimeEvent W A g (m + 1)]).trim (histSigma_le hW (m + 1)))
              {ω | C < |iterCondExp P W A g (m + (d + 1)) (m + 1) Z ω|} = 0 := by
          rw [ae_iff] at h_bdd_succ
          rw [trim_measurableSet_eq (histSigma_le hW (m + 1)) h_set_meas]
          simpa only [not_le] using h_bdd_succ
        have hac := hpos.2 (m + 1) (by omega) hm1_le_τ
        have h_null_prev :
            ((P[|regimeEvent W A g m]).trim (histSigma_le hW (m + 1)))
              {ω | C < |iterCondExp P W A g (m + (d + 1)) (m + 1) Z ω|} = 0 := by
          simpa only [Nat.add_sub_cancel] using hac h_null_succ
        rw [trim_measurableSet_eq (histSigma_le hW (m + 1)) h_set_meas] at h_null_prev
        rw [ae_iff]
        simpa only [not_le] using h_null_prev
  intro m hmk
  have _ : IsProbabilityMeasure (P[|regimeEvent W A g m]) :=
    hpos.isProbabilityMeasure_cond (le_trans hmk hk)
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · rw [iterCondExp_succ_self]
    refine Integrable.mono' (integrable_const C) hZ_meas.aestronglyMeasurable ?_
    filter_upwards [hae_stage m le_rfl] with ω hω
    rw [iterCondExp_succ_self] at hω; rwa [Real.norm_eq_abs]
  · refine Integrable.mono' (integrable_const C)
      ((stronglyMeasurable_iterCondExp P W A g (by omega) Z).mono
        (histSigma_le hW (m + 1))).aestronglyMeasurable ?_
    filter_upwards [hae_stage m hmk] with ω hω
    rwa [Real.norm_eq_abs]

omit [StandardBorelSpace Ω] [MeasurableSpace 𝒜] in
private theorem ae_prev_of_ae_succ_latent
    {P : Measure Ω} {W : ℕ → Ω → 𝒲} (hW : ∀ s, Measurable (W s))
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {U₀ : Ω → 𝒰} (hU₀ : Measurable U₀)
    {τ m : ℕ} (hm : m + 1 ≤ τ)
    (hposU : ∀ s, 1 ≤ s → s ≤ τ →
      (P[|staticRegimeEvent A a (s - 1)]).trim (sup_le (histSigma_le hW s) hU₀.comap_le) ≪
        (P[|staticRegimeEvent A a s]).trim (sup_le (histSigma_le hW s) hU₀.comap_le))
    {h₁ h₂ : Ω → ℝ}
    (hh₁ : StronglyMeasurable[histSigma W (m + 1) ⊔
      MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›] h₁)
    (hh₂ : StronglyMeasurable[histSigma W (m + 1) ⊔
      MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›] h₂)
    (hae : h₁ =ᵐ[P[|staticRegimeEvent A a (m + 1)]] h₂) :
    h₁ =ᵐ[P[|staticRegimeEvent A a m]] h₂ := by
  have hmU_le : histSigma W (m + 1) ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰› ≤ mΩ :=
    sup_le (histSigma_le hW (m + 1)) hU₀.comap_le
  have hmeas_set :
      MeasurableSet[histSigma W (m + 1) ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
        {ω | h₁ ω ≠ h₂ ω} :=
    (measurableSet_eq_fun hh₁.measurable hh₂.measurable).compl
  have hnull_succ : ((P[|staticRegimeEvent A a (m + 1)]).trim hmU_le) {ω | h₁ ω ≠ h₂ ω} = 0 := by
    rw [trim_measurableSet_eq hmU_le hmeas_set]; exact ae_iff.mp hae
  have hnull_prev : ((P[|staticRegimeEvent A a m]).trim hmU_le) {ω | h₁ ω ≠ h₂ ω} = 0 := by
    have hac := hposU (m + 1) (by omega) hm
    simpa only [Nat.add_sub_cancel] using hac hnull_succ
  rw [trim_measurableSet_eq hmU_le hmeas_set] at hnull_prev
  exact ae_iff.mpr hnull_prev

/-- Equation & of Appendix B: for all $1 \le m \le t \le \tau$,
the conditional expectation of $Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*)$ given
$(\overline{W}_m, U_0)$ under $\overline{A}_m = \overline{a}_m^*$ agrees with the iterated
conditional expectation `iterCondExp P W A (staticRegime a) t m (Y_pot t - Y_pot (t - 1))`. -/
theorem condExp_sup_u0_eq_iterCondExp
    [MeasurableSingletonClass 𝒜] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ s, Measurable (W s)} {A : ℕ → Ω → 𝒜} (hA : ∀ s, Measurable (A s))
    {a : ℕ → 𝒜} {U₀ : Ω → 𝒰} {hU₀ : Measurable U₀} {Y_pot : ℕ → Ω → ℝ} {τ t : ℕ}
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hposU : ∀ s, 1 ≤ s → s ≤ τ →
      (P[|staticRegimeEvent A a (s - 1)]).trim (sup_le (histSigma_le hW s) hU₀.comap_le) ≪
        (P[|staticRegimeEvent A a s]).trim (sup_le (histSigma_le hW s) hU₀.comap_le))
    (haec : SatisfiesAdditiveEquiConfounding P W A a U₀ Y_pot τ)
    (hign : SatisfiesLatentIgnorability P W hW A a U₀ hU₀ Y_pot τ)
    (hcov : SatisfiesCovariateIndepUnmeasured P W hW A a U₀ τ)
    (hY : ∀ s ≤ τ, Measurable (Y_pot s)) (hint : ∀ s ≤ τ, Integrable (Y_pot s) P)
    (hiter : ∀ s, 1 ≤ s → s ≤ τ →
      IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) s
        (fun ω ↦ Y_pot s ω - Y_pot (s - 1) ω))
    (ht1 : 1 ≤ t) (ht2 : t ≤ τ) :
    ∀ m, 1 ≤ m → m ≤ t →
      (P[|staticRegimeEvent A a m])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω |
        histSigma W m ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
        =ᵐ[P[|staticRegimeEvent A a m]]
      iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) t m
        (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) := by
  set D : Ω → ℝ := fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω
  let g : DynamicRegime 𝒲 𝒜 := staticRegime (𝒲 := 𝒲) a
  intro m hm1 hmt
  obtain ⟨d, htd⟩ : ∃ d, t = m + d := ⟨t - m, by omega⟩
  induction d generalizing m with
  | zero =>
      subst htd
      rw [iterCondExp_eq_condExp P W A g le_rfl D, iterCondExp_succ_self, regimeEvent_staticRegime]
      exact haec.ae_eq ht1 ht2
  | succ d ih =>
      have hm1_le : m + 1 ≤ t := by omega
      have hih :
          (P[|staticRegimeEvent A a (m + 1)])[D |
            histSigma W (m + 1) ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
            =ᵐ[P[|staticRegimeEvent A a (m + 1)]]
          iterCondExp P W A g t (m + 1) D := ih (m + 1) (by omega) hm1_le (by omega)
      have hign_step :
          (P[|staticRegimeEvent A a (m + 1)])[D |
            histSigma W (m + 1) ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
            =ᵐ[P[|staticRegimeEvent A a (m + 1)]]
          (P[|staticRegimeEvent A a m])[D |
            histSigma W (m + 1) ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›] := by
        simpa only [Nat.add_sub_cancel] using
          condExp_diff_succ_ae_eq_of_latentIgnorability hA hpos hign hY hint (by omega) hm1_le ht2
      have hae_succ_prev :
          (P[|staticRegimeEvent A a m])[D |
            histSigma W (m + 1) ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
            =ᵐ[P[|staticRegimeEvent A a m]]
          iterCondExp P W A g t (m + 1) D :=
        ae_prev_of_ae_succ_latent hW hU₀ (le_trans hm1_le ht2) hposU stronglyMeasurable_condExp
          ((stronglyMeasurable_iterCondExp P W A g hm1_le D).mono le_sup_left)
          (hign_step.symm.trans hih)
      have h_le_sup :
          histSigma W m ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰› ≤
            histSigma W (m + 1) ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰› :=
        sup_le_sup_right (histSigma_mono W (Nat.le_succ m)) _
      have htower :
          (P[|staticRegimeEvent A a m])[D |
            histSigma W m ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
            =ᵐ[P[|staticRegimeEvent A a m]]
          (P[|staticRegimeEvent A a m])[
            (P[|staticRegimeEvent A a m])[D |
              histSigma W (m + 1) ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›] |
            histSigma W m ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›] :=
        (condExp_condExp_of_le h_le_sup (sup_le (histSigma_le hW (m + 1)) hU₀.comap_le)).symm
      have hcov_step :
          (P[|staticRegimeEvent A a m])[iterCondExp P W A g t (m + 1) D |
            histSigma W m ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
            =ᵐ[P[|staticRegimeEvent A a m]]
          (P[|staticRegimeEvent A a m])[iterCondExp P W A g t (m + 1) D | histSigma W m] := by
        simpa only [Nat.add_sub_cancel] using
          condExp_sup_u0_ae_eq_of_covIndep hU₀ hcov (by omega)
            (le_trans hm1_le ht2) (stronglyMeasurable_iterCondExp P W A g hm1_le D)
            (hiter t ht1 ht2 m (by omega))
      have h_iter_eq :
          (P[|staticRegimeEvent A a m])[iterCondExp P W A g t (m + 1) D | histSigma W m] =
            iterCondExp P W A g t m D := by
        conv_rhs => rw [iterCondExp_eq_condExp P W A g (by omega) D, regimeEvent_staticRegime]
      exact htower.trans ((condExp_congr_ae hae_succ_prev).trans
        (hcov_step.trans (Filter.EventuallyEq.of_eq h_iter_eq)))

/-- **Implied conditional parallel trends** (Appendix B, Lemma 3, ):
under additive equi-confounding, latent ignorability,
conditional independence of measured covariates from $U_0$, and
sequential positivity on $(\overline{W}_s, U_0)$, conditional parallel trends
(`SatisfiesParallelTrends`) holds up to horizon $\tau$. -/
theorem satisfiesParallelTrends_of_latentConfounding
    [MeasurableSingletonClass 𝒜] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ s, Measurable (W s)} {A : ℕ → Ω → 𝒜} (hA : ∀ s, Measurable (A s))
    {a : ℕ → 𝒜} {U₀ : Ω → 𝒰} {hU₀ : Measurable U₀} {Y_pot : ℕ → Ω → ℝ} {τ : ℕ}
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hposU : ∀ s, 1 ≤ s → s ≤ τ →
      (P[|staticRegimeEvent A a (s - 1)]).trim (sup_le (histSigma_le hW s) hU₀.comap_le) ≪
        (P[|staticRegimeEvent A a s]).trim (sup_le (histSigma_le hW s) hU₀.comap_le))
    (haec : SatisfiesAdditiveEquiConfounding P W A a U₀ Y_pot τ)
    (hign : SatisfiesLatentIgnorability P W hW A a U₀ hU₀ Y_pot τ)
    (hcov : SatisfiesCovariateIndepUnmeasured P W hW A a U₀ τ)
    (hY : ∀ s ≤ τ, Measurable (Y_pot s)) (hint : ∀ s ≤ τ, Integrable (Y_pot s) P)
    (hiter : ∀ s, 1 ≤ s → s ≤ τ →
      IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) s
        (fun ω ↦ Y_pot s ω - Y_pot (s - 1) ω)) :
    SatisfiesParallelTrends P W A a Y_pot τ := by
  rw [satisfiesParallelTrends_iff]
  intro t ht1 ht2 k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact Filter.EventuallyEq.rfl
  · set D : Ω → ℝ := fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω
    let g : DynamicRegime 𝒲 𝒜 := staticRegime (𝒲 := 𝒲) a
    have h_temp2_u0 :
        (P[|staticRegimeEvent A a k])[D |
          histSigma W k ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
          =ᵐ[P[|staticRegimeEvent A a k]]
        iterCondExp P W A g t k D :=
      condExp_sup_u0_eq_iterCondExp hA hpos hposU haec hign hcov hY hint hiter ht1 ht2 k hk1 hk
    have h_rhs_succ :
        (P[|staticRegimeEvent A a k])[D | histSigma W k]
          =ᵐ[P[|staticRegimeEvent A a k]]
        iterCondExp P W A g t k D := by
      have htower := (condExp_condExp_of_le (le_sup_left : histSigma W k ≤ _)
        (sup_le (histSigma_le hW k) hU₀.comap_le) (μ := P[|staticRegimeEvent A a k]) (f := D)).symm
      have h_id :
          (P[|staticRegimeEvent A a k])[iterCondExp P W A g t k D | histSigma W k] =
            iterCondExp P W A g t k D :=
        condExp_of_stronglyMeasurable (histSigma_le hW k)
          (stronglyMeasurable_iterCondExp P W A g hk D)
          (by simpa only [g, regimeEvent_staticRegime] using integrable_iterCondExp P W A g hk D)
      exact htower.trans ((condExp_congr_ae h_temp2_u0).trans (Filter.EventuallyEq.of_eq h_id))
    have h_rhs_prev :
        (P[|staticRegimeEvent A a k])[D | histSigma W k]
          =ᵐ[P[|staticRegimeEvent A a (k - 1)]]
        iterCondExp P W A g t k D := by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hpos_dyn : HasSequentialPositivityDyn P W hW A g τ := hpos
      simpa only [g, regimeEvent_staticRegime] using
        hpos_dyn.ae_prev_of_ae_succ (le_trans hk ht2) stronglyMeasurable_condExp
          (stronglyMeasurable_iterCondExp P W A g hk D) h_rhs_succ
    have hign_k := condExp_diff_succ_ae_eq_of_latentIgnorability hA hpos hign hY hint hk1 hk ht2
    have h_prev_u0 :
        (P[|staticRegimeEvent A a (k - 1)])[D |
          histSigma W k ⊔ MeasurableSpace.comap U₀ ‹MeasurableSpace 𝒰›]
          =ᵐ[P[|staticRegimeEvent A a (k - 1)]]
        iterCondExp P W A g t k D := by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hign_k h_temp2_u0 ⊢
      exact ae_prev_of_ae_succ_latent hW hU₀ (le_trans hk ht2) hposU stronglyMeasurable_condExp
        ((stronglyMeasurable_iterCondExp P W A g hk D).mono le_sup_left)
        (hign_k.symm.trans h_temp2_u0)
    have h_lhs_prev :
        (P[|staticRegimeEvent A a (k - 1)])[D | histSigma W k]
          =ᵐ[P[|staticRegimeEvent A a (k - 1)]]
        iterCondExp P W A g t k D := by
      have htower := (condExp_condExp_of_le (le_sup_left : histSigma W k ≤ _)
        (sup_le (histSigma_le hW k) hU₀.comap_le)
        (μ := P[|staticRegimeEvent A a (k - 1)]) (f := D)).symm
      have h_id :
          (P[|staticRegimeEvent A a (k - 1)])[iterCondExp P W A g t k D | histSigma W k] =
            iterCondExp P W A g t k D := by
        refine condExp_of_stronglyMeasurable (histSigma_le hW k)
          (stronglyMeasurable_iterCondExp P W A g hk D) ?_
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; exact hiter t ht1 ht2 r (by omega)
      exact htower.trans ((condExp_congr_ae h_prev_u0).trans (Filter.EventuallyEq.of_eq h_id))
    exact h_lhs_prev.trans h_rhs_prev.symm

end AppendixBLemma3

section LinearUnmeasuredConfoundingAndWitness

variable {Ω 𝒲 𝒜 : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableSpace 𝒲] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]

/-- **Linear unmeasured confounding corollary** (Section 5.1,  & Appendix B):
if potential outcomes follow $Y_t(\overline{a}^*)(\omega) = \mu_t(\overline{W}_t(\omega)) +
\theta U_0(\omega) + \varepsilon_t(\omega)$ with time-invariant $\theta \in \mathbb{R}$ and
conditionally mean-zero innovations $\varepsilon_t$ given $(\overline{W}_t, \overline{A}_t =
\overline{a}_t^*, U_0)$, together with latent ignorability and $W_s \perp\!\!\!\perp U_0 \mid
\overline{W}_{s-1}, \overline{A}_{s-1} = \overline{a}_{s-1}^*$, then `SatisfiesParallelTrends`
holds up to horizon $\tau$. -/
theorem satisfiesParallelTrends_of_linear_unmeasured_confounding
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ s, Measurable (W s)} {A : ℕ → Ω → 𝒜} (hA : ∀ s, Measurable (A s))
    {a : ℕ → 𝒜} {U₀ : Ω → ℝ} {hU₀ : Measurable U₀}
    {μ : (s : ℕ) → (Fin (s + 1) → 𝒲) → ℝ} (hμ : ∀ s, Measurable (μ s))
    (θ : ℝ) {ε Y_pot : ℕ → Ω → ℝ} {τ : ℕ}
    (hY_eq : ∀ s ≤ τ, ∀ ω, Y_pot s ω = μ s (hist W s ω) + θ * U₀ ω + ε s ω)
    (hε_meas : ∀ s ≤ τ, Measurable (ε s)) (hε_int : ∀ s ≤ τ, Integrable (ε s) P)
    (hε_zero : ∀ t, 1 ≤ t → t ≤ τ →
      ((P[|staticRegimeEvent A a t])[ε t |
        histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance] =ᵐ[P[|staticRegimeEvent A a t]] 0) ∧
      ((P[|staticRegimeEvent A a t])[ε (t - 1) |
        histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance] =ᵐ[P[|staticRegimeEvent A a t]] 0))
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hposU : ∀ s, 1 ≤ s → s ≤ τ →
      (P[|staticRegimeEvent A a (s - 1)]).trim (sup_le (histSigma_le hW s) hU₀.comap_le) ≪
        (P[|staticRegimeEvent A a s]).trim (sup_le (histSigma_le hW s) hU₀.comap_le))
    (hign : SatisfiesLatentIgnorability P W hW A a U₀ hU₀ Y_pot τ)
    (hcov : SatisfiesCovariateIndepUnmeasured P W hW A a U₀ τ)
    (hint : ∀ s ≤ τ, Integrable (Y_pot s) P)
    (hiter : ∀ s, 1 ≤ s → s ≤ τ →
      IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) s (fun ω ↦ Y_pot s ω - Y_pot (s - 1) ω)) :
    SatisfiesParallelTrends P W A a Y_pot τ := by
  have hY_meas : ∀ s ≤ τ, Measurable (Y_pot s) := fun s hs ↦ by
    have heq : Y_pot s = fun ω ↦ μ s (hist W s ω) + θ * U₀ ω + ε s ω := by
      ext ω; exact hY_eq s hs ω
    rw [heq]
    exact (((hμ s).comp (measurable_hist hW s)).add (measurable_const.mul hU₀)).add (hε_meas s hs)
  have haec : SatisfiesAdditiveEquiConfounding P W A a U₀ Y_pot τ := by
    rw [satisfiesAdditiveEquiConfounding_iff]; intro t ht1 ht2
    have hmU_le : histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance ≤ mΩ :=
      sup_le (histSigma_le hW t) hU₀.comap_le
    let g_t : Ω → ℝ := fun ω ↦ μ t (hist W t ω) - μ (t - 1) (hist W (t - 1) ω)
    have hg_sm : StronglyMeasurable[histSigma W t] g_t := by
      have hm1 : Measurable[histSigma W t] (fun ω ↦ μ t (hist W t ω)) :=
        (hμ t).comp (measurable_hist_histSigma W t)
      have hm2 : Measurable[histSigma W t] (fun ω ↦ μ (t - 1) (hist W (t - 1) ω)) := by
        have hcomp :
            (fun ω ↦ μ (t - 1) (hist W (t - 1) ω)) =
              fun ω ↦ μ (t - 1) (histPrefix (Nat.sub_le t 1) (hist W t ω)) := by ext ω; simp
        rw [hcomp]
        exact ((hμ (t - 1)).comp (measurable_histPrefix (Nat.sub_le t 1))).comp
          (measurable_hist_histSigma W t)
      exact (hm1.sub hm2).stronglyMeasurable
    have hdiff_eq :
        (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) = g_t + fun ω ↦ ε t ω - ε (t - 1) ω := by
      ext ω; simp only [Pi.add_apply, g_t]
      rw [hY_eq t ht2 ω, hY_eq (t - 1) (le_trans (Nat.sub_le t 1) ht2) ω]; ring
    have hε_t_cond : Integrable (ε t) (P[|staticRegimeEvent A a t]) := by
      rw [ProbabilityTheory.cond]
      exact (hε_int t ht2).integrableOn.smul_measure
        (ENNReal.inv_ne_top.mpr (hpos.event_ne_zero ht2))
    have hε_prev_cond : Integrable (ε (t - 1)) (P[|staticRegimeEvent A a t]) := by
      rw [ProbabilityTheory.cond]
      exact (hε_int (t - 1) (le_trans (Nat.sub_le t 1) ht2)).integrableOn.smul_measure
        (ENNReal.inv_ne_top.mpr (hpos.event_ne_zero ht2))
    have hdiff_cond :
        Integrable (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) (P[|staticRegimeEvent A a t]) := by
      rw [ProbabilityTheory.cond]
      exact ((hint t ht2).sub
        (hint (t - 1) (le_trans (Nat.sub_le t 1) ht2))).integrableOn.smul_measure
        (ENNReal.inv_ne_top.mpr (hpos.event_ne_zero ht2))
    have hg_cond : Integrable g_t (P[|staticRegimeEvent A a t]) := by
      have heq : g_t = (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) - fun ω ↦ ε t ω - ε (t - 1) ω := by
        rw [hdiff_eq]; ext ω; simp
      rw [heq]; exact hdiff_cond.sub (hε_t_cond.sub hε_prev_cond)
    have hε_diff_u0 :
        (P[|staticRegimeEvent A a t])[fun ω ↦ ε t ω - ε (t - 1) ω |
          histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance]
          =ᵐ[P[|staticRegimeEvent A a t]] 0 := by
      obtain ⟨h0_t, h0_prev⟩ := hε_zero t ht1 ht2
      filter_upwards [condExp_sub hε_t_cond hε_prev_cond
        (histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance), h0_t, h0_prev] with ω hsub h1 h2
      change (P[|staticRegimeEvent A a t])[ε t - ε (t - 1) |
        histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance] ω = (0 : Ω → ℝ) ω
      rw [hsub, Pi.sub_apply, h1, h2, Pi.zero_apply, sub_self]
    have hε_diff_W :
        (P[|staticRegimeEvent A a t])[fun ω ↦ ε t ω - ε (t - 1) ω | histSigma W t]
          =ᵐ[P[|staticRegimeEvent A a t]] 0 := by
      have htower := (condExp_condExp_of_le (le_sup_left : histSigma W t ≤ _) hmU_le
        (μ := P[|staticRegimeEvent A a t]) (f := fun ω ↦ ε t ω - ε (t - 1) ω)).symm
      refine htower.trans ((condExp_congr_ae hε_diff_u0).trans ?_); rw [condExp_zero]
    rw [hdiff_eq]
    have h_lhs :
        (P[|staticRegimeEvent A a t])[g_t + fun ω ↦ ε t ω - ε (t - 1) ω |
          histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance]
          =ᵐ[P[|staticRegimeEvent A a t]] g_t := by
      refine (condExp_add hg_cond (hε_t_cond.sub hε_prev_cond)
        (histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance)).trans ?_
      rw [condExp_of_stronglyMeasurable hmU_le (hg_sm.mono le_sup_left) hg_cond]
      filter_upwards [hε_diff_u0] with ω hω
      change g_t ω + (P[|staticRegimeEvent A a t])[fun ω ↦ ε t ω - ε (t - 1) ω |
        histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance] ω = g_t ω
      rw [hω, Pi.zero_apply, add_zero]
    have h_rhs :
        (P[|staticRegimeEvent A a t])[g_t + fun ω ↦ ε t ω - ε (t - 1) ω | histSigma W t]
          =ᵐ[P[|staticRegimeEvent A a t]] g_t := by
      refine (condExp_add hg_cond (hε_t_cond.sub hε_prev_cond) (histSigma W t)).trans ?_
      rw [condExp_of_stronglyMeasurable (histSigma_le hW t) hg_sm hg_cond]
      filter_upwards [hε_diff_W] with ω hω
      change g_t ω + (P[|staticRegimeEvent A a t])[fun ω ↦ ε t ω - ε (t - 1) ω |
        histSigma W t] ω = g_t ω
      rw [hω, Pi.zero_apply, add_zero]
    exact h_lhs.trans h_rhs.symm
  exact satisfiesParallelTrends_of_latentConfounding hA hpos hposU haec hign hcov hY_meas hint hiter

/-- Identification of $\mu_t = \mathbb{E}\{Y_t(\overline{a}^*)\}$ by the parallel trends
$g$-formula $\psi_t$ under staggered discontinuation, SUTVA, and linear unmeasured confounding
(Section 5.1,  & Lemma 1). -/
theorem ptGFormulaParam_eq_causalMean_of_linear_unmeasured_confounding
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ s, Measurable (W s)} {A : ℕ → Ω → 𝒜} (hA : ∀ s, Measurable (A s))
    {a : ℕ → 𝒜} {U₀ : Ω → ℝ} {hU₀ : Measurable U₀}
    {μ : (s : ℕ) → (Fin (s + 1) → 𝒲) → ℝ} (hμ : ∀ s, Measurable (μ s))
    (θ : ℝ) {ε Y Y_pot : ℕ → Ω → ℝ} {τ : ℕ}
    (hY_eq : ∀ s ≤ τ, ∀ ω, Y_pot s ω = μ s (hist W s ω) + θ * U₀ ω + ε s ω)
    (hε_meas : ∀ s ≤ τ, Measurable (ε s)) (hε_int : ∀ s ≤ τ, Integrable (ε s) P)
    (hε_zero : ∀ t, 1 ≤ t → t ≤ τ →
      ((P[|staticRegimeEvent A a t])[ε t |
        histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance] =ᵐ[P[|staticRegimeEvent A a t]] 0) ∧
      ((P[|staticRegimeEvent A a t])[ε (t - 1) |
        histSigma W t ⊔ MeasurableSpace.comap U₀ inferInstance] =ᵐ[P[|staticRegimeEvent A a t]] 0))
    (hstag : IsStaggeredDiscontinuation P A a) (hpos : HasSequentialPositivity P W hW A a τ)
    (hposU : ∀ s, 1 ≤ s → s ≤ τ →
      (P[|staticRegimeEvent A a (s - 1)]).trim (sup_le (histSigma_le hW s) hU₀.comap_le) ≪
        (P[|staticRegimeEvent A a s]).trim (sup_le (histSigma_le hW s) hU₀.comap_le))
    (hsutva : SatisfiesSUTVA W A a Y Y_pot τ)
    (hign : SatisfiesLatentIgnorability P W hW A a U₀ hU₀ Y_pot τ)
    (hcov : SatisfiesCovariateIndepUnmeasured P W hW A a U₀ τ)
    (hint : ∀ s ≤ τ, Integrable (Y_pot s) P)
    (hiter : ∀ s, 1 ≤ s → s ≤ τ →
      IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) s (fun ω ↦ Y_pot s ω - Y_pot (s - 1) ω))
    {t : ℕ} (ht : t ≤ τ) :
    ptGFormulaParam P W A a t Y = causalMean P Y_pot t :=
  ptGFormulaParam_eq_causalMean hA hstag hpos hsutva
    (satisfiesParallelTrends_of_linear_unmeasured_confounding hA hμ θ hY_eq hε_meas hε_int
      hε_zero hpos hposU hign hcov hint hiter)
    hint ht

end LinearUnmeasuredConfoundingAndWitness

section LatentConfoundingWitness

/-- Finite sample space $\Omega_{\mathrm{lat}} = \{0, 1\}^3$ for $(U_0, W_1, A_1)$ illustrating
Appendix B and Section 5.1 with $W_0 \equiv \mathrm{false}$ and $A_0 \equiv \mathrm{false}$. -/
abbrev LatentWitnessOmega : Type := Bool × Bool × Bool

/-- Unmeasured baseline confounder $U_0 \in \{0, 1\}$. -/
def latentWitnessU (ω : LatentWitnessOmega) : Bool := ω.1

/-- Time-varying covariate process $W_t \in \{0, 1\}$ ($W_0 \equiv \mathrm{false}$,
$W_1 = \omega_2$). -/
def latentWitnessW (t : ℕ) (ω : LatentWitnessOmega) : Bool :=
  match t with | 1 => ω.2.1 | _ => false

/-- Treatment process $A_t \in \{0, 1\}$ ($A_0 \equiv \mathrm{false}$, $A_1 = \omega_3$). -/
def latentWitnessA (t : ℕ) (ω : LatentWitnessOmega) : Bool :=
  match t with | 1 => ω.2.2 | _ => false

/-- Sustained static intervention plan $\overline{a}^* = \overline{0}$. -/
def latentWitnessPlan : ℕ → Bool := fun _ ↦ false

private def latentBoolInd (b : Bool) : ℝ := if b then 1 else 0

/-- Potential outcome process $Y_t(\overline{0}) = 2 \mathbf{1}_{t \ge 1} W_1 + 4 U_0$ with
time-invariant additive unmeasured confounding by $U_0$. -/
def latentWitnessYPot (t : ℕ) (ω : LatentWitnessOmega) : ℝ :=
  match t with
  | 0 => 4 * latentBoolInd (latentWitnessU ω)
  | _ => 2 * latentBoolInd (latentWitnessW 1 ω) + 4 * latentBoolInd (latentWitnessU ω)

private noncomputable def latentWitnessPA1 (u w1 a1 : Bool) : ℝ :=
  match u, w1, a1 with
  | false, false, false => 3 / 4 | false, false, true => 1 / 4
  | false, true, false => 1 / 2  | false, true, true => 1 / 2
  | true, false, false => 1 / 4  | true, false, true => 3 / 4
  | true, true, false => 1 / 4   | true, true, true => 3 / 4

/-- Joint probability mass function on `LatentWitnessOmega`: $U_0 \sim \mathrm{Bernoulli}(1/2)$,
$W_1 \sim \mathrm{Bernoulli}(1/2)$ independent of $U_0$, and $A_1$ depends on both $U_0$ and
$W_1$. -/
noncomputable def latentWitnessProbMass (ω : LatentWitnessOmega) : ℝ :=
  (1 / 4 : ℝ) * latentWitnessPA1 ω.1 ω.2.1 ω.2.2

private theorem latentWitnessProbMass_nonneg (ω : LatentWitnessOmega) :
    0 ≤ latentWitnessProbMass ω := by
  rcases ω with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [latentWitnessProbMass, latentWitnessPA1] <;> norm_num

private theorem sum_latentWitnessProbMass_univ :
    ∑ ω : LatentWitnessOmega, latentWitnessProbMass ω = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, latentWitnessProbMass, latentWitnessPA1]
  norm_num

/-- Probability measure on `LatentWitnessOmega` generated by `latentWitnessProbMass`. -/
noncomputable def latentWitnessMeasure : Measure LatentWitnessOmega :=
  Measure.sum (fun ω ↦ ENNReal.ofReal (latentWitnessProbMass ω) • Measure.dirac ω)

private theorem latentWitnessMeasure_apply (s : Set LatentWitnessOmega) :
    latentWitnessMeasure s =
      ∑ ω : LatentWitnessOmega,
        s.indicator (fun ω' ↦ ENNReal.ofReal (latentWitnessProbMass ω')) ω := by
  rw [latentWitnessMeasure, Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; by_cases hω : ω ∈ s <;> simp [hω]

private theorem latentWitnessMeasure_isProb : IsProbabilityMeasure latentWitnessMeasure where
  measure_univ := by
    rw [latentWitnessMeasure_apply]
    simp only [indicator_univ, ← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦
      latentWitnessProbMass_nonneg ω), sum_latentWitnessProbMass_univ, ENNReal.ofReal_one]

private theorem latentWitnessMeasure_integral (f : LatentWitnessOmega → ℝ) :
    ∫ ω, f ω ∂latentWitnessMeasure = ∑ ω : LatentWitnessOmega, latentWitnessProbMass ω * f ω := by
  have _ := latentWitnessMeasure_isProb
  have _ : IsFiniteMeasure (Measure.sum
      (fun ω ↦ ENNReal.ofReal (latentWitnessProbMass ω) • Measure.dirac ω)) := by
    rw [← latentWitnessMeasure]; exact inferInstance
  rw [latentWitnessMeasure, integral_sum_measure Integrable.of_finite, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (latentWitnessProbMass_nonneg ω)]

private theorem latentWitness_condExp_indicator_eq_const (E : Set LatentWitnessOmega) (c : ℝ)
    (hsum : ∀ R : Set (Fin 1 → Bool),
      (∑ ω : LatentWitnessOmega,
        ((hist latentWitnessW 0 ⁻¹' R) ∩ E).indicator (fun _ ↦ latentWitnessProbMass ω) ω) =
      (∑ ω : LatentWitnessOmega,
        (hist latentWitnessW 0 ⁻¹' R).indicator (fun _ ↦ latentWitnessProbMass ω * c) ω)) :
    (latentWitnessMeasure⟦E | histSigma latentWitnessW 0⟧) =ᵐ[latentWitnessMeasure] fun _ ↦ c := by
  have _ := latentWitnessMeasure_isProb
  have hW0 : Measurable (hist latentWitnessW 0) := measurable_of_finite _
  refine (ae_eq_condExp_of_forall_setIntegral_eq hW0.comap_le
    ((integrable_indicator_iff (MeasurableSet.of_discrete)).2 integrableOn_const)
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun S hS _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rcases hS with ⟨R, _, rfl⟩
  have h1 :
      ∫ ω in hist latentWitnessW 0 ⁻¹' R, (fun _ : LatentWitnessOmega ↦ c) ω ∂latentWitnessMeasure =
        ∑ ω : LatentWitnessOmega,
          (hist latentWitnessW 0 ⁻¹' R).indicator (fun _ ↦ latentWitnessProbMass ω * c) ω := by
    rw [← integral_indicator (MeasurableSet.of_discrete), latentWitnessMeasure_integral]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ hist latentWitnessW 0 ⁻¹' R <;> simp [hω]
  have h2 :
      ∫ ω in hist latentWitnessW 0 ⁻¹' R, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂latentWitnessMeasure =
        ∑ ω : LatentWitnessOmega,
          ((hist latentWitnessW 0 ⁻¹' R) ∩ E).indicator (fun _ ↦ latentWitnessProbMass ω) ω := by
    rw [← integral_indicator (MeasurableSet.of_discrete), latentWitnessMeasure_integral]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hωR : ω ∈ hist latentWitnessW 0 ⁻¹' R <;> by_cases hωE : ω ∈ E <;> simp [hωR, hωE]
  rw [h1, h2]; exact (hsum R).symm

/-- `LatentWitnessOmega` is a standard Borel space. -/
theorem standardBorelSpace_latentWitness : StandardBorelSpace LatentWitnessOmega :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Non-vacuity verification of Appendix B on `LatentWitnessOmega` / `latentWitnessMeasure`:
all three latent confounding assumptions (`SatisfiesAdditiveEquiConfounding`,
`SatisfiesLatentIgnorability`, `SatisfiesCovariateIndepUnmeasured`) hold jointly while $U_0$
confounds both $A_1$ and $Y_1(\overline{0})$. -/
theorem latentWitness_assumptions :
    SatisfiesAdditiveEquiConfounding latentWitnessMeasure latentWitnessW latentWitnessA
      latentWitnessPlan latentWitnessU latentWitnessYPot 1 ∧
    @SatisfiesLatentIgnorability LatentWitnessOmega Bool Bool Bool _
      standardBorelSpace_latentWitness _ _ _
      latentWitnessMeasure latentWitnessW (fun _ ↦ measurable_of_finite _)
      latentWitnessA latentWitnessPlan latentWitnessU (measurable_of_finite _)
      latentWitnessYPot 1 ∧
    @SatisfiesCovariateIndepUnmeasured LatentWitnessOmega Bool Bool Bool _
      standardBorelSpace_latentWitness _ _
      latentWitnessMeasure latentWitnessW (fun _ ↦ measurable_of_finite _)
      latentWitnessA latentWitnessPlan latentWitnessU 1 := by
  classical
  have _ := latentWitnessMeasure_isProb
  have hW : ∀ s, Measurable (latentWitnessW s) := fun _ ↦ measurable_of_finite _
  have hU : Measurable latentWitnessU := measurable_of_finite _
  have hE0_univ : staticRegimeEvent latentWitnessA latentWitnessPlan 0 = univ := by
    ext ω; simp only [mem_staticRegimeEvent_iff, mem_univ, iff_true]
    intro i; obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2); rfl
  have hE1_eq :
      staticRegimeEvent latentWitnessA latentWitnessPlan 1 =
        {ω : LatentWitnessOmega | ω.2.2 = false} := by
    ext ω; simp only [mem_staticRegimeEvent_iff, mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h ⟨i, hi⟩ ↦ by interval_cases i <;> first | rfl | exact h⟩
    simpa [latentWitnessA, latentWitnessPlan] using h ⟨1, by omega⟩
  have hcE1 : latentWitnessMeasure (staticRegimeEvent latentWitnessA latentWitnessPlan 1) ≠ 0 := by
    rw [latentWitnessMeasure_apply, hE1_eq]
    simp only [indicator_apply, mem_ofPred_eq, Fintype.sum_prod_type, Fintype.sum_bool,
      latentWitnessProbMass, latentWitnessPA1]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesAdditiveEquiConfounding_iff]
    intro t ht1 ht2; obtain rfl : t = 1 := by omega
    have _ := cond_isProbabilityMeasure hcE1
    have hdiff_eq :
        (fun ω ↦ latentWitnessYPot 1 ω - latentWitnessYPot 0 ω) =
          fun ω ↦ 2 * latentBoolInd (latentWitnessW 1 ω) := by
      ext ω; simp only [latentWitnessYPot]; ring
    have hsm : StronglyMeasurable[histSigma latentWitnessW 1]
        (fun ω ↦ latentWitnessYPot 1 ω - latentWitnessYPot 0 ω) := by
      rw [hdiff_eq]
      exact stronglyMeasurable_const.mul ((measurable_of_finite latentBoolInd).comp
        (measurable_coord_histSigma latentWitnessW (le_refl 1))).stronglyMeasurable
    have hmU_le : histSigma latentWitnessW 1 ⊔ MeasurableSpace.comap latentWitnessU inferInstance ≤
        (inferInstance : MeasurableSpace LatentWitnessOmega) :=
      sup_le (histSigma_le hW 1) hU.comap_le
    rw [condExp_of_stronglyMeasurable hmU_le (hsm.mono le_sup_left) Integrable.of_finite,
      condExp_of_stronglyMeasurable (histSigma_le hW 1) hsm Integrable.of_finite]
  · rw [satisfiesLatentIgnorability_iff]
    intro t ht1 ht2 k hk1 hkt
    have ht_eq : t = 1 := by omega
    have hk_eq : k = 1 := by omega
    subst ht_eq hk_eq
    simp only [Nat.sub_self]
    have hE0_ne :
        latentWitnessMeasure (staticRegimeEvent latentWitnessA latentWitnessPlan 0) ≠ 0 := by
      rw [hE0_univ, measure_univ]; exact one_ne_zero
    have _ := cond_isProbabilityMeasure hE0_ne
    have hmU_le : histSigma latentWitnessW 1 ⊔ MeasurableSpace.comap latentWitnessU inferInstance ≤
        (inferInstance : MeasurableSpace LatentWitnessOmega) :=
      sup_le (histSigma_le hW 1) hU.comap_le
    have hpair_meas :
        @Measurable LatentWitnessOmega (ℝ × ℝ)
          (histSigma latentWitnessW 1 ⊔ MeasurableSpace.comap latentWitnessU inferInstance)
          inferInstance (fun ω ↦ (latentWitnessYPot 1 ω, latentWitnessYPot 0 ω)) := by
      let fPair : ((Fin 2 → Bool) × Bool) → ℝ × ℝ := fun p ↦
        (2 * latentBoolInd (p.1 1) + 4 * latentBoolInd p.2, 4 * latentBoolInd p.2)
      have heq : (fun ω ↦ (latentWitnessYPot 1 ω, latentWitnessYPot 0 ω)) =
          fun ω ↦ fPair (hist latentWitnessW 1 ω, latentWitnessU ω) := by
        ext ω <;> simp [fPair, latentWitnessYPot]
      rw [heq]
      exact (measurable_of_finite fPair).comp
        (((measurable_hist_histSigma latentWitnessW 1).mono le_sup_left le_rfl).prodMk
          ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl))
    exact @condIndepFun_of_measurable_left LatentWitnessOmega (ℝ × ℝ) Bool
      (histSigma latentWitnessW 1 ⊔ MeasurableSpace.comap latentWitnessU inferInstance)
      inferInstance standardBorelSpace_latentWitness hmU_le
      (latentWitnessMeasure[|staticRegimeEvent latentWitnessA latentWitnessPlan 0]) _
      inferInstance inferInstance _ (latentWitnessA 1) hpair_meas (measurable_of_finite _)
  · rw [satisfiesCovariateIndepUnmeasured_iff]
    intro s hs1 hs2; obtain rfl : s = 1 := by omega
    have hcond0 :
        latentWitnessMeasure[|staticRegimeEvent latentWitnessA latentWitnessPlan 0] =
          latentWitnessMeasure := by rw [hE0_univ, cond_univ]
    suffices h : @CondIndepFun LatentWitnessOmega
        (histSigma latentWitnessW 0) inferInstance standardBorelSpace_latentWitness
        (histSigma_le hW 0) Bool Bool inferInstance inferInstance
        (latentWitnessW 1) latentWitnessU latentWitnessMeasure _ by
      change @CondIndepFun LatentWitnessOmega
        (histSigma latentWitnessW 0) inferInstance standardBorelSpace_latentWitness
        (histSigma_le hW 0) Bool Bool inferInstance inferInstance
        (latentWitnessW 1) latentWitnessU
        (latentWitnessMeasure[|staticRegimeEvent latentWitnessA latentWitnessPlan 0]) _
      convert h using 2
    refine (@condIndepFun_iff_condExp_inter_preimage_eq_mul LatentWitnessOmega Bool Bool
      (histSigma latentWitnessW 0) inferInstance standardBorelSpace_latentWitness
      (histSigma_le hW 0) latentWitnessMeasure _
      (latentWitnessW 1) latentWitnessU inferInstance inferInstance (hW 1) hU).mpr fun S T _ _ ↦ ?_
    have hhist0 : ∀ ω : LatentWitnessOmega, hist latentWitnessW 0 ω = fun _ : Fin 1 ↦ false := by
      intro ω; ext i; obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2); rfl
    have hce_W1 :
        (latentWitnessMeasure⟦latentWitnessW 1 ⁻¹' S | histSigma latentWitnessW 0⟧)
          =ᵐ[latentWitnessMeasure]
        fun _ ↦ (if false ∈ S then (1 / 2 : ℝ) else 0) + (if true ∈ S then 1 / 2 else 0) := by
      refine latentWitness_condExp_indicator_eq_const (latentWitnessW 1 ⁻¹' S) _ fun R ↦ ?_
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, indicator_apply, Set.mem_inter_iff,
        Set.mem_preimage, hhist0, latentWitnessProbMass, latentWitnessPA1, latentWitnessW]
      by_cases hR : (fun _ : Fin 1 ↦ false) ∈ R <;>
        by_cases hS0 : false ∈ S <;> by_cases hS1 : true ∈ S <;> simp [hR, hS0, hS1] <;> norm_num
    have hce_U :
        (latentWitnessMeasure⟦latentWitnessU ⁻¹' T | histSigma latentWitnessW 0⟧)
          =ᵐ[latentWitnessMeasure]
        fun _ ↦ (if false ∈ T then (1 / 2 : ℝ) else 0) + (if true ∈ T then 1 / 2 else 0) := by
      refine latentWitness_condExp_indicator_eq_const (latentWitnessU ⁻¹' T) _ fun R ↦ ?_
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, indicator_apply, Set.mem_inter_iff,
        Set.mem_preimage, hhist0, latentWitnessProbMass, latentWitnessPA1, latentWitnessU]
      by_cases hR : (fun _ : Fin 1 ↦ false) ∈ R <;>
        by_cases hT0 : false ∈ T <;> by_cases hT1 : true ∈ T <;> simp [hR, hT0, hT1] <;> norm_num
    have hce_inter :
        (latentWitnessMeasure⟦latentWitnessW 1 ⁻¹' S ∩ latentWitnessU ⁻¹' T |
          histSigma latentWitnessW 0⟧) =ᵐ[latentWitnessMeasure]
        fun _ ↦
          ((if false ∈ S then (1 / 2 : ℝ) else 0) + (if true ∈ S then 1 / 2 else 0)) *
          ((if false ∈ T then (1 / 2 : ℝ) else 0) + (if true ∈ T then 1 / 2 else 0)) := by
      refine latentWitness_condExp_indicator_eq_const
        (latentWitnessW 1 ⁻¹' S ∩ latentWitnessU ⁻¹' T) _ fun R ↦ ?_
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, indicator_apply, Set.mem_inter_iff,
        Set.mem_preimage, hhist0, latentWitnessProbMass, latentWitnessPA1, latentWitnessW,
        latentWitnessU]
      by_cases hR : (fun _ : Fin 1 ↦ false) ∈ R <;>
        by_cases hS0 : false ∈ S <;> by_cases hS1 : true ∈ S <;>
        by_cases hT0 : false ∈ T <;> by_cases hT1 : true ∈ T <;>
        simp [hR, hS0, hS1, hT0, hT1] <;> norm_num
    filter_upwards [hce_inter, hce_W1, hce_U] with ω h1 h2 h3
    change (latentWitnessMeasure⟦latentWitnessW 1 ⁻¹' S ∩ latentWitnessU ⁻¹' T |
        histSigma latentWitnessW 0⟧) ω =
      (latentWitnessMeasure⟦latentWitnessW 1 ⁻¹' S | histSigma latentWitnessW 0⟧) ω *
        (latentWitnessMeasure⟦latentWitnessU ⁻¹' T | histSigma latentWitnessW 0⟧) ω
    rw [h1, h2, h3]

end LatentConfoundingWitness

end

end Papers.arxiv_2206_05788
