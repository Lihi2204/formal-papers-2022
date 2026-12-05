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

/-!
# Extensions: Violations of Parallel Trends and Dynamic Treatment Regimes

Formalizes Section 7 of Renson et al. (`arXiv:2206.05788v1`):
1. **Dynamic treatment regimes** (Section 7.2): dynamic SUTVA (`SatisfiesSUTVADyn`, Assumption 4),
   dynamic sequential positivity (`HasSequentialPositivityDyn` from `Defs.lean`, Assumption 5),
   dynamic parallel trends (`SatisfiesParallelTrendsDyn`, Assumption 6), and identification of
   the dynamic parallel trends $g$-formula $\psi_t^g = \mathbb{E}\{Y_t(\overline{g})\}$
   (`ptGFormulaParamDyn_eq_causalMeanDyn`, Lemma 2).
2. **Violations of parallel trends and sensitivity analysis** (Section 7.1): parallel trends
   violation bias $\Delta(\overline{w}_k, t)$ (`ptViolationBias`), sensitivity-adjusted
   functional $\psi_t'$ (`ptSensitivityParam`), shifted $g$-formula functional $\phi_{j,k}'$
   (`shiftedGFormulaParam`), sensitivity identification $\psi_t' = \mu_t$ without parallel trends
   (`ptSensitivityParam_eq_causalMean`), zero-bias reduction
   (`ptSensitivityParam_zero_eq_ptGFormulaParam`), and the shifted $g$-formula decomposition
   $\psi_t' = \phi_{0,0} + \sum_{k=1}^t (\phi_{k,k}' - \phi_{k-1,k})$
   (`ptSensitivityParam_eq_sum_shiftedGFormulaParam`).

## Main declarations

- `Papers.arxiv_2206_05788.SatisfiesSUTVADyn`
- `Papers.arxiv_2206_05788.SatisfiesParallelTrendsDyn`
- `Papers.arxiv_2206_05788.ptGFormulaParamDyn_eq_causalMeanDyn`
- `Papers.arxiv_2206_05788.ptViolationBias`
- `Papers.arxiv_2206_05788.ptSensitivityParam`
- `Papers.arxiv_2206_05788.shiftedGFormulaParam`
- `Papers.arxiv_2206_05788.ptSensitivityParam_eq_causalMean`
- `Papers.arxiv_2206_05788.ptSensitivityParam_zero_eq_ptGFormulaParam`
- `Papers.arxiv_2206_05788.ptSensitivityParam_eq_sum_shiftedGFormulaParam`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.05788v1`), Section 7:
- Section 7.1: sensitivity bias $\Delta(\overline{w}_k, t)$, sensitivity parameter $\psi_t'$,
  shifted $g$-formula $\phi_{j,k}'$, identification $\mu_t = \psi_t'$, and decomposition
  $\psi_t' = \phi_{0,0} + \sum_{k=1}^t (\phi_{k,k}' - \phi_{k-1,k})$.
- Section 7.2:  (Assumption 4),  (Assumption 5),
   (Assumption 6), and  (Lemma 2).

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace Papers.arxiv_2206_05788

@[expose] public section

section DynamicRegimes

variable {Ω 𝒲 𝒜 : Type*}

/-- **SUTVA for dynamic regimes** (Assumption 4): if observed treatments through time $t$ agree
with the dynamic regime $\overline{g}$, then $Y_t = Y_t(\overline{g})$ for all $t \le \tau$. -/
def SatisfiesSUTVADyn (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜)
    (Y : ℕ → Ω → ℝ) (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) : Prop :=
  ∀ t ≤ τ, ∀ ω ∈ regimeEvent W A g t, Y t ω = Y_pot t ω

/-- Definitional equation for `SatisfiesSUTVADyn`. -/
theorem satisfiesSUTVADyn_def (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜)
    (Y : ℕ → Ω → ℝ) (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesSUTVADyn W A g Y Y_pot τ =
      (∀ t ≤ τ, ∀ ω ∈ regimeEvent W A g t, Y t ω = Y_pot t ω) := rfl

/-- Characterization of `SatisfiesSUTVADyn`. -/
@[simp] theorem satisfiesSUTVADyn_iff (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜)
    (Y : ℕ → Ω → ℝ) (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesSUTVADyn W A g Y Y_pot τ ↔
      ∀ t ≤ τ, ∀ ω ∈ regimeEvent W A g t, Y t ω = Y_pot t ω := Iff.rfl

/-- **Parallel trends for dynamic regimes** (Assumption 6): for $1 \le t \le \tau$ and $k \le t$,
conditional on $\overline{W}_k$, the mean potential outcome trend $Y_t(\overline{g}) -
Y_{t-1}(\overline{g})$ among units adhering to $\overline{g}$ through time $k - 1$ coincides
almost everywhere with that among units adhering through time $k$. -/
def SatisfiesParallelTrendsDyn [MeasurableSpace Ω] [MeasurableSpace 𝒲] (P : Measure Ω)
    (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜)
    (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ τ → ∀ k ≤ t,
    (P[|regimeEvent W A g (k - 1)])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]
      =ᵐ[P[|regimeEvent W A g (k - 1)]]
    (P[|regimeEvent W A g k])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]

/-- Definitional equation for `SatisfiesParallelTrendsDyn`. -/
theorem satisfiesParallelTrendsDyn_def [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜)
    (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesParallelTrendsDyn P W A g Y_pot τ =
      (∀ t, 1 ≤ t → t ≤ τ → ∀ k ≤ t,
        (P[|regimeEvent W A g (k - 1)])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]
          =ᵐ[P[|regimeEvent W A g (k - 1)]]
        (P[|regimeEvent W A g k])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]) :=
  rfl

/-- Characterization of `SatisfiesParallelTrendsDyn`. -/
@[simp] theorem satisfiesParallelTrendsDyn_iff [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜)
    (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesParallelTrendsDyn P W A g Y_pot τ ↔
      ∀ t, 1 ≤ t → t ≤ τ → ∀ k ≤ t,
        (P[|regimeEvent W A g (k - 1)])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]
          =ᵐ[P[|regimeEvent W A g (k - 1)]]
        (P[|regimeEvent W A g k])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k] :=
  Iff.rfl

end DynamicRegimes

section SensitivityDefinitions

variable {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]

/-- Parallel trends violation bias $\Delta(\overline{w}_k, t)$ for a static intervention plan
$\overline{a}^*$, quantifying the discrepancy between conditional potential outcome trends under
$\{\overline{A}_{k-1} = \overline{a}_{k-1}^*\}$ and $\{\overline{A}_k = \overline{a}_k^*\}$
given covariate history $\overline{W}_k$. -/
noncomputable def ptViolationBias (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Y_pot : ℕ → Ω → ℝ) (k t : ℕ) (ω : Ω) : ℝ :=
  (P[|staticRegimeEvent A a (k - 1)])[fun ω' ↦ Y_pot t ω' - Y_pot (t - 1) ω' | histSigma W k] ω -
    (P[|staticRegimeEvent A a k])[fun ω' ↦ Y_pot t ω' - Y_pot (t - 1) ω' | histSigma W k] ω

/-- Definitional equation for `ptViolationBias`. -/
theorem ptViolationBias_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Y_pot : ℕ → Ω → ℝ) (k t : ℕ) (ω : Ω) :
    ptViolationBias P W A a Y_pot k t ω =
      (P[|staticRegimeEvent A a (k - 1)])[fun ω' ↦ Y_pot t ω' - Y_pot (t - 1) ω' |
        histSigma W k] ω -
      (P[|staticRegimeEvent A a k])[fun ω' ↦ Y_pot t ω' - Y_pot (t - 1) ω' |
        histSigma W k] ω := rfl

/-- Sensitivity-adjusted parallel trends $g$-formula functional $\psi_t'$ incorporating
cumulative deviation terms $\sum_{m=1}^k \Delta(\overline{W}_m, k)$. -/
noncomputable def ptSensitivityParam (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Δ : ℕ → ℕ → Ω → ℝ) (t : ℕ) (Y : ℕ → Ω → ℝ) : ℝ :=
  (∫ ω, Y 0 ω ∂P) +
    ∑ k ∈ Finset.Icc 1 t, seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) k
      (fun ω ↦ (Y k ω - Y (k - 1) ω) + ∑ m ∈ Finset.Icc 1 k, Δ m k ω)

/-- Definitional equation for `ptSensitivityParam`. -/
theorem ptSensitivityParam_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Δ : ℕ → ℕ → Ω → ℝ) (t : ℕ) (Y : ℕ → Ω → ℝ) :
    ptSensitivityParam P W A a Δ t Y =
      (∫ ω, Y 0 ω ∂P) +
        ∑ k ∈ Finset.Icc 1 t, seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) k
          (fun ω ↦ (Y k ω - Y (k - 1) ω) + ∑ m ∈ Finset.Icc 1 k, Δ m k ω) := rfl

/-- At $t = 0$, $\psi_0' = \mathbb{E}(Y_0)$. -/
@[simp] theorem ptSensitivityParam_zero (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Δ : ℕ → ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ) :
    ptSensitivityParam P W A a Δ 0 Y = ∫ ω, Y 0 ω ∂P := by
  simp [ptSensitivityParam_def]

/-- Shifted $g$-formula functional $\phi_{j,k}'$ for sensitivity analysis, obtained by replacing
the outcome $Y_j$ in $\phi_{j,k}$ with $Y_j + \sum_{m=1}^k \Delta(\overline{W}_m, k)$. -/
noncomputable def shiftedGFormulaParam (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Δ : ℕ → ℕ → Ω → ℝ) (j k : ℕ) (Y : ℕ → Ω → ℝ) : ℝ :=
  seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) k
    (fun ω ↦ Y j ω + ∑ m ∈ Finset.Icc 1 k, Δ m k ω)

/-- Definitional equation for `shiftedGFormulaParam`. -/
theorem shiftedGFormulaParam_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Δ : ℕ → ℕ → Ω → ℝ) (j k : ℕ) (Y : ℕ → Ω → ℝ) :
    shiftedGFormulaParam P W A a Δ j k Y =
      seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) k
        (fun ω ↦ Y j ω + ∑ m ∈ Finset.Icc 1 k, Δ m k ω) := rfl

/-- When $\Delta = 0$, the shifted $g$-formula $\phi_{j,k}'$ reduces to the standard
$g$-formula $\phi_{j,k}$. -/
@[simp] theorem shiftedGFormulaParam_zero_bias (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (j k : ℕ) (Y : ℕ → Ω → ℝ) :
    shiftedGFormulaParam P W A a 0 j k Y = gFormulaParam P W A a j k Y := by
  simp [shiftedGFormulaParam_def, gFormulaParam_def, gFormulaParamDyn_def]

end SensitivityDefinitions

end

public section

section HelperLemmas

variable {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]

/-- One-step conditional expectation discrepancy at stage $m$ for a random variable $D$ under a
dynamic regime $\overline{g}$. -/
private noncomputable def condExpStepDiff (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (D : Ω → ℝ) (m : ℕ) : Ω → ℝ :=
  (P[|regimeEvent W A g (m - 1)])[D | histSigma W m] -
    (P[|regimeEvent W A g m])[D | histSigma W m]

/-- Partial cumulative sum of conditional expectation discrepancies up to stage $m$. -/
private noncomputable def condExpBiasSum (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (D : Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ r ∈ Finset.Icc 1 m, condExpStepDiff P W A g D r ω

private theorem stronglyMeasurable_condExpStepDiff (P : Measure Ω) (W : ℕ → Ω → 𝒲)
    (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜) (D : Ω → ℝ) (r : ℕ) :
    StronglyMeasurable[histSigma W r] (condExpStepDiff P W A g D r) :=
  stronglyMeasurable_condExp.sub stronglyMeasurable_condExp

private theorem stronglyMeasurable_condExpBiasSum (P : Measure Ω) (W : ℕ → Ω → 𝒲)
    (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜) (D : Ω → ℝ) (m : ℕ) :
    StronglyMeasurable[histSigma W m] (condExpBiasSum P W A g D m) := by
  unfold condExpBiasSum
  refine Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 m) fun r hr ↦ ?_
  have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
  exact (stronglyMeasurable_condExpStepDiff P W A g D r).mono (histSigma_mono W hrm)

private theorem integrable_cond_of_integrable {P : Measure Ω}
    {E : Set Ω} (hE : P E ≠ 0) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable f (P[|E]) :=
  hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hE)

private theorem integrable_cond_of_subset {P : Measure Ω} [IsFiniteMeasure P]
    {E₁ E₂ : Set Ω} (hsub : E₁ ⊆ E₂) (hE₁ : P E₁ ≠ 0) (hE₂ : P E₂ ≠ 0) {f : Ω → ℝ}
    (hf : Integrable f (P[|E₂])) :
    Integrable f (P[|E₁]) := by
  have hinv_ne_zero : (P E₂)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P E₂)
  have hinv_ne_top : (P E₂)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hE₂
  have hf_res₂ : Integrable f (P.restrict E₂) :=
    (integrable_smul_measure hinv_ne_zero hinv_ne_top).mp hf
  have hf_res₁ : Integrable f (P.restrict E₁) :=
    hf_res₂.mono_measure (Measure.restrict_mono hsub le_rfl)
  exact hf_res₁.smul_measure (ENNReal.inv_ne_top.mpr hE₁)

private theorem cond_absolutelyContinuous_of_subset {P : Measure Ω} [IsFiniteMeasure P]
    {E₁ E₂ : Set Ω} (hsub : E₁ ⊆ E₂) :
    P[|E₁] ≪ P[|E₂] := by
  refine Measure.AbsolutelyContinuous.mk fun S _ hS ↦ ?_
  simp only [ProbabilityTheory.cond, smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.inv_eq_zero, measure_ne_top P E₂, false_or] at hS ⊢
  right
  have hle : (P.restrict E₁) S ≤ (P.restrict E₂) S := Measure.restrict_mono hsub le_rfl S
  exact le_antisymm (hle.trans hS.le) zero_le

private theorem integrable_condExpBiasSum {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    {τ m : ℕ} (hm : m ≤ τ) (hpos : HasSequentialPositivityDyn P W hW A g τ) (D : Ω → ℝ) :
    Integrable (condExpBiasSum P W A g D m) (P[|regimeEvent W A g m]) := by
  have hterm : ∀ r ∈ Finset.Icc 1 m,
      Integrable (condExpStepDiff P W A g D r) (P[|regimeEvent W A g m]) := by
    intro r hr
    have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
    have h1 : Integrable ((P[|regimeEvent W A g (r - 1)])[D | histSigma W r])
        (P[|regimeEvent W A g m]) :=
      integrable_cond_of_subset (regimeEvent_anti W A g (by omega))
        (hpos.event_ne_zero hm) (hpos.event_ne_zero (by omega)) integrable_condExp
    have h2 : Integrable ((P[|regimeEvent W A g r])[D | histSigma W r])
        (P[|regimeEvent W A g m]) :=
      integrable_cond_of_subset (regimeEvent_anti W A g hrm)
        (hpos.event_ne_zero hm) (hpos.event_ne_zero (le_trans hrm hm)) integrable_condExp
    exact h1.sub h2
  have hsum : ∀ s : Finset ℕ, (∀ r ∈ s, Integrable (condExpStepDiff P W A g D r)
      (P[|regimeEvent W A g m])) →
      Integrable (fun ω ↦ ∑ r ∈ s, condExpStepDiff P W A g D r ω)
        (P[|regimeEvent W A g m]) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
        intro hs
        have hstep : (fun ω ↦ ∑ r ∈ insert a s, condExpStepDiff P W A g D r ω) =
            fun ω ↦ condExpStepDiff P W A g D a ω + ∑ r ∈ s, condExpStepDiff P W A g D r ω := by
          ext ω; exact Finset.sum_insert ha
        rw [hstep]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))
  exact hsum (Finset.Icc 1 m) hterm

/-- Backward induction step: adding `condExpBiasSum P W A g D k` cancels the regime-conditioning
shifts at each stage $m = k - d$ down to $m = 0$. -/
private theorem iterCondExp_add_bias_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    {τ k : ℕ} (hk : k ≤ τ) (hpos : HasSequentialPositivityDyn P W hW A g τ)
    {D : Ω → ℝ} (hD : Integrable D P) :
    ∀ d ≤ k,
      iterCondExp P W A g k (k - d) (fun ω ↦ D ω + condExpBiasSum P W A g D k ω)
        =ᵐ[P[|regimeEvent W A g (k - d)]]
        fun ω ↦ (P[|regimeEvent W A g (k - d)])[D | histSigma W (k - d)] ω +
          condExpBiasSum P W A g D (k - d) ω := by
  intro d hd
  induction d with
  | zero =>
      simp only [Nat.sub_zero]
      have hprob_k : IsProbabilityMeasure (P[|regimeEvent W A g k]) :=
        hpos.isProbabilityMeasure_cond hk
      have hDk : Integrable D (P[|regimeEvent W A g k]) :=
        integrable_cond_of_integrable (hpos.event_ne_zero hk) hD
      have hBk : Integrable (condExpBiasSum P W A g D k) (P[|regimeEvent W A g k]) :=
        integrable_condExpBiasSum hk hpos D
      rw [iterCondExp_eq_condExp P W A g le_rfl _, iterCondExp_succ_self]
      refine (condExp_add hDk hBk (histSigma W k)).trans ?_
      have hfix : (P[|regimeEvent W A g k])[condExpBiasSum P W A g D k | histSigma W k] =
          condExpBiasSum P W A g D k :=
        condExp_of_stronglyMeasurable (histSigma_le hW k)
          (stronglyMeasurable_condExpBiasSum P W A g D k) hBk
      filter_upwards with ω
      simp [hfix]
  | succ d ih =>
      set m := k - (d + 1)
      have hm1 : k - d = m + 1 := by omega
      have hm1_le_k : m + 1 ≤ k := by omega
      have hm1_le_τ : m + 1 ≤ τ := le_trans hm1_le_k hk
      have hm_le_k : m ≤ k := Nat.le_of_succ_le hm1_le_k
      have hm_le_τ : m ≤ τ := le_trans hm_le_k hk
      have hprob_m : IsProbabilityMeasure (P[|regimeEvent W A g m]) :=
        hpos.isProbabilityMeasure_cond hm_le_τ
      have hih : iterCondExp P W A g k (m + 1) (fun ω ↦ D ω + condExpBiasSum P W A g D k ω)
          =ᵐ[P[|regimeEvent W A g (m + 1)]]
          fun ω ↦ (P[|regimeEvent W A g (m + 1)])[D | histSigma W (m + 1)] ω +
            condExpBiasSum P W A g D (m + 1) ω := by
        simpa only [hm1] using ih (Nat.le_of_succ_le hd)
      have hcancel : (fun ω ↦ (P[|regimeEvent W A g (m + 1)])[D | histSigma W (m + 1)] ω +
          condExpBiasSum P W A g D (m + 1) ω) =
          fun ω ↦ (P[|regimeEvent W A g m])[D | histSigma W (m + 1)] ω +
            condExpBiasSum P W A g D m ω := by
        ext ω
        simp only [condExpBiasSum, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
          condExpStepDiff, Pi.sub_apply, Nat.add_sub_cancel]
        ring
      rw [hcancel] at hih
      have hsm_lhs : StronglyMeasurable[histSigma W (m + 1)]
          (iterCondExp P W A g k (m + 1) (fun ω ↦ D ω + condExpBiasSum P W A g D k ω)) :=
        stronglyMeasurable_iterCondExp P W A g hm1_le_k _
      have hsm_rhs : StronglyMeasurable[histSigma W (m + 1)]
          (fun ω ↦ (P[|regimeEvent W A g m])[D | histSigma W (m + 1)] ω +
            condExpBiasSum P W A g D m ω) :=
        stronglyMeasurable_condExp.add
          ((stronglyMeasurable_condExpBiasSum P W A g D m).mono
            (histSigma_mono W (Nat.le_succ m)))
      have hae_m : iterCondExp P W A g k (m + 1) (fun ω ↦ D ω + condExpBiasSum P W A g D k ω)
          =ᵐ[P[|regimeEvent W A g m]]
          fun ω ↦ (P[|regimeEvent W A g m])[D | histSigma W (m + 1)] ω +
            condExpBiasSum P W A g D m ω :=
        hpos.ae_prev_of_ae_succ hm1_le_τ hsm_lhs hsm_rhs hih
      have hBm : Integrable (condExpBiasSum P W A g D m) (P[|regimeEvent W A g m]) :=
        integrable_condExpBiasSum hm_le_τ hpos D
      have hfix : (P[|regimeEvent W A g m])[condExpBiasSum P W A g D m | histSigma W m] =
          condExpBiasSum P W A g D m :=
        condExp_of_stronglyMeasurable (histSigma_le hW m)
          (stronglyMeasurable_condExpBiasSum P W A g D m) hBm
      have htower :
          (P[|regimeEvent W A g m])[(P[|regimeEvent W A g m])[D | histSigma W (m + 1)] |
            histSigma W m]
          =ᵐ[P[|regimeEvent W A g m]]
          (P[|regimeEvent W A g m])[D | histSigma W m] :=
        condExp_condExp_of_le (histSigma_mono W (Nat.le_succ m)) (histSigma_le hW (m + 1))
      rw [iterCondExp_eq_condExp P W A g hm_le_k _]
      refine (condExp_congr_ae hae_m).trans ?_
      refine (condExp_add integrable_condExp hBm (histSigma W m)).trans ?_
      filter_upwards [htower] with ω hω
      simp [hω, hfix]

/-- Master identification identity: under staggered discontinuation and sequential positivity,
adding the cumulative conditional expectation discrepancy $\sum_{r=1}^k \Delta_D(r, k)$ to an
integrable random variable $D$ recovers its unconditional expectation $\mathbb{E}[D]$. -/
private theorem seqGFormulaTerm_add_bias_eq_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    {τ k : ℕ} (hk : k ≤ τ)
    (hE0 : MeasurableSet (regimeEvent W A g 0))
    (hstag : IsStaggeredDiscontinuationDyn P W A g)
    (hpos : HasSequentialPositivityDyn P W hW A g τ)
    {D : Ω → ℝ} (hD : Integrable D P) :
    seqGFormulaTerm P W A g k (fun ω ↦ D ω + condExpBiasSum P W A g D k ω) =
      ∫ ω, D ω ∂P := by
  have hae0 : iterCondExp P W A g k 0 (fun ω ↦ D ω + condExpBiasSum P W A g D k ω)
      =ᵐ[P[|regimeEvent W A g 0]]
      (P[|regimeEvent W A g 0])[D | histSigma W 0] := by
    have h := iterCondExp_add_bias_ae hk hpos hD k le_rfl
    have h0 : condExpBiasSum P W A g D 0 = fun _ ↦ 0 := by
      ext ω; simp [condExpBiasSum]
    simpa only [Nat.sub_self, h0, Pi.add_apply, add_zero] using h
  have hcond0 : P[|regimeEvent W A g 0] = P := cond_regimeEvent_zero_eq_self hE0 hstag
  rw [seqGFormulaTerm_def, integral_congr_ae hae0, hcond0, integral_condExp (histSigma_le hW 0)]

/-- Telescoping identity for partial sums over `Icc 1 t`. -/
private theorem sum_Icc_sub_eq (f : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, (f k - f (k - 1)) = f t - f 0 := by
  induction t with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Nat.add_sub_cancel]
      ring

/-- Negation equivariance of `iterCondExp` under sequential positivity. -/
private theorem iterCondExp_neg {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    {τ k : ℕ} (hk : k ≤ τ) (hpos : HasSequentialPositivityDyn P W hW A g τ) (Z : Ω → ℝ) :
    ∀ j ≤ k, iterCondExp P W A g k j (fun ω ↦ -Z ω) =ᵐ[P[|regimeEvent W A g j]]
      fun ω ↦ -iterCondExp P W A g k j Z ω := by
  intro j hjk
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  induction d generalizing j with
  | zero =>
      simp only [Nat.add_zero]
      rw [iterCondExp_eq_condExp P W A g le_rfl _, iterCondExp_eq_condExp P W A g le_rfl Z,
        iterCondExp_succ_self, iterCondExp_succ_self]
      exact condExp_neg Z (histSigma W j)
  | succ d ihd =>
      have hj_le : j ≤ j + (d + 1) := by omega
      have hj1_le : j + 1 ≤ j + (d + 1) := by omega
      have hsub : j + (d + 1) = (j + 1) + d := by omega
      have hih : iterCondExp P W A g (j + (d + 1)) (j + 1) (fun ω ↦ -Z ω)
          =ᵐ[P[|regimeEvent W A g (j + 1)]]
          fun ω ↦ -iterCondExp P W A g (j + (d + 1)) (j + 1) Z ω := by
        rw [hsub] at hk ⊢
        exact ihd (j + 1) hk (Nat.le_add_right (j + 1) d)
      have hae_j := hpos.ae_prev_of_ae_succ (le_trans hj1_le hk)
        (stronglyMeasurable_iterCondExp P W A g hj1_le _)
        (stronglyMeasurable_iterCondExp P W A g hj1_le Z).neg hih
      rw [iterCondExp_eq_condExp P W A g hj_le _, iterCondExp_eq_condExp P W A g hj_le Z]
      exact (condExp_congr_ae hae_j).trans (condExp_neg _ (histSigma W j))

/-- Stagewise integrability is closed under pointwise addition. -/
private theorem isIterIntegrable_add {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    {τ k : ℕ} (hk : k ≤ τ) (hpos : HasSequentialPositivityDyn P W hW A g τ)
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : IsIterIntegrable P W A g k Z₁)
    (hZ₂ : IsIterIntegrable P W A g k Z₂) :
    IsIterIntegrable P W A g k (fun ω ↦ Z₁ ω + Z₂ ω) := by
  intro m hmk
  rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
  · rw [iterCondExp_succ_self]
    have h1 : Integrable Z₁ (P[|regimeEvent W A g m]) := by
      simpa only [iterCondExp_succ_self] using hZ₁ m le_rfl
    have h2 : Integrable Z₂ (P[|regimeEvent W A g m]) := by
      simpa only [iterCondExp_succ_self] using hZ₂ m le_rfl
    exact h1.add h2
  · have hm1_le_k : m + 1 ≤ k := hlt
    have hm1_le_τ : m + 1 ≤ τ := le_trans hm1_le_k hk
    have hm_le_τ : m ≤ τ := le_trans hmk hk
    have hprob_m : IsProbabilityMeasure (P[|regimeEvent W A g m]) :=
      hpos.isProbabilityMeasure_cond hm_le_τ
    have hprob_m1 : IsProbabilityMeasure (P[|regimeEvent W A g (m + 1)]) :=
      hpos.isProbabilityMeasure_cond hm1_le_τ
    have hneg_iter : IsIterIntegrable P W A g k (fun ω ↦ -Z₂ ω) := by
      intro j hjk
      rcases Nat.eq_or_lt_of_le hjk with rfl | hjlt
      · rw [iterCondExp_succ_self]
        have h2 : Integrable Z₂ (P[|regimeEvent W A g j]) := by
          simpa only [iterCondExp_succ_self] using hZ₂ j le_rfl
        exact h2.neg
      · have hj1_le_τ : j + 1 ≤ τ := le_trans hjlt hk
        have hae_j := hpos.ae_prev_of_ae_succ hj1_le_τ
          (stronglyMeasurable_iterCondExp P W A g hjlt _)
          (stronglyMeasurable_iterCondExp P W A g hjlt Z₂).neg
          (iterCondExp_neg hk hpos Z₂ (j + 1) hjlt)
        exact (hZ₂ j hjk).neg.congr hae_j.symm
    have hsub_eq : (fun ω ↦ Z₁ ω + Z₂ ω) = fun ω ↦ Z₁ ω - (-Z₂ ω) := by
      ext ω; ring
    have hae_add : iterCondExp P W A g k (m + 1) (fun ω ↦ Z₁ ω + Z₂ ω)
        =ᵐ[P[|regimeEvent W A g (m + 1)]]
        fun ω ↦ iterCondExp P W A g k (m + 1) Z₁ ω + iterCondExp P W A g k (m + 1) Z₂ ω := by
      rw [hsub_eq]
      refine (iterCondExp_sub hk hpos hZ₁ hneg_iter (m + 1) hm1_le_k).trans ?_
      filter_upwards [iterCondExp_neg hk hpos Z₂ (m + 1) hm1_le_k] with ω hω
      simp [hω, sub_eq_add_neg]
    have hae_add_m : iterCondExp P W A g k (m + 1) (fun ω ↦ Z₁ ω + Z₂ ω)
        =ᵐ[P[|regimeEvent W A g m]]
        fun ω ↦ iterCondExp P W A g k (m + 1) Z₁ ω + iterCondExp P W A g k (m + 1) Z₂ ω :=
      hpos.ae_prev_of_ae_succ hm1_le_τ
        (stronglyMeasurable_iterCondExp P W A g hm1_le_k _)
        ((stronglyMeasurable_iterCondExp P W A g hm1_le_k Z₁).add
          (stronglyMeasurable_iterCondExp P W A g hm1_le_k Z₂)) hae_add
    exact ((hZ₁ m hmk).add (hZ₂ m hmk)).congr hae_add_m.symm

end HelperLemmas

section MainTheorems

variable {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]

/-- **Parallel trends $g$-formula for dynamic regimes** (Lemma 2, ):
under a staggered discontinuation design (`IsStaggeredDiscontinuationDyn`), sequential positivity
(`HasSequentialPositivityDyn`), dynamic SUTVA (`SatisfiesSUTVADyn`), and dynamic parallel
trends (`SatisfiesParallelTrendsDyn`), the dynamic parallel trends $g$-formula functional
$\psi_t^g$ identifies the target causal mean $\mu_t^g = \mathbb{E}\{Y_t(\overline{g})\}$ for
all $t \le \tau$. -/
theorem ptGFormulaParamDyn_eq_causalMeanDyn
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    {Y Y_pot : ℕ → Ω → ℝ} {τ : ℕ}
    (hE : ∀ k ≤ τ, MeasurableSet (regimeEvent W A g k))
    (hstag : IsStaggeredDiscontinuationDyn P W A g)
    (hpos : HasSequentialPositivityDyn P W hW A g τ)
    (hsutva : SatisfiesSUTVADyn W A g Y Y_pot τ)
    (hpt : SatisfiesParallelTrendsDyn P W A g Y_pot τ)
    (hint : ∀ t ≤ τ, Integrable (Y_pot t) P)
    {t : ℕ} (ht : t ≤ τ) :
    ptGFormulaParamDyn P W A g t Y = causalMean P Y_pot t := by
  have hE0 : MeasurableSet (regimeEvent W A g 0) := hE 0 (Nat.zero_le τ)
  have hbase : ∫ ω, Y 0 ω ∂P = ∫ ω, Y_pot 0 ω ∂P := by
    have hcond0 : P[|regimeEvent W A g 0] = P := cond_regimeEvent_zero_eq_self hE0 hstag
    rw [← hcond0]
    refine integral_congr_ae ?_
    filter_upwards [ae_cond_of_forall_mem hE0 (hsutva 0 (Nat.zero_le τ))] with ω hω
    exact hω
  have hterm : ∀ k ∈ Finset.Icc 1 t,
      seqGFormulaTerm P W A g k (fun ω ↦ Y k ω - Y (k - 1) ω) =
        (∫ ω, Y_pot k ω ∂P) - (∫ ω, Y_pot (k - 1) ω ∂P) := by
    intro k hk_mem
    obtain ⟨hk1, hkt⟩ := Finset.mem_Icc.mp hk_mem
    have hk_le_τ : k ≤ τ := le_trans hkt ht
    let D : Ω → ℝ := fun ω ↦ Y_pot k ω - Y_pot (k - 1) ω
    have hD_int : Integrable D P := (hint k hk_le_τ).sub (hint (k - 1) (by omega))
    have hbias_zero : condExpBiasSum P W A g D k =ᵐ[P[|regimeEvent W A g k]] 0 := by
      have hall : ∀ r ∈ Finset.Icc 1 k,
          condExpStepDiff P W A g D r =ᵐ[P[|regimeEvent W A g k]] 0 := by
        intro r hr
        have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
        have hpt_r := hpt k hk1 hk_le_τ r hrk
        have hae_prev : condExpStepDiff P W A g D r =ᵐ[P[|regimeEvent W A g (r - 1)]] 0 := by
          filter_upwards [hpt_r] with ω hω
          simp [condExpStepDiff, D, hω]
        exact (cond_absolutelyContinuous_of_subset
          (regimeEvent_anti W A g (by omega : r - 1 ≤ k))) hae_prev
      have hfin : ∀ᵐ ω ∂(P[|regimeEvent W A g k]),
          ∀ r ∈ Finset.Icc 1 k, condExpStepDiff P W A g D r ω = 0 :=
        (Filter.eventually_all_finset (Finset.Icc 1 k)).mpr hall
      filter_upwards [hfin] with ω hω
      simp [condExpBiasSum, Finset.sum_eq_zero hω]
    have hsutva_k : (fun ω ↦ Y k ω - Y (k - 1) ω) =ᵐ[P[|regimeEvent W A g k]]
        fun ω ↦ D ω + condExpBiasSum P W A g D k ω := by
      have hae_mem := ae_cond_of_forall_mem (μ := P) (hE k hk_le_τ) (fun ω hω ↦ hω)
      filter_upwards [hae_mem, hbias_zero] with ω hω hbias
      have hYk : Y k ω = Y_pot k ω := hsutva k hk_le_τ ω hω
      have hYk1 : Y (k - 1) ω = Y_pot (k - 1) ω :=
        hsutva (k - 1) (by omega) ω (regimeEvent_anti W A g (Nat.sub_le k 1) hω)
      simp [D, hYk, hYk1, hbias]
    rw [seqGFormulaTerm_congr_ae hk_le_τ hpos hsutva_k,
      seqGFormulaTerm_add_bias_eq_integral hk_le_τ hE0 hstag hpos hD_int]
    exact integral_sub (hint k hk_le_τ) (hint (k - 1) (by omega))
  rw [ptGFormulaParamDyn_def, hbase, Finset.sum_congr rfl hterm,
    sum_Icc_sub_eq (fun k ↦ ∫ ω, Y_pot k ω ∂P) t, causalMean_def]
  ring

/-- **Sensitivity identification theorem** (Section 7.1): under a staggered discontinuation
design, sequential positivity (`HasSequentialPositivity`), and SUTVA (without requiring parallel
trends), evaluating $\psi_t'$ at the true parallel trends violation bias
$\Delta = \text{ptViolationBias}$ recovers the target causal mean
$\mu_t = \mathbb{E}\{Y_t(\overline{a}^*)\}$ for all $t \le \tau$. -/
theorem ptSensitivityParam_eq_causalMean
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    {Y Y_pot : ℕ → Ω → ℝ} {τ : ℕ}
    (hE : ∀ k ≤ τ, MeasurableSet (staticRegimeEvent A a k))
    (hstag : IsStaggeredDiscontinuation P A a)
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hsutva : SatisfiesSUTVADyn W A (staticRegime (𝒲 := 𝒲) a) Y Y_pot τ)
    (hint : ∀ t ≤ τ, Integrable (Y_pot t) P)
    {t : ℕ} (ht : t ≤ τ) :
    ptSensitivityParam P W A a (ptViolationBias P W A a Y_pot) t Y = causalMean P Y_pot t := by
  let g : DynamicRegime 𝒲 𝒜 := staticRegime (𝒲 := 𝒲) a
  have hE_dyn : ∀ k ≤ τ, MeasurableSet (regimeEvent W A g k) := hE
  have hE0 : MeasurableSet (regimeEvent W A g 0) := hE_dyn 0 (Nat.zero_le τ)
  have hstag_dyn : IsStaggeredDiscontinuationDyn P W A g := hstag
  have hpos_dyn : HasSequentialPositivityDyn P W hW A g τ := hpos
  have hbase : ∫ ω, Y 0 ω ∂P = ∫ ω, Y_pot 0 ω ∂P := by
    have hcond0 : P[|regimeEvent W A g 0] = P := cond_regimeEvent_zero_eq_self hE0 hstag_dyn
    rw [← hcond0]
    refine integral_congr_ae ?_
    filter_upwards [ae_cond_of_forall_mem hE0 (hsutva 0 (Nat.zero_le τ))] with ω hω
    exact hω
  have hterm : ∀ k ∈ Finset.Icc 1 t,
      seqGFormulaTerm P W A g k
        (fun ω ↦ (Y k ω - Y (k - 1) ω) +
          ∑ m ∈ Finset.Icc 1 k, ptViolationBias P W A a Y_pot m k ω) =
        (∫ ω, Y_pot k ω ∂P) - (∫ ω, Y_pot (k - 1) ω ∂P) := by
    intro k hk_mem
    have hkt : k ≤ t := (Finset.mem_Icc.mp hk_mem).2
    have hk_le_τ : k ≤ τ := le_trans hkt ht
    let D : Ω → ℝ := fun ω ↦ Y_pot k ω - Y_pot (k - 1) ω
    have hD_int : Integrable D P := (hint k hk_le_τ).sub (hint (k - 1) (by omega))
    have hbias_eq : (fun ω ↦ ∑ m ∈ Finset.Icc 1 k, ptViolationBias P W A a Y_pot m k ω) =
        condExpBiasSum P W A g D k := by
      ext ω
      simp [condExpBiasSum, condExpStepDiff, ptViolationBias, D, g]
    have hbias_pt : ∀ ω, ∑ m ∈ Finset.Icc 1 k, ptViolationBias P W A a Y_pot m k ω =
        condExpBiasSum P W A g D k ω := fun ω ↦ congrFun hbias_eq ω
    have hsutva_k :
        (fun ω ↦ (Y k ω - Y (k - 1) ω) +
          ∑ m ∈ Finset.Icc 1 k, ptViolationBias P W A a Y_pot m k ω)
        =ᵐ[P[|regimeEvent W A g k]]
        fun ω ↦ D ω + condExpBiasSum P W A g D k ω := by
      simp only [hbias_pt]
      filter_upwards [ae_cond_of_forall_mem (μ := P) (hE_dyn k hk_le_τ) (fun ω hω ↦ hω)] with ω hω
      have hYk : Y k ω = Y_pot k ω := hsutva k hk_le_τ ω hω
      have hYk1 : Y (k - 1) ω = Y_pot (k - 1) ω :=
        hsutva (k - 1) (by omega) ω (regimeEvent_anti W A g (Nat.sub_le k 1) hω)
      simp [D, hYk, hYk1]
    rw [seqGFormulaTerm_congr_ae hk_le_τ hpos_dyn hsutva_k,
      seqGFormulaTerm_add_bias_eq_integral hk_le_τ hE0 hstag_dyn hpos_dyn hD_int]
    exact integral_sub (hint k hk_le_τ) (hint (k - 1) (by omega))
  rw [ptSensitivityParam_def, hbase, Finset.sum_congr rfl hterm,
    sum_Icc_sub_eq (fun k ↦ ∫ ω, Y_pot k ω ∂P) t, causalMean_def]
  ring

/-- **Zero-bias reduction** (Section 7.1): when $\Delta = 0$, the sensitivity parameter $\psi_t'$
coincides with the baseline parallel trends $g$-formula parameter $\psi_t$. -/
theorem ptSensitivityParam_zero_eq_ptGFormulaParam
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜)
    (t : ℕ) (Y : ℕ → Ω → ℝ) :
    ptSensitivityParam P W A a 0 t Y = ptGFormulaParam P W A a t Y := by
  simp [ptSensitivityParam_def, ptGFormulaParam_def, ptGFormulaParamDyn_def]

/-- **Shifted $g$-formula decomposition** (Section 7.1): under a staggered discontinuation
design and sequential positivity, when $Y_j$ ($j \le k \le t$) and the cumulative sensitivity
terms $\sum_{m=1}^k \Delta(\overline{W}_m, k)$ ($k \le t$) satisfy `IsIterIntegrable`,
$$\psi_t' = \phi_{0,0} + \sum_{k=1}^t (\phi_{k,k}' - \phi_{k-1,k}).$$ -/
theorem ptSensitivityParam_eq_sum_shiftedGFormulaParam
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {Δ : ℕ → ℕ → Ω → ℝ}
    {t : ℕ} {Y : ℕ → Ω → ℝ}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a)
    (hpos : HasSequentialPositivity P W hW A a t)
    (hY : ∀ k ≤ t, ∀ j ≤ k, IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j))
    (hΔ : ∀ k ≤ t, IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k
      (fun ω ↦ ∑ m ∈ Finset.Icc 1 k, Δ m k ω)) :
    ptSensitivityParam P W A a Δ t Y =
      gFormulaParam P W A a 0 0 Y +
        ∑ k ∈ Finset.Icc 1 t,
          (shiftedGFormulaParam P W A a Δ k k Y - gFormulaParam P W A a (k - 1) k Y) := by
  let g : DynamicRegime 𝒲 𝒜 := staticRegime (𝒲 := 𝒲) a
  have hbase : ∫ ω, Y 0 ω ∂P = gFormulaParam P W A a 0 0 Y := by
    have hcond0 : P[|regimeEvent W A g 0] = P := cond_regimeEvent_zero_eq_self hE0 hstag
    rw [gFormulaParam_def, gFormulaParamDyn_def, seqGFormulaTerm_def,
      iterCondExp_eq_condExp P W A g le_rfl (Y 0), iterCondExp_succ_self, hcond0,
      integral_condExp (histSigma_le hW 0)]
  have hterm : ∀ k ∈ Finset.Icc 1 t,
      seqGFormulaTerm P W A g k
        (fun ω ↦ (Y k ω - Y (k - 1) ω) + ∑ m ∈ Finset.Icc 1 k, Δ m k ω) =
        shiftedGFormulaParam P W A a Δ k k Y - gFormulaParam P W A a (k - 1) k Y := by
    intro k hk_mem
    have hkt : k ≤ t := (Finset.mem_Icc.mp hk_mem).2
    have hshift_int : IsIterIntegrable P W A g k
        (fun ω ↦ Y k ω + ∑ m ∈ Finset.Icc 1 k, Δ m k ω) :=
      isIterIntegrable_add hkt hpos (hY k hkt k le_rfl) (hΔ k hkt)
    have hrearr : (fun ω ↦ (Y k ω - Y (k - 1) ω) + ∑ m ∈ Finset.Icc 1 k, Δ m k ω) =
        fun ω ↦ (Y k ω + ∑ m ∈ Finset.Icc 1 k, Δ m k ω) - Y (k - 1) ω := by
      ext ω; ring
    rw [hrearr, seqGFormulaTerm_sub hkt hpos hshift_int (hY k hkt (k - 1) (Nat.sub_le k 1)),
      shiftedGFormulaParam_def, gFormulaParam_def, gFormulaParamDyn_def]
  rw [ptSensitivityParam_def, hbase, Finset.sum_congr rfl hterm]

end MainTheorems

end

end Papers.arxiv_2206_05788
