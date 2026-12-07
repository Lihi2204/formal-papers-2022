module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audrey Renson, Michael Hudgens, Alexander
   Keil, Paul Zivich, Allison Aiello, "Identifying and estimating effects of sustained
   interventions under parallel trends assumptions", arXiv:2206.05788 (v2),
   https://arxiv.org/abs/2206.05788, DOI: https://doi.org/10.1111/biom.13862. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05788.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Identification of Sustained Intervention Means under Parallel Trends

Formalization of Section 3 and Appendix A of Renson et al. (`arXiv:2206.05788v2`), establishing
nonparametric identification of the mean potential outcome
$\mu_t = \mathbb{E}\{Y_t(\overline{a}^*)\}$ under a sustained static intervention plan
$\overline{a}^*$ via the parallel trends $g$-formula $\psi_t$.

## Main declarations

- `Papers.arxiv_2206_05788.SatisfiesSUTVA`: Stable Unit Treatment Value Assumption (Assumption 1).
- `Papers.arxiv_2206_05788.SatisfiesParallelTrends`: Conditional parallel trends assumption for
  potential outcome trajectories (Assumption 3).
- `Papers.arxiv_2206_05788.seqGFormulaTerm_static_step`: One-step inductive equality for
  $\mathcal{G}_m(Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*))$ under parallel trends.
- `Papers.arxiv_2206_05788.seqGFormulaTerm_static_eq_integral`: Inductive representation of
  $\mathbb{E}\{Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*)\}$ across intermediate horizons
  $m \le t$ (Appendix A).
- `Papers.arxiv_2206_05788.seqGFormulaTerm_potential_diff_eq` and
  `Papers.arxiv_2206_05788.seqGFormulaTerm_obs_diff_eq_potential_diff`: Identification of each
  increment term $\mathcal{G}_k(Y_k - Y_{k-1})$.
- `Papers.arxiv_2206_05788.ptGFormulaParam_eq_causalMean`: Parallel trends $g$-formula
  identification $\psi_t = \mu_t$ (Lemma 1).
- `Papers.arxiv_2206_05788.witnessMeasure` and
  `Papers.arxiv_2206_05788.witness_ptGFormulaParam_eq_causalMean`: Concrete finite longitudinal
  model with unmeasured baseline confounding where all identification assumptions hold jointly
  while sequential exchangeability (and the standard $g$-formula $\phi_{1,1}$) fails.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.05788v2`):
-  (Section 3, Assumption 1): `SatisfiesSUTVA`.
-  (Section 3, Assumption 3): `SatisfiesParallelTrends`.
-  and  (Appendix A): `seqGFormulaTerm_static_eq_integral`
  and `seqGFormulaTerm_static_step`.
-  (Section 3, Lemma 1): `ptGFormulaParam_eq_causalMean`.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace Papers.arxiv_2206_05788

@[expose] public section

section IdentificationAssumptions

variable {Ω 𝒲 𝒜 : Type*}

/-- **Stable Unit Treatment Value Assumption (SUTVA)** (Assumption 1): for every time
$t \in \{0, 1, \dots, \tau\}$, if an individual's observed treatment history matches the
intervention plan $\overline{a}^*$ through time $t$ ($\overline{A}_t = \overline{a}_t^*$), then
the observed outcome equals the potential outcome: $Y_t = Y_t(\overline{a}^*)$. -/
def SatisfiesSUTVA (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜)
    (Y : ℕ → Ω → ℝ) (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) : Prop :=
  ∀ t ≤ τ, ∀ ω ∈ regimeEvent W A (staticRegime (𝒲 := 𝒲) a) t, Y t ω = Y_pot t ω

/-- Definitional equation for `SatisfiesSUTVA`. -/
theorem satisfiesSUTVA_def (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜)
    (Y : ℕ → Ω → ℝ) (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesSUTVA W A a Y Y_pot τ =
      (∀ t ≤ τ, ∀ ω ∈ staticRegimeEvent A a t, Y t ω = Y_pot t ω) := rfl

/-- Characterization of `SatisfiesSUTVA` in terms of `staticRegimeEvent`. -/
@[simp] theorem satisfiesSUTVA_iff (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜)
    (Y : ℕ → Ω → ℝ) (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesSUTVA W A a Y Y_pot τ ↔
      ∀ t ≤ τ, ∀ ω ∈ staticRegimeEvent A a t, Y t ω = Y_pot t ω := Iff.rfl

/-- Under SUTVA, `Y t ω = Y_pot t ω` whenever `ω ∈ staticRegimeEvent A a t` and `t ≤ τ`. -/
theorem SatisfiesSUTVA.eq_of_mem {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    {Y : ℕ → Ω → ℝ} {Y_pot : ℕ → Ω → ℝ} {τ t : ℕ}
    (hsutva : SatisfiesSUTVA W A a Y Y_pot τ) (ht : t ≤ τ) {ω : Ω}
    (hω : ω ∈ staticRegimeEvent A a t) :
    Y t ω = Y_pot t ω :=
  hsutva t ht ω hω

/-- Under SUTVA, outcome differences `Y k ω - Y (k - 1) ω` agree with potential outcome
differences `Y_pot k ω - Y_pot (k - 1) ω` on `staticRegimeEvent A a k` for `k ≤ τ`. -/
theorem SatisfiesSUTVA.diff_eq_of_mem {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    {Y : ℕ → Ω → ℝ} {Y_pot : ℕ → Ω → ℝ} {τ k : ℕ}
    (hsutva : SatisfiesSUTVA W A a Y Y_pot τ) (hk : k ≤ τ) {ω : Ω}
    (hω : ω ∈ staticRegimeEvent A a k) :
    Y k ω - Y (k - 1) ω = Y_pot k ω - Y_pot (k - 1) ω := by
  have hω_prev : ω ∈ staticRegimeEvent A a (k - 1) :=
    staticRegimeEvent_anti A a (Nat.sub_le k 1) hω
  rw [hsutva.eq_of_mem hk hω, hsutva.eq_of_mem (le_trans (Nat.sub_le k 1) hk) hω_prev]

/-- Under a staggered discontinuation design and SUTVA, `Y 0 =ᵐ[P] Y_pot 0`. -/
theorem SatisfiesSUTVA.ae_eq_zero [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    {Y : ℕ → Ω → ℝ} {Y_pot : ℕ → Ω → ℝ} {τ : ℕ}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a)
    (hsutva : SatisfiesSUTVA W A a Y Y_pot τ) :
    Y 0 =ᵐ[P] Y_pot 0 := by
  have hcompl : P (staticRegimeEvent A a 0)ᶜ = 0 := by
    rw [measure_compl hE0 (measure_ne_top P _), hstag, measure_univ, tsub_self]
  filter_upwards [ae_iff.mpr hcompl] with ω hω
  exact hsutva.eq_of_mem (Nat.zero_le τ) hω

/-- Under SUTVA, observed and potential outcome increments agree almost surely under the
conditional law `P[|staticRegimeEvent A a k]` for `k ≤ τ`. -/
theorem SatisfiesSUTVA.ae_diff_eq [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    {Y : ℕ → Ω → ℝ} {Y_pot : ℕ → Ω → ℝ} {τ k : ℕ}
    (hEk : MeasurableSet (staticRegimeEvent A a k))
    (hk : k ≤ τ)
    (hsutva : SatisfiesSUTVA W A a Y Y_pot τ) :
    (fun ω ↦ Y k ω - Y (k - 1) ω) =ᵐ[P[|staticRegimeEvent A a k]]
      (fun ω ↦ Y_pot k ω - Y_pot (k - 1) ω) := by
  have hnull : (P[|staticRegimeEvent A a k]) (staticRegimeEvent A a k)ᶜ = 0 := by
    rw [cond_apply' hEk.compl, inter_compl_self, measure_empty, mul_zero]
  filter_upwards [ae_iff.mpr hnull] with ω hω
  exact hsutva.diff_eq_of_mem hk hω

/-- **Parallel trends assumption** (Assumption 3): for every $t \in \{1, \dots, \tau\}$ and
$k \le t$, conditional on covariate history $\overline{W}_k$ and prior adherence
$\overline{A}_{k-1} = \overline{a}_{k-1}^*$, the conditional mean trend in potential outcomes
$Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*)$ is invariant to treatment adherence at time $k$:
$$\mathbb{E}\{Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*) \mid \overline{W}_k,
\overline{A}_{k-1} = \overline{a}_{k-1}^*\} =
\mathbb{E}\{Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*) \mid \overline{W}_k,
\overline{A}_k = \overline{a}_k^*\}.$$ -/
def SatisfiesParallelTrends [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜)
    (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ τ → ∀ k ≤ t,
    (P[|staticRegimeEvent A a (k - 1)])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]
      =ᵐ[P[|staticRegimeEvent A a (k - 1)]]
    (P[|staticRegimeEvent A a k])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]

/-- Definitional equation for `SatisfiesParallelTrends`. -/
theorem satisfiesParallelTrends_def [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜)
    (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesParallelTrends P W A a Y_pot τ =
      (∀ t, 1 ≤ t → t ≤ τ → ∀ k ≤ t,
        (P[|staticRegimeEvent A a (k - 1)])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]
          =ᵐ[P[|staticRegimeEvent A a (k - 1)]]
        (P[|staticRegimeEvent A a k])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]) :=
  rfl

/-- Characterization of `SatisfiesParallelTrends`. -/
@[simp] theorem satisfiesParallelTrends_iff [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜)
    (Y_pot : ℕ → Ω → ℝ) (τ : ℕ) :
    SatisfiesParallelTrends P W A a Y_pot τ ↔
      ∀ t, 1 ≤ t → t ≤ τ → ∀ k ≤ t,
        (P[|staticRegimeEvent A a (k - 1)])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]
          =ᵐ[P[|staticRegimeEvent A a (k - 1)]]
        (P[|staticRegimeEvent A a k])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k] :=
  Iff.rfl

/-- Extract the conditional expectation invariance from `SatisfiesParallelTrends` at $(t, k)$. -/
theorem SatisfiesParallelTrends.ae_eq [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    {P : Measure Ω} {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    {Y_pot : ℕ → Ω → ℝ} {τ t k : ℕ}
    (hpt : SatisfiesParallelTrends P W A a Y_pot τ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ τ) (hk : k ≤ t) :
    (P[|staticRegimeEvent A a (k - 1)])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k]
      =ᵐ[P[|staticRegimeEvent A a (k - 1)]]
    (P[|staticRegimeEvent A a k])[fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω | histSigma W k] :=
  hpt t ht1 ht2 k hk

end IdentificationAssumptions

end

public section

section AppendixAInductionAndLemma1

variable {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]

/-- Base step $m = 0$ of the Appendix A induction: under a staggered discontinuation design,
$\mathcal{G}_0(Z) = \mathbb{E}[Z]$. -/
theorem seqGFormulaTerm_static_zero_eq_integral
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} (hW : ∀ t, Measurable (W t))
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a)
    {Z : Ω → ℝ} :
    seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) 0 Z = ∫ ω, Z ω ∂P := by
  rw [seqGFormulaTerm_def, iterCondExp_eq_condExp P W A (staticRegime a) le_rfl Z,
    iterCondExp_succ_self, integral_condExp (histSigma_le hW 0),
    cond_regimeEvent_zero_eq_self (W := W) (regimeEvent_staticRegime W A a 0 ▸ hE0)
      ((isStaggeredDiscontinuation_iff_dyn P W A a).mp hstag)]

/-- Stagewise almost-sure equality for backward iterated conditional expectations when advancing
the outer conditioning horizon from $m$ to $m + 1$ under parallel trends. -/
theorem iterCondExp_static_step_ae
    {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {Y_pot : ℕ → Ω → ℝ} {τ t m : ℕ}
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hpt : SatisfiesParallelTrends P W A a Y_pot τ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ τ) (hmt : m < t) :
    ∀ l ≤ m,
      iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) m l
        (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω)
        =ᵐ[P[|staticRegimeEvent A a l]]
      iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) (m + 1) l
        (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) := by
  set D : Ω → ℝ := fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω
  let g : DynamicRegime 𝒲 𝒜 := staticRegime (𝒲 := 𝒲) a
  intro l hlm
  obtain ⟨d, rfl⟩ : ∃ d, m = l + d := ⟨m - l, by omega⟩
  induction d generalizing l with
  | zero =>
      simp only [Nat.add_zero] at hmt ⊢
      rw [iterCondExp_eq_condExp P W A g le_rfl D, iterCondExp_succ_self,
        iterCondExp_eq_condExp P W A g (Nat.le_succ l) D,
        iterCondExp_eq_condExp P W A g le_rfl D, iterCondExp_succ_self,
        regimeEvent_staticRegime, regimeEvent_staticRegime]
      have htower :
          (P[|staticRegimeEvent A a l])[D | histSigma W l]
            =ᵐ[P[|staticRegimeEvent A a l]]
          (P[|staticRegimeEvent A a l])[(P[|staticRegimeEvent A a l])[D | histSigma W (l + 1)] |
            histSigma W l] :=
        (condExp_condExp_of_le (histSigma_mono W (Nat.le_succ l)) (histSigma_le hW (l + 1))).symm
      have hpt_step :
          (P[|staticRegimeEvent A a l])[D | histSigma W (l + 1)]
            =ᵐ[P[|staticRegimeEvent A a l]]
          (P[|staticRegimeEvent A a (l + 1)])[D | histSigma W (l + 1)] := by
        have hpt_r := hpt.ae_eq ht1 ht2 (show l + 1 ≤ t by omega)
        simpa only [Nat.add_sub_cancel] using hpt_r
      exact htower.trans (condExp_congr_ae hpt_step)
  | succ d ih =>
      have hl1_le : l + 1 ≤ l + (d + 1) := by omega
      have hsub : l + (d + 1) = (l + 1) + d := by omega
      have hih_raw :
          iterCondExp P W A g (l + 1 + d) (l + 1) D
            =ᵐ[P[|staticRegimeEvent A a (l + 1)]]
          iterCondExp P W A g (l + 1 + d + 1) (l + 1) D := by
        rw [hsub] at hmt
        exact ih (l + 1) hmt (Nat.le_add_right (l + 1) d)
      have hih :
          iterCondExp P W A g (l + (d + 1)) (l + 1) D
            =ᵐ[P[|staticRegimeEvent A a (l + 1)]]
          iterCondExp P W A g (l + (d + 1) + 1) (l + 1) D := by
        simpa only [hsub] using hih_raw
      have hae_prev :
          iterCondExp P W A g (l + (d + 1)) (l + 1) D
            =ᵐ[P[|staticRegimeEvent A a l]]
          iterCondExp P W A g (l + (d + 1) + 1) (l + 1) D := by
        rw [← regimeEvent_staticRegime (W := W) (A := A) (a := a)] at hih ⊢
        have hpos_dyn : HasSequentialPositivityDyn P W hW A g τ := hpos
        exact hpos_dyn.ae_prev_of_ae_succ (by omega)
          (stronglyMeasurable_iterCondExp P W A g hl1_le D)
          (stronglyMeasurable_iterCondExp P W A g (by omega) D) hih
      conv_lhs => rw [iterCondExp_eq_condExp P W A (staticRegime a) (by omega) D]
      conv_rhs => rw [iterCondExp_eq_condExp P W A (staticRegime a) (by omega) D]
      rw [regimeEvent_staticRegime]
      exact condExp_congr_ae hae_prev

/-- One-step induction implication ( in Appendix A): for $1 \le t \le \tau$
and $m < t$, advancing the sequential $g$-formula conditioning horizon from $m$ to $m + 1$
preserves the expectation of $Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*)$. -/
theorem seqGFormulaTerm_static_step
    {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {Y_pot : ℕ → Ω → ℝ} {τ t m : ℕ}
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hpt : SatisfiesParallelTrends P W A a Y_pot τ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ τ) (hmt : m < t) :
    seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) m
      (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) =
    seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) (m + 1)
      (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) := by
  rw [seqGFormulaTerm_def, seqGFormulaTerm_def, regimeEvent_staticRegime]
  exact integral_congr_ae
    (iterCondExp_static_step_ae hpos hpt ht1 ht2 hmt 0 (Nat.zero_le m))

/-- Inductive hypothesis ( in Appendix A): for all $1 \le t \le \tau$ and
$m \le t$,
$$\mathcal{G}_m(Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*)) =
\mathbb{E}\{Y_t(\overline{a}^*) - Y_{t-1}(\overline{a}^*)\}.$$ -/
theorem seqGFormulaTerm_static_eq_integral
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    {Y_pot : ℕ → Ω → ℝ} {τ t m : ℕ}
    (hstag : IsStaggeredDiscontinuation P A a)
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hpt : SatisfiesParallelTrends P W A a Y_pot τ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ τ) (hmt : m ≤ t) :
    seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) m
      (fun ω ↦ Y_pot t ω - Y_pot (t - 1) ω) =
    ∫ ω, (Y_pot t ω - Y_pot (t - 1) ω) ∂P := by
  induction m with
  | zero =>
      exact seqGFormulaTerm_static_zero_eq_integral hW hE0 hstag
  | succ m ih =>
      rw [← seqGFormulaTerm_static_step hpos hpt ht1 ht2 (Nat.lt_of_succ_le hmt)]
      exact ih (Nat.le_of_succ_le hmt)

/-- Identification of the $k$-th potential outcome increment term: for $1 \le k \le \tau$,
$$\mathcal{G}_k(Y_k(\overline{a}^*) - Y_{k-1}(\overline{a}^*)) =
\mathbb{E}\{Y_k(\overline{a}^*) - Y_{k-1}(\overline{a}^*)\}.$$ -/
theorem seqGFormulaTerm_potential_diff_eq
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    {Y_pot : ℕ → Ω → ℝ} {τ k : ℕ}
    (hstag : IsStaggeredDiscontinuation P A a)
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hpt : SatisfiesParallelTrends P W A a Y_pot τ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ τ) :
    seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) k
      (fun ω ↦ Y_pot k ω - Y_pot (k - 1) ω) =
    ∫ ω, (Y_pot k ω - Y_pot (k - 1) ω) ∂P :=
  seqGFormulaTerm_static_eq_integral hE0 hstag hpos hpt hk1 hk2 le_rfl

/-- Under sequential positivity and SUTVA, replacing potential outcome differences
$Y_k(\overline{a}^*) - Y_{k-1}(\overline{a}^*)$ by observed outcome differences $Y_k - Y_{k-1}$
leaves $\mathcal{G}_k$ unchanged for all $k \le \tau$. -/
theorem seqGFormulaTerm_obs_diff_eq_potential_diff
    {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {Y Y_pot : ℕ → Ω → ℝ} {τ k : ℕ}
    (hEk : MeasurableSet (staticRegimeEvent A a k))
    (hk : k ≤ τ)
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hsutva : SatisfiesSUTVA W A a Y Y_pot τ) :
    seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) k
      (fun ω ↦ Y k ω - Y (k - 1) ω) =
    seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) k
      (fun ω ↦ Y_pot k ω - Y_pot (k - 1) ω) :=
  seqGFormulaTerm_congr_ae hk hpos (hsutva.ae_diff_eq hEk hk)

private theorem sum_Icc_sub_telescope (f : ℕ → ℝ) (t : ℕ) :
    f 0 + ∑ k ∈ Finset.Icc 1 t, (f k - f (k - 1)) = f t := by
  induction t with
  | zero =>
      simp
  | succ t ih =>
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : t + 1 ∉ Finset.Icc 1 t := by
        simp
      rw [hIcc, sum_insert hnotmem, Nat.add_sub_cancel]
      linarith

/-- **Parallel trends $g$-formula identification** (Lemma 1): under a staggered discontinuation
design, sequential positivity, SUTVA, and parallel trends up to horizon $\tau$, the parallel
trends $g$-formula functional $\psi_t$ identifies the target causal mean
$\mu_t = \mathbb{E}\{Y_t(\overline{a}^*)\}$ for every $t \le \tau$. -/
theorem ptGFormulaParam_eq_causalMean
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} (hA : ∀ t, Measurable (A t))
    {a : ℕ → 𝒜} {Y Y_pot : ℕ → Ω → ℝ} {τ : ℕ}
    (hstag : IsStaggeredDiscontinuation P A a)
    (hpos : HasSequentialPositivity P W hW A a τ)
    (hsutva : SatisfiesSUTVA W A a Y Y_pot τ)
    (hpt : SatisfiesParallelTrends P W A a Y_pot τ)
    (hint : ∀ s ≤ τ, Integrable (Y_pot s) P)
    {t : ℕ} (ht : t ≤ τ) :
    ptGFormulaParam P W A a t Y = causalMean P Y_pot t := by
  rw [ptGFormulaParam_def, ptGFormulaParamDyn_def, causalMean_def]
  have hE0 : MeasurableSet (staticRegimeEvent A a 0) :=
    measurableSet_staticRegimeEvent hA a 0
  have hzero : ∫ ω, Y 0 ω ∂P = ∫ ω, Y_pot 0 ω ∂P :=
    integral_congr_ae (hsutva.ae_eq_zero hE0 hstag)
  have hsum :
      ∑ k ∈ Finset.Icc 1 t,
        seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) k (fun ω ↦ Y k ω - Y (k - 1) ω) =
      ∑ k ∈ Finset.Icc 1 t, ((∫ ω, Y_pot k ω ∂P) - (∫ ω, Y_pot (k - 1) ω ∂P)) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hkτ : k ≤ τ := le_trans hk.2 ht
    have hEk : MeasurableSet (staticRegimeEvent A a k) :=
      measurableSet_staticRegimeEvent hA a k
    rw [seqGFormulaTerm_obs_diff_eq_potential_diff hEk hkτ hpos hsutva,
      seqGFormulaTerm_potential_diff_eq hE0 hstag hpos hpt hk.1 hkτ,
      integral_sub (hint k hkτ) (hint (k - 1) (le_trans (Nat.sub_le k 1) hkτ))]
  rw [hzero, hsum]
  exact sum_Icc_sub_telescope (fun s ↦ ∫ ω, Y_pot s ω ∂P) t

end AppendixAInductionAndLemma1

section LongitudinalWitness

/-- Sample space $\Omega = \{0,1\}^4$ for a two-period ($t \in \{0, 1\}$) longitudinal study
with an unmeasured baseline confounder $U$, baseline covariate $W_0$, time-varying covariate $W_1$,
and time-1 treatment $A_1$. -/
abbrev WitnessOmega : Type := Bool × Bool × Bool × Bool

/-- Unmeasured time-invariant baseline confounder $U \in \{0, 1\}$. -/
def witnessU (ω : WitnessOmega) : Bool := ω.1

/-- Time-varying observed covariate process $W_t \in \{0, 1\}$. -/
def witnessW (t : ℕ) (ω : WitnessOmega) : Bool :=
  match t with
  | 0 => ω.2.1
  | 1 => ω.2.2.1
  | _ => false

/-- Observed treatment process $A_t \in \{0, 1\}$ satisfying staggered discontinuation
($A_0 \equiv 0$). -/
def witnessA (t : ℕ) (ω : WitnessOmega) : Bool :=
  match t with
  | 0 => false
  | 1 => ω.2.2.2
  | _ => false

/-- Target sustained static intervention plan $\overline{a}^* = \overline{0}$. -/
def witnessPlan : ℕ → Bool := fun _ ↦ false

private def boolInd (b : Bool) : ℝ := if b then 1 else 0

/-- Potential outcome process $Y_t(\overline{0}) = 1 + 2 W_0 + 4 \mathbf{1}_{t \ge 1} W_1 + 4 U$,
exhibiting additive time-invariant unmeasured confounding by $U$. -/
def witnessYPot (t : ℕ) (ω : WitnessOmega) : ℝ :=
  match t with
  | 0 => 1 + 2 * boolInd (witnessW 0 ω) + 4 * boolInd (witnessU ω)
  | _ => 3 + 2 * boolInd (witnessW 0 ω) + 4 * boolInd (witnessW 1 ω) + 4 * boolInd (witnessU ω)

/-- Observed outcome process $Y_t = Y_t(\overline{0}) + 5 A_t$, agreeing with $Y_t(\overline{0})$
whenever $\overline{A}_t = \overline{0}$ and differing by $+5$ upon discontinuation. -/
def witnessY (t : ℕ) (ω : WitnessOmega) : ℝ :=
  witnessYPot t ω + 5 * boolInd (witnessA t ω)

private noncomputable def witnessPU : Bool → ℝ := fun _ ↦ 1 / 2

private noncomputable def witnessPW0 : Bool → ℝ := fun _ ↦ 1 / 2

private noncomputable def witnessPW1 (w0 w1 : Bool) : ℝ :=
  if w0 == w1 then 3 / 4 else 1 / 4

private noncomputable def witnessPA1 (u w1 a1 : Bool) : ℝ :=
  match u, w1, a1 with
  | false, false, false => 3 / 4
  | false, false, true => 1 / 4
  | false, true, false => 1 / 2
  | false, true, true => 1 / 2
  | true, false, false => 1 / 4
  | true, false, true => 3 / 4
  | true, true, false => 1 / 4
  | true, true, true => 3 / 4

/-- Joint probability mass function on `WitnessOmega` where $U \sim \mathrm{Bernoulli}(1/2)$,
$W_0 \sim \mathrm{Bernoulli}(1/2)$, $W_1 \perp U \mid W_0$ with $\Pr(W_1 = W_0 \mid W_0) = 3/4$,
and $A_1$ depends on both $U$ and $W_1$. -/
noncomputable def witnessProbMass (ω : WitnessOmega) : ℝ :=
  witnessPU ω.1 * witnessPW0 ω.2.1 * witnessPW1 ω.2.1 ω.2.2.1 * witnessPA1 ω.1 ω.2.2.1 ω.2.2.2

private theorem witnessProbMass_nonneg (ω : WitnessOmega) : 0 ≤ witnessProbMass ω := by
  rcases ω with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;>
    simp [witnessProbMass, witnessPU, witnessPW0, witnessPW1, witnessPA1] <;> norm_num

private theorem sum_witnessProbMass_univ : ∑ ω : WitnessOmega, witnessProbMass ω = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, witnessProbMass, witnessPU, witnessPW0,
    witnessPW1, witnessPA1]
  norm_num

/-- Probability measure on `WitnessOmega` generated by `witnessProbMass`. -/
noncomputable def witnessMeasure : Measure WitnessOmega :=
  Measure.sum (fun ω : WitnessOmega ↦ ENNReal.ofReal (witnessProbMass ω) • Measure.dirac ω)

private theorem witnessMeasure_apply (s : Set WitnessOmega) :
    witnessMeasure s =
      ∑ ω : WitnessOmega, s.indicator (fun ω' ↦ ENNReal.ofReal (witnessProbMass ω')) ω := by
  rw [witnessMeasure, Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω]

/-- `witnessMeasure` is a genuine probability measure. -/
instance instIsProbabilityMeasureWitness : IsProbabilityMeasure witnessMeasure where
  measure_univ := by
    rw [witnessMeasure_apply]
    simp only [indicator_univ, ← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦
      witnessProbMass_nonneg ω), sum_witnessProbMass_univ, ENNReal.ofReal_one]

private theorem witnessMeasure_integral (f : WitnessOmega → ℝ) :
    ∫ ω, f ω ∂witnessMeasure = ∑ ω : WitnessOmega, witnessProbMass ω * f ω := by
  have _ : IsFiniteMeasure (Measure.sum
      (fun ω : WitnessOmega ↦ ENNReal.ofReal (witnessProbMass ω) • Measure.dirac ω)) := by
    rw [← witnessMeasure]
    exact inferInstance
  rw [witnessMeasure, integral_sum_measure Integrable.of_finite, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (witnessProbMass_nonneg ω)]

/-- Staggered discontinuation holds in the witness model (`A 0 ≡ false = witnessPlan 0`). -/
theorem witness_isStaggeredDiscontinuation :
    IsStaggeredDiscontinuation witnessMeasure witnessA witnessPlan := by
  have huniv : staticRegimeEvent witnessA witnessPlan 0 = univ := by
    ext ω
    simp only [mem_staticRegimeEvent_iff, mem_univ, iff_true]
    intro i
    obtain rfl : i = 0 := by ext; exact Nat.lt_one_iff.mp i.2
    rfl
  rw [isStaggeredDiscontinuation_def, huniv, measure_univ]

private theorem witness_event_one_eq :
    staticRegimeEvent witnessA witnessPlan 1 = {ω : WitnessOmega | ω.2.2.2 = false} := by
  ext ω
  simp only [mem_staticRegimeEvent_iff, mem_ofPred_eq]
  constructor
  · intro h
    exact h ⟨1, by omega⟩
  · intro h ⟨i, hi⟩
    interval_cases i
    · rfl
    · exact h

private theorem witness_event_one_measure :
    witnessMeasure (staticRegimeEvent witnessA witnessPlan 1) = ENNReal.ofReal (7 / 16) := by
  rw [witnessMeasure_apply, witness_event_one_eq]
  simp only [indicator_apply, mem_ofPred_eq, Fintype.sum_prod_type, Fintype.sum_bool,
    witnessProbMass, witnessPU, witnessPW0, witnessPW1, witnessPA1]
  have hsum7 :
      (3 / 64 : ℝ) + 1 / 64 + (1 / 64 + 3 / 64) +
        (3 / 32 + 3 / 64 + (1 / 32 + 9 / 64)) = 7 / 16 := by norm_num
  rw [← hsum7]
  repeat rw [ENNReal.ofReal_add]
  all_goals norm_num

/-- Sequential positivity holds up to horizon $\tau = 1$ in the witness model. -/
theorem witness_hasSequentialPositivity :
    HasSequentialPositivity witnessMeasure witnessW (fun _ ↦ measurable_of_finite _)
      witnessA witnessPlan 1 := by
  rw [hasSequentialPositivity_def, hasSequentialPositivityDyn_def]
  refine ⟨?_, ?_⟩
  · intro k hk
    interval_cases k
    · rw [regimeEvent_staticRegime, witness_isStaggeredDiscontinuation]
      exact one_ne_zero
    · rw [regimeEvent_staticRegime, witness_event_one_measure]
      norm_num
  · intro t ht1 ht2
    obtain rfl : t = 1 := by omega
    rw [Nat.sub_self,
      cond_regimeEvent_zero_eq_self (W := witnessW) (MeasurableSet.of_discrete)
        ((isStaggeredDiscontinuation_iff_dyn _ witnessW _ _).mp witness_isStaggeredDiscontinuation)]
    refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
    have hsub : s ∩ staticRegimeEvent witnessA witnessPlan 1 = ∅ := by
      by_contra hne
      obtain ⟨ω₀, hω₀s, hω₀E1⟩ := nonempty_iff_ne_empty.mpr hne
      have hpos_atom : 0 < witnessProbMass ω₀ := by
        rcases ω₀ with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;>
          simp [witnessProbMass, witnessPU, witnessPW0, witnessPW1, witnessPA1] at hω₀E1 ⊢
      have hcond_zero :
          witnessMeasure (staticRegimeEvent witnessA witnessPlan 1 ∩ s) = 0 := by
        rw [trim_measurableSet_eq _ hs, regimeEvent_staticRegime,
          cond_apply' (MeasurableSet.of_discrete), witness_event_one_measure] at hzero
        have hinv : (ENNReal.ofReal (7 / 16))⁻¹ ≠ 0 := by norm_num
        exact (mul_eq_zero.mp hzero).resolve_left hinv
      rw [witnessMeasure_apply, sum_eq_zero_iff] at hcond_zero
      have hω₀_zero := hcond_zero ω₀ (mem_univ ω₀)
      have hmem₀ : ω₀ ∈ staticRegimeEvent witnessA witnessPlan 1 ∩ s := ⟨hω₀E1, hω₀s⟩
      rw [indicator_of_mem hmem₀, ENNReal.ofReal_eq_zero] at hω₀_zero
      linarith
    have hs_empty : s = ∅ := by
      by_contra hne
      obtain ⟨ω₀, hω₀s⟩ := nonempty_iff_ne_empty.mpr hne
      let ω₁ : WitnessOmega := (ω₀.1, ω₀.2.1, ω₀.2.2.1, false)
      have hhist_eq : hist witnessW 1 ω₁ = hist witnessW 1 ω₀ := by
        ext ⟨i, hi⟩
        interval_cases i <;> rfl
      have hω₁s : ω₁ ∈ s := by
        rcases hs with ⟨T, _, rfl⟩
        simpa only [Set.mem_preimage, hhist_eq] using hω₀s
      have hω₁E1 : ω₁ ∈ staticRegimeEvent witnessA witnessPlan 1 := by
        rw [witness_event_one_eq]; rfl
      have hmem : ω₁ ∈ s ∩ staticRegimeEvent witnessA witnessPlan 1 := ⟨hω₁s, hω₁E1⟩
      rw [hsub] at hmem
      exact hmem
    rw [hs_empty, measure_empty]

private theorem witness_prob_cond0 :
    IsProbabilityMeasure (witnessMeasure[|staticRegimeEvent witnessA witnessPlan 0]) :=
  witness_hasSequentialPositivity.isProbabilityMeasure_cond (Nat.zero_le 1)

private theorem witness_prob_cond1 :
    IsProbabilityMeasure (witnessMeasure[|staticRegimeEvent witnessA witnessPlan 1]) :=
  witness_hasSequentialPositivity.isProbabilityMeasure_cond (le_refl 1)

/-- SUTVA holds up to horizon $\tau = 1$ in the witness model. -/
theorem witness_satisfiesSUTVA :
    SatisfiesSUTVA witnessW witnessA witnessPlan witnessY witnessYPot 1 := by
  rw [satisfiesSUTVA_iff]
  intro t ht ω hω
  have hAt : witnessA t ω = witnessPlan t := hω ⟨t, Nat.lt_succ_self t⟩
  simp [witnessY, hAt, witnessPlan, boolInd]

/-- Conditional parallel trends holds up to horizon $\tau = 1$ in the witness model because the
time-invariant unmeasured confounder $U$ cancels in $Y_1(\overline{0}) - Y_0(\overline{0})$. -/
theorem witness_satisfiesParallelTrends :
    SatisfiesParallelTrends witnessMeasure witnessW witnessA witnessPlan witnessYPot 1 := by
  have hW : ∀ t, Measurable (witnessW t) := fun _ ↦ measurable_of_finite _
  have hpos_dyn :
      HasSequentialPositivityDyn witnessMeasure witnessW hW
        witnessA (staticRegime (𝒲 := Bool) witnessPlan) 1 := witness_hasSequentialPositivity
  have _ := witness_prob_cond0
  have _ := witness_prob_cond1
  rw [satisfiesParallelTrends_iff]
  intro t ht1 ht2 k hk
  obtain rfl : t = 1 := by omega
  interval_cases k
  · exact Filter.EventuallyEq.rfl
  · have hdiff_eq :
        (fun ω ↦ witnessYPot 1 ω - witnessYPot 0 ω) =
          fun ω ↦ 2 + 4 * boolInd (witnessW 1 ω) := by
      ext ω
      simp only [witnessYPot]
      ring
    have hsm : StronglyMeasurable[histSigma witnessW 1]
        (fun ω ↦ witnessYPot 1 ω - witnessYPot 0 ω) := by
      rw [hdiff_eq]
      exact stronglyMeasurable_const.add
        (stronglyMeasurable_const.mul
          ((measurable_of_finite boolInd).comp
            (measurable_coord_histSigma witnessW (le_refl 1))).stronglyMeasurable)
    have h0 :
        (witnessMeasure[|staticRegimeEvent witnessA witnessPlan 0])[
          fun ω ↦ witnessYPot 1 ω - witnessYPot 0 ω | histSigma witnessW 1]
          =ᵐ[witnessMeasure[|staticRegimeEvent witnessA witnessPlan 0]]
        (fun ω ↦ witnessYPot 1 ω - witnessYPot 0 ω) :=
      Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (histSigma_le hW 1) hsm Integrable.of_finite)
    have h1 :
        (witnessMeasure[|staticRegimeEvent witnessA witnessPlan 1])[
          fun ω ↦ witnessYPot 1 ω - witnessYPot 0 ω | histSigma witnessW 1]
          =ᵐ[witnessMeasure[|staticRegimeEvent witnessA witnessPlan 1]]
        (fun ω ↦ witnessYPot 1 ω - witnessYPot 0 ω) :=
      Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (histSigma_le hW 1) hsm Integrable.of_finite)
    have h1_prev :
        (witnessMeasure[|staticRegimeEvent witnessA witnessPlan 1])[
          fun ω ↦ witnessYPot 1 ω - witnessYPot 0 ω | histSigma witnessW 1]
          =ᵐ[witnessMeasure[|staticRegimeEvent witnessA witnessPlan 0]]
        (fun ω ↦ witnessYPot 1 ω - witnessYPot 0 ω) := by
      simpa only [regimeEvent_staticRegime] using
        hpos_dyn.ae_prev_of_ae_succ (le_refl 1) stronglyMeasurable_condExp hsm h1
    exact h0.trans h1_prev.symm

/-- Verification of Lemma 1 (`ptGFormulaParam_eq_causalMean`) on the witness model: the parallel
trends $g$-formula $\psi_1$ recovers $\mu_1 = \mathbb{E}\{Y_1(\overline{0})\}$. -/
theorem witness_ptGFormulaParam_eq_causalMean :
    ptGFormulaParam witnessMeasure witnessW witnessA witnessPlan 1 witnessY =
      causalMean witnessMeasure witnessYPot 1 :=
  ptGFormulaParam_eq_causalMean (fun _ ↦ measurable_of_finite _)
    witness_isStaggeredDiscontinuation witness_hasSequentialPositivity
    witness_satisfiesSUTVA witness_satisfiesParallelTrends
    (fun _ _ ↦ Integrable.of_finite) (le_refl 1)

private noncomputable def witnessStdInner (ω : WitnessOmega) : ℝ :=
  match witnessW 0 ω, witnessW 1 ω with
  | false, false => 4
  | false, true => 25 / 3
  | true, false => 6
  | true, true => 31 / 3

private theorem witness_condExp_Y1_E1 :
    (witnessMeasure[|staticRegimeEvent witnessA witnessPlan 1])[witnessY 1 | histSigma witnessW 1]
      =ᵐ[witnessMeasure[|staticRegimeEvent witnessA witnessPlan 1]]
    witnessStdInner := by
  classical
  have hW : ∀ t, Measurable (witnessW t) := fun _ ↦ measurable_of_finite _
  have _ := witness_prob_cond1
  have hsm_inner : StronglyMeasurable[histSigma witnessW 1] witnessStdInner := by
    let gFn : (Fin 2 → Bool) → ℝ := fun w ↦
      match w 0, w 1 with
      | false, false => 4
      | false, true => 25 / 3
      | true, false => 6
      | true, true => 31 / 3
    have heq : witnessStdInner = fun ω ↦ gFn (hist witnessW 1 ω) := by
      ext ω; rfl
    rw [heq]
    exact ((measurable_of_finite gFn).comp
      (measurable_hist_histSigma witnessW 1)).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (histSigma_le hW 1)
    Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
    hsm_inner.aestronglyMeasurable).symm
  intro s hs _
  have hcond_int : ∀ f : WitnessOmega → ℝ,
      ∫ ω in s, f ω ∂(witnessMeasure[|staticRegimeEvent witnessA witnessPlan 1]) =
        (16 / 7 : ℝ) * ∑ ω : WitnessOmega,
          if ω ∈ staticRegimeEvent witnessA witnessPlan 1 ∩ s then
            witnessProbMass ω * f ω
          else 0 := by
    intro f
    rw [← integral_indicator (MeasurableSet.of_discrete), ProbabilityTheory.cond,
      integral_smul_measure]
    have hinv :
        (witnessMeasure (staticRegimeEvent witnessA witnessPlan 1))⁻¹.toReal = 16 / 7 := by
      rw [witness_event_one_measure, ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [smul_eq_mul, hinv, integral_indicator (MeasurableSet.of_discrete),
      Measure.restrict_restrict (MeasurableSet.of_discrete),
      ← integral_indicator (MeasurableSet.of_discrete), witnessMeasure_integral]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [inter_comm]
    by_cases hω : ω ∈ staticRegimeEvent witnessA witnessPlan 1 ∩ s <;> simp [hω]
  rw [hcond_int witnessStdInner, hcond_int (witnessY 1)]
  congr 1
  rcases hs with ⟨T, _, rfl⟩
  have hpair_eq : ∀ w0 w1 : Bool,
      (∑ u : Bool,
        if (u, w0, w1, false) ∈ staticRegimeEvent witnessA witnessPlan 1 ∩
            (hist witnessW 1 ⁻¹' T) then
          witnessProbMass (u, w0, w1, false) * witnessStdInner (u, w0, w1, false)
        else 0) =
      (∑ u : Bool,
        if (u, w0, w1, false) ∈ staticRegimeEvent witnessA witnessPlan 1 ∩
            (hist witnessW 1 ⁻¹' T) then
          witnessProbMass (u, w0, w1, false) * witnessY 1 (u, w0, w1, false)
        else 0) := by
    intro w0 w1
    have hE1_mem : ∀ u : Bool, (u, w0, w1, false) ∈ staticRegimeEvent witnessA witnessPlan 1 := by
      intro u; rw [witness_event_one_eq]; rfl
    have hhist_const : ∀ u : Bool,
        hist witnessW 1 (u, w0, w1, false) = hist witnessW 1 (false, w0, w1, false) := by
      intro u; ext ⟨i, hi⟩; interval_cases i <;> rfl
    by_cases hT : hist witnessW 1 (false, w0, w1, false) ∈ T
    · simp only [Fintype.sum_bool, mem_inter_iff, Set.mem_preimage, hE1_mem, hhist_const, hT,
        and_self, ↓reduceIte, witnessProbMass, witnessPU, witnessPW0, witnessPW1, witnessPA1,
        witnessStdInner, witnessY, witnessYPot, witnessW, witnessA, witnessU, boolInd]
      cases w0 <;> cases w1 <;> norm_num
    · simp only [Fintype.sum_bool, mem_inter_iff, Set.mem_preimage, hE1_mem, hhist_const, hT,
        and_false, ↓reduceIte, add_zero]
  have hsplit : ∀ f : WitnessOmega → ℝ,
      (∑ ω : WitnessOmega,
        if ω ∈ staticRegimeEvent witnessA witnessPlan 1 ∩ (hist witnessW 1 ⁻¹' T) then
          witnessProbMass ω * f ω
        else 0) =
      ∑ w0 : Bool, ∑ w1 : Bool, ∑ u : Bool,
        if (u, w0, w1, false) ∈ staticRegimeEvent witnessA witnessPlan 1 ∩
            (hist witnessW 1 ⁻¹' T) then
          witnessProbMass (u, w0, w1, false) * f (u, w0, w1, false)
        else 0 := by
    intro f
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, witness_event_one_eq, mem_inter_iff,
      mem_ofPred_eq, Bool.true_eq_false, false_and, ↓reduceIte]
    ring
  rw [hsplit witnessStdInner, hsplit (witnessY 1)]
  refine Finset.sum_congr rfl fun w0 _ ↦ Finset.sum_congr rfl fun w1 _ ↦ hpair_eq w0 w1

/-- Sequential exchangeability fails in the witness model: the standard $g$-formula $\phi_{1,1}$
is biased for the causal mean $\mu_1 = \mathbb{E}\{Y_1(\overline{0})\}$ because $U$ confounds
both $A_1$ and $Y_1(\overline{0})$. -/
theorem witness_gFormulaParam_ne_causalMean :
    gFormulaParam witnessMeasure witnessW witnessA witnessPlan 1 1 witnessY ≠
      causalMean witnessMeasure witnessYPot 1 := by
  have hW : ∀ t, Measurable (witnessW t) := fun _ ↦ measurable_of_finite _
  have hpos_dyn :
      HasSequentialPositivityDyn witnessMeasure witnessW hW
        witnessA (staticRegime (𝒲 := Bool) witnessPlan) 1 := witness_hasSequentialPositivity
  have _ := witness_prob_cond0
  have h_mu1 : causalMean witnessMeasure witnessYPot 1 = 8 := by
    rw [causalMean_def, witnessMeasure_integral]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, witnessProbMass, witnessPU, witnessPW0,
      witnessPW1, witnessPA1, witnessYPot, witnessW, witnessU, boolInd]
    norm_num
  have hae_E0 :
      iterCondExp witnessMeasure witnessW witnessA
        (staticRegime (𝒲 := Bool) witnessPlan) 1 1 (witnessY 1)
        =ᵐ[witnessMeasure[|staticRegimeEvent witnessA witnessPlan 0]]
      witnessStdInner := by
    rw [iterCondExp_eq_condExp witnessMeasure witnessW witnessA
      (staticRegime (𝒲 := Bool) witnessPlan) le_rfl (witnessY 1),
      iterCondExp_succ_self, regimeEvent_staticRegime]
    have hsm_inner : StronglyMeasurable[histSigma witnessW 1] witnessStdInner := by
      let gFn : (Fin 2 → Bool) → ℝ := fun w ↦
        match w 0, w 1 with
        | false, false => 4
        | false, true => 25 / 3
        | true, false => 6
        | true, true => 31 / 3
      have heq : witnessStdInner = fun ω ↦ gFn (hist witnessW 1 ω) := by
        ext ω; rfl
      rw [heq]
      exact ((measurable_of_finite gFn).comp
        (measurable_hist_histSigma witnessW 1)).stronglyMeasurable
    simpa only [regimeEvent_staticRegime] using
      hpos_dyn.ae_prev_of_ae_succ (le_refl 1) stronglyMeasurable_condExp hsm_inner
        witness_condExp_Y1_E1
  have h_phi11 :
      gFormulaParam witnessMeasure witnessW witnessA witnessPlan 1 1 witnessY = 43 / 6 := by
    rw [gFormulaParam_def, gFormulaParamDyn_def, seqGFormulaTerm_def,
      iterCondExp_eq_condExp witnessMeasure witnessW witnessA
        (staticRegime (𝒲 := Bool) witnessPlan) (Nat.zero_le 1) (witnessY 1),
      integral_condExp (histSigma_le hW 0), regimeEvent_staticRegime,
      integral_congr_ae hae_E0,
      ← regimeEvent_staticRegime (W := witnessW),
      cond_regimeEvent_zero_eq_self (W := witnessW) (MeasurableSet.of_discrete)
        ((isStaggeredDiscontinuation_iff_dyn _ witnessW _ _).mp
          witness_isStaggeredDiscontinuation),
      witnessMeasure_integral]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, witnessProbMass, witnessPU, witnessPW0,
      witnessPW1, witnessPA1, witnessStdInner, witnessW]
    norm_num
  rw [h_mu1, h_phi11]
  norm_num

end LongitudinalWitness

end

end Papers.arxiv_2206_05788
