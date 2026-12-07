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
public import Papers.arxiv_2206_05788.Estimators

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Doubly Robust Targeted Maximum Likelihood Estimation (TMLE)

Formalization of Section 4.4 of Renson et al. (`arXiv:2206.05788v2`),
defining the longitudinal efficient influence curve `tmleEIC`, proving double
robustness of both the component estimating equations (`tmleEIC_doubly_robust`) and the assembled
parallel trends TMLE estimator (`tmle_ptGFormulaParam_doubly_robust`), and verifying separation
from singly robust IPW and ICE estimators on a two-state longitudinal model
(`tmle_double_robustness_separation`).

## Main declarations

- `Papers.arxiv_2206_05788.tmleEIC`
- `Papers.arxiv_2206_05788.tmleEIC_mean_zero_of_outcome_correct`
- `Papers.arxiv_2206_05788.tmleEIC_mean_zero_of_treatment_correct`
- `Papers.arxiv_2206_05788.tmleEIC_doubly_robust`
- `Papers.arxiv_2206_05788.tmlePtGFormula`
- `Papers.arxiv_2206_05788.tmle_ptGFormulaParam_doubly_robust`
- `Papers.arxiv_2206_05788.tmle_double_robustness_separation`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.05788v2`), Section 4.4.

## Formalization Notes

None.
-/

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_05788

public section

section DoublyRobustTMLE

variable {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]

/-- Efficient influence curve $D^*_{j,k}(O; Q, g, \phi_{j,k})$:
$$D^*_{j,k}(O; Q, g, \phi_{j,k}) =
\sum_{m=0}^k \frac{\mathbf{1}_{\{\overline{A}_m = \overline{a}_m^*\}}}
{g_{0,m}(\overline{a}_m^*, \overline{W}_m)}
\big\{Q^{j,k,m+1}(\overline{a}^*) - Q^{j,k,m}(\overline{a}^*)\big\} +
Q^{j,k,0}(\overline{a}^*) - \phi_{j,k}.$$ -/
noncomputable def tmleEIC (A : ℕ → Ω → 𝒜) (W : ℕ → Ω → 𝒲) (a : ℕ → 𝒜)
    (g : (m : ℕ) → (Fin (m + 1) → 𝒲) → ℝ) (Q : ℕ → Ω → ℝ) (k : ℕ) (φ : ℝ) (ω : Ω) : ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    (Set.indicator (staticRegimeEvent A a m) (fun _ ↦ (1 : ℝ)) ω / g m (hist W m ω)) *
      (Q (m + 1) ω - Q m ω) + Q 0 ω - φ

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Definitional equation for `tmleEIC`. -/
theorem tmleEIC_def (A : ℕ → Ω → 𝒜) (W : ℕ → Ω → 𝒲) (a : ℕ → 𝒜)
    (g : (m : ℕ) → (Fin (m + 1) → 𝒲) → ℝ) (Q : ℕ → Ω → ℝ) (k : ℕ) (φ : ℝ) (ω : Ω) :
    tmleEIC A W a g Q k φ ω =
      ∑ m ∈ Finset.range (k + 1),
        (Set.indicator (staticRegimeEvent A a m) (fun _ ↦ (1 : ℝ)) ω / g m (hist W m ω)) *
          (Q (m + 1) ω - Q m ω) + Q 0 ω - φ := by
  unfold tmleEIC; rfl

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Evaluation of `tmleEIC`. -/
@[simp] theorem tmleEIC_apply (A : ℕ → Ω → 𝒜) (W : ℕ → Ω → 𝒲) (a : ℕ → 𝒜)
    (g : (m : ℕ) → (Fin (m + 1) → 𝒲) → ℝ) (Q : ℕ → Ω → ℝ) (k : ℕ) (φ : ℝ) (ω : Ω) :
    tmleEIC A W a g Q k φ ω =
      ∑ m ∈ Finset.range (k + 1),
        (Set.indicator (staticRegimeEvent A a m) (fun _ ↦ (1 : ℝ)) ω / g m (hist W m ω)) *
          (Q (m + 1) ω - Q m ω) + Q 0 ω - φ := by
  unfold tmleEIC; rfl

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
private noncomputable def tmleWt (A : ℕ → Ω → 𝒜) (W : ℕ → Ω → 𝒲) (a : ℕ → 𝒜)
    (g : (m : ℕ) → (Fin (m + 1) → 𝒲) → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  Set.indicator (staticRegimeEvent A a m) (fun _ ↦ (1 : ℝ)) ω / g m (hist W m ω)

private theorem integrable_range_sum {μ : Measure Ω} {f : ℕ → Ω → ℝ} {n : ℕ}
    (hf : ∀ m < n, Integrable (f m) μ) : Integrable (fun ω ↦ ∑ m ∈ Finset.range n, f m ω) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ih fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)).add (hf n (Nat.lt_succ_self n))

private theorem integral_range_sum_eq {μ : Measure Ω} {f : ℕ → Ω → ℝ} (n : ℕ)
    (hf : ∀ m < n, Integrable (f m) μ) :
    ∫ ω, (∑ m ∈ Finset.range n, f m ω) ∂μ = ∑ m ∈ Finset.range n, ∫ ω, f m ω ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      rw [integral_add (integrable_range_sum fun m hm ↦ hf m (Nat.lt_succ_of_lt hm))
        (hf n (Nat.lt_succ_self n)), ih fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)]

omit [MeasurableSpace 𝒲] in
private theorem integrable_tmle_aug_sub {P : Measure Ω} {A : ℕ → Ω → 𝒜} {W : ℕ → Ω → 𝒲}
    {a : ℕ → 𝒜} {g : (m : ℕ) → (Fin (m + 1) → 𝒲) → ℝ} {Q : ℕ → Ω → ℝ} {k : ℕ}
    (hint_Q_next : ∀ m ≤ k, Integrable (fun ω ↦ tmleWt A W a g m ω * Q (m + 1) ω) P)
    (hint_Q_curr : ∀ m ≤ k, Integrable (fun ω ↦ tmleWt A W a g m ω * Q m ω) P) :
    ∀ m ≤ k, Integrable (fun ω ↦ tmleWt A W a g m ω * (Q (m + 1) ω - Q m ω)) P := by
  intro m hmk
  have heq : (fun ω ↦ tmleWt A W a g m ω * (Q (m + 1) ω - Q m ω)) =
      fun ω ↦ tmleWt A W a g m ω * Q (m + 1) ω - tmleWt A W a g m ω * Q m ω := by ext ω; ring
  rw [heq]; exact (hint_Q_next m hmk).sub (hint_Q_curr m hmk)

omit [MeasurableSpace 𝒲] in
private theorem integral_tmleEIC_split {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → 𝒜} {W : ℕ → Ω → 𝒲} {a : ℕ → 𝒜}
    {g : (m : ℕ) → (Fin (m + 1) → 𝒲) → ℝ} {Q : ℕ → Ω → ℝ} {k : ℕ} {φ : ℝ}
    (hint_aug : ∀ m ≤ k, Integrable (fun ω ↦ tmleWt A W a g m ω * (Q (m + 1) ω - Q m ω)) P)
    (hint_Q0 : Integrable (Q 0) P) :
    ∫ ω, tmleEIC A W a g Q k φ ω ∂P =
      (∑ m ∈ Finset.range (k + 1), ∫ ω, tmleWt A W a g m ω * (Q (m + 1) ω - Q m ω) ∂P) +
        (∫ ω, Q 0 ω ∂P) - φ := by
  let S : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.range (k + 1), tmleWt A W a g m ω * (Q (m + 1) ω - Q m ω)
  have hS_int : Integrable S P :=
    integrable_range_sum fun m hm ↦ hint_aug m (Nat.lt_succ_iff.mp hm)
  have h_eq : tmleEIC A W a g Q k φ = fun ω ↦ (S ω + Q 0 ω) - φ := by
    ext ω; rw [tmleEIC_def]; rfl
  rw [h_eq, integral_sub (f := fun ω ↦ S ω + Q 0 ω) (g := fun _ ↦ φ)
      (hS_int.add hint_Q0) (integrable_const _),
    integral_add (f := S) (g := Q 0) hS_int hint_Q0,
    integral_range_sum_eq (μ := P) (k + 1) fun m hm ↦ hint_aug m (Nat.lt_succ_iff.mp hm),
    integral_const, probReal_univ, one_smul]

/-- **Unbiasedness of `tmleEIC` under correctly specified outcome regressions**:
$\mathbb{E}[D^*_{j,k}(O; Q, g, \phi_{j,k})] = 0$ for arbitrary measurable $g$. -/
theorem tmleEIC_mean_zero_of_outcome_correct
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {g : (m : ℕ) → (Fin (m + 1) → 𝒲) → ℝ}
    {Q : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ} {j k : ℕ}
    (hE : ∀ m ≤ k, MeasurableSet (staticRegimeEvent A a m))
    (hstag : IsStaggeredDiscontinuation P A a) (hpos : HasSequentialPositivity P W hW A a k)
    (hg_meas : ∀ m ≤ k, Measurable (g m))
    (hQ_sm : ∀ m ≤ k, StronglyMeasurable[histSigma W m] (Q m)) (hQ_term : Q (k + 1) = Y j)
    (hQ_correct : ∀ m ≤ k,
      Q m =ᵐ[P[|staticRegimeEvent A a m]] iceIterRegression P W A a Y j k m)
    (hint_Q : IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j))
    (hint_aug : ∀ m ≤ k, Integrable (fun ω ↦
      (Set.indicator (staticRegimeEvent A a m) (fun _ ↦ (1 : ℝ)) ω / g m (hist W m ω)) *
        (Q (m + 1) ω - Q m ω)) P)
    (hint_true_aug : ∀ m ≤ k, Integrable (fun ω ↦
      (g m (hist W m ω))⁻¹ * iceIterRegression P W A a Y j k (m + 1) ω)
      (P[|staticRegimeEvent A a m])) :
    ∫ ω, tmleEIC A W a g Q k (gFormulaParam P W A a j k Y) ω ∂P = 0 := by
  have hE0_eq : MeasurableSet (staticRegimeEvent A a 0) := hE 0 (Nat.zero_le k)
  have hQ0_ae_P : Q 0 =ᵐ[P] iceIterRegression P W A a Y j k 0 := by
    have h0 := hQ_correct 0 (Nat.zero_le k)
    rwa [← regimeEvent_staticRegime (W := W),
      cond_regimeEvent_zero_eq_self (W := W) (regimeEvent_staticRegime W A a 0 ▸ hE0_eq)
        ((isStaggeredDiscontinuation_iff_dyn P W A a).mp hstag)] at h0
  have hQ0_int : Integrable (Q 0) P := by
    have h0_cond : Integrable (iceIterRegression P W A a Y j k 0)
        (P[|staticRegimeEvent A a 0]) := by
      rw [iceIterRegression_def]; simpa only [regimeEvent_staticRegime] using
        integrable_iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) (Nat.zero_le k) (Y j)
    rw [← regimeEvent_staticRegime (W := W),
      cond_regimeEvent_zero_eq_self (W := W) (regimeEvent_staticRegime W A a 0 ▸ hE0_eq)
        ((isStaggeredDiscontinuation_iff_dyn P W A a).mp hstag)] at h0_cond
    exact h0_cond.congr hQ0_ae_P.symm
  rw [integral_tmleEIC_split hint_aug hQ0_int]
  have h_each_zero : ∀ m ∈ Finset.range (k + 1),
      ∫ ω, tmleWt A W a g m ω * (Q (m + 1) ω - Q m ω) ∂P = 0 := by
    intro m hm; have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hEm_ne : P (staticRegimeEvent A a m) ≠ 0 := by
      simpa only [regimeEvent_staticRegime] using hpos.event_ne_zero hmk
    have hProb_m : IsProbabilityMeasure (P[|staticRegimeEvent A a m]) :=
      cond_isProbabilityMeasure hEm_ne
    have h_ind : (fun ω ↦ tmleWt A W a g m ω * (Q (m + 1) ω - Q m ω)) =
        (staticRegimeEvent A a m).indicator (fun ω ↦
          (g m (hist W m ω))⁻¹ * (Q (m + 1) ω - Q m ω)) := by
      ext ω; dsimp [tmleWt]; by_cases hω : ω ∈ staticRegimeEvent A a m <;> simp [hω, div_eq_mul_inv]
    rw [h_ind, integral_indicator_cond_eq (hE m hmk) hEm_ne]
    have hQ_next_ae : Q (m + 1) =ᵐ[P[|staticRegimeEvent A a m]]
        iceIterRegression P W A a Y j k (m + 1) := by
      rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
      · have hpos_dyn : HasSequentialPositivityDyn P W hW A (staticRegime (𝒲 := 𝒲) a) k := hpos
        simpa only [regimeEvent_staticRegime, iceIterRegression_def] using
          hpos_dyn.ae_prev_of_ae_succ (Nat.succ_le_of_lt hlt)
            (hQ_sm (m + 1) (Nat.succ_le_of_lt hlt))
            (stronglyMeasurable_iterCondExp P W A (staticRegime (𝒲 := 𝒲) a)
              (Nat.succ_le_of_lt hlt) (Y j))
            (by simpa only [regimeEvent_staticRegime, iceIterRegression_def] using
              hQ_correct (m + 1) (Nat.succ_le_of_lt hlt))
      · rw [hQ_term, iceIterRegression_succ_self]
    have hg_sm : StronglyMeasurable[histSigma W m] (fun ω ↦ (g m (hist W m ω))⁻¹) :=
      ((hg_meas m hmk).comp (measurable_hist_histSigma W m)).inv.stronglyMeasurable
    have hZ_int : Integrable (iceIterRegression P W A a Y j k (m + 1))
        (P[|staticRegimeEvent A a m]) := by
      simpa only [iceIterRegression_def, regimeEvent_staticRegime] using hint_Q m hmk
    have hpull := condExp_mul_of_stronglyMeasurable_left hg_sm (hint_true_aug m hmk) hZ_int
    have hae_integrand : (fun ω ↦ (g m (hist W m ω))⁻¹ * (Q (m + 1) ω - Q m ω))
          =ᵐ[P[|staticRegimeEvent A a m]]
        fun ω ↦ (g m (hist W m ω))⁻¹ * iceIterRegression P W A a Y j k (m + 1) ω -
          (P[|staticRegimeEvent A a m])[fun ω' ↦
            (g m (hist W m ω'))⁻¹ * iceIterRegression P W A a Y j k (m + 1) ω' |
              histSigma W m] ω := by
      filter_upwards [hQ_next_ae, hQ_correct m hmk, hpull] with ω h1 h2 h3
      have h3' : (P[|staticRegimeEvent A a m])[fun ω' ↦
          (g m (hist W m ω'))⁻¹ * iceIterRegression P W A a Y j k (m + 1) ω' | histSigma W m] ω =
          (g m (hist W m ω))⁻¹ *
            (P[|staticRegimeEvent A a m])[iceIterRegression P W A a Y j k (m + 1) |
              histSigma W m] ω := h3
      rw [h1, h2, h3', iceIterRegression_eq_condExp P W A a Y hmk, mul_sub]
    rw [integral_congr_ae hae_integrand, integral_sub (hint_true_aug m hmk) integrable_condExp,
      integral_condExp (histSigma_le hW m), sub_self, mul_zero]
  rw [Finset.sum_eq_zero h_each_zero, zero_add, integral_congr_ae hQ0_ae_P,
    ← gFormulaParam_eq_integral_ice hE0_eq hstag Y j k, sub_self]

/-- **Unbiasedness of `tmleEIC` under correctly specified treatment propensities**:
$\mathbb{E}[D^*_{j,k}(O; Q, g, \phi_{j,k})] = 0$ for arbitrary $\sigma(\overline{W}_m)$-measurable
$Q_m$, by telescoping cancellation. -/
theorem tmleEIC_mean_zero_of_treatment_correct
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ}
    {g : (m : ℕ) → (Fin (m + 1) → 𝒲) → ℝ} {Q : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ} {j k : ℕ}
    (hE : ∀ m ≤ k, MeasurableSet (staticRegimeEvent A a m))
    (hA_eq : ∀ m ≤ k, MeasurableSet {ω | A m ω = a m})
    (hstag : IsStaggeredDiscontinuation P A a) (hpos : HasSequentialPositivity P W hW A a k)
    (hp : IsCorrectTreatmentPropensity P W A a p k)
    (hg_eq : ∀ m ≤ k, ∀ ω, g m (hist W m ω) = cumTreatmentProb p a W m ω)
    (hQ_sm : ∀ m ≤ k, StronglyMeasurable[histSigma W m] (Q m)) (hQ_term : Q (k + 1) = Y j)
    (hint_Q_next : ∀ m ≤ k, Integrable (fun ω ↦
      (Set.indicator (staticRegimeEvent A a m) (fun _ ↦ (1 : ℝ)) ω / g m (hist W m ω)) *
        Q (m + 1) ω) P)
    (hint_Q_curr : ∀ m ≤ k, Integrable (fun ω ↦
      (Set.indicator (staticRegimeEvent A a m) (fun _ ↦ (1 : ℝ)) ω / g m (hist W m ω)) *
        Q m ω) P)
    (hint_Q0 : Integrable (Q 0) P)
    (hint_Q_cond : ∀ m ≤ k, Integrable (Q m) (P[|staticRegimeEvent A a m]))
    (hint_ipw_iter : ∀ m ≤ k, Integrable (fun ω ↦
      (staticRegimeEvent A a m).indicator (fun _ ↦ (1 : ℝ)) ω / cumTreatmentProb p a W m ω *
        iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) k (m + 1) (Y j) ω) P)
    (hint_iter : IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j)) :
    ∫ ω, tmleEIC A W a g Q k (gFormulaParam P W A a j k Y) ω ∂P = 0 := by
  rw [integral_tmleEIC_split (integrable_tmle_aug_sub hint_Q_next hint_Q_curr) hint_Q0]
  let aSeq : ℕ → ℝ := fun m ↦ ∫ ω, tmleWt A W a g m ω * Q m ω ∂P
  have h_wt_eq : ∀ m ≤ k, ∀ f : Ω → ℝ, (fun ω ↦ tmleWt A W a g m ω * f ω) =
      fun ω ↦ (staticRegimeEvent A a m).indicator (fun _ ↦ (1 : ℝ)) ω /
        cumTreatmentProb p a W m ω * f ω := by
    intro m hmk f; ext ω; dsimp [tmleWt]; rw [hg_eq m hmk]
  have h_stage_collapse : ∀ m < k,
      ∫ ω, tmleWt A W a g m ω * Q (m + 1) ω ∂P = aSeq (m + 1) := by
    intro m hmk; have hm_le : m ≤ k := Nat.le_of_lt hmk; have hm1_le : m + 1 ≤ k := hmk
    have hstep := integral_regime_cumProb_step (hE m hm_le) (hA_eq (m + 1) hm1_le) hpos hp hm1_le
      (hint_Q_cond (m + 1) hm1_le)
      (by rw [← h_wt_eq (m + 1) hm1_le]; exact hint_Q_curr (m + 1) hm1_le)
    have hProb_m1 : IsProbabilityMeasure (P[|staticRegimeEvent A a (m + 1)]) := by
      simpa only [regimeEvent_staticRegime] using hpos.isProbabilityMeasure_cond hm1_le
    rw [condExp_of_stronglyMeasurable (histSigma_le hW (m + 1))
      (hQ_sm (m + 1) hm1_le) (hint_Q_cond (m + 1) hm1_le)] at hstep
    dsimp [aSeq]; rw [h_wt_eq (m + 1) hm1_le, h_wt_eq m hm_le, hstep]
  have h_base0 : aSeq 0 = ∫ ω, Q 0 ω ∂P := by
    dsimp [aSeq]
    rw [h_wt_eq 0 (Nat.zero_le k), integral_regime_cumProb_base hW (hE 0 (Nat.zero_le k)) hstag hp
      (hint_Q_cond 0 (Nat.zero_le k))
      (by rw [← h_wt_eq 0 (Nat.zero_le k)]; exact hint_Q_curr 0 (Nat.zero_le k)),
      condExp_of_stronglyMeasurable (histSigma_le hW 0)
        (hQ_sm 0 (Nat.zero_le k)) (hint_Q_cond 0 (Nat.zero_le k))]
  have h_ipw_k : ∫ ω, tmleWt A W a g k ω * Q (k + 1) ω ∂P = gFormulaParam P W A a j k Y := by
    rw [h_wt_eq k le_rfl, hQ_term]
    exact ipw_gFormulaParam_eq hE hA_eq hstag hpos hp hint_ipw_iter hint_iter
  have h_split_sum :
      (∑ m ∈ Finset.range (k + 1), ∫ ω, tmleWt A W a g m ω * (Q (m + 1) ω - Q m ω) ∂P) =
      ∑ m ∈ Finset.range (k + 1), (∫ ω, tmleWt A W a g m ω * Q (m + 1) ω ∂P - aSeq m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have heq : (fun ω ↦ tmleWt A W a g m ω * (Q (m + 1) ω - Q m ω)) =
        fun ω ↦ tmleWt A W a g m ω * Q (m + 1) ω - tmleWt A W a g m ω * Q m ω := by ext ω; ring
    rw [heq, integral_sub (f := fun ω ↦ tmleWt A W a g m ω * Q (m + 1) ω)
      (g := fun ω ↦ tmleWt A W a g m ω * Q m ω) (hint_Q_next m hmk) (hint_Q_curr m hmk)]
  rw [h_split_sum, Finset.sum_range_succ,
    Finset.sum_congr rfl fun m hm ↦ by rw [h_stage_collapse m (Finset.mem_range.mp hm)],
    Finset.sum_range_sub aSeq k, h_ipw_k, h_base0]
  dsimp [aSeq]; ring

/-- **Double robustness of `tmleEIC`**:
$\mathbb{E}[D^*_{j,k}(O; Q, g, \phi_{j,k})] = 0$ if **either** the outcome regressions $Q_m$
**or** the treatment propensities $g_m$ are correctly specified. -/
theorem tmleEIC_doubly_robust
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ}
    {g : (m : ℕ) → (Fin (m + 1) → 𝒲) → ℝ} {Q : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ} {j k : ℕ}
    (hE : ∀ m ≤ k, MeasurableSet (staticRegimeEvent A a m))
    (hA_eq : ∀ m ≤ k, MeasurableSet {ω | A m ω = a m})
    (hstag : IsStaggeredDiscontinuation P A a) (hpos : HasSequentialPositivity P W hW A a k)
    (hg_meas : ∀ m ≤ k, Measurable (g m))
    (hQ_sm : ∀ m ≤ k, StronglyMeasurable[histSigma W m] (Q m)) (hQ_term : Q (k + 1) = Y j)
    (hint_Q_next : ∀ m ≤ k, Integrable (fun ω ↦
      (Set.indicator (staticRegimeEvent A a m) (fun _ ↦ (1 : ℝ)) ω / g m (hist W m ω)) *
        Q (m + 1) ω) P)
    (hint_Q_curr : ∀ m ≤ k, Integrable (fun ω ↦
      (Set.indicator (staticRegimeEvent A a m) (fun _ ↦ (1 : ℝ)) ω / g m (hist W m ω)) *
        Q m ω) P)
    (hint_Q0 : Integrable (Q 0) P)
    (hint_Q_cond : ∀ m ≤ k, Integrable (Q m) (P[|staticRegimeEvent A a m]))
    (hint_true_aug : ∀ m ≤ k, Integrable (fun ω ↦
      (g m (hist W m ω))⁻¹ * iceIterRegression P W A a Y j k (m + 1) ω)
      (P[|staticRegimeEvent A a m]))
    (hint_ipw_iter : ∀ m ≤ k, Integrable (fun ω ↦
      (staticRegimeEvent A a m).indicator (fun _ ↦ (1 : ℝ)) ω / cumTreatmentProb p a W m ω *
        iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) k (m + 1) (Y j) ω) P)
    (hint_iter : IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j))
    (hdr :
      (∀ m ≤ k, Q m =ᵐ[P[|staticRegimeEvent A a m]] iceIterRegression P W A a Y j k m) ∨
      (IsCorrectTreatmentPropensity P W A a p k ∧
        ∀ m ≤ k, ∀ ω, g m (hist W m ω) = cumTreatmentProb p a W m ω)) :
    ∫ ω, tmleEIC A W a g Q k (gFormulaParam P W A a j k Y) ω ∂P = 0 := by
  rcases hdr with hQ_ok | ⟨hp_ok, hg_ok⟩
  · exact tmleEIC_mean_zero_of_outcome_correct hE hstag hpos hg_meas hQ_sm hQ_term hQ_ok
      hint_iter (integrable_tmle_aug_sub hint_Q_next hint_Q_curr) hint_true_aug
  · exact tmleEIC_mean_zero_of_treatment_correct hE hA_eq hstag hpos hp_ok hg_ok
      hQ_sm hQ_term hint_Q_next hint_Q_curr hint_Q0 hint_Q_cond hint_ipw_iter hint_iter

/-- TMLE estimator functional assembling component estimates $\widehat{\phi}_{j,k}^{\mathrm{TMLE}}$
into an estimate of $\psi_t$. -/
def tmlePtGFormula (φHat : ℕ × ℕ → ℝ) (t : ℕ) : ℝ :=
  φHat (0, 0) + ∑ k ∈ Finset.Icc 1 t, (φHat (k, k) - φHat (k - 1, k))

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Definitional equation for `tmlePtGFormula`. -/
theorem tmlePtGFormula_def (φHat : ℕ × ℕ → ℝ) (t : ℕ) :
    tmlePtGFormula φHat t =
      φHat (0, 0) + ∑ k ∈ Finset.Icc 1 t, (φHat (k, k) - φHat (k - 1, k)) := by
  unfold tmlePtGFormula; rfl

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Evaluation of `tmlePtGFormula`. -/
@[simp] theorem tmlePtGFormula_apply (φHat : ℕ × ℕ → ℝ) (t : ℕ) :
    tmlePtGFormula φHat t =
      φHat (0, 0) + ∑ k ∈ Finset.Icc 1 t, (φHat (k, k) - φHat (k - 1, k)) := by
  unfold tmlePtGFormula; rfl

/-- **Double robustness for the parallel trends TMLE estimator** (Section 4.4). -/
theorem tmle_ptGFormulaParam_doubly_robust
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a) {Y : ℕ → Ω → ℝ} {t : ℕ}
    (hpos : HasSequentialPositivity P W hW A a t)
    (hint : ∀ k ≤ t, ∀ j ≤ k, IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j))
    {gMod : ℕ → ℕ → (m : ℕ) → (Fin (m + 1) → 𝒲) → ℝ} {QMod : ℕ → ℕ → ℕ → Ω → ℝ}
    (heic_zero : ∀ k ≤ t, ∀ j ≤ k,
      ∫ ω, tmleEIC A W a (gMod j k) (QMod j k) k (gFormulaParam P W A a j k Y) ω ∂P = 0)
    {φHat : ℕ × ℕ → ℝ}
    (hroot : ∀ k ≤ t, ∀ j ≤ k,
      ∫ ω, tmleEIC A W a (gMod j k) (QMod j k) k (φHat (j, k)) ω ∂P = 0)
    (hint_eic : ∀ k ≤ t, ∀ j ≤ k,
      Integrable (tmleEIC A W a (gMod j k) (QMod j k) k (φHat (j, k))) P) :
    (∀ k ≤ t, ∀ j ≤ k,
      ∫ ω, tmleEIC A W a (gMod j k) (QMod j k) k (gFormulaParam P W A a j k Y) ω ∂P = 0) ∧
    psiEstFn t (fun p ↦ gFormulaParam P W A a p.1 p.2 Y) (ptGFormulaParam P W A a t Y) = 0 ∧
    tmlePtGFormula φHat t = ptGFormulaParam P W A a t Y := by
  have hφ_eq : ∀ k ≤ t, ∀ j ≤ k, φHat (j, k) = gFormulaParam P W A a j k Y := by
    intro k hkt j hjk
    have hr := hroot k hkt j hjk; have ht := heic_zero k hkt j hjk
    have heq_fn : tmleEIC A W a (gMod j k) (QMod j k) k (gFormulaParam P W A a j k Y) =
        fun ω ↦ tmleEIC A W a (gMod j k) (QMod j k) k (φHat (j, k)) ω +
          (φHat (j, k) - gFormulaParam P W A a j k Y) := by ext ω; simp [tmleEIC_apply]
    rw [heq_fn, integral_add (f := tmleEIC A W a (gMod j k) (QMod j k) k (φHat (j, k)))
        (g := fun _ ↦ φHat (j, k) - gFormulaParam P W A a j k Y)
        (hint_eic k hkt j hjk) (integrable_const _),
      hr, zero_add, integral_const, probReal_univ, one_smul] at ht; linarith
  refine ⟨heic_zero, psiEstFn_ptGFormulaParam_eq_zero hE0 hstag hpos hint, ?_⟩
  rw [tmlePtGFormula_def, ptGFormulaParam_eq_sum_gFormulaParam hE0 hstag hpos hint,
    hφ_eq 0 (Nat.zero_le t) 0 le_rfl]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  rw [hφ_eq k hk.2 k le_rfl, hφ_eq k hk.2 (k - 1) (Nat.sub_le k 1)]

section SeparationWitness

/-- Finite two-state covariate / binary treatment sample space $\Omega = \{0, 1\}^2$ representing
$(W_0, A_1)$ with staggered discontinuation $A_0 \equiv 0$ and horizon $\tau = 1$. -/
abbrev DRWitnessOmega : Type := Bool × Bool

/-- Baseline covariate $W_0 \in \{0, 1\}$ (and $W_t \equiv 0$ for $t \ge 1$). -/
def drW (t : ℕ) (ω : DRWitnessOmega) : Bool := match t with | 0 => ω.1 | _ => false

/-- Observed treatment process $A_t \in \{0, 1\}$ with staggered discontinuation $A_0 \equiv 0$. -/
def drA (t : ℕ) (ω : DRWitnessOmega) : Bool := match t with | 0 => false | 1 => ω.2 | _ => false

/-- Target sustained static intervention plan $\overline{a}^* = \overline{0}$. -/
def drPlan : ℕ → Bool := fun _ ↦ false

/-- Observed outcome process $Y_1(W_0, A_1) = 4 \mathbf{1}_{W_0 = 1}$ (and $Y_0 \equiv 0$). -/
def drY (t : ℕ) (ω : DRWitnessOmega) : ℝ := match t with | 0 => 0 | _ => if ω.1 then 4 else 0

private noncomputable def drProbMass (ω : DRWitnessOmega) : ℝ :=
  match ω with | (false, false) | (true, true) => 1 / 8 | _ => 3 / 8

private theorem drProbMass_nonneg (ω : DRWitnessOmega) : 0 ≤ drProbMass ω := by
  rcases ω with ⟨_ | _, _ | _⟩ <;> norm_num [drProbMass]

/-- Joint probability measure on `DRWitnessOmega` with $\Pr(W_0 = 1) = 1/2$,
$\Pr(A_1 = 0 \mid W_0 = 0) = 1/4$, and $\Pr(A_1 = 0 \mid W_0 = 1) = 3/4$. -/
noncomputable def drMeasure : Measure DRWitnessOmega :=
  Measure.sum (fun ω : DRWitnessOmega ↦ ENNReal.ofReal (drProbMass ω) • Measure.dirac ω)

private theorem drMeasure_apply (s : Set DRWitnessOmega) :
    drMeasure s =
      ∑ ω : DRWitnessOmega, s.indicator (fun ω' ↦ ENNReal.ofReal (drProbMass ω')) ω := by
  rw [drMeasure, Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; by_cases hω : ω ∈ s <;> simp [hω]

/-- `drMeasure` is a probability measure. -/
instance instIsProbabilityMeasureDRWitness : IsProbabilityMeasure drMeasure where
  measure_univ := by
    rw [drMeasure_apply, indicator_univ,
      ← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ drProbMass_nonneg ω)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, drProbMass]; norm_num

private theorem drMeasure_integral (f : DRWitnessOmega → ℝ) :
    ∫ ω, f ω ∂drMeasure = ∑ ω : DRWitnessOmega, drProbMass ω * f ω := by
  have hint : Integrable f (Measure.sum fun ω ↦ ENNReal.ofReal (drProbMass ω) • Measure.dirac ω) :=
    Integrable.of_finite (μ := drMeasure)
  rw [drMeasure, integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (drProbMass_nonneg ω)]

/-- Cumulative true treatment propensity $g_{0,m}(\overline{w}_m)$ for `DRWitnessOmega`. -/
noncomputable def drTrueG (m : ℕ) (w : Fin (m + 1) → Bool) : ℝ :=
  match m with | 0 => 1 | 1 => if w 0 then 3 / 4 else 1 / 4 | _ => 1

/-- Misspecified cumulative treatment propensity $g_{\mathrm{mis},m}$ ignoring $W_0$. -/
noncomputable def drMisG (m : ℕ) (_w : Fin (m + 1) → Bool) : ℝ :=
  match m with | 0 => 1 | 1 => 1 / 2 | _ => 1

/-- Misspecified sequential treatment propensity function ignoring $W_0$. -/
noncomputable def drMisProp (m : ℕ) (_w : Fin (m + 1) → Bool) (_a_m : Bool) : ℝ :=
  match m with | 0 => 1 | 1 => 1 / 2 | _ => 1

/-- Correctly specified sequential outcome regressions $Q_0^{1,1,0} = Q_0^{1,1,1} =
4 \mathbf{1}_{W_0 = 1}$. -/
def drTrueQ (m : ℕ) (ω : DRWitnessOmega) : ℝ :=
  match m with | 0 | 1 => if ω.1 then 4 else 0 | _ => drY 1 ω

/-- Misspecified sequential outcome regressions ($Q_{\mathrm{mis}, 0} = Q_{\mathrm{mis}, 1} = 0$).
-/
def drMisQ (m : ℕ) (ω : DRWitnessOmega) : ℝ :=
  match m with | 0 | 1 => 0 | _ => drY 1 ω

private theorem dr_stag : IsStaggeredDiscontinuation drMeasure drA drPlan := by
  have huniv : staticRegimeEvent drA drPlan 0 = univ := by
    ext ω; simp only [mem_staticRegimeEvent_iff, mem_univ, iff_true]
    intro i; obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2); rfl
  rw [isStaggeredDiscontinuation_def, huniv, measure_univ]

private theorem dr_event_one_eq :
    staticRegimeEvent drA drPlan 1 = {ω : DRWitnessOmega | ω.2 = false} := by
  ext ω; simp only [mem_staticRegimeEvent_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ by simpa [drA, drPlan] using h ⟨1, by omega⟩, fun h ⟨i, hi⟩ ↦ ?_⟩
  interval_cases i <;> [rfl; simpa [drA, drPlan] using h]

/-- **Two-state double-robustness separation witness** (Section 4.4): in `DRWitnessOmega`
($k = 1$, $j = 1$, $\phi_{1,1} = 2$), when $g$ is misspecified (`drMisProp`/`drMisG`) and $Q$ is
correct (`drTrueQ`), IPW is biased ($3 \ne 2$) while `tmleEIC` has mean zero; and when $Q$ is
misspecified (`drMisQ`) and $g$ is correct (`drTrueG`), ICE is biased ($0 \ne 2$) while `tmleEIC`
has mean zero. -/
theorem tmle_double_robustness_separation :
    gFormulaParam drMeasure drW drA drPlan 1 1 drY = 2 ∧
    (∫ ω, (staticRegimeEvent drA drPlan 1).indicator (fun _ ↦ (1 : ℝ)) ω /
      cumTreatmentProb drMisProp drPlan drW 1 ω * drY 1 ω ∂drMeasure ≠
        gFormulaParam drMeasure drW drA drPlan 1 1 drY) ∧
    (∫ ω, tmleEIC drA drW drPlan drMisG drTrueQ 1
      (gFormulaParam drMeasure drW drA drPlan 1 1 drY) ω ∂drMeasure = 0) ∧
    (∫ ω, drMisQ 0 ω ∂drMeasure ≠ gFormulaParam drMeasure drW drA drPlan 1 1 drY) ∧
    (∫ ω, tmleEIC drA drW drPlan drTrueG drMisQ 1
      (gFormulaParam drMeasure drW drA drPlan 1 1 drY) ω ∂drMeasure = 0) := by
  have hW : ∀ t, Measurable (drW t) := fun _ ↦ measurable_of_finite _
  have hY1_sm1 : StronglyMeasurable[histSigma drW 1] (drY 1) :=
    ((measurable_of_finite fun w : Fin 2 → Bool ↦ if w 0 then (4 : ℝ) else 0).comp
      (measurable_hist_histSigma drW 1)).stronglyMeasurable
  have h_phi11 : gFormulaParam drMeasure drW drA drPlan 1 1 drY = 2 := by
    rw [gFormulaParam_def, gFormulaParamDyn_def, seqGFormulaTerm_def,
      iterCondExp_eq_condExp drMeasure drW drA (staticRegime (𝒲 := Bool) drPlan) (Nat.zero_le 1),
      iterCondExp_eq_condExp drMeasure drW drA (staticRegime (𝒲 := Bool) drPlan) le_rfl,
      iterCondExp_succ_self, regimeEvent_staticRegime, regimeEvent_staticRegime,
      condExp_of_stronglyMeasurable (histSigma_le hW 1) hY1_sm1 Integrable.of_finite,
      integral_condExp (histSigma_le hW 0), ← regimeEvent_staticRegime (W := drW),
      cond_regimeEvent_zero_eq_self (W := drW) MeasurableSet.of_discrete
        ((isStaggeredDiscontinuation_iff_dyn _ drW _ _).mp dr_stag), drMeasure_integral]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, drProbMass, drY]; norm_num
  have h_ipw : ∫ ω, (staticRegimeEvent drA drPlan 1).indicator (fun _ ↦ (1 : ℝ)) ω /
      cumTreatmentProb drMisProp drPlan drW 1 ω * drY 1 ω ∂drMeasure = 3 := by
    rw [drMeasure_integral]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, drProbMass,
      dr_event_one_eq, indicator_apply, mem_ofPred_eq, Bool.true_eq_false, ↓reduceIte,
      cumTreatmentProb_def, Finset.prod_range_succ, Finset.prod_range_zero, drMisProp, drY]
    norm_num
  have h_eic_Q : ∫ ω, tmleEIC drA drW drPlan drMisG drTrueQ 1 2 ω ∂drMeasure = 0 := by
    rw [drMeasure_integral]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, drProbMass,
      tmleEIC_apply, Finset.sum_range_succ, Finset.sum_range_zero, dr_event_one_eq,
      indicator_apply, mem_ofPred_eq, Bool.true_eq_false, ↓reduceIte, drMisG, drTrueQ, drY]
    norm_num
  have h_ice : ∫ ω, drMisQ 0 ω ∂drMeasure = 0 := by
    rw [drMeasure_integral]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, drProbMass, drMisQ]; norm_num
  have h_eic_g : ∫ ω, tmleEIC drA drW drPlan drTrueG drMisQ 1 2 ω ∂drMeasure = 0 := by
    rw [drMeasure_integral]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, drProbMass,
      tmleEIC_apply, Finset.sum_range_succ, Finset.sum_range_zero, dr_event_one_eq,
      indicator_apply, mem_ofPred_eq, Bool.true_eq_false, ↓reduceIte,
      hist_apply, drTrueG, drMisQ, drY, drW]; norm_num
  rw [h_phi11, h_ipw, h_eic_Q, h_ice, h_eic_g]; refine ⟨rfl, by norm_num, rfl, by norm_num, rfl⟩

end SeparationWitness
end DoublyRobustTMLE
end
end Papers.arxiv_2206_05788
