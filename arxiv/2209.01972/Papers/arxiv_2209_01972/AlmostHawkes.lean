module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.BranchingMartingale
public import Papers.arxiv_2209_01972.HawkesWellPosedness

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Almost-Hawkes Branching Process and Its Non-Counting Features

Formalizes Sections 5.1 and 5.3 of Hillairet and Réveillac, *On the chaotic expansion for counting
processes* (`arXiv:2209.01972`) under standard Lean axioms:

- The compensated branching processes `branchingCompensated` and `branchingCompensatedPred`,
  their adaptedness, integrability, indistinguishability, and martingale properties with respect to
  `natFiltration` and `branchingFiltration`, bundled in `theorem_almostHawkes`.
- Equality of expectations between the branching process $X_t$ and the linear Hawkes process $H_t$
  via the Volterra resolvent formula (`integral_branchingSum_eq_resolvent`,
  `integral_hawkesH_eq_resolvent`, `integral_branchingSum_eq_integral_hawkesH`).
- Simultaneous jumps of size at least $2$ (deterministic witness
  `branchingSum_jump_ge_two_deterministic`, positive-probability witness
  `poissonP_branchingSum_jump_ge_two_pos`, and failure of the linear Hawkes counting property
  `not_isLinearHawkesProcess_branchingSum`).
- Invariance of the branching generations and total process under inserting marks exceeding
  $\max(\mu, B)$ when $\Phi \le B$ on $[0, \infty)$ (`branchingGenENN_insertPt_of_gt_max`,
  `branchingSum_insertPt_of_gt_max`).

## Main declarations

- `Papers.«arxiv-2209.01972».branchingCompensated`,
  `Papers.«arxiv-2209.01972».branchingCompensated_eq_sub_Ioc`,
  `Papers.«arxiv-2209.01972».stronglyAdapted_branchingCompensated_natFiltration`,
  `Papers.«arxiv-2209.01972».integrable_branchingCompensated`,
  `Papers.«arxiv-2209.01972».martingale_branchingCompensated_natFiltration`,
  `Papers.«arxiv-2209.01972».branchingCompensatedPred`,
  `Papers.«arxiv-2209.01972».ae_branchingCompensatedPred_eq`,
  `Papers.«arxiv-2209.01972».stronglyAdapted_branchingCompensatedPred`,
  `Papers.«arxiv-2209.01972».integrable_branchingCompensatedPred`,
  `Papers.«arxiv-2209.01972».martingale_branchingCompensatedPred_branchingFiltration`,
  `Papers.«arxiv-2209.01972».theorem_almostHawkes`,
  `Papers.«arxiv-2209.01972».integral_branchingSum_eq_resolvent`,
  `Papers.«arxiv-2209.01972».integral_hawkesH_eq_resolvent`,
  `Papers.«arxiv-2209.01972».integral_branchingSum_eq_integral_hawkesH`,
  `Papers.«arxiv-2209.01972».branchingSum_jump_ge_two_deterministic`,
  `Papers.«arxiv-2209.01972».poissonP_branchingSum_jump_ge_two_pos`,
  `Papers.«arxiv-2209.01972».not_isLinearHawkesProcess_branchingSum`,
  `Papers.«arxiv-2209.01972».branchingGenENN_insertPt_of_gt_max`,
  `Papers.«arxiv-2209.01972».branchingSum_insertPt_of_gt_max`.

## Source correspondence

- `main.tex`:
  - `\label{th:almostHawkes}`, `\label{eq:M}`: `branchingCompensated`, `branchingCompensatedPred`,
    `martingale_branchingCompensated_natFiltration`,
    `martingale_branchingCompensatedPred_branchingFiltration`, `theorem_almostHawkes`.
  - `\label{discussion:finale}`: `integral_branchingSum_eq_integral_hawkesH`,
    `branchingSum_jump_ge_two_deterministic`, `poissonP_branchingSum_jump_ge_two_pos`,
    `not_isLinearHawkesProcess_branchingSum`, `branchingGenENN_insertPt_of_gt_max`,
    `branchingSum_insertPt_of_gt_max`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Compensated Branching Processes and Martingale Properties -/

/-- Compensated branching process $M_t(\omega) := X_t(\omega) - \int_{(0, t)} \ell_r(\omega)\,dr$
using the natural-filtration candidate intensity `branchingIntensity`. -/
def branchingCompensated (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ :=
  branchingSum μ Φ t ω - ∫ r in Set.Ioo (0 : ℝ) (t : ℝ), branchingIntensity μ Φ r.toNNReal ω

/-- Definitional unfolding of `branchingCompensated`. -/
lemma branchingCompensated_def (μ : ℝ) (Φ : ℝ → ℝ) :
    branchingCompensated μ Φ = fun t ω ↦
      branchingSum μ Φ t ω - ∫ r in Set.Ioo (0 : ℝ) (t : ℝ), branchingIntensity μ Φ r.toNNReal ω :=
  (rfl)

@[simp, grind =] theorem branchingCompensated_apply (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    branchingCompensated μ Φ t ω =
      branchingSum μ Φ t ω - ∫ r in Set.Ioo (0 : ℝ) (t : ℝ), branchingIntensity μ Φ r.toNNReal ω :=
  (rfl)

/-- Rewriting `branchingCompensated` using the half-open interval `(0, t]`. -/
theorem branchingCompensated_eq_sub_Ioc (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    branchingCompensated μ Φ t ω =
      branchingSum μ Φ t ω -
        ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), branchingIntensity μ Φ r.toNNReal ω := by
  rw [branchingCompensated_apply, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- `branchingCompensated μ Φ` is strongly adapted to `natFiltration`. -/
theorem stronglyAdapted_branchingCompensated_natFiltration (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) : StronglyAdapted natFiltration (branchingCompensated μ Φ) := by
  rw [show branchingCompensated μ Φ = fun t ω ↦ branchingSum μ Φ t ω -
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), branchingIntensity μ Φ r.toNNReal ω from
    funext fun t ↦ funext fun ω ↦ branchingCompensated_eq_sub_Ioc μ Φ t ω]
  exact (stronglyAdapted_branchingSum_natFiltration μ hΦ).sub
    (stronglyAdapted_setIntegral_Ioc_of_predictable
      (isStronglyPredictable_branchingIntensity_natFiltration μ hΦ))

/-- `branchingCompensated μ Φ t` is integrable under `poissonP`. -/
theorem integrable_branchingCompensated (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    Integrable (branchingCompensated μ Φ t) poissonP := by
  rw [show branchingCompensated μ Φ t = fun ω ↦ branchingSum μ Φ t ω -
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), branchingIntensity μ Φ r.toNNReal ω from
    funext fun ω ↦ branchingCompensated_eq_sub_Ioc μ Φ t ω]
  have h := (integrable_branchingSum μ hΦ t).sub
    (integrable_setIntegral_branchingIntensity μ hΦ 0 t)
  simpa only [Pi.sub_def, NNReal.coe_zero] using h

private lemma ae_integrableOn_branchingIntensity_Ioc (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂poissonP,
      IntegrableOn (fun r : ℝ ↦ branchingIntensity μ Φ r.toNNReal ω) (Set.Ioc (0 : ℝ) (t : ℝ)) := by
  have hm_prod : Measurable fun p : ConfigX × ℝ ↦ branchingIntensityENN μ Φ p.2.toNNReal p.1 :=
    (measurable_branchingIntensityENN_uncurry μ hΦ.measurable).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hlt : ∫⁻ ω, (∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ),
      branchingIntensityENN μ Φ r.toNNReal ω) ∂poissonP < ⊤ := by
    rw [lintegral_lintegral_swap hm_prod.aemeasurable]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun r _ ↦
      lintegral_branchingIntensityENN_le μ hΦ r.toNNReal) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top
  filter_upwards [ae_lt_top (hm_prod.lintegral_prod_right'
      (ν := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))) hlt.ne] with ω hω
  have hm_r : Measurable fun r : ℝ ↦ branchingIntensity μ Φ r.toNNReal ω :=
    (show (fun r : ℝ ↦ branchingIntensity μ Φ r.toNNReal ω) =
        ENNReal.toReal ∘ fun r : ℝ ↦ branchingIntensityENN μ Φ r.toNNReal ω from
      funext fun _ ↦ branchingIntensity_def _ _ _ _) ▸
      ENNReal.measurable_toReal.comp (hm_prod.comp (measurable_const.prodMk measurable_id))
  refine ⟨hm_r.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun r ↦ ?_) hω⟩
  rw [Real.eNorm_eq_ofReal (branchingIntensity_nonneg μ Φ r.toNNReal ω), branchingIntensity_def]
  exact ENNReal.ofReal_toReal_le

/-- `branchingCompensated μ Φ` is a martingale with respect to `natFiltration` and `poissonP`. -/
theorem martingale_branchingCompensated_natFiltration {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) :
    Martingale (branchingCompensated μ Φ) natFiltration poissonP := by
  let M := branchingCompensated μ Φ
  have hadap : StronglyAdapted natFiltration M :=
    stronglyAdapted_branchingCompensated_natFiltration μ hΦ.measurable
  have hint : ∀ t : ℝ≥0, Integrable (M t) poissonP := integrable_branchingCompensated μ hΦ
  have hset : ∀ (s t : ℝ≥0), s ≤ t → ∀ E : Set ConfigX, MeasurableSet[natFiltration s] E →
      ∫ ω in E, M s ω ∂poissonP = ∫ ω in E, M t ω ∂poissonP := by
    intro s t hst E hE
    have hint_diff : ∀ᵐ ω ∂poissonP,
        (∫ r in Set.Ioc (0 : ℝ) (t : ℝ), branchingIntensity μ Φ r.toNNReal ω) -
          (∫ r in Set.Ioc (0 : ℝ) (s : ℝ), branchingIntensity μ Φ r.toNNReal ω) =
          ∫ r in Set.Ioc (s : ℝ) (t : ℝ), branchingIntensity μ Φ r.toNNReal ω := by
      filter_upwards [ae_integrableOn_branchingIntensity_Ioc μ hΦ t] with ω hω
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
      have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
      rw [← Set.Ioc_union_Ioc_eq_Ioc hs0 hst',
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hω.mono_set (Set.Ioc_subset_Ioc_right hst'))
          (hω.mono_set (Set.Ioc_subset_Ioc_left hs0)), add_sub_cancel_left]
    have hae : ∀ᵐ ω ∂(poissonP.restrict E),
        M t ω - M s ω = (branchingSum μ Φ t ω - branchingSum μ Φ s ω) -
          ∫ r in Set.Ioc (s : ℝ) (t : ℝ), branchingIntensity μ Φ r.toNNReal ω := by
      filter_upwards [ae_restrict_of_ae hint_diff] with ω hω
      dsimp only [M]
      rw [branchingCompensated_eq_sub_Ioc, branchingCompensated_eq_sub_Ioc]
      linarith
    have hi1 : IntegrableOn (fun ω ↦ branchingSum μ Φ t ω - branchingSum μ Φ s ω) E poissonP :=
      ((integrable_branchingSum μ hΦ t).sub (integrable_branchingSum μ hΦ s)).integrableOn
    have hi2 : IntegrableOn (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ),
        branchingIntensity μ Φ r.toNNReal ω) E poissonP :=
      (integrable_setIntegral_branchingIntensity μ hΦ s t).integrableOn
    have hMdiff : ∫ ω in E, (M t ω - M s ω) ∂poissonP = 0 := by
      rw [integral_congr_ae hae, integral_sub hi1 hi2,
        setIntegral_branchingSum_sub_eq_setIntegral_intensity hμ hΦ hst hE, sub_self]
    have h1 := integral_sub (μ := poissonP.restrict E) (hint t).integrableOn (hint s).integrableOn
    change (∫ ω in E, (M t ω - M s ω) ∂poissonP) =
      (∫ ω in E, M t ω ∂poissonP) - ∫ ω in E, M s ω ∂poissonP at h1
    linarith
  rw [martingale_iff]
  refine ⟨?_, submartingale_of_setIntegral_le hadap hint fun s t hst E hE ↦ (hset s t hst E hE).le⟩
  have hneg : Submartingale (-M) natFiltration poissonP :=
    submartingale_of_setIntegral_le hadap.neg (fun t ↦ (hint t).neg) fun s t hst E hE ↦ by
      simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
      exact (hset s t hst E hE).ge
  simpa using hneg.neg

/-- $\mathbb{F}^X$-adapted compensated branching process
$M_t^{\mathrm{pred}}(\omega) := X_t(\omega) - \int_{(0, t)} \ell_r^{\mathrm{pred}}(\omega)\,dr$
defined via the $\mathbb{F}^X$-predictable intensity `branchingPredictableIntensity`. -/
def branchingCompensatedPred (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ :=
  branchingSum μ Φ t ω -
    ∫ r in Set.Ioo (0 : ℝ) (t : ℝ), branchingPredictableIntensity μ Φ r.toNNReal ω

/-- Definitional unfolding of `branchingCompensatedPred`. -/
lemma branchingCompensatedPred_def (μ : ℝ) (Φ : ℝ → ℝ) :
    branchingCompensatedPred μ Φ = fun t ω ↦
      branchingSum μ Φ t ω -
        ∫ r in Set.Ioo (0 : ℝ) (t : ℝ), branchingPredictableIntensity μ Φ r.toNNReal ω :=
  (rfl)

@[simp, grind =] theorem branchingCompensatedPred_apply (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0)
    (ω : ConfigX) :
    branchingCompensatedPred μ Φ t ω =
      branchingSum μ Φ t ω -
        ∫ r in Set.Ioo (0 : ℝ) (t : ℝ), branchingPredictableIntensity μ Φ r.toNNReal ω :=
  (rfl)

/-- Rewriting `branchingCompensatedPred` using the half-open interval `(0, t]`. -/
theorem branchingCompensatedPred_eq_sub_Ioc (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    branchingCompensatedPred μ Φ t ω =
      branchingSum μ Φ t ω -
        ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), branchingPredictableIntensity μ Φ r.toNNReal ω := by
  rw [branchingCompensatedPred_apply, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- `branchingCompensatedPred μ Φ` and `branchingCompensated μ Φ` are `poissonP`-indistinguishable.
-/
theorem ae_forall_branchingCompensatedPred_eq (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    ∀ᵐ ω ∂poissonP, ∀ t : ℝ≥0,
      branchingCompensatedPred μ Φ t ω = branchingCompensated μ Φ t ω := by
  filter_upwards [ae_branchingPredictableIntensity_eq μ hΦ] with ω hω t
  rw [branchingCompensatedPred_apply, branchingCompensated_apply]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun r ↦ hω r.toNNReal)

/-- For each `t : ℝ≥0`, `branchingCompensatedPred μ Φ t` equals `branchingCompensated μ Φ t` a.s.
-/
theorem ae_branchingCompensatedPred_eq (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    branchingCompensatedPred μ Φ t =ᵐ[poissonP] branchingCompensated μ Φ t :=
  (ae_forall_branchingCompensatedPred_eq μ hΦ).mono fun _ hω ↦ hω t

/-- `branchingCompensatedPred μ Φ` is strongly adapted to `branchingFiltration μ Φ`. -/
theorem stronglyAdapted_branchingCompensatedPred (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    StronglyAdapted (branchingFiltration μ Φ) (branchingCompensatedPred μ Φ) := by
  rw [show branchingCompensatedPred μ Φ = fun t ω ↦ branchingSum μ Φ t ω -
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), branchingPredictableIntensity μ Φ r.toNNReal ω from
    funext fun t ↦ funext fun ω ↦ branchingCompensatedPred_eq_sub_Ioc μ Φ t ω]
  exact (stronglyAdapted_branchingSum μ hΦ).sub
    (stronglyAdapted_setIntegral_Ioc_of_predictable
      (isStronglyPredictable_branchingPredictableIntensity μ hΦ))

/-- `branchingCompensatedPred μ Φ t` is integrable under `poissonP`. -/
theorem integrable_branchingCompensatedPred (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) : Integrable (branchingCompensatedPred μ Φ t) poissonP :=
  (integrable_branchingCompensated μ hΦ t).congr (ae_branchingCompensatedPred_eq μ hΦ t).symm

/-- `branchingCompensatedPred μ Φ` is a martingale with respect to `branchingFiltration μ Φ` and
`poissonP`. -/
theorem martingale_branchingCompensatedPred_branchingFiltration {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) :
    Martingale (branchingCompensatedPred μ Φ) (branchingFiltration μ Φ) poissonP := by
  let M := branchingCompensatedPred μ Φ
  have hadap : StronglyAdapted (branchingFiltration μ Φ) M :=
    stronglyAdapted_branchingCompensatedPred μ hΦ.measurable
  have hint : ∀ t : ℝ≥0, Integrable (M t) poissonP := integrable_branchingCompensatedPred μ hΦ
  have hmartN := martingale_branchingCompensated_natFiltration hμ hΦ
  have hset : ∀ (s t : ℝ≥0), s ≤ t → ∀ E : Set ConfigX,
      MeasurableSet[branchingFiltration μ Φ s] E →
      ∫ ω in E, M s ω ∂poissonP = ∫ ω in E, M t ω ∂poissonP := by
    intro s t hst E hE
    have hEN : MeasurableSet[natFiltration s] E := branchingFiltration_le_natFiltration μ Φ s E hE
    rw [integral_congr_ae (ae_restrict_of_ae (ae_branchingCompensatedPred_eq μ hΦ s)),
      integral_congr_ae (ae_restrict_of_ae (ae_branchingCompensatedPred_eq μ hΦ t))]
    exact hmartN.setIntegral_eq hst hEN
  rw [martingale_iff]
  refine ⟨?_, submartingale_of_setIntegral_le hadap hint fun s t hst E hE ↦ (hset s t hst E hE).le⟩
  have hneg : Submartingale (-M) (branchingFiltration μ Φ) poissonP :=
    submartingale_of_setIntegral_le hadap.neg (fun t ↦ (hint t).neg) fun s t hst E hE ↦ by
      simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
      exact (hset s t hst E hE).ge
  simpa using hneg.neg

/-- Almost-Hawkes characterization of the branching process $X$ and its predictable intensity
$\ell$: almost surely $X$ is $\mathbb{N}$-valued, non-decreasing, and piecewise constant; $\ell$
is strongly $\mathbb{F}^N$-predictable and indistinguishable from the strongly
$\mathbb{F}^X$-predictable intensity `branchingPredictableIntensity`; and the compensated
processes $M$ and $M^{\mathrm{pred}}$ are $\mathbb{F}^N$- and $\mathbb{F}^X$-martingales,
respectively. -/
theorem theorem_almostHawkes {μ : ℝ} (hμ : 0 < μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    (∀ᵐ ω ∂poissonP,
      Monotone (fun t : ℝ≥0 ↦ branchingSum μ Φ t ω) ∧
      (∀ t : ℝ≥0, ∃ k : ℕ, branchingSum μ Φ t ω = k) ∧
      (∀ T : ℝ≥0, ∃ J : Finset ℝ≥0, ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        (∀ u ∈ J, ¬ (s < u ∧ u ≤ t)) → branchingSum μ Φ s ω = branchingSum μ Φ t ω)) ∧
    IsStronglyPredictable natFiltration (branchingIntensity μ Φ) ∧
    IsStronglyPredictable (branchingFiltration μ Φ) (branchingPredictableIntensity μ Φ) ∧
    (∀ᵐ ω ∂poissonP, ∀ t : ℝ≥0,
      branchingPredictableIntensity μ Φ t ω = branchingIntensity μ Φ t ω) ∧
    Martingale (branchingCompensated μ Φ) natFiltration poissonP ∧
    Martingale (branchingCompensatedPred μ Φ) (branchingFiltration μ Φ) poissonP :=
  ⟨ae_branchingSum_natValued_monotone_piecewiseConstant μ hΦ,
   isStronglyPredictable_branchingIntensity_natFiltration μ hΦ.measurable,
   isStronglyPredictable_branchingPredictableIntensity μ hΦ.measurable,
   ae_branchingPredictableIntensity_eq μ hΦ,
   martingale_branchingCompensated_natFiltration hμ.le hΦ,
   martingale_branchingCompensatedPred_branchingFiltration hμ.le hΦ⟩

/-! ### 2. Equality of Expectations with the Linear Hawkes Process -/

private lemma branchingPastIntensity_zero_s (μ : ℝ) (Φ : ℝ → ℝ) (v : ℝ≥0) (ω : ConfigX) :
    branchingPastIntensity μ Φ 0 v ω = 0 := by
  have hgen (m : ℕ) : branchingPastIntensityGenENN μ Φ (m + 1) 0 v ω = 0 := by
    rw [branchingPastIntensityGenENN_succ]
    exact tsum_eq_zero_iff.mpr fun x ↦ by simp
  rw [branchingPastIntensity_def, branchingPastIntensityENN_def]
  simp [hgen]

/-- Exact Volterra resolvent formula for the mean of the branching process $X_t$:
$\mathbb{E}[X_t] = \mu t + \mu \int_0^t \int_0^u \Psi(u - r)\,dr\,du$. -/
theorem integral_branchingSum_eq_resolvent {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    ∫ ω, branchingSum μ Φ t ω ∂poissonP =
      μ * (t : ℝ) +
        μ * ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
          ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ (u - r) := by
  have h0 := setIntegral_branchingSum_sub_eq hμ hΦ (zero_le : (0 : ℝ≥0) ≤ t)
    (@MeasurableSet.univ ConfigX (natFiltration 0))
  simp only [Measure.restrict_univ, branchingSum_zero_time, sub_zero] at h0
  rw [h0]
  have hrhs (ω : ConfigX) : branchingMartingaleRHS μ Φ 0 t ω =
      μ * (t : ℝ) +
        μ * ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
          ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ (u - r) := by
    rw [branchingMartingaleRHS_def]
    simp only [NNReal.coe_zero, branchingPastIntensity_zero_s, add_zero]
    have h1 : ∫ _ in Set.Ioc (0 : ℝ) (t : ℝ), μ = μ * (t : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal t.coe_nonneg, mul_comm]
    have h2 : ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
          ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ (u - r) * μ =
        μ * ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
          ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ (u - r) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ mul_comm _ _
    rw [h1, h2]
  simp_rw [hrhs]
  rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]

/-- Exact Volterra resolvent formula for the mean of the linear Hawkes process $H_t$:
$\mathbb{E}[H_t] = \mu t + \mu \int_0^t \int_0^u \Psi(u - r)\,dr\,du$. -/
theorem integral_hawkesH_eq_resolvent {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    ∫ ω, hawkesH μ Φ t ω ∂poissonP =
      μ * (t : ℝ) +
        μ * ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
          ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ (u - r) := by
  rw [integral_hawkesH_eq hμ hΦ t]
  have hrev (u : ℝ) (hu : 0 ≤ u) :
      ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ r =
        ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ (u - r) := by
    rw [← intervalIntegral.integral_of_le hu, ← intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_comp_sub_left (resolventKernel Φ) u, sub_self, sub_zero]
  have hcongr : ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), ∫ ω, hawkesLambda μ Φ u.toNNReal ω ∂poissonP =
      ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
        (μ + μ * ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ (u - r)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [integral_hawkesLambda_eq hμ hΦ u.toNNReal, Real.coe_toNNReal u hu.1.le, hrev u hu.1.le,
      mul_add, mul_one]
  rw [hcongr]
  have hint_g : IntegrableOn (fun u : ℝ ↦ ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ (u - r))
      (Set.Ioc (0 : ℝ) (t : ℝ)) := by
    let C : ℝ := ∫ r in Set.Ici (0 : ℝ), resolventKernel Φ r
    have hmono : Monotone fun u : ℝ ↦ ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ r := by
      intro a b hab
      exact setIntegral_mono_set
        ((integrableOn_resolventKernel hΦ).mono_set fun _ h ↦ h.1.le)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ resolventKernel_nonneg Φ r)
        (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right hab))
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ ↦ ∫ r in Set.Ioc (0 : ℝ) u, resolventKernel Φ (u - r))
        (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) :=
      (hmono.measurable.aestronglyMeasurable).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hrev u hu.1.le)
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [← hrev u hu.1.le, Real.norm_eq_abs, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Ioc fun r _ ↦ resolventKernel_nonneg Φ r)]
    exact setIntegral_mono_set (integrableOn_resolventKernel hΦ)
      (ae_restrict_of_forall_mem measurableSet_Ici fun r _ ↦ resolventKernel_nonneg Φ r)
      (Filter.Eventually.of_forall fun _ hr ↦ hr.1.le)
  rw [integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hint_g.const_mul μ),
    integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal t.coe_nonneg, mul_comm]

/-- The branching process $X_t$ and the linear Hawkes process $H_t$ have the exact same expectation
for all $t \ge 0$. -/
theorem integral_branchingSum_eq_integral_hawkesH {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    ∫ ω, branchingSum μ Φ t ω ∂poissonP = ∫ ω, hawkesH μ Φ t ω ∂poissonP :=
  (integral_branchingSum_eq_resolvent hμ hΦ t).trans
    (integral_hawkesH_eq_resolvent hμ hΦ t).symm

/-! ### 3. Simultaneous Jumps of Size at Least Two -/

private lemma branchingSumENN_eq_add_tsum_Ioc (μ : ℝ) (Φ : ℝ → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : ConfigX) :
    branchingSumENN μ Φ t ω =
      branchingSumENN μ Φ s ω + ∑' m : ℕ, branchingGenIocENN μ Φ (m + 1) s t ω := by
  rw [branchingSumENN_def, branchingSumENN_def,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  refine tsum_congr fun m ↦ ?_
  rw [branchingGenENN_succ, branchingGenENN_succ, branchingGenIocENN_succ, ← tsum_add]
  refine tsum_congr fun x ↦ ?_
  rcases le_or_gt (x.1 (Fin.last m)).1 s with h1 | h1
  · simp [h1, h1.trans hst, not_lt_of_ge h1]
  · by_cases h2 : (x.1 (Fin.last m)).1 ≤ t <;> simp [h1, not_le_of_gt h1, h2]

private lemma processJump_ge_two_of_two_pts {ω : ConfigX} {x₁ x₂ : SpaceX}
    (hx₁ : x₁ ∈ ω.pts) (hx₂ : x₂ ∈ ω.pts) (h0 : (0 : ℝ≥0) < x₁.1) (hlt : x₁.1 < x₂.1)
    (hdiff : (x₂.1 : ℝ) - (x₁.1 : ℝ) ≤ 1) (hθ₁ : (x₁.2 : ℝ) ≤ 1) (hθ₂ : (x₂.2 : ℝ) ≤ 1 / 2)
    (hfin : branchingSumENN 1 ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))) x₂.1 ω < ⊤) :
    2 ≤ processJump
      (branchingSum 1 ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)))) x₂.1 ω := by
  let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  have ht₂_pos : (0 : ℝ≥0) < x₂.1 := h0.trans hlt
  have hstep : ∀ s : ℝ≥0, s < x₂.1 →
      branchingSum 1 Φ s ω ≤ branchingSum 1 Φ x₂.1 ω - 2 := by
    intro s hs
    have hu₁_mem : (fun _ : Fin 1 ↦ x₂) ∈ distinctTuples 1 ω.pts := by
      refine mem_distinctTuples_iff.mpr ⟨fun i j _ ↦ Subsingleton.elim i j, ?_⟩
      rintro _ ⟨_, rfl⟩; exact hx₂
    have hgen1 : (1 : ℝ≥0∞) ≤ branchingGenIocENN 1 Φ 1 s x₂.1 ω := by
      rw [branchingGenIocENN_succ]
      refine le_trans ?_ (le_tsum _ ⟨fun _ : Fin 1 ↦ x₂, hu₁_mem⟩)
      have hk1 : branchingChainKernel 1 Φ 1 (fun _ : Fin 1 ↦ x₂) = 1 := by
        rw [branchingChainKernel_one]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht₂_pos, by linarith⟩ h
      simp [hs, hk1]
    let u₂ : Fin 2 → SpaceX := ![x₁, x₂]
    have hne : x₁ ≠ x₂ := fun h ↦ hlt.ne (congrArg Prod.fst h)
    have hu₂_mem : u₂ ∈ distinctTuples 2 ω.pts := by
      refine mem_distinctTuples_iff.mpr ⟨?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij.symm hne
        · rfl
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> assumption
    have hgen2 : (1 : ℝ≥0∞) ≤ branchingGenIocENN 1 Φ 2 s x₂.1 ω := by
      rw [branchingGenIocENN_succ]
      refine le_trans ?_ (le_tsum _ ⟨u₂, hu₂_mem⟩)
      have hΦ_eq : Φ ((x₂.1 : ℝ) - (x₁.1 : ℝ)) = 1 / 2 := by
        dsimp only [Φ]
        rw [Set.indicator_of_mem
          (Set.mem_Icc.mpr ⟨sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlt.le), hdiff⟩)]
      have hk2 : branchingChainKernel 1 Φ 2 u₂ = 1 := by
        rw [branchingChainKernel_succ]
        refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ h
        refine ⟨h0, hθ₁, fun i ↦ ?_⟩
        fin_cases i
        refine ⟨hlt.le, ?_⟩
        simpa [u₂, hΦ_eq] using hθ₂
      simp [u₂, hs, hk2]
    have hsum_ge : (2 : ℝ≥0∞) ≤ ∑' m : ℕ, branchingGenIocENN 1 Φ (m + 1) s x₂.1 ω := by
      have hpair : branchingGenIocENN 1 Φ 1 s x₂.1 ω + branchingGenIocENN 1 Φ 2 s x₂.1 ω ≤
          ∑' m : ℕ, branchingGenIocENN 1 Φ (m + 1) s x₂.1 ω := by
        have h2 := sum_le_tsum (Finset.range 2)
          (f := fun m ↦ branchingGenIocENN 1 Φ (m + 1) s x₂.1 ω)
        simpa [Finset.sum_range_succ] using h2
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ ≤ branchingGenIocENN 1 Φ 1 s x₂.1 ω + branchingGenIocENN 1 Φ 2 s x₂.1 ω :=
            add_le_add hgen1 hgen2
        _ ≤ ∑' m : ℕ, branchingGenIocENN 1 Φ (m + 1) s x₂.1 ω := hpair
    have heq := branchingSumENN_eq_add_tsum_Ioc 1 Φ hs.le ω
    have hle_enn : branchingSumENN 1 Φ s ω + 2 ≤ branchingSumENN 1 Φ x₂.1 ω := by
      rw [heq]; exact add_le_add le_rfl hsum_ge
    have hs_fin : branchingSumENN 1 Φ s ω < ⊤ :=
      lt_of_le_of_lt (branchingSumENN_mono 1 Φ ω hs.le) hfin
    have hle_real := ENNReal.toReal_mono hfin.ne hle_enn
    rw [ENNReal.toReal_add hs_fin.ne (by simp), ENNReal.toReal_ofNat] at hle_real
    rw [branchingSum_def, branchingSum_def]
    linarith
  rw [processJump_apply, leftLimProcess_of_pos _ ht₂_pos]
  have hne_Iio : Nonempty (Set.Iio x₂.1) := ⟨⟨0, ht₂_pos⟩⟩
  have hsup : ⨆ s : Set.Iio x₂.1, branchingSum 1 Φ s.1 ω ≤ branchingSum 1 Φ x₂.1 ω - 2 :=
    ciSup_le fun s ↦ hstep s.1 s.2
  linarith

/-- Deterministic witness of a jump of size at least $2$ for the branching process with $\mu = 1$
and $\Phi = \frac{1}{2}\mathbf{1}_{[0, 1]}$: inserting $x_1 = (1/4, 1/4)$ and $x_2 = (1/2, 1/4)$
produces simultaneous jumps in generations $1$ and $2$ at time $t = 1/2$. -/
theorem branchingSum_jump_ge_two_deterministic :
    2 ≤ processJump
      (branchingSum 1 ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))))
      (1 / 2 : ℝ≥0)
      ((PointConfig.empty.insertPt ((1 / 4 : ℝ≥0), (1 / 4 : ℝ≥0))).insertPt
        ((1 / 2 : ℝ≥0), (1 / 4 : ℝ≥0))) := by
  let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  let x₁ : SpaceX := ((1 / 4 : ℝ≥0), (1 / 4 : ℝ≥0))
  let x₂ : SpaceX := ((1 / 2 : ℝ≥0), (1 / 4 : ℝ≥0))
  let ω : ConfigX := (PointConfig.empty.insertPt x₁).insertPt x₂
  have hpts : ω.pts = {x₂, x₁} := by
    simp [ω, PointConfig.pts_insertPt]
  have hfin : branchingSumENN 1 Φ x₂.1 ω < ⊤ := by
    rw [branchingSumENN_def]
    have hzero : ∀ m : ℕ, 2 ≤ m → branchingGenENN 1 Φ (m + 1) x₂.1 ω = 0 := by
      intro m hm
      rw [branchingGenENN_succ]
      refine tsum_eq_zero_iff.mpr fun u ↦ False.elim ?_
      have hinj := (mem_distinctTuples_iff.mp u.2).1
      have hsub := (mem_distinctTuples_iff.mp u.2).2
      have hcard_le : Fintype.card (Fin (m + 1)) ≤ ({x₂, x₁} : Finset SpaceX).card := by
        let f : Fin (m + 1) → ({x₂, x₁} : Finset SpaceX) := fun i ↦
          ⟨u.1 i, by
            have hi : u.1 i ∈ ({x₂, x₁} : Set SpaceX) := hpts ▸ hsub ⟨i, rfl⟩
            simpa using hi⟩
        have hf : Function.Injective f := fun i j h ↦ hinj (congrArg Subtype.val h)
        simpa using Fintype.card_le_of_injective f hf
      have hcard_two : ({x₂, x₁} : Finset SpaceX).card ≤ 2 := Finset.card_le_two
      simp only [Fintype.card_fin] at hcard_le
      omega
    rw [tsum_eq_sum (s := Finset.range 2) fun m hm ↦ hzero m (by
      rw [Finset.mem_range, not_lt] at hm; exact hm)]
    refine ENNReal.sum_lt_top.mpr fun m _ ↦ ?_
    rw [branchingGenENN_succ]
    have hpts_fin : ω.pts.Finite := by rw [hpts]; exact (Set.finite_singleton x₁).insert x₂
    have : Finite ω.pts := hpts_fin.to_subtype
    let emb : distinctTuples (m + 1) ω.pts → (Fin (m + 1) → ω.pts) :=
      fun u i ↦ ⟨u.1 i, (mem_distinctTuples_iff.mp u.2).2 ⟨i, rfl⟩⟩
    have hemb : Function.Injective emb := fun u v h ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
    have : Finite (distinctTuples (m + 1) ω.pts) := Finite.of_injective emb hemb
    let _ : Fintype (distinctTuples (m + 1) ω.pts) := Fintype.ofFinite _
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun u _ ↦ ?_
    split_ifs
    · rcases branchingChainKernel_eq_zero_or_one 1 Φ (m + 1) u.1 with h | h <;> simp [h]
    · simp
  exact processJump_ge_two_of_two_pts (x₁ := x₁) (x₂ := x₂)
    (by rw [hpts]; simp) (by rw [hpts]; simp) (by norm_num [x₁])
    (by norm_num [x₁, x₂]) (by norm_num [x₁, x₂]) (by norm_num [x₁]) (by norm_num [x₂]) hfin

/-- Under `poissonP`, the event that the branching process exhibits a jump of size at least $2$
has strictly positive probability for $\mu = 1$ and $\Phi = \frac{1}{2}\mathbf{1}_{[0, 1]}$. -/
theorem poissonP_branchingSum_jump_ge_two_pos :
    0 < poissonP {ω : ConfigX | ∃ t : ℝ≥0,
      2 ≤ processJump
        (branchingSum 1 ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)))) t ω} := by
  let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  let A₁ : Set SpaceX := Set.Ioc (0 : ℝ≥0) (1 / 4) ×ˢ Set.Icc (0 : ℝ≥0) (1 / 4)
  let A₂ : Set SpaceX := Set.Ioc (1 / 4 : ℝ≥0) (1 / 2) ×ˢ Set.Icc (0 : ℝ≥0) (1 / 4)
  have hA₁m : MeasurableSet A₁ := measurableSet_Ioc.prod measurableSet_Icc
  have hA₂m : MeasurableSet A₂ := measurableSet_Ioc.prod measurableSet_Icc
  have hA₂_sub : A₂ ⊆ A₁ᶜ := fun x hx hx₁ ↦ not_lt_of_ge hx₁.1.2 hx.1.1
  let E₁ : Set ConfigX := {ω : ConfigX | ω.pts ∩ A₁ ≠ ∅}
  let E₂ : Set ConfigX := {ω : ConfigX | ω.pts ∩ A₂ ≠ ∅}
  let F : Set ConfigX := {ω : ConfigX | branchingSumENN 1 Φ (1 / 2 : ℝ≥0) ω < ⊤}
  have hE₁m : MeasurableSet E₁ := (measurableSet_pts_inter_eq_empty hA₁m).compl
  have hE₂m : MeasurableSet E₂ := (measurableSet_pts_inter_eq_empty hA₂m).compl
  have hvol_A₁ : lebesgueX A₁ = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [lebesgueX_def, Measure.prod_prod, nnvolume_Ioc, nnvolume_Icc, tsub_zero,
      ← ENNReal.coe_mul]
    congr 1; norm_num
  have hvol_A₂ : lebesgueX A₂ = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [lebesgueX_def, Measure.prod_prod, nnvolume_Ioc, nnvolume_Icc, tsub_zero,
      ← ENNReal.coe_mul]
    congr 1
    rw [show (1 / 2 : ℝ≥0) - 1 / 4 = 1 / 4 by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]; norm_num]
    norm_num
  have h16_ne : ((1 / 16 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    intro h
    have h0 : (1 / 16 : ℝ≥0) = 0 := ENNReal.coe_eq_zero.mp h
    norm_num at h0
  have hE₁_pos : 0 < poissonP E₁ := by
    have hcomp : poissonP E₁ᶜ = ENNReal.expNeg ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
      rw [show E₁ᶜ = {ω : ConfigX | ω.pts ∩ A₁ = ∅} from by ext ω; simp [E₁],
        poissonP_def, poissonConfigMeasure_inter_eq_empty 1 lebesgueX hA₁m, hvol_A₁]
      simp
    have hlt1 : poissonP E₁ᶜ < 1 := by
      rw [hcomp]
      exact ENNReal.expNeg_lt_one h16_ne
    rw [prob_compl_eq_one_sub hE₁m] at hlt1
    have hne : poissonP E₁ ≠ 0 := by
      intro h0
      rw [h0, tsub_zero] at hlt1
      exact lt_irrefl 1 hlt1
    exact pos_iff_ne_zero.mpr hne
  have hE₂_pos : 0 < poissonP E₂ := by
    have hcomp : poissonP E₂ᶜ = ENNReal.expNeg ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
      rw [show E₂ᶜ = {ω : ConfigX | ω.pts ∩ A₂ = ∅} from by ext ω; simp [E₂],
        poissonP_def, poissonConfigMeasure_inter_eq_empty 1 lebesgueX hA₂m, hvol_A₂]
      simp
    have hlt1 : poissonP E₂ᶜ < 1 := by
      rw [hcomp]
      exact ENNReal.expNeg_lt_one h16_ne
    rw [prob_compl_eq_one_sub hE₂m] at hlt1
    have hne : poissonP E₂ ≠ 0 := by
      intro h0
      rw [h0, tsub_zero] at hlt1
      exact lt_irrefl 1 hlt1
    exact pos_iff_ne_zero.mpr hne
  have hindep : poissonP (E₁ ∩ E₂) = poissonP E₁ * poissonP E₂ := by
    have hpre₁ : PointConfig.window A₁ ⁻¹' E₁ = E₁ := by
      ext ω
      simp [E₁, PointConfig.pts_window]
    have hpre₂ : PointConfig.window A₁ᶜ ⁻¹' E₂ = E₂ := by
      ext ω
      simp [E₂, PointConfig.pts_window, Set.inter_assoc, Set.inter_eq_right.mpr hA₂_sub]
    have hind := indepFun_window_compl_poissonConfigMeasure (z := 1) (ν := lebesgueX) hA₁m
    rw [← poissonP_def, indepFun_iff_measure_inter_preimage_eq_mul] at hind
    simpa only [hpre₁, hpre₂] using hind E₁ E₂ hE₁m hE₂m
  have hE₁₂_pos : 0 < poissonP (E₁ ∩ E₂) := by
    rw [hindep]
    exact ENNReal.mul_pos hE₁_pos.ne' hE₂_pos.ne'
  have hFc_zero : poissonP Fᶜ = 0 := by
    have hae := ae_branchingSumENN_lt_top 1 isHawkesKernel_indicator_half (1 / 2 : ℝ≥0)
    rwa [ae_iff] at hae
  have hE₁₂F_eq : poissonP ((E₁ ∩ E₂) ∩ F) = poissonP (E₁ ∩ E₂) := by
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    have hsub : E₁ ∩ E₂ ⊆ ((E₁ ∩ E₂) ∩ F) ∪ Fᶜ := fun ω hω ↦ by
      by_cases hF : ω ∈ F
      · exact Or.inl ⟨hω, hF⟩
      · exact Or.inr hF
    calc poissonP (E₁ ∩ E₂) ≤ poissonP (((E₁ ∩ E₂) ∩ F) ∪ Fᶜ) := measure_mono hsub
      _ ≤ poissonP ((E₁ ∩ E₂) ∩ F) + poissonP Fᶜ := measure_union_le _ _
      _ = poissonP ((E₁ ∩ E₂) ∩ F) := by rw [hFc_zero, add_zero]
  have hsub_target : (E₁ ∩ E₂) ∩ F ⊆ {ω : ConfigX | ∃ t : ℝ≥0,
      2 ≤ processJump (branchingSum 1 Φ) t ω} := by
    rintro ω ⟨⟨h1, h2⟩, hF⟩
    obtain ⟨x₁, hx₁_pts, hx₁_A₁⟩ := Set.nonempty_iff_ne_empty.mpr h1
    obtain ⟨x₂, hx₂_pts, hx₂_A₂⟩ := Set.nonempty_iff_ne_empty.mpr h2
    refine ⟨x₂.1, processJump_ge_two_of_two_pts hx₁_pts hx₂_pts hx₁_A₁.1.1
      (hx₁_A₁.1.2.trans_lt hx₂_A₂.1.1) ?_ ?_ ?_ ?_⟩
    · have h1r : (0 : ℝ) ≤ (x₁.1 : ℝ) := x₁.1.coe_nonneg
      have h2r : (x₂.1 : ℝ) ≤ (1 / 2 : ℝ) := by exact_mod_cast hx₂_A₂.1.2
      linarith
    · have h1r : (x₁.2 : ℝ) ≤ (1 / 4 : ℝ) := by exact_mod_cast hx₁_A₁.2.2
      linarith
    · have h2r : (x₂.2 : ℝ) ≤ (1 / 4 : ℝ) := by exact_mod_cast hx₂_A₂.2.2
      linarith
    · exact lt_of_le_of_lt (branchingSumENN_mono 1 Φ ω hx₂_A₂.1.2) hF
  exact hE₁₂_pos.trans_le (hE₁₂F_eq ▸ measure_mono hsub_target)

/-- Because `branchingSum 1 Φ` has jumps of size at least $2$ with positive probability for
$\Phi = \frac{1}{2}\mathbf{1}_{[0, 1]}$, `(branchingSum 1 Φ, branchingIntensity 1 Φ)` is not a
linear Hawkes counting process. -/
theorem not_isLinearHawkesProcess_branchingSum :
    ¬ IsLinearHawkesProcess poissonP natFiltration 1
        ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)))
        (branchingSum 1 ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))))
        (branchingIntensity 1 ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)))) := by
  intro hH
  let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  have hbad_zero : poissonP {ω : ConfigX | ∃ t : ℝ≥0,
      2 ≤ processJump (branchingSum 1 Φ) t ω} = 0 := by
    refine measure_mono_null (fun ω ⟨t, ht⟩ ↦ ?_) (ae_iff.mp hH.counting_paths_ae)
    intro hgood
    by_cases ht0 : t = 0
    · rw [ht0, processJump_zero] at ht; linarith
    · linarith [hgood.2.2.2 t (pos_iff_ne_zero.mpr ht0)]
  exact (ne_of_gt poissonP_branchingSum_jump_ge_two_pos) hbad_zero

/-! ### 4. Invariance Under Inserting Large Marks -/

private lemma branchingChainKernel_eq_zero_of_mem_range_gt_max {μ B : ℝ} {Φ : ℝ → ℝ}
    (hB : ∀ u ≥ 0, Φ u ≤ B) {z : SpaceX} (hz : max μ B < (z.2 : ℝ)) {m : ℕ}
    {x : Fin (m + 1) → SpaceX} (hmem : z ∈ Set.range x) :
    branchingChainKernel μ Φ (m + 1) x = 0 := by
  by_contra hne
  classical
  rw [branchingChainKernel_succ] at hne
  split_ifs at hne with hc
  · obtain ⟨j, hj⟩ := hmem
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · have hle : (z.2 : ℝ) ≤ μ := by rw [← hj]; exact hc.2.1
      linarith [le_max_left μ B]
    · have hmono : (x i.castSucc).1 ≤ (x i.succ).1 := (hc.2.2 i).1
      have hdiff : 0 ≤ ((x i.succ).1 : ℝ) - ((x i.castSucc).1 : ℝ) :=
        sub_nonneg.mpr (NNReal.coe_le_coe.mpr hmono)
      have hle : (z.2 : ℝ) ≤ B := by
        rw [← hj]
        exact (hc.2.2 i).2.trans (hB _ hdiff)
      linarith [le_max_right μ B]
  · exact hne rfl

/-- If $\Phi(u) \le B$ for all $u \ge 0$, inserting a point $z$ with mark $\theta > \max(\mu, B)$
leaves every generation $X_t^{(n)}$ unchanged. -/
theorem branchingGenENN_insertPt_of_gt_max {μ B : ℝ} {Φ : ℝ → ℝ} (hB : ∀ u ≥ 0, Φ u ≤ B)
    {z : SpaceX} (hz : max μ B < (z.2 : ℝ)) (n : ℕ) (t : ℝ≥0) (ω : ConfigX) :
    branchingGenENN μ Φ n t (ω.insertPt z) = branchingGenENN μ Φ n t ω := by
  rcases n with _ | m
  · simp
  · rw [branchingGenENN_succ, branchingGenENN_succ]
    let ι : distinctTuples (m + 1) ω.pts → distinctTuples (m + 1) (ω.insertPt z).pts :=
      fun x ↦ ⟨x.1, distinctTuples_mono (m + 1)
        (by rw [PointConfig.pts_insertPt]; exact Set.subset_insert z ω.pts) x.2⟩
    have hι : Function.Injective ι := fun x₁ x₂ h ↦
      Subtype.ext (congrArg (Subtype.val : distinctTuples (m + 1) (ω.insertPt z).pts → _) h)
    refine (hι.tsum_eq (f := fun x : distinctTuples (m + 1) (ω.insertPt z).pts ↦
        if (x.1 (Fin.last m)).1 ≤ t then branchingChainKernel μ Φ (m + 1) x.1 else 0)
      fun x hx ↦ ?_).symm
    simp only [Function.mem_support, ne_eq] at hx
    have hk_ne : branchingChainKernel μ Φ (m + 1) x.1 ≠ 0 := by
      split_ifs at hx
      · exact hx
      · exact absurd rfl hx
    have hz_not : z ∉ Set.range x.1 := fun hmem ↦
      hk_ne (branchingChainKernel_eq_zero_of_mem_range_gt_max hB hz hmem)
    have hsub : Set.range x.1 ⊆ ω.pts := by
      intro y hy
      have hy' : y ∈ insert z ω.pts := by
        rw [← PointConfig.pts_insertPt]
        exact (mem_distinctTuples_iff.mp x.2).2 hy
      exact (Set.mem_insert_iff.mp hy').resolve_left fun heq ↦ hz_not (heq ▸ hy)
    exact ⟨⟨x.1, mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp x.2).1, hsub⟩⟩,
      Subtype.ext rfl⟩

/-- If $\Phi(u) \le B$ for all $u \ge 0$, inserting a point $z$ with mark $\theta > \max(\mu, B)$
leaves `branchingSumENN μ Φ t` unchanged. -/
theorem branchingSumENN_insertPt_of_gt_max {μ B : ℝ} {Φ : ℝ → ℝ} (hB : ∀ u ≥ 0, Φ u ≤ B)
    {z : SpaceX} (hz : max μ B < (z.2 : ℝ)) (t : ℝ≥0) (ω : ConfigX) :
    branchingSumENN μ Φ t (ω.insertPt z) = branchingSumENN μ Φ t ω := by
  simp_rw [branchingSumENN_def, branchingGenENN_insertPt_of_gt_max hB hz]

/-- If $\Phi(u) \le B$ for all $u \ge 0$, inserting a point $z$ with mark $\theta > \max(\mu, B)$
leaves the branching process $X_t$ unchanged. -/
theorem branchingSum_insertPt_of_gt_max {μ B : ℝ} {Φ : ℝ → ℝ} (hB : ∀ u ≥ 0, Φ u ≤ B)
    {z : SpaceX} (hz : max μ B < (z.2 : ℝ)) (t : ℝ≥0) (ω : ConfigX) :
    branchingSum μ Φ t (ω.insertPt z) = branchingSum μ Φ t ω := by
  rw [branchingSum_def, branchingSum_def, branchingSumENN_insertPt_of_gt_max hB hz t ω]

end Papers.arxiv_2209_01972
