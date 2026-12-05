module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "Generalized Estimators,
   Slope, Efficiency, and Fisher Information Bounds", arXiv:2208.03630,
   https://arxiv.org/abs/2208.03630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.ExponentialSpacings
public import PaperLib.Statistics.Sufficiency.Basu
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2208_03630.CauchyDensityAndKL
public import Papers.arxiv_2208_03630.CauchyInferenceAndErrata
public import Papers.arxiv_2208_03630.FisherInformationBounds
public import Papers.arxiv_2208_03630.GeneralizedEstimators
public import Papers.arxiv_2208_03630.LogLikelihoodRatio
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Cauchy Ancillary Subspaces, Score E-Ancillarity, Observed Information, and KL Intervals

Formalization of Sections 7.3.4–7.3.6 of Paul W. Vos, *Generalized Estimators, Slope, Efficiency,
and Fisher Information Bounds*:

1. **Order-Statistic Spacing Ancillarity & Conditional Subspace (Section 7.3.4)**:
   translation invariance and canonical distributional ancillarity of `orderSpacing`
   (bridged to `ProbabilityTheory.expOrderSpacings` via `orderSpacing_eq_expOrderSpacings_succ`,
   `orderSpacing_isAncillaryFamily`), 1D affine line parametrization `cauchyAncillaryLine`
   (`cauchyAncillaryLine_strictMono`, `cauchyAncillaryLine_injective`,
   `cauchyAncillarySubspace_eq_line`, `cauchyAncillarySubspace_eq_range`), and order-statistic
   vector membership (`orderStatisticVec_mem_cauchyAncillarySubspace`).
2. **Score $E$-Ancillarity at Infinity, Confidence Set Boundedness, and Observed Information
   (Section 7.3.5)**:
   exact log-likelihood decomposition (`cauchyLogLik_eq_sum_log_cauchyPDFReal`), vanishing of
   `cauchySingleScore` and `cauchyStdScore` along rays, parameter infinity, and general cobounded
   sample paths (`tendsto_cauchyStdScore_cobounded`), unboundedness of score confidence sets
   (`not_bddAbove_genConfidenceInterval_cauchySampleScore`,
   `not_bddBelow_genConfidenceInterval_cauchySampleScore`,
   `not_isBounded_genConfidenceInterval_cauchySampleScore`), full-line collapse for $k > \sqrt{2n}$
   (`genConfidenceInterval_cauchySampleScore_eq_univ`,
   `genConfidenceInterval_cauchySampleScore_one_eq_univ`), boundedness and non-emptiness of
   `cauchyLrtStat` confidence sets (`isBounded_cauchyLrtConfidenceInterval`,
   `nonempty_cauchyLrtConfidenceInterval`), observed Fisher information `cauchyObsInfo`
   (`hasDerivAt_cauchySampleScore`), linear-approximation expected and observed information
   intervals (`cauchyExpectedCI_eq_Ioo`, `cauchyObsCI_eq_Ioo`), and the $n = 1$ / bimodal $n = 2$
   witnesses (`cauchyObsInfo_single_zero_gt`, `cauchyObsInfo_bimodal_neg`,
   `cauchyObsInfo_bimodal_max_pos`).
3. **Kullback–Leibler Balls & Exact KL Length (Section 7.3.6)**:
   `cauchyKLBall`, `cauchyCoversInterval`, `cauchyCoversInterval_midpoint`, `cauchyKLLength_eq`,
   and `cauchyKLLength_strictMono_width`.

## Source correspondence

- `m2rev1.tex` (`arXiv:2208.03630`, Section 7.3,
  lines 881–987).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_03630

/-! ### Section 7.3.4: Order-Statistic Spacing Ancillarity & Conditional Subspace -/

section OrderSpacingAncillarity

/-- Order-statistic spacing statistic $a_i(y) = y_{(i+1)} - y_{(i)}$ ($i = 0, \dots, n - 1$)
for a sample $y \in \mathbb{R}^{n+1}$, defined via `ProbabilityTheory.expOrderSpacings`. -/
noncomputable def orderSpacing (n : ℕ) (y : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i ↦ ProbabilityTheory.expOrderSpacings y i.succ

/-- Bridge identifying `orderSpacing n y i` with `ProbabilityTheory.expOrderSpacings y i.succ`. -/
theorem orderSpacing_eq_expOrderSpacings_succ (n : ℕ) (y : Fin (n + 1) → ℝ) (i : Fin n) :
    orderSpacing n y i = ProbabilityTheory.expOrderSpacings y i.succ := by rfl

/-- Definitional unfolding of `orderSpacing` as successive order-statistic differences. -/
lemma orderSpacing_def (n : ℕ) :
    orderSpacing n = fun y i ↦ TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ y -
      TauCeti.orderStatistic ⟨i.1, by omega⟩ y := by
  ext y i
  exact ProbabilityTheory.expOrderSpacings_succ y i

/-- Pointwise evaluation of `orderSpacing`. -/
@[simp, grind =]
theorem orderSpacing_apply (n : ℕ) (y : Fin (n + 1) → ℝ) (i : Fin n) :
    orderSpacing n y i = TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ y -
      TauCeti.orderStatistic ⟨i.1, by omega⟩ y :=
  ProbabilityTheory.expOrderSpacings_succ y i

/-- Measurability of `orderSpacing n`. -/
@[fun_prop]
theorem measurable_orderSpacing (n : ℕ) : Measurable (orderSpacing n) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact (measurable_pi_apply i.succ).comp (ProbabilityTheory.measurable_expOrderSpacings (n + 1))

/-- Translation invariance of `orderSpacing`: shifting all coordinates by $c \in \mathbb{R}$
leaves `orderSpacing n y` unchanged. -/
theorem orderSpacing_shift_invariant (n : ℕ) (y : Fin (n + 1) → ℝ) (c : ℝ) :
    orderSpacing n (fun i ↦ y i + c) = orderSpacing n y := by
  ext i
  rw [orderSpacing_apply, orderSpacing_apply]
  change TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ ((fun x ↦ x + c) ∘ y) -
      TauCeti.orderStatistic ⟨i.1, by omega⟩ ((fun x ↦ x + c) ∘ y) =
    TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ y - TauCeti.orderStatistic ⟨i.1, by omega⟩ y
  rw [TauCeti.orderStatistic_comp_of_monotone (fun x ↦ x + c) (monotone_id.add_const c),
    TauCeti.orderStatistic_comp_of_monotone (fun x ↦ x + c) (monotone_id.add_const c)]
  ring

/-- Distributional ancillarity of `orderSpacing n`: its pushforward law under
`cauchyIidMeasure (n + 1) θ` is independent of $\theta \in \mathbb{R}$. -/
theorem map_orderSpacing_cauchyIidMeasure (n : ℕ) (θ : ℝ) :
    (cauchyIidMeasure (n + 1) θ).map (orderSpacing n) =
      (cauchyIidMeasure (n + 1) 0).map (orderSpacing n) := by
  have hpi_shift : (cauchyIidMeasure (n + 1) 0).map (fun y : Fin (n + 1) → ℝ ↦ fun i ↦ y i + θ) =
      cauchyIidMeasure (n + 1) θ := by
    rw [cauchyIidMeasure_apply, cauchyIidMeasure_apply, iidSampleMeasure_apply,
      iidSampleMeasure_apply]
    change (Measure.pi fun _ : Fin (n + 1) ↦ cauchyMeasure 0 1).map
        (fun (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) ↦ (fun x : ℝ ↦ x + θ) (y i)) =
      Measure.pi fun _ : Fin (n + 1) ↦ cauchyMeasure θ 1
    have hf_meas : ∀ _ : Fin (n + 1), AEMeasurable (fun x : ℝ ↦ x + θ) (cauchyMeasure 0 1) :=
      fun _ ↦ (measurable_id.add_const θ).aemeasurable
    rw [Measure.pi_map_pi hf_meas]
    congr 1
    ext i
    rw [TauCeti.Probability.cauchyMeasure_map_add_const 0 θ 1, zero_add]
  rw [← hpi_shift, Measure.map_map (measurable_orderSpacing n) (by fun_prop)]
  congr 1
  ext y i
  exact congr_fun (orderSpacing_shift_invariant n y θ) i

/-- Canonical `ProbabilityTheory.IsAncillaryFamily` witness for the order-statistic spacings
`orderSpacing n` under the i.i.d. unit-scale Cauchy location family `cauchyIidMeasure (n + 1)`. -/
theorem orderSpacing_isAncillaryFamily (n : ℕ) :
    ProbabilityTheory.IsAncillaryFamily (cauchyIidMeasure (n + 1)) (orderSpacing n) := by
  rw [ProbabilityTheory.isAncillaryFamily_iff]
  intro θ₁ θ₂
  rw [map_orderSpacing_cauchyIidMeasure n θ₁, map_orderSpacing_cauchyIidMeasure n θ₂]

/-- Conditional subspace $\{y \in \mathbb{R}^{n+1} : y \text{ monotone and } y_{i+1} - y_i = a_i\}$
of ordered samples having fixed order-statistic spacings $a \in \mathbb{R}^n$. -/
def cauchyAncillarySubspace (n : ℕ) (a : Fin n → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {y | Monotone y ∧ ∀ i : Fin n, y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩ = a i}

/-- Definitional unfolding of `cauchyAncillarySubspace`. -/
lemma cauchyAncillarySubspace_def (n : ℕ) (a : Fin n → ℝ) :
    cauchyAncillarySubspace n a =
      {y | Monotone y ∧ ∀ i : Fin n, y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩ = a i} := by
  rfl

/-- Membership characterization for `cauchyAncillarySubspace`. -/
@[simp, grind =]
theorem mem_cauchyAncillarySubspace_iff (n : ℕ) (a : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    y ∈ cauchyAncillarySubspace n a ↔
      Monotone y ∧ ∀ i : Fin n, y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩ = a i := by
  rfl

/-- For any sample $y \in \mathbb{R}^{n+1}$, its sorted order-statistic vector
$(y_{(1)}, \dots, y_{(n+1)})$ lies in the conditional subspace
`cauchyAncillarySubspace n (orderSpacing n y)`. -/
theorem orderStatisticVec_mem_cauchyAncillarySubspace (n : ℕ) (y : Fin (n + 1) → ℝ) :
    (fun i : Fin (n + 1) ↦ TauCeti.orderStatistic i y) ∈
      cauchyAncillarySubspace n (orderSpacing n y) := by
  rw [mem_cauchyAncillarySubspace_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · intro i j hij
    dsimp only
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort y hij
  · rw [orderSpacing_apply]

/-- For any nonnegative spacing vector $a \in \mathbb{R}_{\ge 0}^n$, `cauchyAncillarySubspace n a`
is the 1-dimensional affine line $\{t \mathbf{1} + c(a) : t \in \mathbb{R}\}$, where
$c_j(a) = \sum_{i < j} a_i$. -/
theorem cauchyAncillarySubspace_eq_line (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    cauchyAncillarySubspace n a =
      {y | ∃ t : ℝ, y = fun j : Fin (n + 1) ↦ t + ∑ i : Fin n, if i.1 < j.1 then a i else 0} := by
  ext y
  rw [mem_cauchyAncillarySubspace_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hy_diff⟩
    refine ⟨y ⟨0, Nat.zero_lt_succ n⟩, funext fun j ↦ ?_⟩
    rcases j with ⟨k, hk⟩
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < n + 1 := by omega
      let i₀ : Fin n := ⟨m, by omega⟩
      have hstep : y ⟨m + 1, hk⟩ = y ⟨m, hm⟩ + a i₀ := by linarith [hy_diff i₀]
      have hsplit : ∀ i : Fin n, (if i.1 < m + 1 then a i else 0) =
          (if i.1 < m then a i else 0) + (if i = i₀ then a i else 0) := by
        intro i
        by_cases hlt : i.1 < m
        · have hne : i ≠ i₀ := fun heq ↦ by subst heq; simp [i₀] at hlt
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases heq : i = i₀
          · subst heq
            simp [i₀]
          · have hnot : ¬ (i.1 < m + 1) :=
              fun hlt1 ↦ heq (Fin.ext (by simp only [i₀]; omega))
            simp [hlt, hnot, heq]
      have hsum : (∑ i : Fin n, if i.1 < m + 1 then a i else 0) =
          (∑ i : Fin n, if i.1 < m then a i else 0) + a i₀ := by
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      rw [hstep, ih hm, hsum]
      ring
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · intro j₁ j₂ hj
      dsimp only
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
      by_cases h1 : i.1 < j₁.1
      · simp [h1, lt_of_lt_of_le h1 hj]
      · by_cases h2 : i.1 < j₂.1 <;> simp [h1, h2, ha i]
    · intro i
      dsimp only
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ m : Fin n,
          (if m.1 < i.1 + 1 then a m else 0) - (if m.1 < i.1 then a m else 0) =
            if m = i then a m else 0 := by
        intro m
        by_cases hlt : m.1 < i.1
        · have hne : m ≠ i := fun heq ↦ by subst heq; omega
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases heq : m = i
          · subst heq
            simp
          · have hnot : ¬ (m.1 < i.1 + 1) := fun hlt1 ↦ heq (Fin.ext (by omega))
            simp [hlt, hnot, heq]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
      simp

/-- 1-dimensional affine line parametrization $t \mapsto t \mathbf{1} + c(a)$ of the conditional
subspace $\mathcal{Y}_a$ with $c_j(a) = \sum_{i < j} a_i$. -/
def cauchyAncillaryLine (n : ℕ) (a : Fin n → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  fun j ↦ t + ∑ i : Fin n, if i.1 < j.1 then a i else 0

/-- Definitional unfolding of `cauchyAncillaryLine`. -/
lemma cauchyAncillaryLine_def (n : ℕ) (a : Fin n → ℝ) :
    cauchyAncillaryLine n a =
      fun t j ↦ t + ∑ i : Fin n, if i.1 < j.1 then a i else 0 := by rfl

/-- Pointwise evaluation of `cauchyAncillaryLine`. -/
@[simp, grind =]
theorem cauchyAncillaryLine_apply (n : ℕ) (a : Fin n → ℝ) (t : ℝ) (j : Fin (n + 1)) :
    cauchyAncillaryLine n a t j = t + ∑ i : Fin n, if i.1 < j.1 then a i else 0 := by rfl

/-- Strict monotonicity of the 1-dimensional affine line parametrization `cauchyAncillaryLine n a`
with respect to the coordinatewise order on `Fin (n + 1) → ℝ`. -/
theorem cauchyAncillaryLine_strictMono (n : ℕ) (a : Fin n → ℝ) :
    StrictMono (cauchyAncillaryLine n a) := by
  intro t₁ t₂ ht
  refine Pi.lt_def.mpr ⟨fun j ↦ ?_, ⟨⟨0, Nat.zero_lt_succ n⟩, ?_⟩⟩
  · simp only [cauchyAncillaryLine_apply]
    linarith
  · simp only [cauchyAncillaryLine_apply]
    linarith

/-- Injectivity of the 1-dimensional affine line parametrization `cauchyAncillaryLine n a`. -/
theorem cauchyAncillaryLine_injective (n : ℕ) (a : Fin n → ℝ) :
    Function.Injective (cauchyAncillaryLine n a) :=
  (cauchyAncillaryLine_strictMono n a).injective

/-- Range characterization of the conditional subspace $\mathcal{Y}_a$:
`cauchyAncillarySubspace n a = Set.range (cauchyAncillaryLine n a)` for
$a \in \mathbb{R}_{\ge 0}^n$. -/
theorem cauchyAncillarySubspace_eq_range (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    cauchyAncillarySubspace n a = Set.range (cauchyAncillaryLine n a) := by
  rw [cauchyAncillarySubspace_eq_line n a ha]
  ext y
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩⟩

end OrderSpacingAncillarity

/-! ### Section 7.3.5: Score E-Ancillarity at Infinity, Confidence Sets, and Observed Info -/

section ScoreEAncillarityAndConfidenceSets

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Vanishing of the single-observation Cauchy score $s(\theta; x) \to 0$ as $x \to +\infty$. -/
theorem tendsto_cauchySingleScore_atTop (θ : ℝ) :
    Tendsto (cauchySingleScore θ) atTop (𝓝 0) := by
  have hsub : Tendsto (fun x : ℝ ↦ (x - θ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-θ) tendsto_id)
  have hne : ∀ᶠ x : ℝ in atTop, x - θ ≠ 0 :=
    (eventually_gt_atTop θ).mono fun x hx ↦ sub_ne_zero.mpr hx.ne'
  have hlim_rat : Tendsto (fun u : ℝ ↦ (2 * u) / (1 + u ^ 2)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ ↦ (2 * u) / (1 + u ^ 2)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hc.tendsto
  refine (hlim_rat.comp hsub).congr' ?_
  filter_upwards [hne] with x hx
  dsimp only [Function.comp_apply]
  rw [cauchySingleScore_apply]
  field_simp [hx]

/-- Vanishing of the single-observation Cauchy score $s(\theta; x) \to 0$ as $x \to -\infty$. -/
theorem tendsto_cauchySingleScore_atBot (θ : ℝ) :
    Tendsto (cauchySingleScore θ) atBot (𝓝 0) := by
  have h1 := ((tendsto_cauchySingleScore_atTop (-θ)).comp tendsto_neg_atBot_atTop).neg
  simpa only [neg_zero] using h1.congr fun x ↦ by
    simp only [Function.comp_apply, cauchySingleScore_apply]
    ring

/-- Vanishing of the standardized Cauchy sample score $\hat{s}(\theta; t v) \to 0$ along any ray
$t \to +\infty$ with all coordinates $v_i \ne 0$. -/
theorem tendsto_cauchyStdScore_ray_atTop (n : ℕ) (θ : ℝ) {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0) :
    Tendsto (fun t : ℝ ↦ cauchyStdScore n θ (fun i ↦ t * v i)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun t : ℝ ↦ ∑ i : Fin n, cauchySingleScore θ (t * v i))
      atTop (𝓝 (∑ _ : Fin n, (0 : ℝ))) := by
    refine tendsto_finset_sum' Finset.univ _ _ fun i _ ↦ ?_
    rcases lt_or_gt_of_ne (hv i) with hneg | hpos
    · exact (tendsto_cauchySingleScore_atBot θ).comp (tendsto_id.atTop_mul_const_of_neg hneg)
    · exact (tendsto_cauchySingleScore_atTop θ).comp (tendsto_id.atTop_mul_const hpos)
  simp only [Finset.sum_const_zero] at hsum
  simpa only [cauchyStdScore_apply, cauchySampleScore_apply, mul_zero] using
    hsum.const_mul (√(2 / (n : ℝ)))

/-- Vanishing of the standardized Cauchy sample score $\hat{s}(\theta; t v) \to 0$ along any ray
$t \to -\infty$ with all coordinates $v_i \ne 0$. -/
theorem tendsto_cauchyStdScore_ray_atBot (n : ℕ) (θ : ℝ) {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0) :
    Tendsto (fun t : ℝ ↦ cauchyStdScore n θ (fun i ↦ t * v i)) atBot (𝓝 0) := by
  have hsum : Tendsto (fun t : ℝ ↦ ∑ i : Fin n, cauchySingleScore θ (t * v i))
      atBot (𝓝 (∑ _ : Fin n, (0 : ℝ))) := by
    refine tendsto_finset_sum' Finset.univ _ _ fun i _ ↦ ?_
    rcases lt_or_gt_of_ne (hv i) with hneg | hpos
    · exact (tendsto_cauchySingleScore_atTop θ).comp (tendsto_id.atBot_mul_const_of_neg hneg)
    · exact (tendsto_cauchySingleScore_atBot θ).comp (tendsto_id.atBot_mul_const hpos)
  simp only [Finset.sum_const_zero] at hsum
  simpa only [cauchyStdScore_apply, cauchySampleScore_apply, mul_zero] using
    hsum.const_mul (√(2 / (n : ℝ)))

/-- Vanishing of the standardized Cauchy sample score along the diagonal $t \mathbf{1}$ as
$t \to +\infty$. -/
theorem tendsto_cauchyStdScore_diagonal_atTop (n : ℕ) (θ : ℝ) :
    Tendsto (fun t : ℝ ↦ cauchyStdScore n θ (fun _ ↦ t)) atTop (𝓝 0) := by
  simpa using tendsto_cauchyStdScore_ray_atTop n θ (v := fun _ ↦ 1) (fun _ ↦ one_ne_zero)

/-- Vanishing of the standardized Cauchy sample score along the diagonal $t \mathbf{1}$ as
$t \to -\infty$. -/
theorem tendsto_cauchyStdScore_diagonal_atBot (n : ℕ) (θ : ℝ) :
    Tendsto (fun t : ℝ ↦ cauchyStdScore n θ (fun _ ↦ t)) atBot (𝓝 0) := by
  simpa using tendsto_cauchyStdScore_ray_atBot n θ (v := fun _ ↦ 1) (fun _ ↦ one_ne_zero)

/-- General score $E$-ancillarity at infinity: if every coordinate satisfies
$|y_i(t)| \to +\infty$ along a filter `l`, then $\hat{s}(\theta; y(t)) \to 0$ along `l`. -/
theorem tendsto_cauchyStdScore_cobounded {α : Type*} {l : Filter α}
    (n : ℕ) (θ : ℝ) {y : α → Fin n → ℝ}
    (hy : ∀ i : Fin n, Tendsto (fun t ↦ |y t i|) l atTop) :
    Tendsto (fun t ↦ cauchyStdScore n θ (y t)) l (𝓝 0) := by
  have hcoord : ∀ i : Fin n, Tendsto (fun t ↦ cauchySingleScore θ (y t i)) l (𝓝 0) := by
    intro i
    have hdiff : Tendsto (fun t ↦ |y t i - θ|) l atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [(hy i).eventually_ge_atTop (b + |θ|)] with t ht
      have htri : |y t i| ≤ |y t i - θ| + |θ| := by
        simpa [sub_add_cancel] using abs_add_le (y t i - θ) θ
      linarith
    have hinv : Tendsto (fun t ↦ 2 * |y t i - θ|⁻¹) l (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hdiff).const_mul (2 : ℝ)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun t ↦ norm_nonneg _) ?_
    filter_upwards [hdiff.eventually_gt_atTop 0] with t ht_pos
    rw [Real.norm_eq_abs, cauchySingleScore_apply, abs_div, abs_mul,
      abs_of_pos zero_lt_two, abs_of_pos (by positivity : 0 < (y t i - θ) ^ 2 + 1)]
    have hden : |y t i - θ| ^ 2 ≤ (y t i - θ) ^ 2 + 1 := by
      rw [sq_abs]
      linarith
    calc
      2 * |y t i - θ| / ((y t i - θ) ^ 2 + 1)
        ≤ 2 * |y t i - θ| / |y t i - θ| ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht_pos) hden
      _ = 2 * |y t i - θ|⁻¹ := by
            rw [sq, div_mul_eq_div_div, mul_div_cancel_right₀ _ ht_pos.ne', div_eq_mul_inv]
  have hsum : Tendsto (fun t ↦ ∑ i : Fin n, cauchySingleScore θ (y t i))
      l (𝓝 (∑ _ : Fin n, (0 : ℝ))) :=
    tendsto_finset_sum' Finset.univ _ _ fun i _ ↦ hcoord i
  simp only [Finset.sum_const_zero] at hsum
  simpa only [cauchyStdScore_apply, cauchySampleScore_apply, mul_zero] using
    hsum.const_mul (√(2 / (n : ℝ)))

/-- Global boundedness of the standardized Cauchy sample score:
$|\hat{s}(\theta; y)| \le \sqrt{2 n}$ for all $n \in \mathbb{N}$, $\theta \in \mathbb{R}$, and
$y \in \mathbb{R}^n$. -/
theorem abs_cauchyStdScore_le (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    |cauchyStdScore n θ y| ≤ √(2 * (n : ℝ)) := by
  rw [cauchyStdScore_apply, cauchySampleScore_apply, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg (2 / (n : ℝ)))]
  have hsum : |∑ i : Fin n, cauchySingleScore θ (y i)| ≤ n :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      abs_cauchySingleScore_le_one θ (y i)).trans_eq (by simp))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul : √(2 / (n : ℝ)) * (n : ℝ) = √(2 * (n : ℝ)) := by
      rw [← Real.sqrt_sq hn_pos.le, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hn_pos.ne']
      exact (Real.sq_sqrt (sq_nonneg (n : ℝ))).symm
    calc
      √(2 / (n : ℝ)) * |∑ i : Fin n, cauchySingleScore θ (y i)|
        ≤ √(2 / (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
      _ = √(2 * (n : ℝ)) := hmul

/-- For every sample size $n \ge 1$ and threshold $k > \sqrt{2 n}$, the standardized score
confidence interval collapses to the entire real line $\mathbb{R}$. -/
theorem genConfidenceInterval_cauchySampleScore_eq_univ {n : ℕ} (hn : 1 ≤ n)
    {k : ℝ} (hk : √(2 * (n : ℝ)) < k) (y : Fin n → ℝ) :
    genConfidenceInterval (cauchyIidMeasure n) (cauchySampleScore n) Set.univ k y = Set.univ := by
  ext θ
  rw [mem_genConfidenceInterval_iff_abs_lt, stdGenEstimator_cauchySampleScore hn θ y]
  exact ⟨fun _ ↦ Set.mem_univ θ,
    fun _ ↦ ⟨Set.mem_univ θ, (abs_cauchyStdScore_le n θ y).trans_lt hk⟩⟩

/-- For sample size $n = 1$ and any threshold $k > \sqrt{2}$ (in particular $k = 2$), the
standardized score confidence interval collapses to the entire real line $\mathbb{R}$. -/
theorem genConfidenceInterval_cauchySampleScore_one_eq_univ
    {k : ℝ} (hk : √2 < k) (y : Fin 1 → ℝ) :
    genConfidenceInterval (cauchyIidMeasure 1) (cauchySampleScore 1) Set.univ k y = Set.univ := by
  simpa using genConfidenceInterval_cauchySampleScore_eq_univ le_rfl (by simpa using hk) y

private lemma tendsto_cauchyStdScore_param {l : Filter ℝ} (n : ℕ) (y : Fin n → ℝ)
    (hsingle : ∀ x : ℝ, Tendsto (cauchySingleScore x) l (𝓝 0)) :
    Tendsto (fun θ : ℝ ↦ cauchyStdScore n θ y) l (𝓝 0) := by
  have hsum : Tendsto (fun θ : ℝ ↦ ∑ i : Fin n, -cauchySingleScore (y i) θ)
      l (𝓝 (∑ _ : Fin n, (0 : ℝ))) :=
    tendsto_finset_sum' Finset.univ _ _ fun i _ ↦ by simpa using (hsingle (y i)).neg
  simp only [Finset.sum_const_zero] at hsum
  have hprod : Tendsto (fun θ : ℝ ↦ √(2 / (n : ℝ)) * ∑ i : Fin n, -cauchySingleScore (y i) θ)
      l (𝓝 0) := by
    simpa only [mul_zero] using hsum.const_mul (√(2 / (n : ℝ)))
  refine hprod.congr fun θ ↦ ?_
  rw [cauchyStdScore_apply, cauchySampleScore_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cauchySingleScore_apply, cauchySingleScore_apply]
  ring

/-- For all $n \ge 1$, all $k > 0$, and all samples $y \in \mathbb{R}^n$, the score confidence
interval is not bounded above. -/
theorem not_bddAbove_genConfidenceInterval_cauchySampleScore
    {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 0 < k) (y : Fin n → ℝ) :
    ¬ BddAbove
      (genConfidenceInterval (cauchyIidMeasure n) (cauchySampleScore n) Set.univ k y) := by
  rintro ⟨b, hb⟩
  have hev : ∀ᶠ θ : ℝ in atTop, |cauchyStdScore n θ y| < k :=
    ((tendsto_cauchyStdScore_param n y tendsto_cauchySingleScore_atTop).eventually
      (Metric.ball_mem_nhds 0 hk)).mono fun θ hθ ↦ by
        have hlt : dist (cauchyStdScore n θ y) 0 < k := hθ
        rwa [Real.dist_eq, sub_zero] at hlt
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  let θ₀ := max b M + 1
  have hmem :
      θ₀ ∈ genConfidenceInterval (cauchyIidMeasure n) (cauchySampleScore n) Set.univ k y := by
    rw [mem_genConfidenceInterval_iff_abs_lt, stdGenEstimator_cauchySampleScore hn θ₀ y]
    exact ⟨Set.mem_univ _, hM θ₀ (by linarith [le_max_right b M])⟩
  linarith [hb hmem, le_max_left b M]

/-- For all $n \ge 1$, all $k > 0$, and all samples $y \in \mathbb{R}^n$, the score confidence
interval is not bounded below. -/
theorem not_bddBelow_genConfidenceInterval_cauchySampleScore
    {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 0 < k) (y : Fin n → ℝ) :
    ¬ BddBelow
      (genConfidenceInterval (cauchyIidMeasure n) (cauchySampleScore n) Set.univ k y) := by
  rintro ⟨b, hb⟩
  have hev : ∀ᶠ θ : ℝ in atBot, |cauchyStdScore n θ y| < k :=
    ((tendsto_cauchyStdScore_param n y tendsto_cauchySingleScore_atBot).eventually
      (Metric.ball_mem_nhds 0 hk)).mono fun θ hθ ↦ by
        have hlt : dist (cauchyStdScore n θ y) 0 < k := hθ
        rwa [Real.dist_eq, sub_zero] at hlt
  obtain ⟨m, hm⟩ := eventually_atBot.mp hev
  let θ₀ := min b m - 1
  have hmem :
      θ₀ ∈ genConfidenceInterval (cauchyIidMeasure n) (cauchySampleScore n) Set.univ k y := by
    rw [mem_genConfidenceInterval_iff_abs_lt, stdGenEstimator_cauchySampleScore hn θ₀ y]
    exact ⟨Set.mem_univ _, hm θ₀ (by linarith [min_le_right b m])⟩
  linarith [hb hmem, min_le_left b m]

/-- For all $n \ge 1$, all $k > 0$, and all samples $y \in \mathbb{R}^n$, the score confidence
interval is unbounded. -/
theorem not_isBounded_genConfidenceInterval_cauchySampleScore
    {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 0 < k) (y : Fin n → ℝ) :
    ¬ Bornology.IsBounded
      (genConfidenceInterval (cauchyIidMeasure n) (cauchySampleScore n) Set.univ k y) :=
  fun h ↦ not_bddAbove_genConfidenceInterval_cauchySampleScore hn hk y h.bddAbove

/-- Exact log-likelihood identity connecting the repaired Cauchy log-likelihood `cauchyLogLik`
to the sum of log-densities $\sum_{i=1}^n \log f_C(y_i; \theta, 1)$. -/
theorem cauchyLogLik_eq_sum_log_cauchyPDFReal (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    cauchyLogLik n θ y =
      ∑ i : Fin n, Real.log (ProbabilityTheory.cauchyPDFReal θ 1 (y i)) := by
  have hterm : ∀ i : Fin n,
      Real.log (ProbabilityTheory.cauchyPDFReal θ 1 (y i)) =
        -Real.log ((y i - θ) ^ 2 + 1) - Real.log Real.pi := fun i ↦ by
    rw [ProbabilityTheory.cauchyPDFReal_def, NNReal.coe_one, mul_one, one_pow]
    have hpi : Real.pi⁻¹ ≠ 0 := inv_ne_zero Real.pi_ne_zero
    have hden : ((y i - θ) ^ 2 + 1)⁻¹ ≠ 0 := by positivity
    rw [Real.log_mul hpi hden, Real.log_inv, Real.log_inv]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_neg_distrib, cauchyLogLik_apply]

/-- By contrast, for all $n \ge 1$, all $k \in \mathbb{R}$, and all samples $y \in \mathbb{R}^n$,
the likelihood-ratio confidence set $\{\theta \in \mathbb{R} : \widehat{S}(\theta; y) > -k^2\}$
is bounded. -/
theorem isBounded_cauchyLrtConfidenceInterval
    {n : ℕ} (hn : 1 ≤ n) (k : ℝ) (y : Fin n → ℝ) :
    Bornology.IsBounded {θ : ℝ | cauchyLrtStat n θ y > -k ^ 2} := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let M_sup : ℝ := ⨆ s : Set.univ, cauchyLogLik n s.1 y
  let B : ℝ := -M_sup + k ^ 2 / 2 - (n : ℝ) * Real.log Real.pi
  refine (Metric.isBounded_closedBall (x := y i₀) (r := √(Real.exp B))).subset fun θ hθ ↦ ?_
  rw [Set.mem_ofPred_eq, cauchyLrtStat_apply, lrtStat_apply] at hθ
  change 2 * (cauchyLogLik n θ y - M_sup) > -k ^ 2 at hθ
  have hlog_nn : ∀ i : Fin n, 0 ≤ Real.log ((y i - θ) ^ 2 + 1) :=
    fun i ↦ Real.log_nonneg (by linarith [sq_nonneg (y i - θ)])
  have hterm_le : Real.log ((y i₀ - θ) ^ 2 + 1) ≤
      ∑ i : Fin n, Real.log ((y i - θ) ^ 2 + 1) :=
    Finset.single_le_sum (fun i _ ↦ hlog_nn i) (Finset.mem_univ i₀)
  have hll_le : cauchyLogLik n θ y ≤
      -Real.log ((y i₀ - θ) ^ 2 + 1) - (n : ℝ) * Real.log Real.pi := by
    rw [cauchyLogLik_apply]
    linarith
  have hlog_lt : Real.log ((y i₀ - θ) ^ 2 + 1) < B := by
    dsimp only [B]
    linarith
  have hexp_lt : (y i₀ - θ) ^ 2 + 1 < Real.exp B := by
    have h1 := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_log (by positivity)] at h1
  have hsq_le : (θ - y i₀) ^ 2 ≤ Real.exp B := by
    have hsq_eq : (θ - y i₀) ^ 2 = (y i₀ - θ) ^ 2 := by ring
    linarith
  rw [Metric.mem_closedBall, Real.dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq_le

/-- Non-emptiness of the Cauchy likelihood-ratio confidence set
$\{\theta \in \mathbb{R} : \widehat{S}(\theta; y) > -k^2\}$ whenever $k \ne 0$. -/
theorem nonempty_cauchyLrtConfidenceInterval
    (n : ℕ) {k : ℝ} (hk : k ≠ 0) (y : Fin n → ℝ) :
    {θ : ℝ | cauchyLrtStat n θ y > -k ^ 2}.Nonempty := by
  have hbdd : BddAbove (Set.range fun θ : ℝ ↦ cauchyLrtStat n θ y) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact cauchyLrtStat_nonpos n θ y⟩
  have hlt : -k ^ 2 < ⨆ θ : ℝ, cauchyLrtStat n θ y := by
    rw [iSup_cauchyLrtStat_eq_zero]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero hk)
  obtain ⟨θ, hθ⟩ := (lt_ciSup_iff hbdd).mp hlt
  exact ⟨θ, hθ⟩

/-- Observed Fisher information
$I_{\mathrm{obs}}(\theta; y) = -\ell''(\theta; y) =
\sum_{i=1}^n \frac{2(1 - (y_i - \theta)^2)}{((y_i - \theta)^2 + 1)^2}$ for $n$ unit-scale
Cauchy observations. -/
noncomputable def cauchyObsInfo (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, 2 * (1 - (y i - θ) ^ 2) / ((y i - θ) ^ 2 + 1) ^ 2

/-- Definitional unfolding of `cauchyObsInfo`. -/
lemma cauchyObsInfo_def (n : ℕ) :
    cauchyObsInfo n =
      fun θ y ↦ ∑ i : Fin n, 2 * (1 - (y i - θ) ^ 2) / ((y i - θ) ^ 2 + 1) ^ 2 := by rfl

/-- Pointwise evaluation of `cauchyObsInfo`. -/
@[simp, grind =]
theorem cauchyObsInfo_apply (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    cauchyObsInfo n θ y =
      ∑ i : Fin n, 2 * (1 - (y i - θ) ^ 2) / ((y i - θ) ^ 2 + 1) ^ 2 := by rfl

private lemma hasDerivAt_cauchySingleScore_negObs (x θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cauchySingleScore s x)
      (-(2 * (1 - (x - θ) ^ 2) / ((x - θ) ^ 2 + 1) ^ 2)) θ := by
  have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) θ := (hasDerivAt_id' θ).const_sub x
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * (x - s)) (-2) θ := by
    simpa using hsub.const_mul 2
  have hden : HasDerivAt (fun s : ℝ ↦ (x - s) ^ 2 + 1) (-2 * (x - θ)) θ := by
    simpa using (hsub.pow 2).add_const 1
  refine (hnum.div hden (by positivity : (x - θ) ^ 2 + 1 ≠ 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by rw [Pi.div_apply, cauchySingleScore_apply])
    |>.congr_deriv (by ring)

/-- Derivative of the $n$-sample Cauchy score equals the negative observed Fisher information:
$\partial_\theta s(\theta; y) = -I_{\mathrm{obs}}(\theta; y)$. -/
theorem hasDerivAt_cauchySampleScore (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    HasDerivAt (fun s ↦ cauchySampleScore n s y) (-cauchyObsInfo n θ y) θ := by
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    hasDerivAt_cauchySingleScore_negObs (y i) θ
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [cauchySampleScore_apply]
  · rw [cauchyObsInfo_apply, Finset.sum_neg_distrib]

/-- Expected-information linear approximation confidence interval
$\hat{\theta} \pm k \widehat{I}^{-1/2} = \{\theta : -k < \sqrt{n / 2}(\theta - \hat{\theta})
< k\} = (\hat{\theta} - k \sqrt{2 / n}, \hat{\theta} + k \sqrt{2 / n})$ for $n \ge 1$. -/
theorem cauchyExpectedCI_eq_Ioo {n : ℕ} (hn : 1 ≤ n) (θhat k : ℝ) :
    let b : ℝ := √((n : ℝ) / 2)
    {θ : ℝ | -k < b * (θ - θhat) ∧ b * (θ - θhat) < k} =
      Set.Ioo (θhat - k * √(2 / (n : ℝ))) (θhat + k * √(2 / (n : ℝ))) := by
  intro b
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hinv : |b|⁻¹ = √(2 / (n : ℝ)) := by
    dsimp only [b]
    rw [abs_of_pos hb_pos, ← Real.sqrt_inv, inv_div]
  rw [linearApproxConfidenceInterval_eq_Ioo hb_pos.ne' θhat k, hinv]

/-- Observed-information linear approximation confidence interval
$\hat{\theta} \pm k I_{\mathrm{obs}}^{-1/2} =
\{\theta : -k < \sqrt{I_{\mathrm{obs}}}(\theta - \hat{\theta}) < k\} =
(\hat{\theta} - k I_{\mathrm{obs}}^{-1/2}, \hat{\theta} + k I_{\mathrm{obs}}^{-1/2})$
whenever $I_{\mathrm{obs}}(\hat{\theta}; y) > 0$. -/
theorem cauchyObsCI_eq_Ioo {n : ℕ} {θhat : ℝ} {y : Fin n → ℝ}
    (hobs : 0 < cauchyObsInfo n θhat y) (k : ℝ) :
    let b : ℝ := √(cauchyObsInfo n θhat y)
    {θ : ℝ | -k < b * (θ - θhat) ∧ b * (θ - θhat) < k} =
      Set.Ioo (θhat - k * (√(cauchyObsInfo n θhat y))⁻¹)
        (θhat + k * (√(cauchyObsInfo n θhat y))⁻¹) := by
  intro b
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hobs
  have hinv : |b|⁻¹ = (√(cauchyObsInfo n θhat y))⁻¹ := by
    dsimp only [b]
    rw [abs_of_pos hb_pos]
  rw [linearApproxConfidenceInterval_eq_Ioo hb_pos.ne' θhat k, hinv]

/-- Witness for $n = 1$, $y = (0)$ at the MLE $\hat{\theta} = 0$: the observed Fisher information
is $I_{\mathrm{obs}}(0; (0)) = 2$, strictly exceeding the expected Fisher information
$I(0) = 1 / 2$. -/
theorem cauchyObsInfo_single_zero_gt :
    let y : Fin 1 → ℝ := fun _ ↦ 0
    cauchyObsInfo 1 0 y = 2 ∧
      (1 / 2 : ℝ) < cauchyObsInfo 1 0 y ∧
      (InformationTheory.fisherInfo (cauchyIidMeasure 1) 0).toReal <
        cauchyObsInfo 1 0 y := by
  intro y
  have hobs : cauchyObsInfo 1 0 y = 2 := by
    rw [cauchyObsInfo_apply, Fin.sum_univ_one]
    norm_num [y]
  have hfi : (InformationTheory.fisherInfo (cauchyIidMeasure 1) 0).toReal = 1 / 2 := by
    rw [fisherInfo_cauchyIidMeasure 1 0]
    norm_num
  exact ⟨hobs, by linarith, by linarith⟩

/-- Witness for $n = 2$ and the bimodal sample $y = (-2, 2)$ at the central score root
$\theta = 0$: the observed Fisher information is strictly negative,
$I_{\mathrm{obs}}(0; (-2, 2)) = -12 / 25 < 0$, reflecting that $\theta = 0$ is a local minimum of
the log-likelihood. -/
theorem cauchyObsInfo_bimodal_neg :
    let y : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then -2 else 2
    cauchyObsInfo 2 0 y = -12 / 25 ∧ cauchyObsInfo 2 0 y < 0 := by
  intro y
  have hobs : cauchyObsInfo 2 0 y = -12 / 25 := by
    rw [cauchyObsInfo_apply, Fin.sum_univ_two]
    norm_num [y]
  exact ⟨hobs, by linarith⟩

/-- Witness for $n = 2$ and the bimodal sample $y = (-2, 2)$ at the two global maxima
$\theta = \pm\sqrt{3}$: observed Fisher information is strictly positive and exceeds the expected
Fisher information $I(\pm\sqrt{3}) = 1$, namely
$I_{\mathrm{obs}}(\pm\sqrt{3}; (-2, 2)) = 3 / 2 > 1$. -/
theorem cauchyObsInfo_bimodal_max_pos :
    let y : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then -2 else 2
    cauchyObsInfo 2 (√3) y = 3 / 2 ∧
      cauchyObsInfo 2 (-√3) y = 3 / 2 ∧
      (InformationTheory.fisherInfo (cauchyIidMeasure 2) (√3)).toReal <
        cauchyObsInfo 2 (√3) y := by
  intro y
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (-2 - √3) ^ 2 + 1 = 8 + 4 * √3 := by linear_combination hsq
  have h2 : (2 - √3) ^ 2 + 1 = 8 - 4 * √3 := by linear_combination hsq
  have h3 : 1 - (-2 - √3) ^ 2 = -6 - 4 * √3 := by linear_combination -hsq
  have h4 : 1 - (2 - √3) ^ 2 = -6 + 4 * √3 := by linear_combination -hsq
  have h1' : (8 + 4 * √3) ^ 2 = 112 + 64 * √3 := by linear_combination 16 * hsq
  have h2' : (8 - 4 * √3) ^ 2 = 112 - 64 * √3 := by linear_combination 16 * hsq
  have hd1 : 112 + 64 * √3 ≠ 0 := by positivity
  have hd2 : 112 - 64 * √3 ≠ 0 := by rw [← h2', ← h2]; positivity
  have hprod : (112 + 64 * √3) * (112 - 64 * √3) = 256 := by linear_combination -4096 * hsq
  have hobs_pos : cauchyObsInfo 2 (√3) y = 3 / 2 := by
    rw [cauchyObsInfo_apply, Fin.sum_univ_two]
    change 2 * (1 - (-2 - √3) ^ 2) / ((-2 - √3) ^ 2 + 1) ^ 2 +
      2 * (1 - (2 - √3) ^ 2) / ((2 - √3) ^ 2 + 1) ^ 2 = 3 / 2
    rw [h1, h2, h3, h4, h1', h2', div_add_div _ _ hd1 hd2, hprod,
      div_eq_div_iff (by norm_num) (by norm_num)]
    linear_combination 2048 * hsq
  have hobs_neg : cauchyObsInfo 2 (-√3) y = 3 / 2 := by
    rw [← hobs_pos, cauchyObsInfo_apply, cauchyObsInfo_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    change 2 * (1 - (-2 - -√3) ^ 2) / ((-2 - -√3) ^ 2 + 1) ^ 2 +
        2 * (1 - (2 - -√3) ^ 2) / ((2 - -√3) ^ 2 + 1) ^ 2 =
      2 * (1 - (-2 - √3) ^ 2) / ((-2 - √3) ^ 2 + 1) ^ 2 +
        2 * (1 - (2 - √3) ^ 2) / ((2 - √3) ^ 2 + 1) ^ 2
    ring
  have hfi : (InformationTheory.fisherInfo (cauchyIidMeasure 2) (√3)).toReal = 1 := by
    rw [fisherInfo_cauchyIidMeasure 2 (√3)]; norm_num
  exact ⟨hobs_pos, hobs_neg, by linarith⟩

end ScoreEAncillarityAndConfidenceSets

/-! ### Section 7.3.6: Kullback–Leibler Balls, Interval Coverage, and Exact KL Length -/

section CauchyKLIntervals

/-- Kullback–Leibler ball $B_{\mathrm{KL}}(\theta_0, r) =
\{\theta \in \mathbb{R} : D_{\mathrm{KL}}(P_\theta \| P_{\theta_0}) < r\}$ in the unit-scale
Cauchy location family. -/
noncomputable def cauchyKLBall (θ₀ r : ℝ) : Set ℝ :=
  {θ : ℝ | (InformationTheory.klDiv (cauchyMeasure θ 1) (cauchyMeasure θ₀ 1)).toReal < r}

/-- Definitional unfolding of `cauchyKLBall`. -/
lemma cauchyKLBall_def (θ₀ r : ℝ) :
    cauchyKLBall θ₀ r =
      {θ : ℝ | (InformationTheory.klDiv (cauchyMeasure θ 1) (cauchyMeasure θ₀ 1)).toReal < r} := by
  rfl

/-- KL-divergence membership characterization for `cauchyKLBall`. -/
theorem mem_cauchyKLBall_iff_klDiv (θ₀ r θ : ℝ) :
    θ ∈ cauchyKLBall θ₀ r ↔
      (InformationTheory.klDiv (cauchyMeasure θ 1) (cauchyMeasure θ₀ 1)).toReal < r := by
  rfl

/-- Closed-form logarithmic membership characterization for `cauchyKLBall`:
$\theta \in B_{\mathrm{KL}}(\theta_0, r) \iff \log((\theta - \theta_0)^2 + 4) - \log 4 < r$. -/
@[simp, grind =]
theorem mem_cauchyKLBall_iff (θ₀ r θ : ℝ) :
    θ ∈ cauchyKLBall θ₀ r ↔ Real.log ((θ - θ₀) ^ 2 + 4) - Real.log 4 < r := by
  rw [mem_cauchyKLBall_iff_klDiv, toReal_klDiv_cauchyMeasure]

/-- Coverage predicate `cauchyCoversInterval θ₀ r θlo θhi`: the KL ball
$B_{\mathrm{KL}}(\theta_0, r)$ contains $(\theta_{\mathrm{lo}}, \theta_{\mathrm{hi}})$. -/
def cauchyCoversInterval (θ₀ r θlo θhi : ℝ) : Prop :=
  ∀ θ ∈ Set.Ioo θlo θhi, θ ∈ cauchyKLBall θ₀ r

/-- Definitional unfolding of `cauchyCoversInterval`. -/
lemma cauchyCoversInterval_def (θ₀ r θlo θhi : ℝ) :
    cauchyCoversInterval θ₀ r θlo θhi =
      ∀ θ ∈ Set.Ioo θlo θhi, θ ∈ cauchyKLBall θ₀ r := by rfl

/-- Pointwise characterization of `cauchyCoversInterval`. -/
@[simp, grind =]
theorem cauchyCoversInterval_iff (θ₀ r θlo θhi : ℝ) :
    cauchyCoversInterval θ₀ r θlo θhi ↔
      ∀ θ ∈ Set.Ioo θlo θhi, θ ∈ cauchyKLBall θ₀ r := by rfl

/-- Minimal KL-ball radius covering $(\theta_{\mathrm{lo}}, \theta_{\mathrm{hi}})$:
$\ell_{\mathrm{KL}}(\theta_{\mathrm{lo}}, \theta_{\mathrm{hi}}) =
\inf \{r > 0 : \exists \theta_0 \in \mathbb{R},\ (\theta_{\mathrm{lo}}, \theta_{\mathrm{hi}})
\subseteq B_{\mathrm{KL}}(\theta_0, r)\}$. -/
noncomputable def cauchyKLLength (θlo θhi : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ θ₀ : ℝ, cauchyCoversInterval θ₀ r θlo θhi}

/-- Definitional unfolding of `cauchyKLLength`. -/
lemma cauchyKLLength_def (θlo θhi : ℝ) :
    cauchyKLLength θlo θhi =
      sInf {r : ℝ | 0 < r ∧ ∃ θ₀ : ℝ, cauchyCoversInterval θ₀ r θlo θhi} := by rfl

/-- Pointwise evaluation of `cauchyKLLength`. -/
theorem cauchyKLLength_apply (θlo θhi : ℝ) :
    cauchyKLLength θlo θhi =
      sInf {r : ℝ | 0 < r ∧ ∃ θ₀ : ℝ, cauchyCoversInterval θ₀ r θlo θhi} := by rfl

/-- Midpoint optimality: for $\theta_{\mathrm{lo}} < \theta_{\mathrm{hi}}$ and every
$r > \log((\theta_{\mathrm{hi}} - \theta_{\mathrm{lo}})^2 / 4 + 4) - \log 4$, the KL ball centered
at $(\theta_{\mathrm{lo}} + \theta_{\mathrm{hi}}) / 2$ of radius $r$ covers
$(\theta_{\mathrm{lo}}, \theta_{\mathrm{hi}})$. -/
theorem cauchyCoversInterval_midpoint {θlo θhi : ℝ} (h : θlo < θhi) {r : ℝ}
    (hr : Real.log ((θhi - θlo) ^ 2 / 4 + 4) - Real.log 4 < r) :
    cauchyCoversInterval ((θlo + θhi) / 2) r θlo θhi := by
  intro θ hθ
  rw [mem_cauchyKLBall_iff]
  have hsq_lt : (θ - (θlo + θhi) / 2) ^ 2 < (θhi - θlo) ^ 2 / 4 := by
    have h1 : -((θhi - θlo) / 2) < θ - (θlo + θhi) / 2 := by linarith [hθ.1]
    have h2 : θ - (θlo + θhi) / 2 < (θhi - θlo) / 2 := by linarith [hθ.2]
    have habs : |θ - (θlo + θhi) / 2| < (θhi - θlo) / 2 := abs_lt.mpr ⟨h1, h2⟩
    have hsq : (θ - (θlo + θhi) / 2) ^ 2 < ((θhi - θlo) / 2) ^ 2 := by
      rw [← sq_abs]
      exact sq_lt_sq' (by linarith [abs_nonneg (θ - (θlo + θhi) / 2)]) habs
    linarith
  have hlog_lt : Real.log ((θ - (θlo + θhi) / 2) ^ 2 + 4) <
      Real.log ((θhi - θlo) ^ 2 / 4 + 4) :=
    Real.log_lt_log (by positivity) (by linarith)
  linarith

private lemma le_of_cauchyCoversInterval {θlo θhi θ₀ r : ℝ} (h : θlo < θhi)
    (hcov : cauchyCoversInterval θ₀ r θlo θhi) :
    Real.log ((θhi - θlo) ^ 2 / 4 + 4) - Real.log 4 ≤ r := by
  have hcont : ∀ x : ℝ,
      ContinuousAt (fun θ : ℝ ↦ Real.log ((θ - θ₀) ^ 2 + 4) - Real.log 4) x :=
    fun x ↦ (ContinuousAt.log (by fun_prop) (by positivity)).sub continuousAt_const
  have hlo : Real.log ((θlo - θ₀) ^ 2 + 4) - Real.log 4 ≤ r := by
    have hev : ∀ᶠ θ in 𝓝[>] θlo, Real.log ((θ - θ₀) ^ 2 + 4) - Real.log 4 ≤ r :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT h) fun θ hθ ↦
        ((mem_cauchyKLBall_iff θ₀ r θ).mp (hcov θ hθ)).le
    exact le_of_tendsto ((hcont θlo).mono_left nhdsWithin_le_nhds) hev
  have hhi : Real.log ((θhi - θ₀) ^ 2 + 4) - Real.log 4 ≤ r := by
    have hev : ∀ᶠ θ in 𝓝[<] θhi, Real.log ((θ - θ₀) ^ 2 + 4) - Real.log 4 ≤ r :=
      Filter.Eventually.mono (Ioo_mem_nhdsLT h) fun θ hθ ↦
        ((mem_cauchyKLBall_iff θ₀ r θ).mp (hcov θ hθ)).le
    exact le_of_tendsto ((hcont θhi).mono_left nhdsWithin_le_nhds) hev
  have hsq_le : (θhi - θlo) ^ 2 / 4 ≤ max ((θlo - θ₀) ^ 2) ((θhi - θ₀) ^ 2) := by
    have h1 : (θlo - θ₀) ^ 2 ≤ max ((θlo - θ₀) ^ 2) ((θhi - θ₀) ^ 2) := le_max_left _ _
    have h2 : (θhi - θ₀) ^ 2 ≤ max ((θlo - θ₀) ^ 2) ((θhi - θ₀) ^ 2) := le_max_right _ _
    nlinarith [sq_nonneg ((θhi - θ₀) + (θlo - θ₀))]
  have hlog_le : Real.log ((θhi - θlo) ^ 2 / 4 + 4) ≤
      Real.log (max ((θlo - θ₀) ^ 2) ((θhi - θ₀) ^ 2) + 4) :=
    Real.log_le_log (by positivity) (by linarith)
  rcases le_total ((θlo - θ₀) ^ 2) ((θhi - θ₀) ^ 2) with hmax | hmax
  · rw [max_eq_right hmax] at hlog_le
    linarith
  · rw [max_eq_left hmax] at hlog_le
    linarith

/-- Exact KL-length formula for $(\theta_{\mathrm{lo}}, \theta_{\mathrm{hi}})$ with
$\theta_{\mathrm{lo}} < \theta_{\mathrm{hi}}$:
$\ell_{\mathrm{KL}}(\theta_{\mathrm{lo}}, \theta_{\mathrm{hi}}) =
\log((\theta_{\mathrm{hi}} - \theta_{\mathrm{lo}})^2 / 4 + 4) - \log 4$. -/
theorem cauchyKLLength_eq {θlo θhi : ℝ} (h : θlo < θhi) :
    cauchyKLLength θlo θhi = Real.log ((θhi - θlo) ^ 2 / 4 + 4) - Real.log 4 := by
  let L : ℝ := Real.log ((θhi - θlo) ^ 2 / 4 + 4) - Real.log 4
  let S : Set ℝ := {r : ℝ | 0 < r ∧ ∃ θ₀ : ℝ, cauchyCoversInterval θ₀ r θlo θhi}
  have hL_pos : 0 < L := by
    have hlt : (4 : ℝ) < (θhi - θlo) ^ 2 / 4 + 4 := by
      linarith [sq_pos_of_pos (sub_pos.mpr h)]
    have hlog := Real.log_lt_log (by norm_num) hlt
    linarith
  have hL_lb : ∀ r ∈ S, L ≤ r := fun r ⟨_, θ₀, hcov⟩ ↦ le_of_cauchyCoversInterval h hcov
  have hmem_add : ∀ ε > 0, L + ε ∈ S := fun ε hε ↦
    ⟨by linarith, (θlo + θhi) / 2, cauchyCoversInterval_midpoint h (by linarith)⟩
  have hne : S.Nonempty := ⟨L + 1, hmem_add 1 zero_lt_one⟩
  have hbdd : BddBelow S := ⟨L, hL_lb⟩
  rw [cauchyKLLength_def]
  refine le_antisymm ?_ (le_csInf hne hL_lb)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have h1 : sInf S ≤ L + ε / 2 := csInf_le hbdd (hmem_add (ε / 2) (half_pos hε))
  linarith

/-- Strict monotonicity of the Cauchy KL-length formula in interval width $w > 0$:
$0 < w_1 < w_2 \implies \log(w_1^2 / 4 + 4) - \log 4 < \log(w_2^2 / 4 + 4) - \log 4$. -/
theorem cauchyKLLength_strictMono_width {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    Real.log (w₁ ^ 2 / 4 + 4) - Real.log 4 < Real.log (w₂ ^ 2 / 4 + 4) - Real.log 4 := by
  have hsq : w₁ ^ 2 < w₂ ^ 2 := sq_lt_sq' (by linarith) hw
  have hlog : Real.log (w₁ ^ 2 / 4 + 4) < Real.log (w₂ ^ 2 / 4 + 4) :=
    Real.log_lt_log (by positivity) (by linarith)
  linarith

end CauchyKLIntervals

end Papers.arxiv_2208_03630
