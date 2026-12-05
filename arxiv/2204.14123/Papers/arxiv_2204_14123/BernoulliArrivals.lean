module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v1), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2204_14123.ModelAndGuidelines

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Bernoulli Request Arrival Process and Geometric Inter-Arrival Equivalence

This module formalizes the discrete-time $\mathrm{Bernoulli}(\lambda)$ request arrival process
($\lambda \in (0, 1)$) for `arXiv:2204.14123v1` on canonical `Mathlib` and `TauCeti` probability
carriers:

1. **Geometric inter-arrival process** (`bernoulliArrivalMeasure`, `geometricInterarrivalStream`):
   independent identically distributed `ProbabilityTheory.geometricMeasure` waiting counts
   $\xi_0, \xi_1, \dots$ determining arrival epochs $r_0 = 0$, $r_{j+1} = r_j + \xi_j + 1$.
2. **Slot-indicator and renewal-cycle block equivalence** (`bernoulliBoolMeasure`,
   `bernoulliSlotMeasure`, `bernoulliCycleMeasure`, `flattenSlots`, `interarrivalsToSlots`): proves
   that concatenating i.i.d. renewal cycles consisting of $m$ independent
   $\mathrm{Bernoulli}(\lambda)$ slots followed by a $\mathrm{Geometric}(\lambda)$ triggering tail
   pushes forward to the slot-level $\mathrm{Bernoulli}(\lambda)$ product measure, and matches
   `interarrivalsToSlots` at $m = 0$.
3. **Long-term average expected cost and online-policy prefix integration**
   (`bernoulliExpectedTotalCost`, `bernoulliExpectedAvgCostN`, `HasBernoulliLongTermAvgCost`,
   `integral_prefix_succ_bernoulliArrivalMeasure`): formalizes the Bernoulli objective (Eq. (4))
   with `Integrable` guards and proves prefix-marginal factorization for online policies.

## Main declarations

* `Papers.arxiv_2204_14123.rateUnitInterval`,
  `Papers.arxiv_2204_14123.bernoulliBoolMeasure`,
  `Papers.arxiv_2204_14123.bernoulliSlotMeasure`
* `Papers.arxiv_2204_14123.geometricInterarrivalStream`,
  `Papers.arxiv_2204_14123.bernoulliArrivalMeasure`
* `Papers.arxiv_2204_14123.bernoulliCycleMeasure`,
  `Papers.arxiv_2204_14123.flattenSlots`,
  `Papers.arxiv_2204_14123.map_flattenSlots_bernoulliCycleMeasure`,
  `Papers.arxiv_2204_14123.interarrivalsToSlots`,
  `Papers.arxiv_2204_14123.map_interarrivalsToSlots_bernoulliArrivalMeasure`
* `Papers.arxiv_2204_14123.bernoulliExpectedTotalCost`,
  `Papers.arxiv_2204_14123.bernoulliExpectedAvgCostN`,
  `Papers.arxiv_2204_14123.HasBernoulliLongTermAvgCost`

## Source correspondence

* Section III (`sec:model`), Eqs. (4)–(5): `bernoulliExpectedTotalCost`,
  `bernoulliExpectedAvgCostN`, `HasBernoulliLongTermAvgCost`.
* Section V (`sec:monotone_optimal_policies`), Eq. (8): `rateUnitInterval`,
  `geometricInterarrivalStream`, `bernoulliArrivalMeasure`,
  `integral_prefix_succ_bernoulliArrivalMeasure`.
* Section VI (`sec:threshold_optimality`) and Appendix D (`appendix:theorem_2`):
  `bernoulliBoolMeasure`, `bernoulliSlotMeasure`, `bernoulliCycleMeasure`, `flattenSlots`,
  `map_flattenSlots_bernoulliCycleMeasure`, `interarrivalsToSlots`,
  `map_interarrivalsToSlots_bernoulliArrivalMeasure`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_14123

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

/-! ### Unit-Interval Parameterization and Product Measures -/

/-- Bundles a real arrival rate `lam ∈ (0, 1)` into `unitInterval`. -/
noncomputable def rateUnitInterval (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : unitInterval :=
  ⟨lam, h0, h1⟩

@[simp]
theorem coe_rateUnitInterval (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (rateUnitInterval lam h0 h1 : ℝ) = lam := by
  simp [rateUnitInterval]

theorem rateUnitInterval_ne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    rateUnitInterval lam h0.le h1 ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp at this
  linarith

theorem rateUnitInterval_ne_one {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    rateUnitInterval lam h0 h1.le ≠ 1 := by
  intro h
  have := congrArg Subtype.val h
  simp at this
  linarith

/-- Single-slot `Bernoulli(lam)` measure on `Bool`, giving mass `lam` to `true` and `1 - lam`
to `false`. -/
noncomputable def bernoulliBoolMeasure (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (rateUnitInterval lam h0 h1)

theorem bernoulliBoolMeasure_def (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    bernoulliBoolMeasure lam h0 h1 =
      ProbabilityTheory.bernoulliMeasure true false (rateUnitInterval lam h0 h1) := by rfl

noncomputable instance instIsProbabilityMeasureBernoulliBoolMeasure
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure lam h0 h1) :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.bernoulliMeasure _ _ _))

/-- Slot-level i.i.d. `Bernoulli(lam)` product measure on `ℕ → Bool`, where index `t` corresponds
to time-slot `t + 1`. -/
noncomputable def bernoulliSlotMeasure (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure lam h0 h1)

theorem bernoulliSlotMeasure_def (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    bernoulliSlotMeasure lam h0 h1 =
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure lam h0 h1) := by rfl

noncomputable instance instIsProbabilityMeasureBernoulliSlotMeasure
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsProbabilityMeasure (bernoulliSlotMeasure lam h0 h1) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- Real single-coordinate probability mass under `bernoulliBoolMeasure`. -/
noncomputable def bernoulliBitProb (lam : ℝ) (b : Bool) : ℝ :=
  if b then lam else 1 - lam

@[simp]
theorem bernoulliBitProb_true (lam : ℝ) : bernoulliBitProb lam true = lam := by
  simp [bernoulliBitProb]

@[simp]
theorem bernoulliBitProb_false (lam : ℝ) : bernoulliBitProb lam false = 1 - lam := by
  simp [bernoulliBitProb]

theorem bernoulliBoolMeasure_singleton (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (b : Bool) :
    bernoulliBoolMeasure lam h0 h1 {b} = ENNReal.ofReal (bernoulliBitProb lam b) := by
  unfold bernoulliBoolMeasure
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton _)
      (by decide) rfl, bernoulliBitProb_false, ← ENNReal.ofReal_coe_nnreal]
    simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton _)
      rfl (by decide), bernoulliBitProb_true, ← ENNReal.ofReal_coe_nnreal]
    simp [unitInterval.coe_toNNReal]

/-! ### Geometric Inter-Arrival Request Streams -/

/-- Arrival-time sequence `r : ℕ → ℕ` induced by inter-arrival failure counts `ξ : ℕ → ℕ`,
with `r 0 = 0` and `r (j + 1) = r j + ξ j + 1`. -/
def interarrivalTime (ξ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => interarrivalTime ξ j + ξ j + 1

@[simp]
theorem interarrivalTime_zero (ξ : ℕ → ℕ) : interarrivalTime ξ 0 = 0 := by
  simp [interarrivalTime]

@[simp]
theorem interarrivalTime_succ (ξ : ℕ → ℕ) (j : ℕ) :
    interarrivalTime ξ (j + 1) = interarrivalTime ξ j + ξ j + 1 := by
  simp [interarrivalTime]

theorem interarrivalTime_eq_sum (ξ : ℕ → ℕ) (j : ℕ) :
    interarrivalTime ξ j = ∑ i ∈ Finset.range j, (ξ i + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [interarrivalTime_succ, ih, Finset.sum_range_succ]
    ring

theorem interarrivalTime_strictMono (ξ : ℕ → ℕ) : StrictMono (interarrivalTime ξ) :=
  strictMono_nat_of_lt_succ (fun j ↦ by simp [interarrivalTime_succ])

/-- The canonical `RequestStream` generated by inter-arrival failure counts `ξ : ℕ → ℕ`. -/
def geometricInterarrivalStream (ξ : ℕ → ℕ) : RequestStream where
  r := interarrivalTime ξ
  r_zero := interarrivalTime_zero ξ
  strictMono := interarrivalTime_strictMono ξ

@[simp]
theorem geometricInterarrivalStream_r (ξ : ℕ → ℕ) (j : ℕ) :
    (geometricInterarrivalStream ξ).r j = interarrivalTime ξ j := by
  simp [geometricInterarrivalStream]

theorem interarrivalTime_congr {ξ₁ ξ₂ : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, ξ₁ i = ξ₂ i) :
    interarrivalTime ξ₁ n = interarrivalTime ξ₂ n := by
  rw [interarrivalTime_eq_sum, interarrivalTime_eq_sum]
  exact Finset.sum_congr rfl (fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)])

theorem interarrivalTime_le_congr {ξ₁ ξ₂ : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, ξ₁ i = ξ₂ i)
    {j : ℕ} (hj : j ≤ n) :
    interarrivalTime ξ₁ j = interarrivalTime ξ₂ j :=
  interarrivalTime_congr (fun i hi ↦ h i (hi.trans_le hj))

/-- If two inter-arrival sequences agree on indices `< n`, then their induced request streams have
identical arrival indicators at all slots `s ≤ interarrivalTime ξ₁ n`. -/
theorem isArrivalTime_geometricInterarrivalStream_congr {ξ₁ ξ₂ : ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n, ξ₁ i = ξ₂ i) {s : ℕ} (hs : s ≤ interarrivalTime ξ₁ n) :
    (geometricInterarrivalStream ξ₁).isArrivalTime s =
      (geometricInterarrivalStream ξ₂).isArrivalTime s := by
  apply Bool.eq_iff_iff.2
  simp only [RequestStream.isArrivalTime_eq_true_iff, geometricInterarrivalStream_r]
  constructor
  · rintro ⟨j, hj1, hjs⟩
    have hjle : j ≤ n := by
      by_contra hgt
      have hlt : n < j := Nat.lt_of_not_ge hgt
      have : interarrivalTime ξ₁ n < interarrivalTime ξ₁ j :=
        (interarrivalTime_strictMono ξ₁) hlt
      omega
    exact ⟨j, hj1, (interarrivalTime_le_congr h hjle).symm.trans hjs⟩
  · rintro ⟨j, hj1, hjs⟩
    have hnr : interarrivalTime ξ₁ n = interarrivalTime ξ₂ n := interarrivalTime_congr h
    have hjle : j ≤ n := by
      by_contra hgt
      have hlt : n < j := Nat.lt_of_not_ge hgt
      have : interarrivalTime ξ₂ n < interarrivalTime ξ₂ j :=
        (interarrivalTime_strictMono ξ₂) hlt
      omega
    exact ⟨j, hj1, (interarrivalTime_le_congr h hjle).trans hjs⟩

/-- Online policy decisions at the `n`-th request (`n ≥ 1`, i.e., `r n`) depend only on the prefix
`ξ 0, ..., ξ (n - 1)`. -/
theorem isOnlinePolicy_geometric_congr {π : Policy} (hπ : IsOnlinePolicy π)
    {ξ₁ ξ₂ : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, ξ₁ i = ξ₂ i) {s : ℕ}
    (hs : s ≤ interarrivalTime ξ₁ n) :
    π (geometricInterarrivalStream ξ₁) s = π (geometricInterarrivalStream ξ₂) s :=
  hπ.congr (fun _ ht ↦ isArrivalTime_geometricInterarrivalStream_congr h (ht.trans hs))

/-- Product probability measure on `ℕ → ℕ` of i.i.d. `Geometric(lam)` failure counts `ξ_j`. -/
noncomputable def bernoulliArrivalMeasure (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0 h1))

theorem bernoulliArrivalMeasure_def (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    bernoulliArrivalMeasure lam h0 h1 =
      Measure.infinitePi
        (fun _ : ℕ ↦ ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0 h1)) := by rfl

noncomputable instance instIsProbabilityMeasureBernoulliArrivalMeasure
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsProbabilityMeasure (bernoulliArrivalMeasure lam h0 h1) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-! ### Long-Term Average Expected Cost under Bernoulli Arrivals -/

/-- Expected total cost over `N` requests under policy `π` and `Bernoulli(lam)` arrivals. -/
noncomputable def bernoulliExpectedTotalCost (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) : ℝ :=
  ∫ ξ, totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) N
    ∂(bernoulliArrivalMeasure lam h0 h1)

theorem bernoulliExpectedTotalCost_def (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) :
    bernoulliExpectedTotalCost lam h0 h1 f p π N =
      ∫ ξ, totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) N
        ∂(bernoulliArrivalMeasure lam h0 h1) := by rfl

/-- Expected average cost per request over `N` requests under `Bernoulli(lam)` arrivals. -/
noncomputable def bernoulliExpectedAvgCostN (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) : ℝ :=
  bernoulliExpectedTotalCost lam h0 h1 f p π N / (N : ℝ)

theorem bernoulliExpectedAvgCostN_def (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) :
    bernoulliExpectedAvgCostN lam h0 h1 f p π N =
      bernoulliExpectedTotalCost lam h0 h1 f p π N / (N : ℝ) := by rfl

/-- Predicate stating that the long-term average expected cost $\bar{C}^\pi$ under
`Bernoulli(lam)` arrivals equals `c` (and finite-horizon expectations are integrable). -/
def HasBernoulliLongTermAvgCost (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f : ℕ → ℝ) (p : ℝ) (π : Policy) (c : ℝ) : Prop :=
  (∀ N, Integrable
    (fun ξ ↦ totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) N)
    (bernoulliArrivalMeasure lam h0 h1)) ∧
    Filter.Tendsto (fun N ↦ bernoulliExpectedAvgCostN lam h0 h1 f p π N) Filter.atTop (nhds c)

theorem hasBernoulliLongTermAvgCost_iff (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f : ℕ → ℝ) (p : ℝ) (π : Policy) (c : ℝ) :
    HasBernoulliLongTermAvgCost lam h0 h1 f p π c ↔
      (∀ N, Integrable
        (fun ξ ↦ totalCost f p (π (geometricInterarrivalStream ξ))
          (geometricInterarrivalStream ξ) N)
        (bernoulliArrivalMeasure lam h0 h1)) ∧
      Filter.Tendsto (fun N ↦ bernoulliExpectedAvgCostN lam h0 h1 f p π N)
        Filter.atTop (nhds c) :=
  Iff.rfl

/-- Every online policy induces a measurable `N`-request cost function under
`bernoulliArrivalMeasure`. -/
theorem measurable_totalCost_of_isOnlinePolicy {f : ℕ → ℝ} {p : ℝ} {π : Policy}
    (hπ : IsOnlinePolicy π) (N : ℕ) :
    Measurable (fun ξ : ℕ → ℕ ↦
      totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) N) := by
  let restrictN : (ℕ → ℕ) → (Fin N → ℕ) := fun ξ i ↦ ξ i.1
  let evalN : (Fin N → ℕ) → ℝ := fun u ↦
    let ξu : ℕ → ℕ := fun i ↦ if h : i < N then u ⟨i, h⟩ else 0
    totalCost f p (π (geometricInterarrivalStream ξu)) (geometricInterarrivalStream ξu) N
  have hmeas_r : Measurable restrictN := measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1)
  have hmeas_e : Measurable evalN := Measurable.of_discrete
  have heq : (fun ξ : ℕ → ℕ ↦
      totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) N) =
      evalN ∘ restrictN := by
    funext ξ
    dsimp only [Function.comp_apply, evalN, restrictN]
    have hcongr : ∀ i < N, ξ i = (fun i ↦ if i < N then ξ i else 0) i := by
      intro i hi
      simp [hi]
    exact totalCost_congr
      (fun j hj ↦ interarrivalTime_le_congr hcongr hj)
      (fun _ ht ↦ isOnlinePolicy_geometric_congr hπ hcongr ht)
  rw [heq]
  exact hmeas_e.comp hmeas_r

/-- Every online capped reactive policy has integrable `N`-request total cost under
`bernoulliArrivalMeasure` (whenever `0 ≤ f`, `f 0 = 0`, and `0 ≤ p`). -/
theorem integrable_totalCost_of_isOnline_isCappedReactive
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ d, 0 ≤ f d) {p : ℝ} (hp : 0 ≤ p)
    {π : Policy} (hπ_on : IsOnlinePolicy π) (hπ_cap : IsCappedReactivePolicy f p π)
    (N : ℕ) :
    Integrable
      (fun ξ ↦ totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) N)
      (bernoulliArrivalMeasure lam h0 h1) := by
  refine Integrable.of_bound
    (measurable_totalCost_of_isOnlinePolicy hπ_on N).aestronglyMeasurable ((N : ℝ) * p) ?_
  filter_upwards with ξ
  have hnn := totalCost_nonneg hf_nn hp (π (geometricInterarrivalStream ξ))
    (geometricInterarrivalStream ξ) N
  have hle := totalCost_le_mul_p_of_isCappedReactiveSchedule hf0 p
    (hπ_cap.schedule (geometricInterarrivalStream ξ)) N
  rw [Real.norm_of_nonneg hnn]
  exact hle

/-- Pointwise sample-path dominance implies expected average-cost dominance under
`bernoulliArrivalMeasure`. -/
theorem bernoulliExpectedAvgCostN_le_of_pointwise
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {f : ℕ → ℝ} {p : ℝ} {π' π : Policy} (N : ℕ)
    (hi' : Integrable
      (fun ξ ↦ totalCost f p (π' (geometricInterarrivalStream ξ))
        (geometricInterarrivalStream ξ) N)
      (bernoulliArrivalMeasure lam h0 h1))
    (hi : Integrable
      (fun ξ ↦ totalCost f p (π (geometricInterarrivalStream ξ))
        (geometricInterarrivalStream ξ) N)
      (bernoulliArrivalMeasure lam h0 h1))
    (h : ∀ req, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) :
    bernoulliExpectedAvgCostN lam h0 h1 f p π' N ≤
      bernoulliExpectedAvgCostN lam h0 h1 f p π N := by
  unfold bernoulliExpectedAvgCostN bernoulliExpectedTotalCost
  exact div_le_div_of_nonneg_right
    (integral_mono hi' hi (fun ξ ↦ h (geometricInterarrivalStream ξ))) (Nat.cast_nonneg N)

theorem hasBernoulliLongTermAvgCost_le_of_pointwise
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {f : ℕ → ℝ} {p : ℝ} {π' π : Policy} {c' c : ℝ}
    (hc' : HasBernoulliLongTermAvgCost lam h0 h1 f p π' c')
    (hc : HasBernoulliLongTermAvgCost lam h0 h1 f p π c)
    (h : ∀ req N, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) :
    c' ≤ c :=
  le_of_tendsto_of_tendsto hc'.2 hc.2
    (Filter.Eventually.of_forall (fun N ↦
      bernoulliExpectedAvgCostN_le_of_pointwise lam h0 h1 N (hc'.1 N) (hc.1 N)
        (fun req ↦ h req N)))

/-! ### Prefix-Plus-Step Integration on `bernoulliArrivalMeasure` -/

/-- Disintegrates an integral depending on the prefix `(ξ 0, ..., ξ (n - 1))` and the `n`-th
inter-arrival count `ξ n` into a prefix integral of a geometric `tsum`. -/
theorem integral_prefix_succ_bernoulliArrivalMeasure
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (n : ℕ)
    (F : (Fin n → ℕ) → ℕ → ℝ) (hF_bdd : ∃ C : ℝ, ∀ u k, |F u k| ≤ C) :
    ∫ ξ, F (fun i : Fin n ↦ ξ i.1) (ξ n) ∂(bernoulliArrivalMeasure lam h0.le h1) =
      ∫ ξ, (∑' k : ℕ, (1 - lam) ^ k * lam * F (fun i : Fin n ↦ ξ i.1) k)
        ∂(bernoulliArrivalMeasure lam h0.le h1) := by
  let P := bernoulliArrivalMeasure lam h0.le h1
  let μg := ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0.le h1)
  let π₁ : (ℕ → ℕ) → (Fin n → ℕ) := fun ξ i ↦ ξ i.1
  let π₂ : (ℕ → ℕ) → ℕ := fun ξ ↦ ξ n
  have hmeas₁ : Measurable π₁ := measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1)
  have hmeas₂ : Measurable π₂ := measurable_pi_apply n
  have hmap₁ : P.map π₁ = Measure.pi (fun _ : Fin n ↦ μg) := by
    have hinj : Function.Injective (fun i : Fin n ↦ i.1) := Fin.val_injective
    have hinf := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μg) hinj
    rw [Measure.infinitePi_eq_pi (μ := fun _ : Fin n ↦ μg)] at hinf
    exact hinf
  have hmap₂ : P.map π₂ = μg := by
    simp only [P, π₂, μg, bernoulliArrivalMeasure]
    exact Measure.infinitePi_map_eval _ n
  have hindep_all : iIndepFun (fun i (ξ : ℕ → ℕ) ↦ ξ i) P :=
    iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) (fun _ ↦ measurable_id)
  have hindep : IndepFun π₁ π₂ P := by
    have hind := hindep_all.indepFun_finset (S := (Finset.univ : Finset (Fin n)).image Fin.val)
      (T := {n}) (by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at ha hb
        rcases ha with ⟨i, rfl⟩
        subst hb
        exact i.2.ne) (fun i ↦ measurable_pi_apply i)
    have hcomp₁ : (fun ξ : ℕ → ℕ ↦ π₁ ξ) =
        (fun f : ↥((Finset.univ : Finset (Fin n)).image Fin.val) → ℕ ↦
          fun i : Fin n ↦ f ⟨i.1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘
        (fun ξ (i : ↥((Finset.univ : Finset (Fin n)).image Fin.val)) ↦ ξ i.1) := by
      funext ξ i
      rfl
    have hcomp₂ : (fun ξ : ℕ → ℕ ↦ π₂ ξ) =
        (fun f : ↥({n} : Finset ℕ) → ℕ ↦ f ⟨n, Finset.mem_singleton_self n⟩) ∘
        (fun ξ (i : ↥({n} : Finset ℕ)) ↦ ξ i.1) := by
      funext ξ
      rfl
    change (fun ξ ↦ π₁ ξ) ⟂ᵢ[P] (fun ξ ↦ π₂ ξ)
    rw [hcomp₁, hcomp₂]
    exact hind.comp Measurable.of_discrete Measurable.of_discrete
  have hprod : P.map (fun ξ ↦ (π₁ ξ, π₂ ξ)) = (P.map π₁).prod (P.map π₂) :=
    hindep.map_prod_eq_prod_map_map hmeas₁.aemeasurable hmeas₂.aemeasurable
  rw [hmap₁, hmap₂] at hprod
  have hF_meas : Measurable (Function.uncurry F) := Measurable.of_discrete
  obtain ⟨C, hC⟩ := hF_bdd
  have hF_int_prod : Integrable (Function.uncurry F)
      ((Measure.pi (fun _ : Fin n ↦ μg)).prod μg) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable C ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hC x.1 x.2
  have hLHS :
      ∫ ξ, F (π₁ ξ) (π₂ ξ) ∂P =
        ∫ x, Function.uncurry F x ∂((Measure.pi (fun _ : Fin n ↦ μg)).prod μg) := by
    rw [← hprod, integral_map (hmeas₁.prodMk hmeas₂).aemeasurable hF_meas.aestronglyMeasurable]
    rfl
  have hinner (u : Fin n → ℕ) :
      ∫ k, F u k ∂μg = ∑' k : ℕ, (1 - lam) ^ k * lam * F u k := by
    rw [ProbabilityTheory.integral_geometricMeasure (rateUnitInterval_ne_zero h0 h1)]
    rfl
  have hRHS :
      ∫ ξ, (∑' k : ℕ, (1 - lam) ^ k * lam * F (π₁ ξ) k) ∂P =
        ∫ u, (∫ k, F u k ∂μg) ∂(Measure.pi (fun _ : Fin n ↦ μg)) := by
    simp_rw [← hinner]
    rw [← hmap₁, integral_map hmeas₁.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hLHS, hRHS]
  exact integral_prod _ hF_int_prod

/-! ### Cycle-Block Concatenation and Slot-Level Equivalence -/

/-- A renewal cycle block of `m` fixed slots followed by `g` empty slots and one arrival slot. -/
def cycleBlock {m : ℕ} (b : Fin m → Bool) (g : ℕ) : List Bool :=
  List.ofFn b ++ List.replicate g false ++ [true]

@[simp]
theorem cycleBlock_length {m : ℕ} (b : Fin m → Bool) (g : ℕ) :
    (cycleBlock b g).length = m + g + 1 := by
  simp [cycleBlock, Nat.add_assoc]

theorem cycleBlock_length_pos {m : ℕ} (b : Fin m → Bool) (g : ℕ) :
    0 < (cycleBlock b g).length := by
  simp [cycleBlock]

/-- Indexes into the infinite concatenation of renewal cycle blocks `ω : ℕ → (Fin m → Bool) × ℕ`. -/
def flattenSlotsAux (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ) : ℕ → ℕ → Bool
  | k, t =>
    if h : t < (cycleBlock (ω k).1 (ω k).2).length then
      (cycleBlock (ω k).1 (ω k).2)[t]
    else
      flattenSlotsAux m ω (k + 1) (t - (cycleBlock (ω k).1 (ω k).2).length)
termination_by _ t => t
decreasing_by
  have hpos := cycleBlock_length_pos (ω k).1 (ω k).2
  omega

theorem flattenSlotsAux_eq (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ) (k t : ℕ) :
    flattenSlotsAux m ω k t =
      if h : t < (cycleBlock (ω k).1 (ω k).2).length then
        (cycleBlock (ω k).1 (ω k).2)[t]
      else
        flattenSlotsAux m ω (k + 1) (t - (cycleBlock (ω k).1 (ω k).2).length) := by
  rw [flattenSlotsAux]

/-- Infinite slot-arrival Boolean stream obtained by concatenating renewal cycle blocks. -/
def flattenSlots (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ) (t : ℕ) : Bool :=
  flattenSlotsAux m ω 0 t

/-- Single-cycle product measure on `(Fin m → Bool) × ℕ`. -/
noncomputable def singleCycleMeasure (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (m : ℕ) :
    Measure ((Fin m → Bool) × ℕ) :=
  (Measure.pi (fun _ : Fin m ↦ bernoulliBoolMeasure lam h0 h1)).prod
    (ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0 h1))

theorem singleCycleMeasure_def (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (m : ℕ) :
    singleCycleMeasure lam h0 h1 m =
      (Measure.pi (fun _ : Fin m ↦ bernoulliBoolMeasure lam h0 h1)).prod
        (ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0 h1)) := by rfl

noncomputable instance instIsProbabilityMeasureSingleCycleMeasure
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (m : ℕ) :
    IsProbabilityMeasure (singleCycleMeasure lam h0 h1 m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.prod _ _))

/-- Infinite product probability measure of i.i.d. renewal cycle blocks. -/
noncomputable def bernoulliCycleMeasure (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (m : ℕ) :
    Measure (ℕ → (Fin m → Bool) × ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ singleCycleMeasure lam h0 h1 m)

theorem bernoulliCycleMeasure_def (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (m : ℕ) :
    bernoulliCycleMeasure lam h0 h1 m =
      Measure.infinitePi (fun _ : ℕ ↦ singleCycleMeasure lam h0 h1 m) := by rfl

noncomputable instance instIsProbabilityMeasureBernoulliCycleMeasure
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (m : ℕ) :
    IsProbabilityMeasure (bernoulliCycleMeasure lam h0 h1 m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

theorem flattenSlotsAux_congr (m k : ℕ) {ω₁ ω₂ : ℕ → (Fin m → Bool) × ℕ} {t : ℕ}
    (h : ∀ j ≤ t, ω₁ (k + j) = ω₂ (k + j)) :
    flattenSlotsAux m ω₁ k t = flattenSlotsAux m ω₂ k t := by
  induction t using Nat.strong_induction_on generalizing k with
  | ind t ih =>
    have h0 : ω₁ k = ω₂ k := by simpa using h 0 (Nat.zero_le t)
    conv_lhs => rw [flattenSlotsAux_eq]
    conv_rhs => rw [flattenSlotsAux_eq]
    rw [h0]
    split_ifs with hlt
    · rfl
    · have hlen_pos : 0 < (cycleBlock (ω₂ k).1 (ω₂ k).2).length :=
        cycleBlock_length_pos _ _
      have ht_lt : t - (cycleBlock (ω₂ k).1 (ω₂ k).2).length < t := by omega
      apply ih _ ht_lt (k + 1)
      intro j hj
      have hj' : 1 + j ≤ t := by omega
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (1 + j) hj'

theorem measurable_flattenSlotsAux (m k t : ℕ) :
    Measurable (fun ω : ℕ → (Fin m → Bool) × ℕ ↦ flattenSlotsAux m ω k t) := by
  let restrictK : (ℕ → (Fin m → Bool) × ℕ) → (Fin (t + 1) → (Fin m → Bool) × ℕ) :=
    fun ω j ↦ ω (k + j.1)
  let evalK : (Fin (t + 1) → (Fin m → Bool) × ℕ) → Bool := fun u ↦
    flattenSlotsAux m
      (fun n ↦ if h : k ≤ n ∧ n - k < t + 1 then u ⟨n - k, h.2⟩ else (fun _ ↦ false, 0)) k t
  have hmeas_r : Measurable restrictK :=
    measurable_pi_iff.2 (fun j ↦ measurable_pi_apply (k + j.1))
  have hmeas_e : Measurable evalK := Measurable.of_discrete
  have heq : (fun ω : ℕ → (Fin m → Bool) × ℕ ↦ flattenSlotsAux m ω k t) = evalK ∘ restrictK := by
    funext ω
    dsimp only [Function.comp_apply, evalK, restrictK]
    apply flattenSlotsAux_congr
    intro j hj
    have hk : k ≤ k + j ∧ (k + j) - k < t + 1 := ⟨Nat.le_add_right k j, by omega⟩
    simp only [hk]
    congr 1
    omega
  rw [heq]
  exact hmeas_e.comp hmeas_r

theorem measurable_flattenSlots (m : ℕ) :
    Measurable (flattenSlots m) :=
  measurable_pi_iff.2 (fun t ↦ measurable_flattenSlotsAux m 0 t)

theorem flattenSlots_head_lt {m : ℕ} (ω : ℕ → (Fin m → Bool) × ℕ) {t : ℕ}
    (ht : t < (cycleBlock (ω 0).1 (ω 0).2).length) :
    flattenSlots m ω t = (cycleBlock (ω 0).1 (ω 0).2)[t] := by
  rw [flattenSlots, flattenSlotsAux_eq]
  simp only [ht, ↓reduceDIte]

theorem flattenSlots_tail_add {m : ℕ} (ω : ℕ → (Fin m → Bool) × ℕ) (t : ℕ) :
    flattenSlots m ω ((cycleBlock (ω 0).1 (ω 0).2).length + t) =
      flattenSlots m (fun n ↦ ω (n + 1)) t := by
  have hstep : ∀ k t, flattenSlotsAux m ω (k + 1) t =
      flattenSlotsAux m (fun n ↦ ω (n + 1)) k t := by
    intro k t
    induction t using Nat.strong_induction_on generalizing k with
    | ind t ih =>
      conv_lhs => rw [flattenSlotsAux_eq]
      conv_rhs => rw [flattenSlotsAux_eq]
      split_ifs with hlt
      · rfl
      · have hpos := cycleBlock_length_pos (ω (k + 1)).1 (ω (k + 1)).2
        exact ih _ (by omega) (k + 1)
  rw [flattenSlots, flattenSlots, flattenSlotsAux_eq]
  have hnot : ¬ ((cycleBlock (ω 0).1 (ω 0).2).length + t < (cycleBlock (ω 0).1 (ω 0).2).length) :=
    by omega
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  exact hstep 0 t

theorem flattenSlots_eq_prefix_of_hit {m M : ℕ} (ω : ℕ → (Fin m → Bool) × ℕ) (v : Fin M → Bool)
    {j₀ : Fin M} (hmj₀ : m ≤ j₀.1) (hvj₀ : v j₀ = true)
    (hmin : ∀ t : Fin M, m ≤ t.1 → t.1 < j₀.1 → v t = false) :
    (∀ i : Fin M, flattenSlots m ω i.1 = v i) ↔
      (∀ i : Fin m, (ω 0).1 i = v ⟨i.1, by omega⟩) ∧
      (ω 0).2 = j₀.1 - m ∧
      (∀ k : Fin (M - (j₀.1 + 1)),
        flattenSlots m (fun n ↦ ω (n + 1)) k.1 = v ⟨j₀.1 + 1 + k.1, by omega⟩) := by
  constructor
  · intro hall
    have hm_eq : ∀ i : Fin m, (ω 0).1 i = v ⟨i.1, by omega⟩ := by
      intro i
      have hi_lt : i.1 < (cycleBlock (ω 0).1 (ω 0).2).length := by
        simp [cycleBlock_length]; omega
      have hf := flattenSlots_head_lt ω hi_lt
      have hiM : i.1 < M := by omega
      have h1 := hall ⟨i.1, hiM⟩
      rw [hf] at h1
      have hget : (cycleBlock (ω 0).1 (ω 0).2)[i.1] = (ω 0).1 i := by
        simp [cycleBlock, List.getElem_append_left, i.2]
      simpa [hget] using h1
    have hg_eq : (ω 0).2 = j₀.1 - m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let t := m + (ω 0).2
        have htm : m ≤ t := Nat.le_add_right _ _
        have htj : t < j₀.1 := by omega
        have htM : t < M := htj.trans j₀.2
        have hvfalse := hmin ⟨t, htM⟩ htm htj
        have ht_lt : t < (cycleBlock (ω 0).1 (ω 0).2).length := by
          simp [cycleBlock_length]; omega
        have hf := flattenSlots_head_lt ω ht_lt
        have hget : (cycleBlock (ω 0).1 (ω 0).2)[t] = true := by
          simp [cycleBlock, t, List.getElem_append_right]
        have h1 := hall ⟨t, htM⟩
        rw [hf, hget, hvfalse] at h1
        cases h1
      · have hj_lt : j₀.1 < (cycleBlock (ω 0).1 (ω 0).2).length := by
          simp [cycleBlock_length]; omega
        have hf := flattenSlots_head_lt ω hj_lt
        have hget : (cycleBlock (ω 0).1 (ω 0).2)[j₀.1] = false := by
          have hj2 : j₀.1 - m < (ω 0).2 := by omega
          simp [cycleBlock, List.getElem_append_left, List.getElem_append_right, hmj₀, hj2]
        have h1 := hall j₀
        rw [hf, hget, hvj₀] at h1
        cases h1
    refine ⟨hm_eq, hg_eq, fun k ↦ ?_⟩
    have h1 := hall ⟨j₀.1 + 1 + k.1, by omega⟩
    have hk_eq : (cycleBlock (ω 0).1 (ω 0).2).length + k.1 = j₀.1 + 1 + k.1 := by
      simp [cycleBlock_length, hg_eq]
      omega
    rw [← flattenSlots_tail_add ω k.1, hk_eq]
    exact h1
  · rintro ⟨hm_eq, hg_eq, htail⟩ i
    have hlen : (cycleBlock (ω 0).1 (ω 0).2).length = j₀.1 + 1 := by
      simp [cycleBlock_length, hg_eq]
      omega
    by_cases him : i.1 < m
    · have hi_lt : i.1 < (cycleBlock (ω 0).1 (ω 0).2).length := by omega
      rw [flattenSlots_head_lt ω hi_lt]
      have hget : (cycleBlock (ω 0).1 (ω 0).2)[i.1] = (ω 0).1 ⟨i.1, him⟩ := by
        simp [cycleBlock, List.getElem_append_left, him]
      rw [hget, hm_eq ⟨i.1, him⟩]
    · by_cases hij : i.1 < j₀.1
      · have hi_lt : i.1 < (cycleBlock (ω 0).1 (ω 0).2).length := by omega
        rw [flattenSlots_head_lt ω hi_lt]
        have him' : m ≤ i.1 := Nat.le_of_not_lt him
        have hget : (cycleBlock (ω 0).1 (ω 0).2)[i.1] = false := by
          have hid : i.1 - m < (ω 0).2 := by omega
          simp [cycleBlock, List.getElem_append_left, List.getElem_append_right, him', hid]
        rw [hget, ← hmin i him' hij]
      · by_cases hieq : i.1 = j₀.1
        · have hi_lt : i.1 < (cycleBlock (ω 0).1 (ω 0).2).length := by omega
          rw [flattenSlots_head_lt ω hi_lt]
          have hget : (cycleBlock (ω 0).1 (ω 0).2)[i.1] = true := by
            have him' : m ≤ i.1 := hmj₀.trans_eq hieq.symm
            have hidx : i.1 - m = (ω 0).2 := by omega
            simp [cycleBlock, List.getElem_append_right, him', hidx]
          rw [hget]
          have : i = j₀ := Fin.ext hieq
          rw [this, hvj₀]
        · have hgt : j₀.1 + 1 ≤ i.1 := by omega
          have hk : i.1 - (j₀.1 + 1) < M - (j₀.1 + 1) := by omega
          have hsum : (cycleBlock (ω 0).1 (ω 0).2).length + (i.1 - (j₀.1 + 1)) = i.1 := by omega
          have htail' := htail ⟨i.1 - (j₀.1 + 1), hk⟩
          rw [← flattenSlots_tail_add ω (i.1 - (j₀.1 + 1)), hsum] at htail'
          rw [htail']
          congr 1
          ext
          exact Nat.add_sub_of_le hgt

theorem flattenSlots_eq_prefix_of_no_hit {m M : ℕ} (ω : ℕ → (Fin m → Bool) × ℕ) (v : Fin M → Bool)
    (hno : ∀ j : Fin M, m ≤ j.1 → v j = false) :
    (∀ i : Fin M, flattenSlots m ω i.1 = v i) ↔
      (∀ i : Fin m, (hi : i.1 < M) → (ω 0).1 i = v ⟨i.1, hi⟩) ∧
      (m < M → M - m ≤ (ω 0).2) := by
  constructor
  · intro hall
    have hm_eq : ∀ i : Fin m, (hi : i.1 < M) → (ω 0).1 i = v ⟨i.1, hi⟩ := by
      intro i hi
      have hi_lt : i.1 < (cycleBlock (ω 0).1 (ω 0).2).length := by
        simp [cycleBlock_length]; omega
      have hf := flattenSlots_head_lt ω hi_lt
      have h1 := hall ⟨i.1, hi⟩
      rw [hf] at h1
      have hget : (cycleBlock (ω 0).1 (ω 0).2)[i.1] = (ω 0).1 i := by
        simp [cycleBlock, List.getElem_append_left, i.2]
      simpa [hget] using h1
    refine ⟨hm_eq, fun hmM ↦ ?_⟩
    by_contra hlt
    have hle : m + (ω 0).2 < M := by omega
    have ht_lt : m + (ω 0).2 < (cycleBlock (ω 0).1 (ω 0).2).length := by
      simp [cycleBlock_length]
    have hf := flattenSlots_head_lt ω ht_lt
    have hget : (cycleBlock (ω 0).1 (ω 0).2)[m + (ω 0).2] = true := by
      simp [cycleBlock, List.getElem_append_right]
    have h1 := hall ⟨m + (ω 0).2, hle⟩
    rw [hf, hget, hno ⟨m + (ω 0).2, hle⟩ (Nat.le_add_right m _)] at h1
    cases h1
  · rintro ⟨hm_eq, hg_ge⟩ i
    by_cases him : i.1 < m
    · have hi_lt : i.1 < (cycleBlock (ω 0).1 (ω 0).2).length := by
        simp [cycleBlock_length]; omega
      rw [flattenSlots_head_lt ω hi_lt]
      have hget : (cycleBlock (ω 0).1 (ω 0).2)[i.1] = (ω 0).1 ⟨i.1, him⟩ := by
        simp [cycleBlock, List.getElem_append_left, him]
      rw [hget, hm_eq ⟨i.1, him⟩ i.2]
    · have hmM : m < M := by omega
      have hg := hg_ge hmM
      have hi_lt : i.1 < (cycleBlock (ω 0).1 (ω 0).2).length := by
        simp [cycleBlock_length]; omega
      rw [flattenSlots_head_lt ω hi_lt]
      have him' : m ≤ i.1 := Nat.le_of_not_lt him
      have hget : (cycleBlock (ω 0).1 (ω 0).2)[i.1] = false := by
        have hid : i.1 - m < (ω 0).2 := by omega
        simp [cycleBlock, List.getElem_append_left, List.getElem_append_right, him', hid]
      rw [hget, hno i him']

theorem bernoulliCycleMeasure_head_tail_indep
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (m : ℕ) :
    (bernoulliCycleMeasure lam h0 h1 m).map (fun ω ↦ (ω 0, fun n ↦ ω (n + 1))) =
      (singleCycleMeasure lam h0 h1 m).prod (bernoulliCycleMeasure lam h0 h1 m) := by
  let μ := singleCycleMeasure lam h0 h1 m
  let P := bernoulliCycleMeasure lam h0 h1 m
  let Ω₀ := (Fin m → Bool) × ℕ
  have hall : iIndepFun (fun i (ω : ℕ → Ω₀) ↦ ω i) P :=
    iIndepFun_infinitePi (X := fun _ (x : Ω₀) ↦ x) (fun _ ↦ measurable_id)
  have hind_set :
      Indep (⨆ i ∈ ({0} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → Ω₀ ↦ ω i) inferInstance)
        (⨆ i ∈ Set.range Nat.succ, MeasurableSpace.comap (fun ω : ℕ → Ω₀ ↦ ω i) inferInstance)
        P :=
    indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hall.iIndep (by simp)
  have hind : IndepFun (fun ω : ℕ → Ω₀ ↦ ω 0) (fun ω : ℕ → Ω₀ ↦ fun n ↦ ω (n + 1)) P := by
    rw [IndepFun]
    refine indep_of_indep_of_le hind_set ?_ ?_
    · exact le_iSup₂ (f := fun i (_ : i ∈ ({0} : Set ℕ)) ↦
        MeasurableSpace.comap (fun ω : ℕ → Ω₀ ↦ ω i) inferInstance) 0 (Set.mem_singleton 0)
    · rw [MeasurableSpace.comap_process_pi (fun n (ω : ℕ → Ω₀) ↦ ω (n + 1))]
      exact iSup_le (fun n ↦
        le_iSup₂ (f := fun i (_ : i ∈ Set.range Nat.succ) ↦
          MeasurableSpace.comap (fun ω : ℕ → Ω₀ ↦ ω i) inferInstance) (n + 1) ⟨n, rfl⟩)
  have hmap₁ : P.map (fun ω ↦ ω 0) = μ := Measure.infinitePi_map_eval _ 0
  have hmap₂ : P.map (fun ω n ↦ ω (n + 1)) = P :=
    Measure.map_infinitePi_infinitePi_of_inj (f := Nat.succ) Nat.succ_injective
  have hmeas₂ : Measurable (fun ω : ℕ → Ω₀ ↦ fun n ↦ ω (n + 1)) :=
    measurable_pi_iff.2 (fun n ↦ measurable_pi_apply (n + 1))
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable hmeas₂.aemeasurable,
    hmap₁, hmap₂]

theorem bernoulliCycleMeasure_prefix_prob {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (m : ℕ) :
    ∀ (M : ℕ) (v : Fin M → Bool),
      bernoulliCycleMeasure lam h0.le h1 m {ω | ∀ i : Fin M, flattenSlots m ω i.1 = v i} =
        ∏ i : Fin M, bernoulliBoolMeasure lam h0.le h1 {v i} := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro v
    let P := bernoulliCycleMeasure lam h0.le h1 m
    let μ := singleCycleMeasure lam h0.le h1 m
    let μbit := bernoulliBoolMeasure lam h0.le h1
    let μm : Measure (Fin m → Bool) := Measure.pi (fun _ : Fin m ↦ μbit)
    let μg : Measure ℕ := ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0.le h1)
    by_cases hM0 : M = 0
    · subst hM0
      simp
    · by_cases hex : ∃ j : Fin M, m ≤ j.1 ∧ v j = true
      · classical
        have hex' : ∃ j, ∃ hj : j < M, m ≤ j ∧ v ⟨j, hj⟩ = true := by
          rcases hex with ⟨j, hm, hv⟩
          exact ⟨j.1, j.2, hm, hv⟩
        set j₀ := Nat.find hex'
        have hj₀_spec : ∃ hj : j₀ < M, m ≤ j₀ ∧ v ⟨j₀, hj⟩ = true := Nat.find_spec hex'
        obtain ⟨hj₀M, hmj₀, hvj₀⟩ := hj₀_spec
        have hj₀_min : ∀ t : Fin M, m ≤ t.1 → t.1 < j₀ → v t = false := by
          intro t hmt htj
          by_contra hv
          have hvt : v t = true := Bool.eq_true_of_not_eq_false hv
          exact Nat.find_min hex' htj ⟨t.2, hmt, hvt⟩
        let S₁ : Set (Fin m → Bool) := {b | ∀ i : Fin m, b i = v ⟨i.1, by omega⟩}
        let S₂ : Set ℕ := {j₀ - m}
        let vtail : Fin (M - (j₀ + 1)) → Bool := fun k ↦ v ⟨j₀ + 1 + k.1, by omega⟩
        let S₃ : Set (ℕ → (Fin m → Bool) × ℕ) :=
          {ω' | ∀ k : Fin (M - (j₀ + 1)), flattenSlots m ω' k.1 = vtail k}
        have hpre :
            {ω : ℕ → (Fin m → Bool) × ℕ | ∀ i : Fin M, flattenSlots m ω i.1 = v i} =
              (fun ω ↦ (ω 0, fun n ↦ ω (n + 1))) ⁻¹' ((S₁ ×ˢ S₂) ×ˢ S₃) := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff,
            S₁, S₂, S₃, vtail]
          rw [flattenSlots_eq_prefix_of_hit ω v (j₀ := ⟨j₀, hj₀M⟩) hmj₀ hvj₀ hj₀_min]
          simp [and_assoc]
        have hm₁ : MeasurableSet S₁ := MeasurableSet.of_discrete
        have hm₂ : MeasurableSet S₂ := MeasurableSet.singleton _
        have hm₃ : MeasurableSet S₃ := by
          have : S₃ = ⋂ k : Fin (M - (j₀ + 1)),
              {ω' | flattenSlots m ω' k.1 = vtail k} := by
            ext ω'; simp [S₃]
          rw [this]
          exact MeasurableSet.iInter (fun k ↦
            (measurable_flattenSlotsAux m 0 k.1) (MeasurableSet.singleton _))
        have hht := bernoulliCycleMeasure_head_tail_indep lam h0.le h1 m
        have hmeas_ht : Measurable (fun ω : ℕ → (Fin m → Bool) × ℕ ↦ (ω 0, fun n ↦ ω (n + 1))) :=
          (measurable_pi_apply 0).prodMk
            (measurable_pi_iff.2 (fun n ↦ measurable_pi_apply (n + 1)))
        rw [hpre, ← Measure.map_apply hmeas_ht ((hm₁.prod hm₂).prod hm₃), hht,
          Measure.prod_prod]
        change μ (S₁ ×ˢ S₂) * P S₃ = _
        have hμprod : μ (S₁ ×ˢ S₂) = μm S₁ * μg S₂ := Measure.prod_prod S₁ S₂
        rw [hμprod]
        have hS₁ : μm S₁ = ∏ i : Fin m, μbit {v ⟨i.1, by omega⟩} := by
          have hpi : S₁ = Set.univ.pi (fun i : Fin m ↦ {v ⟨i.1, by omega⟩}) := by
            ext b; simp [S₁]
          rw [hpi, Measure.pi_pi]
        have hS₂ : μg S₂ = ENNReal.ofReal ((1 - lam) ^ (j₀ - m) * lam) := by
          simpa [S₂, μg] using
            ProbabilityTheory.geometricMeasure_singleton (rateUnitInterval_ne_zero h0 h1) (j₀ - m)
        have hS₃ : P S₃ = ∏ k : Fin (M - (j₀ + 1)), μbit {vtail k} :=
          ih (M - (j₀ + 1)) (by omega) vtail
        rw [hS₁, hS₂, hS₃]
        have hmid :
            ENNReal.ofReal ((1 - lam) ^ (j₀ - m) * lam) =
              (∏ _i ∈ Finset.Ico m j₀, μbit {false}) * μbit {true} := by
          have hfalse : μbit {false} = ENNReal.ofReal (1 - lam) :=
            bernoulliBoolMeasure_singleton lam h0.le h1 false
          have htrue : μbit {true} = ENNReal.ofReal lam :=
            bernoulliBoolMeasure_singleton lam h0.le h1 true
          rw [hfalse, htrue, Finset.prod_const, Nat.card_Ico]
          rw [← ENNReal.ofReal_pow (sub_nonneg.mpr h1),
            ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr h1) _)]
        rw [hmid]
        have hsplit2 :
            (∏ _i ∈ Finset.Ico m j₀, μbit {false}) =
              ∏ i ∈ Finset.Ico m j₀, μbit {if h : i < M then v ⟨i, h⟩ else false} := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [Finset.mem_Ico] at hi
          have hiM : i < M := hi.2.trans hj₀M
          have hvfalse := hj₀_min ⟨i, hiM⟩ hi.1 hi.2
          simp [hiM, hvfalse]
        have hhead :
            (∏ i : Fin m, μbit {v ⟨i.1, by omega⟩}) =
              ∏ i ∈ Finset.range m, μbit {if h : i < M then v ⟨i, h⟩ else false} := by
          refine Finset.prod_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.2 i.2)
            (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun i _ ↦ ?_)
          · intro b hb; exact ⟨⟨b, Finset.mem_range.1 hb⟩, Finset.mem_univ _, rfl⟩
          · have hiM : i.1 < M := i.2.trans_le (hmj₀.trans hj₀M.le)
            simp [hiM]
        have htail_bij :
            (∏ k : Fin (M - (j₀ + 1)), μbit {vtail k}) =
              ∏ i ∈ Finset.Ico (j₀ + 1) M, μbit {if h : i < M then v ⟨i, h⟩ else false} := by
          refine Finset.prod_bij (fun k _ ↦ j₀ + 1 + k.1)
            (fun k _ ↦ Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_ (fun k _ ↦ ?_)
          · intro b hb
            rw [Finset.mem_Ico] at hb
            refine ⟨⟨b - (j₀ + 1), by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only
            omega
          · have hkM : j₀ + 1 + k.1 < M := by omega
            simp [vtail, hkM]
        have hprod_fin :
            (∏ i : Fin M, μbit {v i}) =
              (∏ i ∈ Finset.range m, μbit {if h : i < M then v ⟨i, h⟩ else false}) *
                ((∏ i ∈ Finset.Ico m j₀, μbit {if h : i < M then v ⟨i, h⟩ else false}) *
                  μbit {v ⟨j₀, hj₀M⟩} *
                  (∏ i ∈ Finset.Ico (j₀ + 1) M,
                    μbit {if h : i < M then v ⟨i, h⟩ else false})) := by
          rw [Finset.prod_fin_eq_prod_range]
          have hd1 : Disjoint (Finset.range j₀) (Finset.Ico j₀ M) := by
            rw [Finset.disjoint_left]
            intro i h1' h2'
            simp only [Finset.mem_range, Finset.mem_Ico] at h1' h2'
            omega
          have hd2 : Disjoint (Finset.range m) (Finset.Ico m j₀) := by
            rw [Finset.disjoint_left]
            intro i h1' h2'
            simp only [Finset.mem_range, Finset.mem_Ico] at h1' h2'
            omega
          have h1' : Finset.range M = Finset.range j₀ ∪ Finset.Ico j₀ M := by
            ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have h2' : Finset.range j₀ = Finset.range m ∪ Finset.Ico m j₀ := by
            ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have h3' : Finset.Ico j₀ M = insert j₀ (Finset.Ico (j₀ + 1) M) := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [h1', Finset.prod_union hd1, h2', Finset.prod_union hd2, h3',
            Finset.prod_insert (by simp)]
          have ha : ∏ i ∈ Finset.range m, (if h : i < M then μbit {v ⟨i, h⟩} else 1) =
              ∏ i ∈ Finset.range m, μbit {if h : i < M then v ⟨i, h⟩ else false} := by
            apply Finset.prod_congr rfl
            intro i hi
            have hiM : i < M := (Finset.mem_range.1 hi).trans_le (hmj₀.trans hj₀M.le)
            simp [hiM]
          have hb : ∏ i ∈ Finset.Ico m j₀, (if h : i < M then μbit {v ⟨i, h⟩} else 1) =
              ∏ i ∈ Finset.Ico m j₀, μbit {if h : i < M then v ⟨i, h⟩ else false} := by
            apply Finset.prod_congr rfl
            intro i hi
            have hiM : i < M := (Finset.mem_Ico.1 hi).2.trans hj₀M
            simp [hiM]
          have hc : ∏ i ∈ Finset.Ico (j₀ + 1) M, (if h : i < M then μbit {v ⟨i, h⟩} else 1) =
              ∏ i ∈ Finset.Ico (j₀ + 1) M, μbit {if h : i < M then v ⟨i, h⟩ else false} := by
            apply Finset.prod_congr rfl
            intro i hi
            simp [(Finset.mem_Ico.1 hi).2]
          rw [ha, hb, hc, dite_eq_left hj₀M]
          ring
        rw [hprod_fin, hhead, hsplit2, htail_bij, hvj₀]
        ring
      · push Not at hex
        have hno : ∀ j : Fin M, m ≤ j.1 → v j = false :=
          fun j hm ↦ Bool.eq_false_iff.2 (hex j hm)
        let S₁ : Set (Fin m → Bool) := {b | ∀ i : Fin m, (hi : i.1 < M) → b i = v ⟨i.1, hi⟩}
        let S₂ : Set ℕ := if m < M then {g | M - m ≤ g} else Set.univ
        have hpre :
            {ω : ℕ → (Fin m → Bool) × ℕ | ∀ i : Fin M, flattenSlots m ω i.1 = v i} =
              (fun ω : ℕ → (Fin m → Bool) × ℕ ↦ ω 0) ⁻¹' (S₁ ×ˢ S₂) := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, S₁, S₂]
          rw [flattenSlots_eq_prefix_of_no_hit ω v hno]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            split_ifs with hmM
            · exact h2 hmM
            · trivial
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun hmM ↦ ?_⟩
            simp only [hmM, ↓reduceIte, Set.mem_ofPred_eq] at h2
            exact h2
        have hmap0 : P.map (fun ω ↦ ω 0) = μ := Measure.infinitePi_map_eval _ 0
        have hmeas0 : Measurable (fun ω : ℕ → (Fin m → Bool) × ℕ ↦ ω 0) := measurable_pi_apply 0
        have hm₁ : MeasurableSet S₁ := MeasurableSet.of_discrete
        have hm₂ : MeasurableSet S₂ := MeasurableSet.of_discrete
        rw [hpre, ← Measure.map_apply hmeas0 (hm₁.prod hm₂), hmap0]
        have hμprod : μ (S₁ ×ˢ S₂) = μm S₁ * μg S₂ := Measure.prod_prod S₁ S₂
        rw [hμprod]
        have hS₁ : μm S₁ = ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < M),
            μbit (if hi : i.1 < M then {v ⟨i.1, hi⟩} else Set.univ) := by
          have hpi : S₁ = Set.univ.pi
              (fun i : Fin m ↦ if hi : i.1 < M then {v ⟨i.1, hi⟩} else Set.univ) := by
            ext b
            simp only [S₁, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
            constructor
            · intro h i
              split_ifs with hi
              · exact h i hi
              · exact Set.mem_univ _
            · intro h i hi; simpa [hi] using h i
          rw [hpi, Measure.pi_pi]
          have hsplit : (Finset.univ : Finset (Fin m)) =
              (Finset.univ.filter (fun i : Fin m ↦ i.1 < M)) ∪
                (Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < M)) := by
            ext i
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            exact em (i.1 < M)
          have hdisj_f : Disjoint (Finset.univ.filter (fun i : Fin m ↦ i.1 < M))
              (Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < M)) :=
            Finset.disjoint_left.2 fun _ h1' h2' ↦
              (Finset.mem_filter.1 h2').2 (Finset.mem_filter.1 h1').2
          have hrew : (∏ i : Fin m, μbit (if hi : i.1 < M then {v ⟨i.1, hi⟩} else Set.univ)) =
              (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < M),
                μbit (if hi : i.1 < M then {v ⟨i.1, hi⟩} else Set.univ)) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < M),
                μbit (if hi : i.1 < M then {v ⟨i.1, hi⟩} else Set.univ)) := by
            conv_lhs => rw [hsplit]
            exact Finset.prod_union hdisj_f
          have htail :
              ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < M),
                μbit (if hi : i.1 < M then {v ⟨i.1, hi⟩} else Set.univ) = 1 := by
            apply Finset.prod_eq_one
            intro i hi
            have hnot : ¬ i.1 < M := (Finset.mem_filter.1 hi).2
            rw [dite_eq_right hnot, measure_univ]
          rw [hrew, htail, mul_one]
        by_cases hmM : m < M
        · have hS₂ : μg S₂ = ENNReal.ofReal ((1 - lam) ^ (M - m)) := by
            simp only [S₂, hmM, ↓reduceIte, μg]
            have hreal := TauCeti.Probability.geometricMeasure_real_Ici
              (rateUnitInterval_ne_zero h0 h1) (M - m)
            rw [measureReal_def] at hreal
            have hlt : ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0.le h1)
                {k | M - m ≤ k} ≠ ⊤ := measure_ne_top _ _
            rw [← ENNReal.ofReal_toReal hlt, hreal]
            rfl
          have hS₁' : μm S₁ = ∏ i : Fin m, μbit {v ⟨i.1, i.2.trans hmM⟩} := by
            rw [hS₁]
            have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 < M) = Finset.univ := by
              ext i; simp [i.2.trans hmM]
            rw [hfilt]
            apply Finset.prod_congr rfl
            intro i _
            simp [i.2.trans hmM]
          rw [hS₁', hS₂]
          have hfalse : μbit {false} = ENNReal.ofReal (1 - lam) :=
            bernoulliBoolMeasure_singleton lam h0.le h1 false
          have hpow : ENNReal.ofReal ((1 - lam) ^ (M - m)) =
              ∏ i ∈ Finset.Ico m M, μbit {if hi : i < M then v ⟨i, hi⟩ else false} := by
            have hpow' : ENNReal.ofReal ((1 - lam) ^ (M - m)) =
                ∏ _i ∈ Finset.Ico m M, μbit {false} := by
              rw [hfalse, Finset.prod_const, Nat.card_Ico,
                ← ENNReal.ofReal_pow (sub_nonneg.mpr h1)]
            rw [hpow']
            apply Finset.prod_congr rfl
            intro i hi
            rw [Finset.mem_Ico] at hi
            have hvf := Bool.eq_false_iff.2 (hex ⟨i, hi.2⟩ hi.1)
            simp [hi.2, hvf]
          have hhead' : (∏ i : Fin m, μbit {v ⟨i.1, i.2.trans hmM⟩}) =
              ∏ i ∈ Finset.range m, μbit {if hi : i < M then v ⟨i, hi⟩ else false} := by
            refine Finset.prod_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.2 i.2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun b hb ↦ ⟨⟨b, Finset.mem_range.1 hb⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ ↦ by simp [i.2.trans hmM])
          have hrhs : (∏ i : Fin M, μbit {v i}) =
              (∏ i ∈ Finset.range m, μbit {if hi : i < M then v ⟨i, hi⟩ else false}) *
                ∏ i ∈ Finset.Ico m M, μbit {if hi : i < M then v ⟨i, hi⟩ else false} := by
            rw [Finset.prod_fin_eq_prod_range]
            have hrange : Finset.range M = Finset.range m ∪ Finset.Ico m M := by
              ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            have hd : Disjoint (Finset.range m) (Finset.Ico m M) := by
              rw [Finset.disjoint_left]
              intro i h1' h2'
              simp only [Finset.mem_range, Finset.mem_Ico] at h1' h2'
              omega
            rw [hrange, Finset.prod_union hd]
            congr 1
            · apply Finset.prod_congr rfl
              intro i hi
              simp [(Finset.mem_range.1 hi).trans hmM]
            · apply Finset.prod_congr rfl
              intro i hi
              simp [(Finset.mem_Ico.1 hi).2]
          rw [hpow, hhead', hrhs]
        · have hMm : M ≤ m := Nat.le_of_not_lt hmM
          have hS₂ : μg S₂ = 1 := by simp [S₂, hmM]
          rw [hS₁, hS₂, mul_one]
          have hbij :
              (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < M),
                μbit (if hi : i.1 < M then {v ⟨i.1, hi⟩} else Set.univ)) =
              ∏ i : Fin M, μbit {v i} := by
            refine Finset.prod_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
            · intro j _
              refine ⟨⟨j.1, j.2.trans_le hMm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, ?_⟩
              ext; rfl
            · intro i hi
              have hiM : i.1 < M := (Finset.mem_filter.1 hi).2
              simp [hiM]
          exact hbij

/-- Concatenating i.i.d. renewal cycles `(b_k, g_k)` pushes `bernoulliCycleMeasure` forward to
the slot-level `Bernoulli(lam)` product measure `bernoulliSlotMeasure`. -/
theorem map_flattenSlots_bernoulliCycleMeasure
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (m : ℕ) :
    (bernoulliCycleMeasure lam h0.le h1 m).map (flattenSlots m) =
      bernoulliSlotMeasure lam h0.le h1 := by
  classical
  apply Measure.eq_infinitePi
  intro s A hA
  rw [Measure.map_apply (measurable_flattenSlots m)
    (MeasurableSet.pi s.countable_toSet (fun i _ ↦ hA i))]
  let M := s.sup id + 1
  have hsM : ∀ i ∈ s, i < M := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let V : Finset (Fin M → Bool) :=
    Finset.univ.filter (fun v : Fin M → Bool ↦ ∀ i : Fin M, i.1 ∈ s → v i ∈ A i.1)
  have hpre :
      flattenSlots m ⁻¹' ((s : Set ℕ).pi A) =
        ⋃ v ∈ V, {ω | ∀ i : Fin M, flattenSlots m ω i.1 = v i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq, V]
    constructor
    · intro h
      refine ⟨fun i ↦ flattenSlots m ω i.1, ?_, fun _ ↦ rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun i hi ↦ h i.1 hi
    · rintro ⟨v, hvA, hveq⟩ i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvA
      simpa [hveq ⟨i, hsM i hi⟩] using hvA ⟨i, hsM i hi⟩ hi
  have hdisj : (V : Set (Fin M → Bool)).PairwiseDisjoint
      (fun v ↦ {ω | ∀ i : Fin M, flattenSlots m ω i.1 = v i}) := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1' h2'
    apply hne
    ext i
    rw [← h1' i, ← h2' i]
  have hmeas_v : ∀ v : Fin M → Bool,
      MeasurableSet {ω : ℕ → (Fin m → Bool) × ℕ | ∀ i : Fin M, flattenSlots m ω i.1 = v i} := by
    intro v
    have : {ω : ℕ → (Fin m → Bool) × ℕ | ∀ i : Fin M, flattenSlots m ω i.1 = v i} =
        ⋂ i : Fin M, {ω | flattenSlots m ω i.1 = v i} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter (fun i ↦
      (measurable_flattenSlotsAux m 0 i.1) (MeasurableSet.singleton _))
  rw [hpre, measure_biUnion_finset hdisj (fun v _ ↦ hmeas_v v)]
  simp_rw [bernoulliCycleMeasure_prefix_prob h0 h1 m M]
  let μbit := bernoulliBoolMeasure lam h0.le h1
  have hprod_sum :
      (∑ v ∈ V, ∏ i : Fin M, μbit {v i}) =
        ∏ i : Fin M, ∑ b ∈ (Finset.univ : Finset Bool).filter
          (fun b ↦ i.1 ∈ s → b ∈ A i.1), μbit {b} := by
    symm
    rw [Finset.prod_sum]
    refine Finset.sum_bij (fun p _ i ↦ p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_pi, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      exact hp i trivial hi
    · intro p₁ _ p₂ _ h
      ext i hi
      exact congrFun h i
    · intro v hv
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨fun i _ ↦ v i, Finset.mem_pi.2 (fun i _ ↦ ?_), rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hv i
    · intro p _
      refine Finset.prod_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) ?_
      intro _ _
      rfl
  rw [hprod_sum]
  have hterm (i : Fin M) :
      (∑ b ∈ (Finset.univ : Finset Bool).filter (fun b ↦ i.1 ∈ s → b ∈ A i.1), μbit {b}) =
        if i.1 ∈ s then μbit (A i.1) else 1 := by
    by_cases his : i.1 ∈ s
    · rw [ite_eq_left his]
      have hset :
          ((Finset.univ.filter (fun b : Bool ↦ i.1 ∈ s → b ∈ A i.1) : Finset Bool) : Set Bool) =
            A i.1 := by
        ext b; simp [his]
      conv_rhs => rw [← hset]
      exact sum_measure_singleton (μ := μbit)
    · rw [ite_eq_right his]
      have hfilt : (Finset.univ : Finset Bool).filter (fun b ↦ i.1 ∈ s → b ∈ A i.1) =
          Finset.univ := by
        ext b; simp [his]
      rw [hfilt]
      exact (sum_measure_singleton (s := (Finset.univ : Finset Bool)) (μ := μbit)).trans
        (by simp only [Finset.coe_univ, measure_univ])
  simp_rw [hterm]
  rw [Finset.prod_fin_eq_prod_range]
  have hsplit : (Finset.range M) = s ∪ ((Finset.range M) \ s) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · intro hi; by_cases h : i ∈ s <;> [left; right] <;> simp_all
    · rintro (hi | hi)
      · exact hsM i hi
      · exact hi.1
  have hdisj_s : Disjoint s ((Finset.range M) \ s) := disjoint_sdiff_self_right
  have hrew : (∏ i ∈ Finset.range M, if hi : i < M then (if i ∈ s then μbit (A i) else 1) else 1) =
      ∏ i ∈ Finset.range M, (if i ∈ s then μbit (A i) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.mem_range.1 hi]
  rw [hrew, hsplit, Finset.prod_union hdisj_s]
  have h1 : ∏ i ∈ s, (if i ∈ s then μbit (A i) else 1) = ∏ i ∈ s, μbit (A i) :=
    Finset.prod_congr rfl (fun i hi ↦ by simp [hi])
  have h2 : ∏ i ∈ (Finset.range M) \ s, (if i ∈ s then μbit (A i) else 1) = 1 :=
    Finset.prod_eq_one (fun i hi ↦ by simp [(Finset.mem_sdiff.1 hi).2])
  rw [h1, h2, mul_one]

/-- Maps geometric inter-arrival failure counts `ξ : ℕ → ℕ` to slot-level arrival indicators
`t ↦ (geometricInterarrivalStream ξ).isArrivalTime (t + 1)`. -/
def interarrivalsToSlots (ξ : ℕ → ℕ) (t : ℕ) : Bool :=
  flattenSlots 0 (fun k ↦ (Fin.elim0, ξ k)) t

theorem interarrivalsToSlots_eq_isArrivalTime (ξ : ℕ → ℕ) (t : ℕ) :
    interarrivalsToSlots ξ t = (geometricInterarrivalStream ξ).isArrivalTime (t + 1) := by
  apply Bool.eq_iff_iff.2
  rw [RequestStream.isArrivalTime_eq_true_iff]
  have hgen : ∀ (k s : ℕ),
      flattenSlotsAux 0 (fun n ↦ (Fin.elim0, ξ n)) k s = true ↔
        ∃ j ≥ 1, interarrivalTime ξ (k + j) = interarrivalTime ξ k + s + 1 := by
    intro k s
    induction s using Nat.strong_induction_on generalizing k with
    | ind s ih =>
      rw [flattenSlotsAux_eq]
      have hlen : (cycleBlock (Fin.elim0 : Fin 0 → Bool) (ξ k)).length = ξ k + 1 := by
        simp [cycleBlock_length]
      by_cases hlt : s < ξ k + 1
      · have hlt' : s < (cycleBlock (Fin.elim0 : Fin 0 → Bool) (ξ k)).length := by omega
        simp only [hlt', ↓reduceDIte]
        by_cases hseq : s = ξ k
        · subst hseq
          have hget : (cycleBlock (Fin.elim0 : Fin 0 → Bool) (ξ k))[ξ k] = true := by
            simp [cycleBlock, List.getElem_append_right]
          simp only [hget, true_iff]
          exact ⟨1, le_rfl, by simp [interarrivalTime_succ]⟩
        · have hs_lt : s < ξ k := by omega
          have hget : (cycleBlock (Fin.elim0 : Fin 0 → Bool) (ξ k))[s] = false := by
            simp [cycleBlock, List.getElem_append_left, hs_lt]
          simp only [hget, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro j hj1 heq
          have hge : interarrivalTime ξ (k + 1) ≤ interarrivalTime ξ (k + j) :=
            (interarrivalTime_strictMono ξ).monotone (by omega)
          rw [interarrivalTime_succ] at hge
          omega
      · simp only [hlen, hlt, ↓reduceDIte]
        have hs' : s - (ξ k + 1) < s := by omega
        rw [ih _ hs' (k + 1)]
        constructor
        · rintro ⟨j, hj1, heq⟩
          refine ⟨j + 1, by omega, ?_⟩
          rw [show k + (j + 1) = (k + 1) + j by omega, heq, interarrivalTime_succ]
          omega
        · rintro ⟨j, hj1, heq⟩
          rcases eq_or_lt_of_le hj1 with rfl | hj2
          · rw [interarrivalTime_succ] at heq; omega
          · refine ⟨j - 1, by omega, ?_⟩
            have : k + 1 + (j - 1) = k + j := by omega
            rw [this, heq, interarrivalTime_succ]
            omega
  simpa [interarrivalsToSlots, flattenSlots] using hgen 0 t

/-- The slot-level arrival indicator stream of a geometric inter-arrival stream has law
`bernoulliSlotMeasure`. -/
theorem map_interarrivalsToSlots_bernoulliArrivalMeasure
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (bernoulliArrivalMeasure lam h0.le h1).map interarrivalsToSlots =
      bernoulliSlotMeasure lam h0.le h1 := by
  let e : ℕ → ((Fin 0 → Bool) × ℕ) := fun g ↦ (Fin.elim0, g)
  have he_meas : Measurable e := Measurable.of_discrete
  let g : (ℕ → ℕ) → (ℕ → (Fin 0 → Bool) × ℕ) := fun ξ k ↦ e (ξ k)
  have hg_meas : Measurable g :=
    measurable_pi_iff.2 (fun k ↦ he_meas.comp (measurable_pi_apply k))
  have hpi_map : (bernoulliArrivalMeasure lam h0.le h1).map g =
      bernoulliCycleMeasure lam h0.le h1 0 := by
    rw [bernoulliArrivalMeasure, Measure.infinitePi_map_pi _ (fun _ ↦ he_meas)]
    congr 1
    funext _
    rw [singleCycleMeasure]
    have h0meas : (Measure.pi (fun _ : Fin 0 ↦ bernoulliBoolMeasure lam h0.le h1)) =
        Measure.dirac Fin.elim0 := by
      apply Measure.ext_of_singleton
      intro x
      have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
      subst hx
      have huniv : ({Fin.elim0} : Set (Fin 0 → Bool)) = Set.univ := by
        ext y; simp [Subsingleton.elim y Fin.elim0]
      simp [huniv]
    rw [h0meas, Measure.dirac_prod]
  have hcomp : interarrivalsToSlots = flattenSlots 0 ∘ g := rfl
  rw [hcomp, ← Measure.map_map (measurable_flattenSlots 0) hg_meas, hpi_map,
    map_flattenSlots_bernoulliCycleMeasure h0 h1 0]

end Papers.arxiv_2204_14123
