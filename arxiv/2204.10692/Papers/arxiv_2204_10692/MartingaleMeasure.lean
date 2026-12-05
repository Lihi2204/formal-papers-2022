module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Nohrouzian, Anatoliy Malyarenko,
   Ying Ni, "Constructing Trinomial Models Based on Cubature Method on Wiener Space:
   Applications to Pricing Financial Derivatives", arXiv:2204.10692 (v1),
   https://arxiv.org/abs/2204.10692. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2204_10692.TrinomialPricing

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Risk-Neutral Martingale Measure, State Conditioning, and Cubature Gap Asymptotics

Formalizes the discrete-time risk-neutral martingale theory, equivalence between physical and
risk-neutral trinomial path measures, state-generated conditional expectations, and cubature
martingale-gap asymptotics from Sections 5 and 6 of Hossein Nohrouzian, Anatoliy Malyarenko, and
Ying Ni, "Constructing Trinomial Models Based on Cubature Method on Wiener Space: Applications to
Pricing Financial Derivatives" (`arXiv:2204.10692v1`).

## Main declarations

* `Papers.arxiv_2204_10692.trinomialPrefix`, `Papers.arxiv_2204_10692.trinomialFiltration`,
  `Papers.arxiv_2204_10692.mutuallyAbsolutelyContinuous_trinomialPathMeasure`.
* `Papers.arxiv_2204_10692.trinomialPrefixStock`,
  `Papers.arxiv_2204_10692.discountedTrinomialStock`,
  `Papers.arxiv_2204_10692.condExp_trinomialPrefixStock_succ`,
  `Papers.arxiv_2204_10692.condExp_trinomialPrefixStock_comap_succ`,
  `Papers.arxiv_2204_10692.condExp_trinomialPrefixStock_comap_succ_of_martingale`,
  `Papers.arxiv_2204_10692.condExp_discountedTrinomialStock_comap_succ`,
  `Papers.arxiv_2204_10692.martingale_discountedTrinomialStock_iff`,
  `Papers.arxiv_2204_10692.isEquivalentMartingaleMeasure_trinomial_iff`,
  `Papers.arxiv_2204_10692.exists_riskNeutral_trinomialProbs`.
* `Papers.arxiv_2204_10692.trinomialMartingaleLHS`,
  `Papers.arxiv_2204_10692.trinomialMartingaleGap`,
  `Papers.arxiv_2204_10692.abs_trinomialMartingaleGap_sub_sq_le`,
  `Papers.arxiv_2204_10692.trinomialMartingaleGap_asymptotic_sq`,
  `Papers.arxiv_2204_10692.trinomialMartingaleGap_isBigO_sq`,
  `Papers.arxiv_2204_10692.trinomialMartingaleGap_three_isBigO_cube`.

## Source correspondence

* Section 5 (`(\mathcal{NA})`, `(\mathcal{M}_1)`, `(\mathcal{M}_2)`, `\eqref{Martingale condition}`,
  and `h → 0` convergence) in `Nohrouzianetal.tex`:
  `mutuallyAbsolutelyContinuous_trinomialPathMeasure`, `condExp_trinomialPrefixStock_succ`,
  `condExp_trinomialPrefixStock_comap_succ`,
  `condExp_trinomialPrefixStock_comap_succ_of_martingale`,
  `condExp_discountedTrinomialStock_comap_succ`, `integral_abs_discountedTrinomialStock`,
  `martingale_discountedTrinomialStock_iff`, `isEquivalentMartingaleMeasure_trinomial_iff`,
  `exists_riskNeutral_trinomialProbs`, `tendsto_trinomialMartingaleLHS_one`,
  `tendsto_trinomialMartingaleGap_zero`.
* Section 6 (Table 6  and `c`-parameterized martingale-gap asymptotics):
  `trinomialMartingaleLHS_eq_cosh`, `trinomialMartingaleLHS_sq`,
  `abs_trinomialMartingaleGap_sub_sq_le`, `trinomialMartingaleGap_asymptotic_sq`,
  `trinomialMartingaleGap_isBigO_sq`, `trinomialMartingaleGap_three_isBigO_cube`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10692

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators MeasureTheory ProbabilityTheory NNReal

section FiltrationAndMartingale

/-- Coordinate prefix projection of `w : Fin n → Fin 3` onto its first `min k n` coordinates. -/
def trinomialPrefix (n k : ℕ) (w : Fin n → Fin 3) : Fin (min k n) → Fin 3 :=
  fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩

/-- Definitional formula for `trinomialPrefix`. -/
theorem trinomialPrefix_def (n k : ℕ) (w : Fin n → Fin 3) :
    trinomialPrefix n k w = fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩ := by rfl

/-- Pointwise coordinate evaluation of `trinomialPrefix`. -/
@[simp, grind =] theorem trinomialPrefix_apply (n k : ℕ) (w : Fin n → Fin 3) (i : Fin (min k n)) :
    trinomialPrefix n k w i = w ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩ := by rfl

/-- Two trinomial words have the same `k`-prefix iff they agree on all indices `< k`. -/
theorem trinomialPrefix_eq_iff {n k : ℕ} {w₁ w₂ : Fin n → Fin 3} :
    trinomialPrefix n k w₁ = trinomialPrefix n k w₂ ↔ ∀ i : Fin n, i.1 < k → w₁ i = w₂ i :=
  ⟨fun h i hik ↦ congrFun h ⟨i.1, lt_min hik i.2⟩, fun h ↦ funext fun i ↦
    h ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩ (lt_of_lt_of_le i.2 (min_le_left k n))⟩

private def prefixRestrict {n i j : ℕ} (hij : i ≤ j)
    (v : Fin (min j n) → Fin 3) : Fin (min i n) → Fin 3 :=
  fun t ↦ v ⟨t.1, lt_of_lt_of_le t.2 (min_le_min_right n hij)⟩
private lemma prefixRestrict_comp_trinomialPrefix {n i j : ℕ} (hij : i ≤ j) :
    prefixRestrict hij ∘ trinomialPrefix n j = trinomialPrefix n i := by rfl

/-- Coordinate filtration generated by the first `min k n` steps of `Fin n → Fin 3`. -/
def trinomialFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin n → Fin 3)) where
  seq k := MeasurableSpace.comap (trinomialPrefix n k) inferInstance
  mono' i j hij := by
    dsimp only; rw [← prefixRestrict_comp_trinomialPrefix hij, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  le' _ := Measurable.of_discrete.comap_le

/-- Definitional formula for the `k`-th sigma-algebra of `trinomialFiltration n`. -/
theorem trinomialFiltration_def (n k : ℕ) :
    trinomialFiltration n k = MeasurableSpace.comap (trinomialPrefix n k) inferInstance := by rfl

/-- At `k = 0`, `trinomialFiltration n 0` is the trivial sigma-algebra `⊥`. -/
@[simp] theorem trinomialFiltration_zero (n : ℕ) : trinomialFiltration n 0 = ⊥ := by
  refine le_antisymm ?_ bot_le; rintro s ⟨B, _, rfl⟩
  have hsub : ∀ w : Fin (min 0 n) → Fin 3, w = fun _ ↦ 0 :=
    fun w ↦ funext fun i ↦ absurd i.2 (by simp)
  by_cases h0 : (fun _ : Fin (min 0 n) ↦ (0 : Fin 3)) ∈ B
  · rw [show trinomialPrefix n 0 ⁻¹' B = Set.univ by ext w; simp [hsub (trinomialPrefix n 0 w), h0]]
    exact @MeasurableSet.univ _ ⊥
  · rw [show trinomialPrefix n 0 ⁻¹' B = ∅ by ext w; simp [hsub (trinomialPrefix n 0 w), h0]]
    exact @MeasurableSet.empty _ ⊥

/-- `s` is `trinomialFiltration n k`-measurable iff membership depends only on `trinomialPrefix`. -/
theorem measurableSet_trinomialFiltration_iff {n k : ℕ} {s : Set (Fin n → Fin 3)} :
    MeasurableSet[trinomialFiltration n k] s ↔
      ∀ w₁ w₂ : Fin n → Fin 3,
        trinomialPrefix n k w₁ = trinomialPrefix n k w₂ → (w₁ ∈ s ↔ w₂ ∈ s) := by
  refine ⟨fun ⟨B, _, hB⟩ w₁ w₂ hpref ↦ by subst hB; simp only [Set.mem_preimage, hpref], fun h ↦ ?_⟩
  refine ⟨trinomialPrefix n k '' s, DiscreteMeasurableSpace.forall_measurableSet _, ?_⟩
  ext w; simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun ⟨w₁, hw₁, hp⟩ ↦ (h w₁ w hp).mp hw₁, fun hw ↦ ⟨w, hw, rfl⟩⟩

/-- `f : (Fin n → Fin 3) → ℝ` is `trinomialFiltration n k`-strongly measurable iff it depends only
on `trinomialPrefix n k`. -/
theorem stronglyMeasurable_trinomialFiltration_iff {n k : ℕ} {f : (Fin n → Fin 3) → ℝ} :
    StronglyMeasurable[trinomialFiltration n k] f ↔
      ∀ w₁ w₂ : Fin n → Fin 3, trinomialPrefix n k w₁ = trinomialPrefix n k w₂ → f w₁ = f w₂ := by
  classical
  refine ⟨fun hf w₁ w₂ hpref ↦ ?_, fun h ↦ ?_⟩
  · have hmeas := hf.measurable (measurableSet_singleton (f w₁))
    exact (Set.mem_singleton_iff.mp
      ((measurableSet_trinomialFiltration_iff.mp hmeas w₁ w₂ hpref).mp (by simp))).symm
  · let g : (Fin (min k n) → Fin 3) → ℝ := fun v ↦
      if hv : ∃ w, trinomialPrefix n k w = v then f hv.choose else 0
    have hcomp : f = g ∘ trinomialPrefix n k := funext fun w ↦ by
      have hex : ∃ w', trinomialPrefix n k w' = trinomialPrefix n k w := ⟨w, rfl⟩
      simp only [Function.comp_apply, g, dite_eq_left_of_eq_true (eq_true hex)]
      exact (h _ w hex.choose_spec).symm
    rw [hcomp]
    exact Measurable.of_discrete.stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)

/-- Strict positivity of `wordProb p_u p_m p_d w` when `0 < p_u`, `0 < p_m`, and `0 < p_d`. -/
theorem wordProb_pos {p_u p_m p_d : ℝ} (hu : 0 < p_u) (hm : 0 < p_m) (hd : 0 < p_d)
    {n : ℕ} (w : Fin n → Fin 3) : 0 < wordProb p_u p_m p_d w := by
  rw [wordProb_def]; exact mul_pos (mul_pos (pow_pos hu _) (pow_pos hm _)) (pow_pos hd _)

/-- Singleton `{w}` has nonzero mass under `trinomialPathMeasure` when `0 < p_u, p_m, p_d`. -/
theorem trinomialPathMeasure_singleton_ne_zero (n : ℕ) {p_u p_m p_d : ℝ}
    (hu : 0 < p_u) (hm : 0 < p_m) (hd : 0 < p_d) (w : Fin n → Fin 3) :
    trinomialPathMeasure n p_u p_m p_d {w} ≠ 0 := by
  rw [trinomialPathMeasure_def, ProbabilityTheory.finiteWeightMeasure_singleton]
  exact (ENNReal.ofReal_pos.mpr (wordProb_pos hu hm hd w)).ne'

/-- **Equivalence of Physical and Risk-Neutral Trinomial Path Measures**: when both step-weight
triples `(q_u, q_m, q_d)` and `(p_u, p_m, p_d)` are strictly positive, the path measures
`Q = trinomialPathMeasure n q_u q_m q_d` and `P = trinomialPathMeasure n p_u p_m p_d` are mutually
absolutely continuous (`Q ≪ P` and `P ≪ Q`). -/
theorem mutuallyAbsolutelyContinuous_trinomialPathMeasure (n : ℕ) {q_u q_m q_d p_u p_m p_d : ℝ}
    (hqu : 0 < q_u) (hqm : 0 < q_m) (hqd : 0 < q_d)
    (hpu : 0 < p_u) (hpm : 0 < p_m) (hpd : 0 < p_d) :
    trinomialPathMeasure n q_u q_m q_d ≪ trinomialPathMeasure n p_u p_m p_d ∧
      trinomialPathMeasure n p_u p_m p_d ≪ trinomialPathMeasure n q_u q_m q_d := by
  have hac := ProbabilityTheory.absolutelyContinuous_finiteWeightMeasure
    (trinomialPathMeasure_singleton_ne_zero n hpu hpm hpd) (wordProb_pos hqu hqm hqd)
  rw [← trinomialPathMeasure_def n q_u q_m q_d] at hac
  exact ⟨hac.2, hac.1⟩

/-- Number of steps equal to `s : Fin 3` among the first `k` coordinates of `w : Fin n → Fin 3`. -/
def prefixStepCount {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) (s : Fin 3) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.1 < k ∧ w i = s).card

/-- Definitional formula for `prefixStepCount`. -/
@[grind =] theorem prefixStepCount_def {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) (s : Fin 3) :
    prefixStepCount k w s =
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.1 < k ∧ w i = s).card := by rfl

/-- Number of upward steps (`stepUp`) among the first `k` coordinates of `w`. -/
def prefixUpCount {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) : ℕ := prefixStepCount k w stepUp

/-- Definitional formula for `prefixUpCount`. -/
@[grind =] theorem prefixUpCount_def {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) :
    prefixUpCount k w = prefixStepCount k w stepUp := by rfl

/-- Number of middle steps (`stepMid`) among the first `k` coordinates of `w`. -/
def prefixMidCount {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) : ℕ := prefixStepCount k w stepMid

/-- Definitional formula for `prefixMidCount`. -/
@[grind =] theorem prefixMidCount_def {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) :
    prefixMidCount k w = prefixStepCount k w stepMid := by rfl

/-- Number of downward steps (`stepDown`) among the first `k` coordinates of `w`. -/
def prefixDownCount {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) : ℕ := prefixStepCount k w stepDown

/-- Definitional formula for `prefixDownCount`. -/
@[grind =] theorem prefixDownCount_def {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) :
    prefixDownCount k w = prefixStepCount k w stepDown := by rfl

/-- On a `0`-step prefix, `prefixStepCount 0 w s` vanishes. -/
@[simp] theorem prefixStepCount_zero {n : ℕ} (w : Fin n → Fin 3) (s : Fin 3) :
    prefixStepCount 0 w s = 0 := by simp [prefixStepCount_def]

/-- On a `0`-step prefix, `prefixUpCount 0 w` vanishes. -/
@[simp] theorem prefixUpCount_zero {n : ℕ} (w : Fin n → Fin 3) : prefixUpCount 0 w = 0 :=
  prefixStepCount_zero w stepUp

/-- On a `0`-step prefix, `prefixMidCount 0 w` vanishes. -/
@[simp] theorem prefixMidCount_zero {n : ℕ} (w : Fin n → Fin 3) : prefixMidCount 0 w = 0 :=
  prefixStepCount_zero w stepMid

/-- On a `0`-step prefix, `prefixDownCount 0 w` vanishes. -/
@[simp] theorem prefixDownCount_zero {n : ℕ} (w : Fin n → Fin 3) : prefixDownCount 0 w = 0 :=
  prefixStepCount_zero w stepDown

/-- For `n ≤ k`, `prefixStepCount k w s` coincides with `wordStepCount w s`. -/
theorem prefixStepCount_of_le {n k : ℕ} (hk : n ≤ k) (w : Fin n → Fin 3) (s : Fin 3) :
    prefixStepCount k w s = wordStepCount w s := by
  rw [prefixStepCount_def, wordStepCount_def]; congr 1; ext i; simp [lt_of_lt_of_le i.2 hk]

/-- Prefix step counts depend only on `trinomialPrefix n k w`. -/
theorem prefixStepCount_eq_of_prefix_eq {n k : ℕ} {w₁ w₂ : Fin n → Fin 3}
    (h : trinomialPrefix n k w₁ = trinomialPrefix n k w₂) (s : Fin 3) :
    prefixStepCount k w₁ s = prefixStepCount k w₂ s := by
  rw [prefixStepCount_def, prefixStepCount_def]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hi, hw⟩ ↦ ⟨hi, (trinomialPrefix_eq_iff.mp h i hi) ▸ hw⟩,
    fun ⟨hi, hw⟩ ↦ ⟨hi, (trinomialPrefix_eq_iff.mp h i hi).symm ▸ hw⟩⟩

/-- Sum of `prefixStepCount k w s` over `s : Fin 3` equals `min k n`. -/
theorem sum_prefixStepCount {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) :
    ∑ s : Fin 3, prefixStepCount k w s = min k n := by
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hPcard : P.card = min k n := by
    rw [← Fintype.card_fin (min k n), ← Finset.card_univ]
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, lt_min (Finset.mem_filter.mp hi).2 i.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_right k n)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le j.2 (min_le_left k n)⟩,
        Fin.ext rfl⟩)
  rw [← hPcard, Finset.card_eq_sum_card_fiberwise (f := w)
    (t := (Finset.univ : Finset (Fin 3))) (fun i _ ↦ Finset.mem_univ (w i))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [prefixStepCount_def]; congr 1; ext i; simp [P]

/-- `prefixUpCount k w + prefixMidCount k w + prefixDownCount k w = min k n`. -/
theorem prefixUpCount_add_mid_add_down {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) :
    prefixUpCount k w + prefixMidCount k w + prefixDownCount k w = min k n := by
  have h := sum_prefixStepCount k w; rw [Fin.sum_univ_three] at h
  simp only [prefixUpCount_def, prefixMidCount_def, prefixDownCount_def,
    stepUp_def, stepMid_def, stepDown_def] at h ⊢; omega

/-- One-step recurrence for `prefixStepCount` when `k < n`. -/
theorem prefixStepCount_succ {n k : ℕ} (hk : k < n) (w : Fin n → Fin 3) (s : Fin 3) :
    prefixStepCount (k + 1) w s = prefixStepCount k w s + if w ⟨k, hk⟩ = s then 1 else 0 := by
  classical
  let idx : Fin n := ⟨k, hk⟩
  let S0 : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 < k ∧ w i = s
  have hnot : idx ∉ S0 := by simp [S0, idx]
  by_cases h : w idx = s
  · have hins : (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1 ∧ w i = s) = insert idx S0 := by
      ext i; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun ⟨hik1, hwi⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hik1).elim
        (fun hik ↦ Or.inr ⟨hik, hwi⟩) (fun heq : i.1 = k ↦ Or.inl (Fin.ext heq)), ?_⟩
      rintro (rfl | ⟨hik, hwi⟩); exacts [⟨Nat.lt_succ_self k, h⟩, ⟨Nat.lt_succ_of_lt hik, hwi⟩]
    rw [prefixStepCount_def, prefixStepCount_def, hins, Finset.card_insert_of_notMem hnot]
    simp [S0, idx, h]
  · have heq : (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1 ∧ w i = s) = S0 := by
      ext i; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hik1, hwi⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hik1).elim (fun hik ↦ ⟨hik, hwi⟩)
        (fun heq : i.1 = k ↦ absurd (congrArg w (Fin.ext heq : i = idx) ▸ hwi) h),
        fun ⟨hik, hwi⟩ ↦ ⟨Nat.lt_succ_of_lt hik, hwi⟩⟩
    rw [prefixStepCount_def, prefixStepCount_def, heq]; simp [S0, idx, h]

/-- Prefix stock price `S₀ * ∏ i : Fin (min k n), trinomialStepFactor u₀ m₀ d₀ (w i)` after `k`
steps along `w : Fin n → Fin 3`. -/
noncomputable def trinomialPrefixStock (S₀ u₀ m₀ d₀ : ℝ) {n : ℕ} (k : ℕ)
    (w : Fin n → Fin 3) : ℝ :=
  S₀ * ∏ i : Fin (min k n), trinomialStepFactor u₀ m₀ d₀ (trinomialPrefix n k w i)

/-- Definitional formula for `trinomialPrefixStock`. -/
@[grind =] theorem trinomialPrefixStock_def (S₀ u₀ m₀ d₀ : ℝ) {n : ℕ} (k : ℕ) (w : Fin n → Fin 3) :
    trinomialPrefixStock S₀ u₀ m₀ d₀ k w =
      S₀ * ∏ i : Fin (min k n), trinomialStepFactor u₀ m₀ d₀ (trinomialPrefix n k w i) := by rfl

/-- Initial value (`k = 0`) of `trinomialPrefixStock` equals `S₀`. -/
@[simp] theorem trinomialPrefixStock_zero (S₀ u₀ m₀ d₀ : ℝ) {n : ℕ} (w : Fin n → Fin 3) :
    trinomialPrefixStock S₀ u₀ m₀ d₀ 0 w = S₀ := by simp [trinomialPrefixStock_def]

/-- For `n ≤ k`, `trinomialPrefixStock` equals the terminal path price `trinomialPathPrice`. -/
theorem trinomialPrefixStock_of_le (S₀ u₀ m₀ d₀ : ℝ) {n k : ℕ} (hk : n ≤ k) (w : Fin n → Fin 3) :
    trinomialPrefixStock S₀ u₀ m₀ d₀ k w = trinomialPathPrice S₀ u₀ m₀ d₀ w := by
  rw [trinomialPrefixStock_def, trinomialPathPrice_def]
  congr 1; exact Fintype.prod_equiv (finCongr (min_eq_right hk)) _ _ fun _ ↦ rfl

/-- One-step multiplicative recurrence for `trinomialPrefixStock` when `k < n`. -/
theorem trinomialPrefixStock_succ (S₀ u₀ m₀ d₀ : ℝ) {n k : ℕ} (hk : k < n) (w : Fin n → Fin 3) :
    trinomialPrefixStock S₀ u₀ m₀ d₀ (k + 1) w =
      trinomialPrefixStock S₀ u₀ m₀ d₀ k w * trinomialStepFactor u₀ m₀ d₀ (w ⟨k, hk⟩) := by
  rw [trinomialPrefixStock_def, trinomialPrefixStock_def]
  have hp1 := Fintype.prod_equiv (finCongr (min_eq_left (Nat.succ_le_of_lt hk)))
    (fun i ↦ trinomialStepFactor u₀ m₀ d₀ (trinomialPrefix n (k + 1) w i))
    (fun i : Fin (k + 1) ↦ trinomialStepFactor u₀ m₀ d₀
      (w ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_of_lt hk)⟩)) (fun _ ↦ rfl)
  have hp0 := Fintype.prod_equiv (finCongr (min_eq_left hk.le))
    (fun i ↦ trinomialStepFactor u₀ m₀ d₀ (trinomialPrefix n k w i))
    (fun i : Fin k ↦ trinomialStepFactor u₀ m₀ d₀ (w ⟨i.1, lt_of_lt_of_le i.2 hk.le⟩))
    (fun _ ↦ rfl)
  rw [hp1, hp0, Fin.prod_univ_castSucc]; simp [mul_assoc]

/-- Stationarity of `trinomialPrefixStock` past horizon `n`: for `n ≤ k`, step `k + 1` equals
step `k`. -/
theorem trinomialPrefixStock_succ_of_le (S₀ u₀ m₀ d₀ : ℝ) {n k : ℕ} (hk : n ≤ k)
    (w : Fin n → Fin 3) :
    trinomialPrefixStock S₀ u₀ m₀ d₀ (k + 1) w = trinomialPrefixStock S₀ u₀ m₀ d₀ k w := by
  rw [trinomialPrefixStock_of_le S₀ u₀ m₀ d₀ (Nat.le_succ_of_le hk) w,
    trinomialPrefixStock_of_le S₀ u₀ m₀ d₀ hk w]

/-- Strong measurability of `trinomialPrefixStock` with respect to `trinomialFiltration n k`. -/
theorem stronglyMeasurable_trinomialPrefixStock (S₀ u₀ m₀ d₀ : ℝ) (n k : ℕ) :
    StronglyMeasurable[trinomialFiltration n k] (trinomialPrefixStock S₀ u₀ m₀ d₀ k) := by
  rw [stronglyMeasurable_trinomialFiltration_iff]
  intro w₁ w₂ hpref; simp only [trinomialPrefixStock_def, hpref]

/-- Recombination identity for `trinomialPrefixStock` when `u₀ * d₀ = m₀ ^ 2` and `i ≤ n`. -/
theorem trinomialPrefixStock_eq_trinomialNodePrice (S₀ : ℝ) {u₀ m₀ d₀ : ℝ}
    (hrec : u₀ * d₀ = m₀ ^ 2) {n i : ℕ} (hi : i ≤ n) (w : Fin n → Fin 3) :
    trinomialPrefixStock S₀ u₀ m₀ d₀ i w =
      trinomialNodePrice S₀ u₀ m₀ d₀ i (i + prefixUpCount i w - prefixDownCount i w) := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk : k < n := hi
    have hcnt := prefixUpCount_add_mid_add_down k w
    rw [min_eq_left hk.le] at hcnt
    have hj_le : k + prefixUpCount k w - prefixDownCount k w ≤ 2 * k := by omega
    have hu_eq : prefixUpCount (k + 1) w =
        prefixUpCount k w + if w ⟨k, hk⟩ = stepUp then 1 else 0 := by
      rw [prefixUpCount_def, prefixUpCount_def, prefixStepCount_succ hk]
    have hd_eq : prefixDownCount (k + 1) w =
        prefixDownCount k w + if w ⟨k, hk⟩ = stepDown then 1 else 0 := by
      rw [prefixDownCount_def, prefixDownCount_def, prefixStepCount_succ hk]
    rw [trinomialPrefixStock_succ S₀ u₀ m₀ d₀ hk w, ih hk.le]
    rcases fin3_eq_step (w ⟨k, hk⟩) with hs | hs | hs
    · have hne : stepDown ≠ stepUp := by decide
      simp only [hs, ↓reduceIte, hne] at hu_eq hd_eq
      rw [hs, trinomialStepFactor_down, show (k + 1) + prefixUpCount (k + 1) w -
        prefixDownCount (k + 1) w = k + prefixUpCount k w - prefixDownCount k w by omega,
        trinomialNodePrice_step_down S₀ hrec hj_le]
    · have hne1 : stepMid ≠ stepUp := by decide
      have hne2 : stepMid ≠ stepDown := by decide
      simp only [hs, hne1, hne2, ↓reduceIte] at hu_eq hd_eq
      rw [hs, trinomialStepFactor_mid, show (k + 1) + prefixUpCount (k + 1) w -
        prefixDownCount (k + 1) w = (k + prefixUpCount k w - prefixDownCount k w) + 1 by omega,
        trinomialNodePrice_step_mid S₀ u₀ m₀ d₀ hj_le]
    · have hne : stepUp ≠ stepDown := by decide
      simp only [hs, ↓reduceIte, hne] at hu_eq hd_eq
      rw [hs, trinomialStepFactor_up, show (k + 1) + prefixUpCount (k + 1) w -
        prefixDownCount (k + 1) w = (k + prefixUpCount k w - prefixDownCount k w) + 2 by omega,
        trinomialNodePrice_step_up S₀ hrec hj_le]

/-- Discounted trinomial stock price process
`Real.exp (-r * ((min k n : ℕ) : ℝ) * h) * trinomialPrefixStock S₀ u₀ m₀ d₀ k w`. -/
noncomputable def discountedTrinomialStock (S₀ r h u₀ m₀ d₀ : ℝ) {n : ℕ} (k : ℕ)
    (w : Fin n → Fin 3) : ℝ :=
  Real.exp (-r * ((min k n : ℕ) : ℝ) * h) * trinomialPrefixStock S₀ u₀ m₀ d₀ k w

/-- Definitional formula for `discountedTrinomialStock`. -/
@[grind =] theorem discountedTrinomialStock_def (S₀ r h u₀ m₀ d₀ : ℝ) {n : ℕ} (k : ℕ)
    (w : Fin n → Fin 3) :
    discountedTrinomialStock S₀ r h u₀ m₀ d₀ k w =
      Real.exp (-r * ((min k n : ℕ) : ℝ) * h) * trinomialPrefixStock S₀ u₀ m₀ d₀ k w := by rfl

/-- Initial value (`k = 0`) of `discountedTrinomialStock` equals `S₀`. -/
@[simp] theorem discountedTrinomialStock_zero (S₀ r h u₀ m₀ d₀ : ℝ) {n : ℕ} (w : Fin n → Fin 3) :
    discountedTrinomialStock S₀ r h u₀ m₀ d₀ 0 w = S₀ := by simp [discountedTrinomialStock_def]

/-- Strong measurability of `discountedTrinomialStock` with respect to `trinomialFiltration`. -/
theorem stronglyMeasurable_discountedTrinomialStock (S₀ r h u₀ m₀ d₀ : ℝ) (n k : ℕ) :
    StronglyMeasurable[trinomialFiltration n k] (discountedTrinomialStock S₀ r h u₀ m₀ d₀ k) :=
  (stronglyMeasurable_trinomialPrefixStock S₀ u₀ m₀ d₀ n k).const_mul _

private lemma trinomialPrefix_insertNth_eq {m k : ℕ} (hk : k < m + 1)
    (s₁ s₂ : Fin 3) (u : Fin m → Fin 3) :
    let p : Fin (m + 1) := ⟨k, hk⟩
    trinomialPrefix (m + 1) k (p.insertNth s₁ u) =
      trinomialPrefix (m + 1) k (p.insertNth s₂ u) := by
  intro p; rw [trinomialPrefix_eq_iff]; intro i hik; have hip : i < p := hik
  rw [Fin.insertNth_apply_below hip, Fin.insertNth_apply_below hip]

/-- One-step conditional expectation formula for any `trinomialFiltration n (k + 1)`-measurable
function `g` under `trinomialPathMeasure n p_u p_m p_d` when `k < n`. -/
theorem condExp_trinomialFiltration_succ {n k : ℕ} (hk : k < n) {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1)
    {g : (Fin n → Fin 3) → ℝ} (hg : StronglyMeasurable[trinomialFiltration n (k + 1)] g) :
    (trinomialPathMeasure n p_u p_m p_d)[g | trinomialFiltration n k] =ᵐ[
      trinomialPathMeasure n p_u p_m p_d] fun w ↦
        p_u * g (Function.update w ⟨k, hk⟩ stepUp) + p_m * g (Function.update w ⟨k, hk⟩ stepMid) +
        p_d * g (Function.update w ⟨k, hk⟩ stepDown) := by
  classical
  cases n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m =>
    have hQprob := isProbabilityMeasure_trinomialPathMeasure (n := m + 1) hu hm hd hsum
    let idx : Fin (m + 1) := ⟨k, hk⟩
    let G : (Fin (m + 1) → Fin 3) → ℝ := fun w ↦
      p_u * g (Function.update w idx stepUp) + p_m * g (Function.update w idx stepMid) +
      p_d * g (Function.update w idx stepDown)
    have hG_sm : StronglyMeasurable[trinomialFiltration (m + 1) k] G := by
      rw [stronglyMeasurable_trinomialFiltration_iff]; intro w₁ w₂ hpref
      have hg_eq : ∀ s : Fin 3, g (Function.update w₁ idx s) = g (Function.update w₂ idx s) :=
        fun s ↦ stronglyMeasurable_trinomialFiltration_iff.mp hg _ _
          (trinomialPrefix_eq_iff.mpr fun i hik1 ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hik1 with hik | hik_eq
            · have hne : i ≠ idx := fun h ↦ by have : i.1 = k := congrArg Fin.val h; omega
              rw [Function.update_of_ne hne, Function.update_of_ne hne,
                trinomialPrefix_eq_iff.mp hpref i hik]
            · have hi_idx : i = idx := Fin.ext hik_eq
              rw [hi_idx, Function.update_self, Function.update_self])
      simp only [G, hg_eq stepUp, hg_eq stepMid, hg_eq stepDown]
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((trinomialFiltration (m + 1)).le k)
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
      hG_sm.aestronglyMeasurable).symm
    intro A hA _; have hA0 : MeasurableSet A := (trinomialFiltration (m + 1)).le k A hA
    rw [← integral_indicator hA0, ← integral_indicator hA0, trinomialPathMeasure_def,
      integral_finiteWeightMeasure (wordProb_nonneg hu hm hd),
      integral_finiteWeightMeasure (wordProb_nonneg hu hm hd), dotProduct, dotProduct]
    have hswap : ∀ f : (Fin (m + 1) → Fin 3) → ℝ,
        (∑ w, wordProb p_u p_m p_d w * A.indicator f w) = ∑ u : Fin m → Fin 3, ∑ s : Fin 3,
          wordProb p_u p_m p_d (idx.insertNth s u) * A.indicator f (idx.insertNth s u) := fun f ↦ by
      rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ Fin 3) idx),
        Fintype.sum_prod_type]; exact Finset.sum_comm
    rw [hswap G, hswap g]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hupd_eq : ∀ s s' : Fin 3, Function.update (idx.insertNth s u) idx s' =
        Fin.insertNth (α := fun _ ↦ Fin 3) idx s' u := fun s s' ↦ funext fun i ↦
      Fin.succAboveCases idx (by simp) (fun j ↦ by
        rw [Function.update_of_ne (Fin.succAbove_ne idx j),
          Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 3) idx s u j,
          Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 3) idx s' u j]) i
    have hwp : ∀ s : Fin 3, wordProb p_u p_m p_d (idx.insertNth s u) =
        trinomialStepFactor p_u p_m p_d s * ∏ j, trinomialStepFactor p_u p_m p_d (u j) := fun s ↦ by
      rw [wordProb_eq_prod]; simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
        Fin.prod_univ_succAbove (fun j : Fin (m + 1) ↦
          trinomialStepFactor p_u p_m p_d ((Fin.insertNth (α := fun _ ↦ Fin 3) idx s u) j)) idx
    by_cases h0 : idx.insertNth stepDown u ∈ A
    · have hind : ∀ (f : (Fin (m + 1) → Fin 3) → ℝ) (s : Fin 3),
          A.indicator f (idx.insertNth s u) = f (idx.insertNth s u) := fun f s ↦
        Set.indicator_of_mem ((measurableSet_trinomialFiltration_iff.mp hA _ _
          (trinomialPrefix_insertNth_eq hk s stepDown u)).mpr h0) f
      simp_rw [hind G, hind g, hwp]
      have hG_val : ∀ s : Fin 3, G (idx.insertNth s u) = p_u * g (idx.insertNth stepUp u) +
          p_m * g (idx.insertNth stepMid u) + p_d * g (idx.insertNth stepDown u) := fun s ↦ by
        simp only [G, hupd_eq s stepUp, hupd_eq s stepMid, hupd_eq s stepDown]
      simp_rw [hG_val, ← Finset.sum_mul, Fin.sum_univ_three, ← stepDown_def, ← stepMid_def,
        ← stepUp_def, trinomialStepFactor_down, trinomialStepFactor_mid, trinomialStepFactor_up]
      rw [show p_d + p_m + p_u = 1 by linarith, one_mul]; ring
    · have hind : ∀ (f : (Fin (m + 1) → Fin 3) → ℝ) (s : Fin 3),
          A.indicator f (idx.insertNth s u) = 0 := fun f s ↦
        Set.indicator_of_notMem (mt (measurableSet_trinomialFiltration_iff.mp hA _ _
          (trinomialPrefix_insertNth_eq hk s stepDown u)).mp h0) f
      simp [hind G, hind g]

/-- One-step conditional expectation of `trinomialPrefixStock S₀ u₀ m₀ d₀ (k + 1)` given
`trinomialFiltration n k` for `k < n`. -/
theorem condExp_trinomialPrefixStock_succ (S₀ u₀ m₀ d₀ : ℝ) {n k : ℕ} (hk : k < n)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) :
    (trinomialPathMeasure n p_u p_m p_d)[
      trinomialPrefixStock S₀ u₀ m₀ d₀ (k + 1) | trinomialFiltration n k] =ᵐ[
      trinomialPathMeasure n p_u p_m p_d]
      fun w ↦ (p_u * u₀ + p_m * m₀ + p_d * d₀) * trinomialPrefixStock S₀ u₀ m₀ d₀ k w := by
  refine (condExp_trinomialFiltration_succ hk hu hm hd hsum
    (stronglyMeasurable_trinomialPrefixStock S₀ u₀ m₀ d₀ n (k + 1))).trans (ae_of_all _ fun w ↦ ?_)
  have hstep : ∀ s : Fin 3,
      trinomialPrefixStock S₀ u₀ m₀ d₀ (k + 1) (Function.update w ⟨k, hk⟩ s) =
        trinomialPrefixStock S₀ u₀ m₀ d₀ k w * trinomialStepFactor u₀ m₀ d₀ s := fun s ↦ by
    rw [trinomialPrefixStock_succ S₀ u₀ m₀ d₀ hk, Function.update_self]
    congr 1; simp only [trinomialPrefixStock_def]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩ : Fin n) ≠ ⟨k, hk⟩ := fun h ↦ by
      have hval : i.1 = k := congrArg Fin.val h
      have hik : i.1 < k := lt_of_lt_of_le i.2 (min_le_left k n); omega
    simp [trinomialPrefix_apply, Function.update_of_ne hi]
  simp_rw [hstep, trinomialStepFactor_up, trinomialStepFactor_mid, trinomialStepFactor_down]; ring

private lemma condExp_comap_of_condExp_ae_eq {n k : ℕ} {μ : Measure (Fin n → Fin 3)}
    [IsFiniteMeasure μ] {f g : (Fin n → Fin 3) → ℝ} {c : ℝ}
    (hg : StronglyMeasurable[trinomialFiltration n k] g)
    (hce : μ[f | trinomialFiltration n k] =ᵐ[μ] fun w ↦ c * g w) :
    μ[f | MeasurableSpace.comap g inferInstance] =ᵐ[μ] fun w ↦ c * g w := by
  let m0 : MeasurableSpace (Fin n → Fin 3) := inferInstance
  let mg : MeasurableSpace (Fin n → Fin 3) := MeasurableSpace.comap g inferInstance
  have hmg_le : mg ≤ trinomialFiltration n k := measurable_iff_comap_le.mp hg.measurable
  have hfk_le : trinomialFiltration n k ≤ m0 := (trinomialFiltration n).le k
  have hcg_sm : StronglyMeasurable[mg] (fun w ↦ c * g w) :=
    (comap_measurable g).stronglyMeasurable.const_mul c
  exact ((condExp_condExp_of_le hmg_le hfk_le).symm.trans (condExp_congr_ae hce)).trans
    (condExp_of_stronglyMeasurable (hmg_le.trans hfk_le) hcg_sm Integrable.of_finite).eventuallyEq

/-- State-generated conditional expectation of `trinomialPrefixStock S₀ u₀ m₀ d₀ (k + 1)` given
`σ(S(t_k)) = MeasurableSpace.comap (trinomialPrefixStock S₀ u₀ m₀ d₀ k) inferInstance` (`k < n`). -/
theorem condExp_trinomialPrefixStock_comap_succ (S₀ u₀ m₀ d₀ : ℝ) {n k : ℕ} (hk : k < n)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) :
    (trinomialPathMeasure n p_u p_m p_d)[trinomialPrefixStock S₀ u₀ m₀ d₀ (k + 1) |
      MeasurableSpace.comap (trinomialPrefixStock S₀ u₀ m₀ d₀ k) inferInstance] =ᵐ[
      trinomialPathMeasure n p_u p_m p_d]
      fun w ↦ (p_u * u₀ + p_m * m₀ + p_d * d₀) * trinomialPrefixStock S₀ u₀ m₀ d₀ k w := by
  have hQprob := isProbabilityMeasure_trinomialPathMeasure (n := n) hu hm hd hsum
  exact condExp_comap_of_condExp_ae_eq (stronglyMeasurable_trinomialPrefixStock S₀ u₀ m₀ d₀ n k)
    (condExp_trinomialPrefixStock_succ S₀ u₀ m₀ d₀ hk hu hm hd hsum)

/-- No-arbitrage return identity `(\mathcal{NA})`: under
`Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀`, the conditional expectation of `S(t_{k + 1})`
given `σ(S(t_k))` equals `Real.exp (r * h) * S(t_k)` almost everywhere (`k < n`). -/
theorem condExp_trinomialPrefixStock_comap_succ_of_martingale (S₀ r h u₀ m₀ d₀ : ℝ)
    {n k : ℕ} (hk : k < n) {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d)
    (hsum : p_u + p_m + p_d = 1)
    (hmart : Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀) :
    (trinomialPathMeasure n p_u p_m p_d)[trinomialPrefixStock S₀ u₀ m₀ d₀ (k + 1) |
      MeasurableSpace.comap (trinomialPrefixStock S₀ u₀ m₀ d₀ k) inferInstance] =ᵐ[
      trinomialPathMeasure n p_u p_m p_d]
      fun w ↦ Real.exp (r * h) * trinomialPrefixStock S₀ u₀ m₀ d₀ k w := by
  simpa only [← hmart] using condExp_trinomialPrefixStock_comap_succ S₀ u₀ m₀ d₀ hk hu hm hd hsum

/-- Expected undiscounted prefix stock price equals
`S₀ * (p_u * u₀ + p_m * m₀ + p_d * d₀) ^ min k n`. -/
theorem integral_trinomialPrefixStock (S₀ u₀ m₀ d₀ : ℝ) {n : ℕ} (k : ℕ)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) :
    ∫ w, trinomialPrefixStock S₀ u₀ m₀ d₀ k w ∂(trinomialPathMeasure n p_u p_m p_d) =
      S₀ * (p_u * u₀ + p_m * m₀ + p_d * d₀) ^ min k n := by
  let Q := trinomialPathMeasure n p_u p_m p_d
  have hQprob : IsProbabilityMeasure Q := isProbabilityMeasure_trinomialPathMeasure hu hm hd hsum
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    rcases lt_or_ge k n with hk | hk
    · rw [← integral_condExp ((trinomialFiltration n).le k),
        integral_congr_ae (condExp_trinomialPrefixStock_succ S₀ u₀ m₀ d₀ hk hu hm hd hsum),
        integral_const_mul, ih, min_eq_left (Nat.succ_le_of_lt hk), min_eq_left hk.le, pow_succ]
      ring
    · rw [funext (trinomialPrefixStock_succ_of_le S₀ u₀ m₀ d₀ hk), ih,
        min_eq_right (Nat.le_succ_of_le hk), min_eq_right hk]

/-- Nonnegativity of `discountedTrinomialStock` when `0 ≤ S₀, u₀, m₀, d₀`. -/
theorem discountedTrinomialStock_nonneg {S₀ : ℝ} (hS₀ : 0 ≤ S₀) (r h : ℝ)
    {u₀ m₀ d₀ : ℝ} (hu₀ : 0 ≤ u₀) (hm₀ : 0 ≤ m₀) (hd₀ : 0 ≤ d₀) {n : ℕ} (k : ℕ)
    (w : Fin n → Fin 3) : 0 ≤ discountedTrinomialStock S₀ r h u₀ m₀ d₀ k w := by
  rw [discountedTrinomialStock_def, trinomialPrefixStock_def]
  refine mul_nonneg (Real.exp_pos _).le (mul_nonneg hS₀ (Finset.prod_nonneg fun i _ ↦ ?_))
  rw [trinomialPrefix_apply]
  rcases fin3_eq_step (w ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩) with hs | hs | hs <;> rw [hs]
  · simp [hd₀]
  · simp [hm₀]
  · simp [hu₀]

/-- Expected discounted absolute value of the trinomial stock price process (`(\mathcal{M}_1)`). -/
theorem integral_abs_discountedTrinomialStock {S₀ : ℝ} (hS₀ : 0 ≤ S₀) (r h : ℝ)
    {u₀ m₀ d₀ : ℝ} (hu₀ : 0 < u₀) (hm₀ : 0 < m₀) (hd₀ : 0 < d₀) {n : ℕ} (k : ℕ)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) :
    ∫ w, |discountedTrinomialStock S₀ r h u₀ m₀ d₀ k w| ∂(trinomialPathMeasure n p_u p_m p_d) =
      S₀ * (Real.exp (-r * h) * (p_u * u₀ + p_m * m₀ + p_d * d₀)) ^ min k n := by
  have habs : (fun w : Fin n → Fin 3 ↦ |discountedTrinomialStock S₀ r h u₀ m₀ d₀ k w|) =
      fun w ↦ Real.exp (-r * ((min k n : ℕ) : ℝ) * h) * trinomialPrefixStock S₀ u₀ m₀ d₀ k w :=
    funext fun w ↦ by
      rw [abs_of_nonneg (discountedTrinomialStock_nonneg hS₀ r h hu₀.le hm₀.le hd₀.le k w),
        discountedTrinomialStock_def]
  rw [habs, integral_const_mul, integral_trinomialPrefixStock S₀ u₀ m₀ d₀ k hu hm hd hsum,
    show Real.exp (-r * ((min k n : ℕ) : ℝ) * h) = (Real.exp (-r * h)) ^ min k n by
      rw [← Real.exp_nat_mul]; congr 1; ring, mul_pow]
  ring

private lemma condExp_discountedTrinomialStock_succ_of_eq (S₀ r h u₀ m₀ d₀ : ℝ) {n : ℕ} (k : ℕ)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1)
    (hmart : Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀) :
    (trinomialPathMeasure n p_u p_m p_d)[discountedTrinomialStock S₀ r h u₀ m₀ d₀ (k + 1) |
      trinomialFiltration n k] =ᵐ[trinomialPathMeasure n p_u p_m p_d]
      discountedTrinomialStock S₀ r h u₀ m₀ d₀ k := by
  let Q := trinomialPathMeasure n p_u p_m p_d
  have hQprob : IsProbabilityMeasure Q := isProbabilityMeasure_trinomialPathMeasure hu hm hd hsum
  let X : ℕ → (Fin n → Fin 3) → ℝ := discountedTrinomialStock S₀ r h u₀ m₀ d₀
  rcases lt_or_ge k n with hk | hk
  · have hfn : X (k + 1) = Real.exp (-r * ((k + 1 : ℕ) : ℝ) * h) •
        trinomialPrefixStock S₀ u₀ m₀ d₀ (k + 1) := funext fun w ↦ by
      change discountedTrinomialStock S₀ r h u₀ m₀ d₀ (k + 1) w = _
      rw [discountedTrinomialStock_def, min_eq_left (Nat.succ_le_of_lt hk),
        Pi.smul_apply, smul_eq_mul]
    have hsm : Q[X (k + 1) | trinomialFiltration n k] =ᵐ[Q]
        Real.exp (-r * ((k + 1 : ℕ) : ℝ) * h) • fun w ↦
          (p_u * u₀ + p_m * m₀ + p_d * d₀) * trinomialPrefixStock S₀ u₀ m₀ d₀ k w :=
      (hfn ▸ condExp_smul _ _ _).trans
        ((condExp_trinomialPrefixStock_succ S₀ u₀ m₀ d₀ hk hu hm hd hsum).const_smul _)
    refine hsm.trans (ae_of_all Q fun w ↦ ?_)
    change Real.exp (-r * ((k + 1 : ℕ) : ℝ) * h) *
        ((p_u * u₀ + p_m * m₀ + p_d * d₀) * trinomialPrefixStock S₀ u₀ m₀ d₀ k w) =
      discountedTrinomialStock S₀ r h u₀ m₀ d₀ k w
    rw [discountedTrinomialStock_def, min_eq_left hk.le, ← hmart, ← mul_assoc,
      show Real.exp (-r * ((k + 1 : ℕ) : ℝ) * h) * Real.exp (r * h) =
        Real.exp (-r * (k : ℝ) * h) by rw [← Real.exp_add]; congr 1; push_cast; ring]
  · have hfn : X (k + 1) = X k := funext fun w ↦ by
      dsimp only [X]
      rw [discountedTrinomialStock_def, discountedTrinomialStock_def,
        min_eq_right (Nat.le_succ_of_le hk), min_eq_right hk,
        trinomialPrefixStock_succ_of_le S₀ u₀ m₀ d₀ hk w]
    change Q[X (k + 1) | trinomialFiltration n k] =ᵐ[Q] X k
    rw [hfn]
    exact (condExp_of_stronglyMeasurable ((trinomialFiltration n).le k)
      (stronglyMeasurable_discountedTrinomialStock S₀ r h u₀ m₀ d₀ n k)
      Integrable.of_finite).eventuallyEq

/-- State-generated martingale condition `(\mathcal{M}_2)`: under
`Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀`, the conditional expectation of
`discountedTrinomialStock S₀ r h u₀ m₀ d₀ (k + 1)` given
`MeasurableSpace.comap (discountedTrinomialStock S₀ r h u₀ m₀ d₀ k) inferInstance` equals
`discountedTrinomialStock S₀ r h u₀ m₀ d₀ k` almost everywhere. -/
theorem condExp_discountedTrinomialStock_comap_succ (S₀ r h u₀ m₀ d₀ : ℝ) {n : ℕ} (k : ℕ)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1)
    (hmart : Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀) :
    (trinomialPathMeasure n p_u p_m p_d)[discountedTrinomialStock S₀ r h u₀ m₀ d₀ (k + 1) |
      MeasurableSpace.comap (discountedTrinomialStock S₀ r h u₀ m₀ d₀ k) inferInstance] =ᵐ[
      trinomialPathMeasure n p_u p_m p_d] discountedTrinomialStock S₀ r h u₀ m₀ d₀ k := by
  have hQprob := isProbabilityMeasure_trinomialPathMeasure (n := n) hu hm hd hsum
  simpa only [one_mul] using condExp_comap_of_condExp_ae_eq (c := 1)
    (stronglyMeasurable_discountedTrinomialStock S₀ r h u₀ m₀ d₀ n k)
    (by simpa only [one_mul] using
      condExp_discountedTrinomialStock_succ_of_eq S₀ r h u₀ m₀ d₀ k hu hm hd hsum hmart)

/-- **Martingale Characterization Theorem**: for `0 < S₀, u₀, m₀, d₀`, `1 ≤ n`, and normalized
nonnegative probabilities `p_u, p_m, p_d`, `discountedTrinomialStock S₀ r h u₀ m₀ d₀` is a
`(trinomialFiltration n, Q)`-martingale iff `Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀`. -/
theorem martingale_discountedTrinomialStock_iff {S₀ : ℝ} (hS₀ : 0 < S₀) (r h : ℝ)
    {u₀ m₀ d₀ : ℝ} (hu₀ : 0 < u₀) (hm₀ : 0 < m₀) (hd₀ : 0 < d₀) {n : ℕ} (hn : 1 ≤ n)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) :
    MeasureTheory.Martingale (discountedTrinomialStock S₀ r h u₀ m₀ d₀)
        (trinomialFiltration n) (trinomialPathMeasure n p_u p_m p_d) ↔
      Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀ := by
  let Q := trinomialPathMeasure n p_u p_m p_d
  have hQprob : IsProbabilityMeasure Q := isProbabilityMeasure_trinomialPathMeasure hu hm hd hsum
  let X : ℕ → (Fin n → Fin 3) → ℝ := discountedTrinomialStock S₀ r h u₀ m₀ d₀
  refine ⟨fun hM ↦ ?_, fun hmart ↦ martingale_nat
    (stronglyMeasurable_discountedTrinomialStock S₀ r h u₀ m₀ d₀ n) (fun _ ↦ Integrable.of_finite)
    fun k ↦
      (condExp_discountedTrinomialStock_succ_of_eq S₀ r h u₀ m₀ d₀ k hu hm hd hsum hmart).symm⟩
  have habs1 : (fun w ↦ |X 1 w|) = X 1 := funext fun w ↦
    abs_of_nonneg (discountedTrinomialStock_nonneg hS₀.le r h hu₀.le hm₀.le hd₀.le 1 w)
  have hia := integral_abs_discountedTrinomialStock hS₀.le r h hu₀ hm₀ hd₀ (n := n) 1 hu hm hd hsum
  have heq_int : ∫ w, X 1 w ∂Q = ∫ w, X 0 w ∂Q := by
    rw [← integral_condExp ((trinomialFiltration n).le 0)]
    exact integral_congr_ae (hM.condExp_ae_eq (Nat.zero_le 1))
  rw [← habs1, hia, min_eq_left hn, pow_one, show ∫ w, X 0 w ∂Q = S₀ by simp [X, Q]] at heq_int
  have hmul1 : Real.exp (-r * h) * (p_u * u₀ + p_m * m₀ + p_d * d₀) = 1 :=
    mul_left_cancel₀ hS₀.ne' (by simpa [mul_one] using heq_int)
  calc Real.exp (r * h)
      = Real.exp (r * h) * (Real.exp (-r * h) * (p_u * u₀ + p_m * m₀ + p_d * d₀)) := by
        rw [hmul1, mul_one]
    _ = (Real.exp (r * h) * Real.exp (-r * h)) * (p_u * u₀ + p_m * m₀ + p_d * d₀) := by ring
    _ = p_u * u₀ + p_m * m₀ + p_d * d₀ := by
        rw [← Real.exp_add, show r * h + -r * h = 0 by ring, Real.exp_zero, one_mul]

/-- Characterization of `ProbabilityTheory.IsEquivalentMartingaleMeasure` for a positive risk-
neutral trinomial path measure `Q = trinomialPathMeasure n q_u q_m q_d` relative to a positive
physical trinomial path measure `P = trinomialPathMeasure n p_u p_m p_d`. -/
theorem isEquivalentMartingaleMeasure_trinomial_iff {S₀ : ℝ} (hS₀ : 0 < S₀) (r h : ℝ)
    {u₀ m₀ d₀ : ℝ} (hu₀ : 0 < u₀) (hm₀ : 0 < m₀) (hd₀ : 0 < d₀) {n : ℕ} (hn : 1 ≤ n)
    {p_u p_m p_d q_u q_m q_d : ℝ} (hpu : 0 < p_u) (hpm : 0 < p_m) (hpd : 0 < p_d)
    (hqu : 0 < q_u) (hqm : 0 < q_m) (hqd : 0 < q_d) (hqsum : q_u + q_m + q_d = 1) :
    ProbabilityTheory.IsEquivalentMartingaleMeasure (trinomialFiltration n)
        (trinomialPathMeasure n p_u p_m p_d) (trinomialPathMeasure n q_u q_m q_d) n
        (fun k _ ↦ Real.exp (r * ((min k n : ℕ) : ℝ) * h))
        (fun _ : Unit ↦ trinomialPrefixStock S₀ u₀ m₀ d₀) ↔
      Real.exp (r * h) = q_u * u₀ + q_m * m₀ + q_d * d₀ := by
  have hdisc : ∀ k, ProbabilityTheory.discountedAssetPrice
      (fun m (_ : Fin n → Fin 3) ↦ Real.exp (r * ((min m n : ℕ) : ℝ) * h))
      (fun _ : Unit ↦ trinomialPrefixStock S₀ u₀ m₀ d₀) () k =
      discountedTrinomialStock S₀ r h u₀ m₀ d₀ k := fun k ↦ funext fun w ↦ by
    rw [ProbabilityTheory.discountedAssetPrice_apply, discountedTrinomialStock_def,
      div_eq_mul_inv, ← Real.exp_neg, show -(r * ((min k n : ℕ) : ℝ) * h) =
        -r * ((min k n : ℕ) : ℝ) * h by ring, mul_comm]
  have hac := mutuallyAbsolutelyContinuous_trinomialPathMeasure n hqu hqm hqd hpu hpm hpd
  have hQprob := isProbabilityMeasure_trinomialPathMeasure (n := n) hqu.le hqm.le hqd.le hqsum
  refine ⟨fun hemm ↦ (martingale_discountedTrinomialStock_iff hS₀ r h hu₀ hm₀ hd₀ hn
    hqu.le hqm.le hqd.le hqsum).mp (martingale_nat
      (stronglyMeasurable_discountedTrinomialStock S₀ r h u₀ m₀ d₀ n)
      (fun _ ↦ Integrable.of_finite) fun k ↦ ?_), fun hmart ↦ ?_⟩
  · rcases lt_or_ge k n with hk | hk
    · have hce := hemm.condExp_discountedAssetPrice () hk
      rw [hdisc (k + 1), hdisc k] at hce; exact hce.symm
    · have hfn : discountedTrinomialStock S₀ r h u₀ m₀ d₀ (k + 1) =
          discountedTrinomialStock S₀ r h u₀ m₀ d₀ k := funext fun w ↦ by
        rw [discountedTrinomialStock_def, discountedTrinomialStock_def,
          min_eq_right (Nat.le_succ_of_le hk), min_eq_right hk,
          trinomialPrefixStock_succ_of_le S₀ u₀ m₀ d₀ hk w]
      rw [hfn, condExp_of_stronglyMeasurable ((trinomialFiltration n).le k)
        (stronglyMeasurable_discountedTrinomialStock S₀ r h u₀ m₀ d₀ n k) Integrable.of_finite]
  · rw [ProbabilityTheory.isEquivalentMartingaleMeasure_iff]
    refine ⟨hQprob, hac.2, hac.1, fun _ k _ ↦ ?_, fun _ _ _ ↦ Integrable.of_finite, fun _ k _ ↦ ?_⟩
    · rw [hdisc k]; exact stronglyMeasurable_discountedTrinomialStock S₀ r h u₀ m₀ d₀ n k
    · rw [hdisc (k + 1), hdisc k]
      exact condExp_discountedTrinomialStock_succ_of_eq S₀ r h u₀ m₀ d₀ k
        hqu.le hqm.le hqd.le hqsum hmart

/-- Under `Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀`, the expected discounted absolute
stock price equals `S₀` at every step `k` (`(\mathcal{M}_1)`). -/
theorem integral_abs_discountedTrinomialStock_of_martingale {S₀ : ℝ} (hS₀ : 0 ≤ S₀) (r h : ℝ)
    {u₀ m₀ d₀ : ℝ} (hu₀ : 0 < u₀) (hm₀ : 0 < m₀) (hd₀ : 0 < d₀) {n : ℕ} (k : ℕ)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1)
    (hmart : Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀) :
    ∫ w, |discountedTrinomialStock S₀ r h u₀ m₀ d₀ k w| ∂(trinomialPathMeasure n p_u p_m p_d) =
      S₀ := by
  rw [integral_abs_discountedTrinomialStock hS₀ r h hu₀ hm₀ hd₀ k hu hm hd hsum, ← hmart,
    ← Real.exp_add, show -r * h + r * h = 0 by ring, Real.exp_zero, one_pow, mul_one]

/-- Explicit upward risk-neutral probability for given middle probability `p_m`. -/
noncomputable def calibratedTrinomialUpProb (r h u₀ m₀ d₀ p_m : ℝ) : ℝ :=
  (Real.exp (r * h) - m₀ * p_m - d₀ * (1 - p_m)) / (u₀ - d₀)

/-- Definitional formula for `calibratedTrinomialUpProb`. -/
@[grind =] theorem calibratedTrinomialUpProb_def (r h u₀ m₀ d₀ p_m : ℝ) :
    calibratedTrinomialUpProb r h u₀ m₀ d₀ p_m =
      (Real.exp (r * h) - m₀ * p_m - d₀ * (1 - p_m)) / (u₀ - d₀) := by rfl

/-- Explicit downward risk-neutral probability for given middle probability `p_m`. -/
noncomputable def calibratedTrinomialDownProb (r h u₀ m₀ d₀ p_m : ℝ) : ℝ :=
  (u₀ * (1 - p_m) + m₀ * p_m - Real.exp (r * h)) / (u₀ - d₀)

/-- Definitional formula for `calibratedTrinomialDownProb`. -/
@[grind =] theorem calibratedTrinomialDownProb_def (r h u₀ m₀ d₀ p_m : ℝ) :
    calibratedTrinomialDownProb r h u₀ m₀ d₀ p_m =
      (u₀ * (1 - p_m) + m₀ * p_m - Real.exp (r * h)) / (u₀ - d₀) := by rfl

/-- **Risk-Neutral Probability Calibration**: given `d₀ < Real.exp (r * h) < u₀` and `0 ≤ p_m < 1`
satisfying `d₀ * (1 - p_m) + m₀ * p_m ≤ Real.exp (r * h) ≤ u₀ * (1 - p_m) + m₀ * p_m`, there
exist explicit `p_u, p_d ≥ 0` with `p_u + p_m + p_d = 1`, `0 < p_u + p_d`, and
`Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀`. -/
theorem exists_riskNeutral_trinomialProbs {r h u₀ m₀ d₀ p_m : ℝ}
    (hd_lt : d₀ < Real.exp (r * h)) (hlt_u : Real.exp (r * h) < u₀)
    (hpm0 : 0 ≤ p_m) (hpm1 : p_m < 1)
    (hlow : d₀ * (1 - p_m) + m₀ * p_m ≤ Real.exp (r * h))
    (hhigh : Real.exp (r * h) ≤ u₀ * (1 - p_m) + m₀ * p_m) :
    ∃ p_u p_d : ℝ, 0 ≤ p_u ∧ 0 ≤ p_m ∧ 0 ≤ p_d ∧ p_u + p_m + p_d = 1 ∧ 0 < p_u + p_d ∧
      Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀ := by
  have hud : 0 < u₀ - d₀ := sub_pos.mpr (hd_lt.trans hlt_u)
  refine ⟨calibratedTrinomialUpProb r h u₀ m₀ d₀ p_m, calibratedTrinomialDownProb r h u₀ m₀ d₀ p_m,
    div_nonneg (by linarith) hud.le, hpm0, div_nonneg (by linarith) hud.le, ?_, ?_, ?_⟩
  · simp only [calibratedTrinomialUpProb_def, calibratedTrinomialDownProb_def]
    field_simp [hud.ne']; ring
  · simp only [calibratedTrinomialUpProb_def, calibratedTrinomialDownProb_def]
    rw [← add_div]; exact div_pos (by nlinarith) hud
  · simp only [calibratedTrinomialUpProb_def, calibratedTrinomialDownProb_def]
    field_simp [hud.ne']; ring

end FiltrationAndMartingale

section Asymptotics

/-- Single-step discounted expected stock factor
`Real.exp (-r * h) * (p_u * u₀ + p_m * m₀ + p_d * d₀)` for the `c`-parameterized trinomial tree. -/
noncomputable def trinomialMartingaleLHS (r σ c h : ℝ) : ℝ :=
  Real.exp (-r * h) * (trinomialUpProb c * trinomialUpFactor r σ h c +
    trinomialMidProb c * trinomialMidFactor r σ h +
    trinomialDownProb c * trinomialDownFactor r σ h c)

/-- Definitional formula for `trinomialMartingaleLHS`. -/
@[grind =] theorem trinomialMartingaleLHS_def (r σ c h : ℝ) :
    trinomialMartingaleLHS r σ c h =
      Real.exp (-r * h) * (trinomialUpProb c * trinomialUpFactor r σ h c +
        trinomialMidProb c * trinomialMidFactor r σ h +
        trinomialDownProb c * trinomialDownFactor r σ h c) := by rfl

/-- Single-step martingale gap `trinomialMartingaleLHS r σ c h - 1`. -/
noncomputable def trinomialMartingaleGap (r σ c h : ℝ) : ℝ := trinomialMartingaleLHS r σ c h - 1

/-- Definitional formula for `trinomialMartingaleGap`. -/
@[grind =] theorem trinomialMartingaleGap_def (r σ c h : ℝ) :
    trinomialMartingaleGap r σ c h = trinomialMartingaleLHS r σ c h - 1 := by rfl

/-- As `h → 0`, `trinomialMartingaleLHS r σ c h → 1` for every `c ≠ 0`. -/
theorem tendsto_trinomialMartingaleLHS_one (r σ c : ℝ) (hc : c ≠ 0) :
    Tendsto (trinomialMartingaleLHS r σ c) (𝓝 0) (𝓝 1) := by
  have hmul : ∀ a : ℝ, Tendsto (fun h : ℝ ↦ a * h) (𝓝 0) (𝓝 0) := fun a ↦ by
    simpa using (continuous_id.const_mul a).tendsto 0
  have hsqrt : Tendsto (fun h : ℝ ↦ Real.sqrt (c * h)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp (hmul c)
  have hexp : ∀ {f : ℝ → ℝ}, Tendsto f (𝓝 0) (𝓝 0) →
      Tendsto (fun h : ℝ ↦ Real.exp (f h)) (𝓝 0) (𝓝 1) := fun {f} hf ↦ by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hf
  have hlin := hmul (r - σ ^ 2 / 2)
  have hu : Tendsto (fun h : ℝ ↦ trinomialUpFactor r σ h c) (𝓝 0) (𝓝 1) := by
    simp_rw [trinomialUpFactor_def, trinomialUpLog_def]
    exact hexp (by simpa using hlin.add (hsqrt.const_mul σ))
  have hm : Tendsto (fun h : ℝ ↦ trinomialMidFactor r σ h) (𝓝 0) (𝓝 1) := by
    simp_rw [trinomialMidFactor_def, trinomialMidLog_def]; exact hexp hlin
  have hd : Tendsto (fun h : ℝ ↦ trinomialDownFactor r σ h c) (𝓝 0) (𝓝 1) := by
    simp_rw [trinomialDownFactor_def, trinomialDownLog_def]
    exact hexp (by simpa using hlin.sub (hsqrt.const_mul σ))
  have hcomb : Tendsto (trinomialMartingaleLHS r σ c) (𝓝 0)
      (𝓝 (1 * (trinomialUpProb c * 1 + trinomialMidProb c * 1 + trinomialDownProb c * 1))) := by
    rw [funext (trinomialMartingaleLHS_def r σ c)]
    exact (hexp (hmul (-r))).mul (((hu.const_mul (trinomialUpProb c)).add
      (hm.const_mul (trinomialMidProb c))).add (hd.const_mul (trinomialDownProb c)))
  rwa [show (1 : ℝ) * (trinomialUpProb c * 1 + trinomialMidProb c * 1 +
    trinomialDownProb c * 1) = 1 by simpa using trinomialUpProb_add_mid_add_down hc] at hcomb

/-- As `h → 0`, `trinomialMartingaleGap r σ c h → 0` for every `c ≠ 0`. -/
theorem tendsto_trinomialMartingaleGap_zero (r σ c : ℝ) (hc : c ≠ 0) :
    Tendsto (trinomialMartingaleGap r σ c) (𝓝 0) (𝓝 0) := by
  rw [funext (trinomialMartingaleGap_def r σ c)]
  simpa only [sub_self] using (tendsto_trinomialMartingaleLHS_one r σ c hc).sub_const 1

/-- Along `h = T / n`, `trinomialMartingaleLHS r σ c (T / n) → 1` as `n → ∞` for `c ≠ 0`. -/
theorem tendsto_trinomialMartingaleLHS_div_nat (r σ c T : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ trinomialMartingaleLHS r σ c (T / n)) atTop (𝓝 1) :=
  (tendsto_trinomialMartingaleLHS_one r σ c hc).comp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Along `h = T / n`, `trinomialMartingaleGap r σ c (T / n) → 0` as `n → ∞` for `c ≠ 0`. -/
theorem tendsto_trinomialMartingaleGap_div_nat (r σ c T : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ trinomialMartingaleGap r σ c (T / n)) atTop (𝓝 0) :=
  (tendsto_trinomialMartingaleGap_zero r σ c hc).comp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Exact hyperbolic-cosine identity for `trinomialMartingaleLHS` when `c ≠ 0`. -/
theorem trinomialMartingaleLHS_eq_cosh (r σ : ℝ) {c : ℝ} (hc : c ≠ 0) (h : ℝ) :
    trinomialMartingaleLHS r σ c h = Real.exp (-(σ ^ 2 * h / 2)) *
      ((1 - 1 / c) + (1 / c) * Real.cosh (σ * Real.sqrt (c * h))) := by
  let u : ℝ := σ * Real.sqrt (c * h)
  have hexp : ∀ y : ℝ, Real.exp (-r * h) * Real.exp ((r - σ ^ 2 / 2) * h + y) =
      Real.exp (-(σ ^ 2 * h / 2)) * Real.exp y := fun y ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [trinomialMartingaleLHS_def, trinomialUpProb_def, trinomialMidProb_def,
    trinomialDownProb_def, trinomialUpFactor_def, trinomialMidFactor_def,
    trinomialDownFactor_def, trinomialUpLog_def, trinomialMidLog_def, trinomialDownLog_def,
    mul_add, mul_add]
  have h1 : Real.exp (-r * h) * (1 / (2 * c) * Real.exp ((r - σ ^ 2 / 2) * h + u)) =
      1 / (2 * c) * (Real.exp (-(σ ^ 2 * h / 2)) * Real.exp u) := by
    rw [← mul_assoc, mul_comm (Real.exp (-r * h)), mul_assoc, hexp u]
  have h2 : Real.exp (-r * h) * ((1 - 1 / c) * Real.exp ((r - σ ^ 2 / 2) * h)) =
      (1 - 1 / c) * Real.exp (-(σ ^ 2 * h / 2)) := by
    have h0 := hexp 0; rw [add_zero, Real.exp_zero, mul_one] at h0
    rw [← mul_assoc, mul_comm (Real.exp (-r * h)), mul_assoc, h0]
  have h3 : Real.exp (-r * h) * (1 / (2 * c) * Real.exp ((r - σ ^ 2 / 2) * h - u)) =
      1 / (2 * c) * (Real.exp (-(σ ^ 2 * h / 2)) * Real.exp (-u)) := by
    rw [← mul_assoc, mul_comm (Real.exp (-r * h)), mul_assoc, sub_eq_add_neg, hexp (-u)]
  rw [h1, h2, h3, Real.cosh_eq]; field_simp [hc]; ring

/-- Re-parameterized hyperbolic-cosine identity in terms of `u = σ * Real.sqrt (c * h)`. -/
theorem trinomialMartingaleLHS_sq (r σ : ℝ) {c h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) :
    let u : ℝ := σ * Real.sqrt (c * h)
    trinomialMartingaleLHS r σ c h =
      Real.exp (-u ^ 2 / (2 * c)) * (1 + (Real.cosh u - 1) / c) := by
  intro u; rw [trinomialMartingaleLHS_eq_cosh r σ hc.ne' h]
  have hu2 : u ^ 2 = c * σ ^ 2 * h := by
    dsimp only [u]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hc.le hh)]; ring
  rw [show -(σ ^ 2 * h / 2) = -u ^ 2 / (2 * c) by rw [hu2]; field_simp [hc.ne']]
  congr 1; field_simp [hc.ne']; ring

private lemma abs_exp_sub_poly5_le (x : ℝ) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)| ≤
      x ^ 6 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 6
  have hsum : (∑ m ∈ Finset.range 6, (x : ℂ) ^ m / (Nat.factorial m : ℂ)) =
      ((1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_sub] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  rwa [show |x| ^ 6 = x ^ 6 by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]] at h

private lemma abs_exp_sub_poly2_le (x : ℝ) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 3
  have hsum : (∑ m ∈ Finset.range 3, (x : ℂ) ^ m / (Nat.factorial m : ℂ)) =
      ((1 + x + x ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_sub] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

private lemma abs_cosh_sub_poly4_le (u : ℝ) :
    |Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)| ≤ u ^ 6 * Real.exp |u| := by
  rw [Real.cosh_eq, show (Real.exp u + Real.exp (-u)) / 2 - (1 + u ^ 2 / 2 + u ^ 4 / 24) =
      ((Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120)) +
       (Real.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6 +
         (-u) ^ 4 / 24 + (-u) ^ 5 / 120))) / 2 by ring,
    abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have h1 := abs_exp_sub_poly5_le u; have h2 := abs_exp_sub_poly5_le (-u)
  rw [abs_neg, show (-u) ^ 6 = u ^ 6 by ring] at h2
  linarith [abs_add_le
    (Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120))
    (Real.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6 + (-u) ^ 4 / 24 + (-u) ^ 5 / 120))]

/-- Explicit non-asymptotic cubic remainder bound for the `h ^ 2` Taylor expansion of
`trinomialMartingaleGap r σ c h` on `0 ≤ h ≤ 1` when `0 < c`. -/
theorem abs_trinomialMartingaleGap_sub_sq_le (r σ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 →
      |trinomialMartingaleGap r σ c h - ((c - 3) / 24) * σ ^ 4 * h ^ 2| ≤ C * h ^ 3 := by
  let C : ℝ := c ^ 2 * σ ^ 6 * Real.exp (|σ| * Real.sqrt c) +
    (σ ^ 6 / 8) * Real.exp (σ ^ 2 / 2) * (1 + σ ^ 2 / 2 + c * σ ^ 4 / 24) +
    (|c - 3| / 48 * σ ^ 6 + c / 192 * σ ^ 8)
  refine ⟨C, by dsimp only [C]; positivity, fun {h} hh0 hh1 ↦ ?_⟩
  let u : ℝ := σ * Real.sqrt (c * h); let a : ℝ := -(σ ^ 2 * h / 2)
  let M : ℝ := (1 - 1 / c) + (1 / c) * Real.cosh u
  let M₀ : ℝ := 1 + (σ ^ 2 / 2) * h + (c * σ ^ 4 / 24) * h ^ 2; let E₀ : ℝ := 1 + a + a ^ 2 / 2
  have hu2 : u ^ 2 = c * σ ^ 2 * h := by
    dsimp only [u]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hc.le hh0)]; ring
  have hu4 : u ^ 4 = c ^ 2 * σ ^ 4 * h ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]; ring
  have hu6 : u ^ 6 = c ^ 3 * σ ^ 6 * h ^ 3 := by rw [show u ^ 6 = (u ^ 2) ^ 3 by ring, hu2]; ring
  have hu_le : |u| ≤ |σ| * Real.sqrt c := by
    dsimp only [u]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (abs_nonneg σ)
  have hMM₀ : |M - M₀| ≤ c ^ 2 * σ ^ 6 * Real.exp (|σ| * Real.sqrt c) * h ^ 3 := by
    rw [show M - M₀ = (1 / c) * (Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)) by
      dsimp only [M, M₀]; rw [hu2, hu4]; field_simp [hc.ne']; ring,
      abs_mul, abs_of_pos (one_div_pos.mpr hc)]
    calc (1 / c) * |Real.cosh u - (1 + u ^ 2 / 2 + u ^ 4 / 24)|
        ≤ (1 / c) * (u ^ 6 * Real.exp |u|) :=
          mul_le_mul_of_nonneg_left (abs_cosh_sub_poly4_le u) (one_div_pos.mpr hc).le
      _ ≤ (1 / c) * (c ^ 3 * σ ^ 6 * h ^ 3 * Real.exp (|σ| * Real.sqrt c)) := by rw [hu6]; gcongr
      _ = c ^ 2 * σ ^ 6 * Real.exp (|σ| * Real.sqrt c) * h ^ 3 := by field_simp [hc.ne']
  have hexp_le : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr (by
    dsimp only [a]; linarith [mul_nonneg (sq_nonneg σ) hh0])
  have ha_abs : |a| = (σ ^ 2 / 2) * h := by
    dsimp only [a]; rw [abs_neg, abs_of_nonneg (by positivity)]; ring
  have hEE₀ : |Real.exp a - E₀| ≤ (σ ^ 6 / 8) * Real.exp (σ ^ 2 / 2) * h ^ 3 := by
    calc |Real.exp a - E₀| ≤ |a| ^ 3 * Real.exp |a| := abs_exp_sub_poly2_le a
      _ = (σ ^ 6 / 8) * Real.exp ((σ ^ 2 / 2) * h) * h ^ 3 := by rw [ha_abs]; ring
      _ ≤ (σ ^ 6 / 8) * Real.exp (σ ^ 2 / 2) * h ^ 3 := by gcongr; nlinarith [sq_nonneg σ]
  have hM₀_bound : |M₀| ≤ 1 + σ ^ 2 / 2 + c * σ ^ 4 / 24 := by
    rw [abs_of_nonneg (by dsimp only [M₀]; positivity)]; dsimp only [M₀]
    nlinarith [sq_nonneg σ, mul_nonneg hc.le (by positivity : 0 ≤ σ ^ 4),
      show h ^ 2 ≤ 1 by nlinarith]
  have hpoly_bound : |E₀ * M₀ - 1 - ((c - 3) / 24) * σ ^ 4 * h ^ 2| ≤
      (|c - 3| / 48 * σ ^ 6 + c / 192 * σ ^ 8) * h ^ 3 := by
    rw [show E₀ * M₀ - 1 - ((c - 3) / 24) * σ ^ 4 * h ^ 2 =
      -((c - 3) / 48) * σ ^ 6 * h ^ 3 + (c / 192) * σ ^ 8 * h ^ 4 by dsimp only [E₀, M₀, a]; ring]
    have hh4 : h ^ 4 ≤ h ^ 3 := by nlinarith [pow_nonneg hh0 3]
    have hσ6 : 0 ≤ σ ^ 6 := by positivity
    have hσ8 : 0 ≤ σ ^ 8 := by positivity
    have h1 : |-((c - 3) / 48) * σ ^ 6 * h ^ 3| = (|c - 3| / 48) * σ ^ 6 * h ^ 3 := by
      rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 48),
        abs_of_nonneg hσ6, abs_of_nonneg (pow_nonneg hh0 3)]
    have h2 : |(c / 192) * σ ^ 8 * h ^ 4| = (c / 192) * σ ^ 8 * h ^ 4 := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hc, abs_of_pos (by norm_num : (0 : ℝ) < 192),
        abs_of_nonneg hσ8, abs_of_nonneg (pow_nonneg hh0 4)]
    have hle2 : (c / 192) * σ ^ 8 * h ^ 4 ≤ (c / 192) * σ ^ 8 * h ^ 3 := by gcongr
    linarith [abs_add_le (-((c - 3) / 48) * σ ^ 6 * h ^ 3) ((c / 192) * σ ^ 8 * h ^ 4)]
  rw [show trinomialMartingaleGap r σ c h - ((c - 3) / 24) * σ ^ 4 * h ^ 2 =
      Real.exp a * (M - M₀) + (Real.exp a - E₀) * M₀ +
        (E₀ * M₀ - 1 - ((c - 3) / 24) * σ ^ 4 * h ^ 2) by
      rw [trinomialMartingaleGap_def, trinomialMartingaleLHS_eq_cosh r σ hc.ne' h]; ring]
  have ht1 : |Real.exp a * (M - M₀)| ≤ c ^ 2 * σ ^ 6 * Real.exp (|σ| * Real.sqrt c) * h ^ 3 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos a)]
    exact (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)).trans (by simpa using hMM₀)
  have ht2 : |(Real.exp a - E₀) * M₀| ≤
      (σ ^ 6 / 8) * Real.exp (σ ^ 2 / 2) * (1 + σ ^ 2 / 2 + c * σ ^ 4 / 24) * h ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hEE₀ hM₀_bound (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hCeq : C * h ^ 3 = c ^ 2 * σ ^ 6 * Real.exp (|σ| * Real.sqrt c) * h ^ 3 +
      (σ ^ 6 / 8) * Real.exp (σ ^ 2 / 2) * (1 + σ ^ 2 / 2 + c * σ ^ 4 / 24) * h ^ 3 +
      (|c - 3| / 48 * σ ^ 6 + c / 192 * σ ^ 8) * h ^ 3 := by dsimp only [C]; ring
  linarith [abs_add_le (Real.exp a * (M - M₀) + (Real.exp a - E₀) * M₀)
    (E₀ * M₀ - 1 - ((c - 3) / 24) * σ ^ 4 * h ^ 2),
    abs_add_le (Real.exp a * (M - M₀)) ((Real.exp a - E₀) * M₀)]

/-- **Asymptotic `O(h ^ 3)` Remainder Expansion**: for any `0 < c`,
`trinomialMartingaleGap r σ c h - ((c - 3) / 24) * σ ^ 4 * h ^ 2 = O(h ^ 3)` as `h → 0⁺`. -/
theorem trinomialMartingaleGap_asymptotic_sq (r σ : ℝ) {c : ℝ} (hc : 0 < c) :
    (fun h : ℝ ↦ trinomialMartingaleGap r σ c h - ((c - 3) / 24) * σ ^ 4 * h ^ 2)
      =O[𝓝[≥] 0] (fun h : ℝ ↦ h ^ 3) := by
  obtain ⟨C, _, hbound⟩ := abs_trinomialMartingaleGap_sub_sq_le r σ hc
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun h hh1 hh0 ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hh0] at hh1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh0 3)] using hbound hh0 hh1.le

/-- **General Second-Order Martingale Gap Rate**: for any `0 < c`,
`trinomialMartingaleGap r σ c h = O(h ^ 2)` as `h → 0⁺`. -/
theorem trinomialMartingaleGap_isBigO_sq (r σ : ℝ) {c : ℝ} (hc : 0 < c) :
    trinomialMartingaleGap r σ c =O[𝓝[≥] 0] (fun h : ℝ ↦ h ^ 2) := by
  have hcube_sq : (fun h : ℝ ↦ h ^ 3) =O[𝓝[≥] 0] (fun h : ℝ ↦ h ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨1, zero_lt_one, fun h hh1 hh0 ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hh0] at hh1
    simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (pow_nonneg hh0 3),
      abs_of_nonneg (pow_nonneg hh0 2)]; nlinarith [sq_nonneg h]
  have hsum := ((trinomialMartingaleGap_asymptotic_sq r σ hc).trans hcube_sq).add
    ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) _).const_mul_left (((c - 3) / 24) * σ ^ 4))
  convert hsum using 1; funext h; ring

/-- **Cubature `O(h ^ 3)` Martingale-Gap Cancellation (`c = 3`)**: for the degree-5 Wiener cubature
tree (`c = 3`), the `O(h ^ 2)` martingale gap cancels identically and
`trinomialMartingaleGap r σ 3 h = O(h ^ 3)` as `h → 0⁺`. -/
theorem trinomialMartingaleGap_three_isBigO_cube (r σ : ℝ) :
    trinomialMartingaleGap r σ 3 =O[𝓝[≥] 0] (fun h : ℝ ↦ h ^ 3) := by
  simpa only [sub_self, zero_div, zero_mul, sub_zero] using
    trinomialMartingaleGap_asymptotic_sq r σ (by norm_num : (0 : ℝ) < 3)

end Asymptotics

end Papers.arxiv_2204_10692
