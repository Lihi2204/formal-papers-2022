module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Durmić, Alex Han, Pamela E. Harris,
   Rodrigo Ribeiro, Mei Yin, "Probabilistic Parking Functions", arXiv:2211.00536
   (arXiv:2211.00536v1), arXiv math.CO, https://arxiv.org/abs/2211.00536v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2211_00536.Invariance

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lucky/Unlucky Cars, OEIS A220884 Polynomials, and the Weighted Pascal Recurrence

Formalizes lucky/unlucky car expectations, generating polynomials, Stirling asymptotics,
counterexamples and sharp repairs, and weighted Pascal recurrences (`arXiv:2211.00536v1`).

## Main declarations

* `Papers.arxiv_2211_00536.leadingPrefPrefixFinset`, `expectedPartialUnlucky`,
  `expectedPartialUnluckyZ`, `expectedCircleUnlucky`, `expectedCircleUnlucky_eq_cond_real`,
  `expectedPartialUnlucky_indep_p`, `expectedPartialUnlucky_rec`, `expectedPartialUnluckyZ_rec`:
  partial/full circular unlucky expectations, conditional law, and weighted Pascal recurrence.
* `Papers.arxiv_2211_00536.oeisGeneratingPoly`, `oeisGeneratingPoly_eq_sum`,
  `unluckyCircleFormula`, `expectedCircleUnlucky_eq_formula`,
  `unluckyCircleFormula_zero_div_pow_tendsto`, `sum_univ_circleUnluckyCount_eq`,
  `sum_oneWayAllPark_unluckyCount_eq`, `sum_parkingFunctions_X_pow_luckyCount`:
  OEIS A220884 polynomial, sum-of-products law, Stirling limit, Pollak coupling, Diaconis–Hicks.
* `Papers.arxiv_2211_00536.unluckyOneWayFormula`, `oneWayUnluckyFormula_counterexample_fin3`,
  `sum_circle_fin_unluckyCount_eq`, `oeisA071208Poly`, `unluckyOneWayFormula_generatingPoly`,
  `oeisA071208Poly_eq_sum_stirlingFirst`:
  `n = 3, k = 2` counterexample, circular `[n]^n` repair, OEIS A071208 / Stirling identity.
* `Papers.arxiv_2211_00536.expectedPartialUnlucky_four_three_one`,
  `expectedPartialUnlucky_self_eq_formula`, `oeisTableFin6`, `pascalTableFin5`,
  `weightedPascalTableFin5`: sample value, limiting-row identities, and explicit triangular arrays.

## Source correspondence

* `ms.tex` (`arXiv:2211.00536v1`):
  `\label{section:relatedresults}`,
  `\eqref{eqn:sumsofprods}`, `\eqref{eqn:generating-one-way}`, `\label{tab:triangular}`
  (`triangular.tex`),
  `\eqref{eqn:weightedpascal}`, `\eqref{eqn:pascal}`, `\label{tab:pascal}` (`pascals.tex`),
  `\label{tab:pascalweighted}` (`weightedpascal.tex`), `\eqref{eq:last}`.

## Formalization Notes

* `\label{coral:generating-one-way}` (`\eqref{eqn:generating-one-way}`): `\mathcal{U}_n(k)`
  assumes `i - 1` occupied spots on a one-way street `Fin n`, ignoring exiting cars: at
  `n = 3, k = 2`, `unluckyOneWayFormula 3 2 = 6` vs. `5` on `[3]^3` and `2` on `OneWayAllPark` for
  all `p ∈ [0, 1]` (`oneWayUnluckyFormula_counterexample_fin3`). Sharp repairs: circular `Fin n`
  (`sum_circle_fin_unluckyCount_eq`) and `OneWayAllPark` (`sum_oneWayAllPark_unluckyCount_eq`).
* `\label{subsection:pascal}`: `\eqref{eqn:weightedpascal}` reduces to `\eqref{eqn:pascal}` iff
  `n = 1, i = 2`; at `n = 3, i = 2` (`n - i = 1`) the first weight is `3`
  (`weightedPascal_weights_eq_one_iff`).
-/

namespace Papers.arxiv_2211_00536

public section

open scoped ENNReal ProbabilityTheory Topology
open Combinatorics Filter MeasureTheory Polynomial

/-! ### Partial and full circular unlucky expectations and the operational recurrence -/

/-- Finset of partial vectors `α : Fin i → Fin (n + 1)` with car `0` preferring spot `a`. -/
def leadingPrefPrefixFinset (n i : ℕ) (a : Fin (n + 1)) : Finset (Fin i → Fin (n + 1)) :=
  if hi : 1 ≤ i then Finset.univ.filter (fun α ↦ α ⟨0, hi⟩ = a) else ∅

/-- Definitional unfolding of `leadingPrefPrefixFinset`. -/
theorem leadingPrefPrefixFinset_def (n i : ℕ) (a : Fin (n + 1)) : leadingPrefPrefixFinset n i a =
    if hi : 1 ≤ i then Finset.univ.filter (fun α ↦ α ⟨0, hi⟩ = a) else ∅ := by rfl

/-- On an empty car sequence `i = 0`, `leadingPrefPrefixFinset n 0 a` is empty. -/
@[simp, grind =] theorem leadingPrefPrefixFinset_zero (n : ℕ) (a : Fin (n + 1)) :
    leadingPrefPrefixFinset n 0 a = ∅ := by rfl

/-- Membership characterization for `leadingPrefPrefixFinset` when `1 ≤ i`. -/
@[simp, grind =] theorem mem_leadingPrefPrefixFinset {n i : ℕ} (hi : 1 ≤ i) {a : Fin (n + 1)}
    {α : Fin i → Fin (n + 1)} : α ∈ leadingPrefPrefixFinset n i a ↔ α ⟨0, hi⟩ = a := by
  simp [leadingPrefPrefixFinset_def, hi]

/-- At `i = n`, `leadingPrefPrefixFinset n n a` coincides with `leadingPrefFinset n a`. -/
theorem leadingPrefPrefixFinset_self (n : ℕ) (a : Fin (n + 1)) :
    leadingPrefPrefixFinset n n a = leadingPrefFinset n a := by
  rw [leadingPrefPrefixFinset_def, leadingPrefFinset_def]

/-- Expected count `E_n(i, k)` of partial vectors `α : Fin i → Fin (n + 1)` with leading
preference `0` and `k` unlucky cars under forward probability `p`. -/
def expectedPartialUnlucky (n i : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ∑ α ∈ leadingPrefPrefixFinset n i 0,
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin i → Bool ↦ circleUnluckyCount α ω = k), coinWeight p ω

/-- Definitional unfolding of `expectedPartialUnlucky`. -/
theorem expectedPartialUnlucky_def (n i : ℕ) (p : ℝ) (k : ℕ) :
    expectedPartialUnlucky n i p k = ∑ α ∈ leadingPrefPrefixFinset n i 0,
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin i → Bool ↦ circleUnluckyCount α ω = k),
        coinWeight p ω := by rfl

/-- Empty-street base value `E_n(0, k) = 0`. -/
@[simp, grind =] theorem expectedPartialUnlucky_zero_left (n : ℕ) (p : ℝ) (k : ℕ) :
    expectedPartialUnlucky n 0 p k = 0 := by simp [expectedPartialUnlucky_def]

/-- Integer-indexed extension of `expectedPartialUnlucky` (`0` for `k < 0`). -/
def expectedPartialUnluckyZ (n i : ℕ) (p : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then expectedPartialUnlucky n i p k.toNat else 0

/-- Definitional unfolding of `expectedPartialUnluckyZ`. -/
theorem expectedPartialUnluckyZ_def (n i : ℕ) (p : ℝ) (k : ℤ) : expectedPartialUnluckyZ n i p k =
    if 0 ≤ k then expectedPartialUnlucky n i p k.toNat else 0 := by rfl

/-- Agreement of `expectedPartialUnluckyZ` and `expectedPartialUnlucky` on `ℕ`. -/
@[simp, grind =] theorem expectedPartialUnluckyZ_natCast (n i : ℕ) (p : ℝ) (k : ℕ) :
    expectedPartialUnluckyZ n i p (k : ℤ) = expectedPartialUnlucky n i p k := by
  simp [expectedPartialUnluckyZ_def]

/-- Vanishing of `expectedPartialUnluckyZ` for negative integer indices. -/
@[simp, grind =] theorem expectedPartialUnluckyZ_of_neg (n i : ℕ) (p : ℝ) {k : ℤ} (hk : k < 0) :
    expectedPartialUnluckyZ n i p k = 0 := by simp [expectedPartialUnluckyZ_def, not_le.mpr hk]

/-- Expected count `U_n(k)` of circular vectors `α : Fin n → Fin (n + 1)` with leading
preference `0` and `k` unlucky cars under forward probability `p`. -/
def expectedCircleUnlucky (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := expectedPartialUnlucky n n p k

/-- Definitional unfolding of `expectedCircleUnlucky`. -/
theorem expectedCircleUnlucky_def (n : ℕ) (p : ℝ) (k : ℕ) :
    expectedCircleUnlucky n p k = expectedPartialUnlucky n n p k := by rfl

/-- Summation representation of `expectedCircleUnlucky n p k` over `leadingPrefFinset n 0`. -/
theorem expectedCircleUnlucky_eq_sum_leadingPrefFinset (n : ℕ) (p : ℝ) (k : ℕ) :
    expectedCircleUnlucky n p k = ∑ α ∈ leadingPrefFinset n 0,
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool ↦ circleUnluckyCount α ω = k),
        coinWeight p ω := by
  rw [expectedCircleUnlucky_def, expectedPartialUnlucky_def, leadingPrefPrefixFinset_self]

private theorem prod_unif_coinVec_real_apply (N m : ℕ) (hN : 1 ≤ N) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (P : (Fin m → Fin N) → (Fin m → Bool) → Prop)
    [∀ α, DecidablePred (P α)] :
    ((unifFinMeasure (Fin m → Fin N)).prod (coinVecMeasure m p)).real {x | P x.1 x.2} =
      ((N : ℝ) ^ m)⁻¹ * ∑ α : Fin m → Fin N, ∑ ω ∈ Finset.univ.filter (P α), coinWeight p ω := by
  classical
  have : Nonempty (Fin m → Fin N) := ⟨fun _ ↦ ⟨0, hN⟩⟩
  have := isProbabilityMeasure_unifFinMeasure (Fin m → Fin N)
  have := isProbabilityMeasure_coinVecMeasure m hp
  rw [show ({x : (Fin m → Fin N) × (Fin m → Bool) | P x.1 x.2} : Set _) =
      ↑(Finset.univ.filter fun x : (Fin m → Fin N) × (Fin m → Bool) ↦ P x.1 x.2) by ext; simp,
    ← sum_measureReal_singleton, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
  have hs : ((unifFinMeasure (Fin m → Fin N)).prod (coinVecMeasure m p)).real {(α, ω)} =
      ((N : ℝ) ^ m)⁻¹ * coinWeight p ω := by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, coinVecMeasure_real_singleton m hp]
    congr 1; simp [measureReal_def, unifFinMeasure_singleton]
  by_cases h : P α ω <;> simp [h, hs]

private theorem sum_leadingPrefFinset_filter {n : ℕ} (hn : 1 ≤ n)
    (P : (Fin n → Fin (n + 1)) → (Fin n → Bool) → Prop) [∀ α, DecidablePred (P α)] (p : ℝ) :
    (∑ α : Fin n → Fin (n + 1),
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ α ⟨0, hn⟩ = 0 ∧ P α ω), coinWeight p ω) =
      ∑ α ∈ leadingPrefFinset n 0, ∑ ω ∈ Finset.univ.filter (P α), coinWeight p ω := by
  simp_rw [show ∀ α : Fin n → Fin (n + 1), (∑ ω ∈ Finset.univ.filter
      (fun ω ↦ α ⟨0, hn⟩ = 0 ∧ P α ω), coinWeight p ω) = if α ∈ leadingPrefFinset n 0 then
        ∑ ω ∈ Finset.univ.filter (P α), coinWeight p ω else 0 from fun α ↦ by
      by_cases h : α ⟨0, hn⟩ = 0 <;> simp [h, mem_leadingPrefFinset hn],
    ← Finset.sum_filter, Finset.filter_univ_mem]

/-- Conditional probability link for `expectedCircleUnlucky n p k` under
`circleParkingMeasure (n + 1) n p` conditioned on leading preference `0`. -/
theorem expectedCircleUnlucky_eq_cond_real {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (k : ℕ) : expectedCircleUnlucky n p k = ((n + 1 : ℝ) ^ (n - 1)) *
      ((circleParkingMeasure (n + 1) n p)[|{x | x.1 ⟨0, hn⟩ = 0}]).real
        {x | circleUnluckyCount x.1 x.2 = k} := by
  classical
  set μ := circleParkingMeasure (n + 1) n p
  have := isProbabilityMeasure_circleParkingMeasure (Nat.succ_pos n) n hp
  have hS : μ.real {x | x.1 ⟨0, hn⟩ = 0} = ((n + 1 : ℝ) ^ (n - 1)) / ((n + 1 : ℝ) ^ n) := by
    rw [show μ = circleParkingMeasure (n + 1) n p from rfl, circleParkingMeasure_def,
      prod_unif_coinVec_real_apply (n + 1) n (Nat.succ_pos n) hp (fun α _ ↦ α ⟨0, hn⟩ = 0)]
    have hs := sum_leadingPrefFinset_filter hn (fun _ _ ↦ True) p
    simp only [and_true, Finset.filter_true, sum_coinWeight, Finset.sum_const,
      card_leadingPrefFinset hn 0, nsmul_eq_mul, mul_one] at hs
    rw [hs, div_eq_inv_mul]; push_cast; rfl
  have hSE : μ.real ({x | x.1 ⟨0, hn⟩ = 0} ∩ {x | circleUnluckyCount x.1 x.2 = k}) =
      expectedCircleUnlucky n p k / ((n + 1 : ℝ) ^ n) := by
    rw [show μ = circleParkingMeasure (n + 1) n p from rfl, circleParkingMeasure_def,
      show ({x : (Fin n → Fin (n + 1)) × (Fin n → Bool) | x.1 ⟨0, hn⟩ = 0} ∩
        {x | circleUnluckyCount x.1 x.2 = k}) =
          {x | x.1 ⟨0, hn⟩ = 0 ∧ circleUnluckyCount x.1 x.2 = k} from rfl,
      prod_unif_coinVec_real_apply (n + 1) n (Nat.succ_pos n) hp
        (fun α ω ↦ α ⟨0, hn⟩ = 0 ∧ circleUnluckyCount α ω = k),
      sum_leadingPrefFinset_filter hn (fun α ω ↦ circleUnluckyCount α ω = k) p,
      ← expectedCircleUnlucky_eq_sum_leadingPrefFinset, div_eq_inv_mul]; push_cast; rfl
  have hpos : 0 < ((n + 1 : ℝ) ^ (n - 1)) / ((n + 1 : ℝ) ^ n) := by positivity
  rw [measureReal_def, ProbabilityTheory.cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ← measureReal_def, hSE, show μ {x | x.1 ⟨0, hn⟩ = 0} =
      ENNReal.ofReal (((n + 1 : ℝ) ^ (n - 1)) / ((n + 1 : ℝ) ^ n)) by
      rw [← hS, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)],
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, inv_div]
  have h1 : ((n + 1 : ℝ) ^ (n - 1)) ≠ 0 := by positivity
  have h2 : ((n + 1 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp

private theorem circleOccupiedBefore_init {N m : ℕ} (α : Fin (m + 1) → Fin N)
    (ω : Fin (m + 1) → Bool) : ∀ {r : ℕ}, r ≤ m →
      circleOccupiedBefore α ω r = circleOccupiedBefore (Fin.init α) (Fin.init ω) r
  | 0, _ => by simp
  | r + 1, hrm => by
    have hlt : r < m := Nat.lt_of_succ_le hrm
    simp only [circleOccupiedBefore_succ, Nat.lt_succ_of_lt hlt, hlt, ↓reduceDIte,
      circleOccupiedBefore_init α ω (le_of_lt hlt)]; rfl

private theorem circleUnluckyCount_snoc {N m : ℕ} (β : Fin m → Fin N) (x : Fin N)
    (ω : Fin (m + 1) → Bool) : circleUnluckyCount (Fin.snoc β x) ω =
      circleUnluckyCount β (Fin.init ω) +
        if x ∈ circleOccupiedBefore β (Fin.init ω) m then 1 else 0 := by
  rw [circleUnluckyCount_def, circleUnluckyCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := circleOccupiedBefore_init (Fin.snoc β x) ω (le_of_lt j.2)
    rw [Fin.init_snoc] at h; simp [isCircleUnlucky_iff, h]
  · have h := circleOccupiedBefore_init (Fin.snoc β x) ω le_rfl
    rw [Fin.init_snoc] at h; simp [isCircleUnlucky_iff, h]

private theorem card_circleOccupiedBefore_eq_min {N m : ℕ} (β : Fin m → Fin N)
    (ω : Fin m → Bool) : (circleOccupiedBefore β ω m).card = min m N := by
  by_cases hmN : m ≤ N
  · rw [min_eq_left hmN]; exact card_circleOccupiedBefore β ω le_rfl hmN
  · have hNm : N ≤ m := le_of_not_ge hmN; rw [min_eq_right hNm]
    exact le_antisymm (by simpa using Finset.card_le_univ (circleOccupiedBefore β ω m))
      ((card_circleOccupiedBefore β ω hNm le_rfl).symm.le.trans
        (Finset.card_le_card (circleOccupiedBefore_mono β ω hNm)))

private def circleUnluckyRec (N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0 | 1, 0 => 1 | 1, _ + 1 => 0
  | m + 2, 0 => (N - min (m + 1) N) * circleUnluckyRec N (m + 1) 0
  | m + 2, k + 1 => (N - min (m + 1) N) * circleUnluckyRec N (m + 1) (k + 1) +
      min (m + 1) N * circleUnluckyRec N (m + 1) k

private theorem circleUnluckyRec_eq_zero_of_le {N : ℕ} :
    ∀ {i k : ℕ}, i ≤ k → circleUnluckyRec N i k = 0
  | 0, _, _ | 1, _ + 1, _ => rfl
  | _ + 2, _ + 1, hik => by
    simp [circleUnluckyRec, circleUnluckyRec_eq_zero_of_le (Nat.le_of_succ_le hik),
      circleUnluckyRec_eq_zero_of_le (Nat.succ_le_succ_iff.mp hik)]

private theorem card_circlePrefixFiber_eq_rec {N : ℕ} :
    ∀ (m : ℕ) (a : Fin N) (ω : Fin (m + 1) → Bool) (k : ℕ),
      (Finset.univ.filter fun α : Fin (m + 1) → Fin N ↦
        α 0 = a ∧ circleUnluckyCount α ω = k).card = circleUnluckyRec N (m + 1) k
  | 0, a, ω, 0 => by
    have hu : (Finset.univ.filter fun α : Fin 1 → Fin N ↦
        α 0 = a ∧ circleUnluckyCount α ω = 0) = {fun _ ↦ a} := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨h0, _⟩ ↦ funext fun r ↦ by simpa [Fin.fin_one_eq_zero r] using h0, fun h ↦ ?_⟩
      subst h; refine ⟨rfl, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ↦ ?_)⟩
      simpa [Fin.fin_one_eq_zero r] using isCircleLucky_zero le_rfl (fun _ : Fin 1 ↦ a) ω
    rw [hu, Finset.card_singleton, circleUnluckyRec]
  | 0, _, ω, _ + 1 => by
    rw [circleUnluckyRec, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro α hα; have := circleLuckyCount_add_circleUnluckyCount α ω
    have hl : 1 ≤ circleLuckyCount α ω := Finset.card_pos.mpr
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCircleLucky_zero le_rfl α ω⟩⟩
    have := (Finset.mem_filter.mp hα).2.2; omega
  | m + 1, a, ω, k => by
    let e : (Fin (m + 1) → Fin N) × Fin N ≃ (Fin (m + 2) → Fin N) :=
      ⟨fun p ↦ Fin.snoc p.1 p.2, fun α ↦ (Fin.init α, α (Fin.last (m + 1))),
        fun _ ↦ by simp, Fin.snoc_init_self⟩
    have hbij : (Finset.univ.filter fun α : Fin (m + 2) → Fin N ↦
        α 0 = a ∧ circleUnluckyCount α ω = k).card =
        ∑ β ∈ Finset.univ.filter (fun β : Fin (m + 1) → Fin N ↦ β 0 = a),
          ∑ x : Fin N, if circleUnluckyCount (Fin.snoc β x) ω = k then 1 else 0 := by
      rw [Finset.card_filter, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      change (∑ x : Fin N, if β 0 = a ∧ circleUnluckyCount (Fin.snoc β x) ω = k then 1 else 0) =
        if β 0 = a then _ else 0
      by_cases hβ : β 0 = a <;> simp [hβ]
    have hstep (β : Fin (m + 1) → Fin N) :
        (∑ x : Fin N, if circleUnluckyCount (Fin.snoc β x) ω = k then 1 else 0) =
          (if circleUnluckyCount β (Fin.init ω) = k then N - min (m + 1) N else 0) +
            if circleUnluckyCount β (Fin.init ω) + 1 = k then min (m + 1) N else 0 := by
      let occ := circleOccupiedBefore β (Fin.init ω) (m + 1)
      have h1 : ∀ x ∈ Finset.univ \ occ, (if circleUnluckyCount (Fin.snoc β x) ω = k then 1 else 0)
          = if circleUnluckyCount β (Fin.init ω) = k then 1 else 0 := fun x hx ↦ by
        simp [occ, circleUnluckyCount_snoc, (Finset.mem_sdiff.mp hx).2]
      have h2 : ∀ x ∈ occ, (if circleUnluckyCount (Fin.snoc β x) ω = k then 1 else 0) =
          if circleUnluckyCount β (Fin.init ω) + 1 = k then 1 else 0 := fun x hx ↦ by
        simp [occ, circleUnluckyCount_snoc, hx]
      rw [← Finset.sum_sdiff (Finset.subset_univ occ), Finset.sum_congr rfl h1,
        Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        card_circleOccupiedBefore_eq_min β (Fin.init ω)]
      congr 1 <;> split_ifs <;> simp
    rw [hbij]; simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_filter,
      Finset.sum_const, smul_eq_mul, mul_comm]
    cases k with
    | zero =>
      simp only [Nat.add_one_ne_zero, and_false, Finset.filter_false, Finset.card_empty, mul_zero,
        add_zero, circleUnluckyRec]
      exact congrArg ((N - min (m + 1) N) * ·) (card_circlePrefixFiber_eq_rec m a (Fin.init ω) 0)
    | succ k =>
      simp only [Nat.add_right_cancel_iff, circleUnluckyRec]
      rw [card_circlePrefixFiber_eq_rec m a (Fin.init ω) (k + 1),
        card_circlePrefixFiber_eq_rec m a (Fin.init ω) k]

private theorem sum_circlePrefixFiber_coinWeight {N : ℕ} (i : ℕ) (a : Fin N) (p : ℝ) (k : ℕ) :
    (∑ α ∈ if hi : 1 ≤ i then Finset.univ.filter (fun α : Fin i → Fin N ↦ α ⟨0, hi⟩ = a)
        else ∅, ∑ ω ∈ Finset.univ.filter (fun ω : Fin i → Bool ↦ circleUnluckyCount α ω = k),
          coinWeight p ω) = (circleUnluckyRec N i k : ℝ) := by
  cases i with
  | zero => simp [circleUnluckyRec]
  | succ m =>
    have hge : 1 ≤ m + 1 := Nat.succ_pos m
    rw [dite_eq_left hge]; conv_lhs => arg 2; ext α; rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [show ∀ ω : Fin (m + 1) → Bool, (∑ α ∈ Finset.univ.filter (fun α ↦ α ⟨0, hge⟩ = a),
        if circleUnluckyCount α ω = k then coinWeight p ω else 0) =
          (circleUnluckyRec N (m + 1) k : ℝ) * coinWeight p ω from fun ω ↦ by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; exact_mod_cast card_circlePrefixFiber_eq_rec m a ω k,
      ← Finset.mul_sum, sum_coinWeight, mul_one]

private theorem sum_univ_circle_unlucky_eq_rec {N i : ℕ} (hi : 1 ≤ i) (p : ℝ) (k : ℕ) :
    (∑ α : Fin i → Fin N, ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin i → Bool ↦ circleUnluckyCount α ω = k), coinWeight p ω) =
      (N : ℝ) * (circleUnluckyRec N i k : ℝ) := by
  let F : Fin N → Finset (Fin i → Fin N) := fun a ↦ Finset.univ.filter fun α ↦ α ⟨0, hi⟩ = a
  change (∑ α ∈ Finset.univ, _) = _
  rw [show (Finset.univ : Finset (Fin i → Fin N)) = Finset.univ.biUnion F by ext α; simp [F],
    Finset.sum_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun α ha hb ↦
      hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)]
  simp_rw [show ∀ a : Fin N, (∑ α ∈ F a, ∑ ω ∈ Finset.univ.filter
      (fun ω ↦ circleUnluckyCount α ω = k), coinWeight p ω) = (circleUnluckyRec N i k : ℝ) from
      fun a ↦ by simpa [F, hi] using sum_circlePrefixFiber_coinWeight i a p k,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem expectedPartialUnlucky_eq_rec (n i : ℕ) (p : ℝ) (k : ℕ) :
    expectedPartialUnlucky n i p k = (circleUnluckyRec (n + 1) i k : ℝ) := by
  rw [expectedPartialUnlucky_def, leadingPrefPrefixFinset_def]
  exact sum_circlePrefixFiber_coinWeight i 0 p k

/-- Forward-probability invariance of `expectedPartialUnlucky` for all `n, i, k : ℕ`. -/
theorem expectedPartialUnlucky_indep_p (n i : ℕ) (p : ℝ) (k : ℕ) :
    expectedPartialUnlucky n i p k = expectedPartialUnlucky n i 1 k := by
  rw [expectedPartialUnlucky_eq_rec, expectedPartialUnlucky_eq_rec]

/-- Forward-probability invariance of `expectedCircleUnlucky` for all `n, k : ℕ`. -/
theorem expectedCircleUnlucky_indep_p (n : ℕ) (p : ℝ) (k : ℕ) :
    expectedCircleUnlucky n p k = expectedCircleUnlucky n 1 k :=
  expectedPartialUnlucky_indep_p n n p k

/-- Base case `i = 1, k = 0`: `expectedPartialUnlucky n 1 p 0 = 1`. -/
@[simp, grind =] theorem expectedPartialUnlucky_one_zero (n : ℕ) (p : ℝ) :
    expectedPartialUnlucky n 1 p 0 = 1 := by simp [expectedPartialUnlucky_eq_rec, circleUnluckyRec]

/-- Base case `i = 1, 1 ≤ k`: `expectedPartialUnlucky n 1 p k = 0`. -/
theorem expectedPartialUnlucky_one_of_pos (n : ℕ) (p : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    expectedPartialUnlucky n 1 p k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp [expectedPartialUnlucky_eq_rec, circleUnluckyRec]

/-- Whenever `i ≤ k`, `expectedPartialUnlucky n i p k = 0`. -/
theorem expectedPartialUnlucky_eq_zero_of_le (n : ℕ) {i k : ℕ} (hik : i ≤ k) (p : ℝ) :
    expectedPartialUnlucky n i p k = 0 := by
  rw [expectedPartialUnlucky_eq_rec, circleUnluckyRec_eq_zero_of_le hik, Nat.cast_zero]

/-- Boundary case `k = 0` of the weighted Pascal recurrence for `2 ≤ i` and `i ≤ n`. -/
theorem expectedPartialUnlucky_rec_zero {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (p : ℝ) :
    expectedPartialUnlucky n i p 0 =
      ((n + 1 - (i - 1) : ℕ) : ℝ) * expectedPartialUnlucky n (i - 1) p 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  simp [expectedPartialUnlucky_eq_rec, circleUnluckyRec, min_eq_left (by omega : m + 1 ≤ n + 1)]

/-- Weighted Pascal recurrence on `ℕ` for `2 ≤ i`, `i ≤ n`, and `1 ≤ k`. -/
theorem expectedPartialUnlucky_rec {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (p : ℝ) {k : ℕ}
    (hk : 1 ≤ k) : expectedPartialUnlucky n i p k =
      ((n + 1 - (i - 1) : ℕ) : ℝ) * expectedPartialUnlucky n (i - 1) p k +
        ((i - 1 : ℕ) : ℝ) * expectedPartialUnlucky n (i - 1) p (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [expectedPartialUnlucky_eq_rec, circleUnluckyRec, min_eq_left (by omega : m + 1 ≤ n + 1)]

/-- Weighted Pascal recurrence on `ℤ` for `2 ≤ i`, `i ≤ n`, and `0 ≤ k`. -/
theorem expectedPartialUnluckyZ_rec {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (p : ℝ) {k : ℤ}
    (hk : 0 ≤ k) : expectedPartialUnluckyZ n i p k =
      ((n + 1 - (i - 1) : ℕ) : ℝ) * expectedPartialUnluckyZ n (i - 1) p k +
        ((i - 1 : ℕ) : ℝ) * expectedPartialUnluckyZ n (i - 1) p (k - 1) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  cases m with
  | zero =>
    rw [expectedPartialUnluckyZ_natCast, expectedPartialUnluckyZ_natCast,
      expectedPartialUnluckyZ_of_neg _ _ _ (by omega), mul_zero, add_zero]
    exact expectedPartialUnlucky_rec_zero hi hin p
  | succ j =>
    rw [expectedPartialUnluckyZ_natCast, expectedPartialUnluckyZ_natCast,
      show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega, expectedPartialUnluckyZ_natCast]
    exact expectedPartialUnlucky_rec hi hin p (Nat.succ_pos j)

/-! ### OEIS A220884 generating polynomial, sum-of-products formula, and one-way coupling -/

private theorem poly_rec_mul_step {r : ℕ} (u u' : ℕ → ℝ) (a b : ℝ) (y z : ℝ[X])
    (hu0 : u (r + 1) = 0) (h0 : u' 0 = a * u 0)
    (hs : ∀ k : ℕ, u' (k + 1) = a * u (k + 1) + b * u k) :
    (∑ k ∈ Finset.range (r + 1), C (u k) * y ^ k * z ^ (r - k)) * (C a * z + C b * y) =
      ∑ k ∈ Finset.range (r + 2), C (u' k) * y ^ k * z ^ (r + 1 - k) := by
  have hmul : (∑ k ∈ Finset.range (r + 1), C (u k) * y ^ k * z ^ (r - k)) * (C a * z + C b * y) =
      (∑ k ∈ Finset.range (r + 1), C (a * u k) * y ^ k * z ^ (r + 1 - k)) +
        ∑ k ∈ Finset.range (r + 1), C (b * u k) * y ^ (k + 1) * z ^ (r - k) := by
    rw [mul_add, Finset.sum_mul, Finset.sum_mul]; congr 1
    · exact Finset.sum_congr rfl fun k hk ↦ by
        rw [map_mul, show r + 1 - k = (r - k) + 1 by have := Finset.mem_range.mp hk; omega,
          pow_succ]; ring
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, pow_succ]; ring
  rw [hmul, show (∑ k ∈ Finset.range (r + 1), C (a * u k) * y ^ k * z ^ (r + 1 - k)) =
      ∑ k ∈ Finset.range (r + 2), C (a * u k) * y ^ k * z ^ (r + 1 - k) by
      simp [Finset.sum_range_succ, hu0],
    Finset.sum_range_succ' (fun k ↦ C (a * u k) * y ^ k * z ^ (r + 1 - k)),
    Finset.sum_range_succ' (fun k ↦ C (u' k) * y ^ k * z ^ (r + 1 - k)),
    add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp only [Nat.add_sub_add_right, hs k, map_add]; ring
  · simp [h0]

private theorem prod_Icc_circleUnluckyRec {N i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) :
    (∏ m ∈ Finset.Icc 2 i, (((m - 1 : ℕ) : ℝ) • X + C ((N - (m - 1) : ℕ) : ℝ))) =
      ∑ k ∈ Finset.range i, C (circleUnluckyRec N i k : ℝ) * X ^ k := by
  induction i with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hi with h1 | hj_gt
    · obtain rfl : j = 0 := by omega
      simp [circleUnluckyRec]
    · obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
      have hmin : min (r + 1) N = r + 1 := min_eq_left (by omega)
      rw [show Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), ih (Nat.succ_pos r) (by omega), mul_comm]
      have hres := @poly_rec_mul_step r (fun k ↦ (circleUnluckyRec N (r + 1) k : ℝ))
        (fun k ↦ (circleUnluckyRec N (r + 2) k : ℝ)) ((N - (r + 1) : ℕ) : ℝ) ((r + 1 : ℕ) : ℝ)
        X 1 (by simp [circleUnluckyRec_eq_zero_of_le le_rfl]) (by simp [circleUnluckyRec, hmin])
        (fun k ↦ by simp only [circleUnluckyRec, hmin]; push_cast; ring)
      simp only [one_pow, mul_one, Polynomial.smul_eq_C_mul] at hres ⊢
      rwa [show r + 2 - 1 = r + 1 from rfl, add_comm (C ((r + 1 : ℕ) : ℝ) * X) _]

/-- Generating polynomial `Q_n(X) = ∏ k ∈ Finset.Icc 2 n, ((n + 1 - k) X + k)` for the OEIS
A220884 triangular array (`1` when `n ≤ 1`). -/
noncomputable def oeisGeneratingPoly (n : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.Icc 2 n, (((n + 1 - k : ℕ) : ℝ) • X + C (k : ℝ))

/-- Definitional unfolding of `oeisGeneratingPoly`. -/
theorem oeisGeneratingPoly_def (n : ℕ) :
    oeisGeneratingPoly n = ∏ k ∈ Finset.Icc 2 n, (((n + 1 - k : ℕ) : ℝ) • X + C (k : ℝ)) := by rfl

/-- Constant base case `Q_0(X) = 1`. -/
@[simp, grind =] theorem oeisGeneratingPoly_zero : oeisGeneratingPoly 0 = 1 := by
  simp [oeisGeneratingPoly_def]

/-- Constant base case `Q_1(X) = 1`. -/
@[simp, grind =] theorem oeisGeneratingPoly_one : oeisGeneratingPoly 1 = 1 := by
  simp [oeisGeneratingPoly_def]

/-- Partial-product generating polynomial identity for `expectedPartialUnlucky` (`1 ≤ i ≤ n`). -/
theorem prod_Icc_expectedPartialUnlucky {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (p : ℝ) :
    (∏ m ∈ Finset.Icc 2 i, (((m - 1 : ℕ) : ℝ) • X + C ((n + 1 - (m - 1) : ℕ) : ℝ))) =
      ∑ k ∈ Finset.range i, C (expectedPartialUnlucky n i p k) * X ^ k := by
  simp_rw [expectedPartialUnlucky_eq_rec]
  exact prod_Icc_circleUnluckyRec hi (hin.trans (Nat.le_succ n))

/-- Reindexing `k ↦ n + 2 - k` on `Finset.Icc 2 n` rewrites `oeisGeneratingPoly n` in terms of
per-car unlucky and lucky choice counts. -/
theorem oeisGeneratingPoly_eq_prod_unlucky_lucky (n : ℕ) : oeisGeneratingPoly n =
    ∏ m ∈ Finset.Icc 2 n, (((m - 1 : ℕ) : ℝ) • X + C ((n + 1 - (m - 1) : ℕ) : ℝ)) := by
  rw [oeisGeneratingPoly_def]; refine Finset.prod_bij (fun k _ ↦ n + 2 - k)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun m hm ↦ ⟨n + 2 - m, by simp only [Finset.mem_Icc] at hm ⊢; omega,
      by simp only [Finset.mem_Icc] at hm; omega⟩) fun k hk ↦ ?_
  simp only [Finset.mem_Icc] at hk
  rw [show n + 2 - k - 1 = n + 1 - k by omega, show n + 1 - (n + 1 - k) = k by omega]

/-- OEIS A220884 generating polynomial identity for `1 ≤ n` and any `p : ℝ`. -/
theorem oeisGeneratingPoly_eq_sum {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    oeisGeneratingPoly n = ∑ k ∈ Finset.range n, C (expectedCircleUnlucky n p k) * X ^ k := by
  rw [oeisGeneratingPoly_eq_prod_unlucky_lucky, prod_Icc_expectedPartialUnlucky hn le_rfl p]; rfl

/-- Closed-form sum-of-products formula `U_n(k)` for the expected number of circular preference
vectors `α : Fin n → Fin (n + 1)` with fixed leading preference `0` and `k` unlucky cars. -/
noncomputable def unluckyCircleFormula (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * ∑ Ck ∈ (Finset.Icc 2 n).powersetCard k,
    ∏ i ∈ Ck, ((i - 1 : ℕ) : ℝ) / ((n + 1 - (i - 1) : ℕ) : ℝ)

/-- Definitional unfolding of `unluckyCircleFormula`. -/
theorem unluckyCircleFormula_def (n k : ℕ) :
    unluckyCircleFormula n k = (n.factorial : ℝ) * ∑ Ck ∈ (Finset.Icc 2 n).powersetCard k,
      ∏ i ∈ Ck, ((i - 1 : ℕ) : ℝ) / ((n + 1 - (i - 1) : ℕ) : ℝ) := by rfl

/-- Zero-unlucky base value `U_n(0) = n!`. -/
@[simp, grind =] theorem unluckyCircleFormula_zero (n : ℕ) :
    unluckyCircleFormula n 0 = (n.factorial : ℝ) := by simp [unluckyCircleFormula_def]

/-- Whenever `1 ≤ n` and `n ≤ k`, `unluckyCircleFormula n k = 0`. -/
theorem unluckyCircleFormula_eq_zero_of_le {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    unluckyCircleFormula n k = 0 := by
  have he : (Finset.Icc 2 n).powersetCard k = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by rw [Nat.card_Icc]; omega)
  simp [unluckyCircleFormula_def, he]

private theorem prod_Icc_sub_succ (n : ℕ) :
    (∏ i ∈ Finset.Icc 2 n, ((n + 1 - (i - 1) : ℕ) : ℝ)) = (n.factorial : ℝ) := by
  have hico : (∏ j ∈ Finset.Ico 2 (n + 1), j) = n.factorial := by
    cases n with
    | zero => simp
    | succ m =>
      rw [← Finset.prod_Ico_id_eq_factorial (m + 1), show Finset.Ico 1 (m + 2) =
        insert 1 (Finset.Ico 2 (m + 2)) by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), one_mul]
  rw [← hico, Nat.cast_prod]; refine Finset.prod_bij (fun i _ ↦ n + 2 - i)
    (fun i hi ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢; omega)
    (fun i₁ hi₁ i₂ hi₂ _ ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨n + 2 - j, by simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega,
      by simp only [Finset.mem_Ico] at hj; omega⟩)
    fun i hi ↦ by simp only [Finset.mem_Icc] at hi; congr 1; omega

private theorem prod_Icc_sub_self {n : ℕ} (hn : 1 ≤ n) :
    (∏ i ∈ Finset.Icc 2 n, ((n - (i - 1) : ℕ) : ℝ)) = ((n - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases m with
  | zero => simp
  | succ r =>
    rw [show Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), Nat.add_sub_cancel, ← prod_Icc_sub_succ (r + 1)]; simp

private theorem prod_Icc_smul_add {M n : ℕ} (hn : 1 ≤ n) (hnM : n ≤ M) (u v : ℝ[X]) :
    (∏ i ∈ Finset.Icc 2 n, (((i - 1 : ℕ) : ℝ) • u + ((M - (i - 1) : ℕ) : ℝ) • v)) =
      ∑ k ∈ Finset.range n, C ((∏ i ∈ Finset.Icc 2 n, ((M - (i - 1) : ℕ) : ℝ)) *
        ∑ Ck ∈ (Finset.Icc 2 n).powersetCard k,
          ∏ i ∈ Ck, ((i - 1 : ℕ) : ℝ) / ((M - (i - 1) : ℕ) : ℝ)) * u ^ k * v ^ (n - 1 - k) := by
  set s := Finset.Icc 2 n
  let a : ℕ → ℝ := fun i ↦ ((i - 1 : ℕ) : ℝ); let w : ℕ → ℝ := fun i ↦ ((M - (i - 1) : ℕ) : ℝ)
  have hs_card : s.card = n - 1 := by simp only [s, Nat.card_Icc]; omega
  simp_rw [Polynomial.smul_eq_C_mul]; change (∏ i ∈ s, (C (a i) * u + C (w i) * v)) = _
  rw [Finset.prod_add, show s.powerset = (Finset.range n).biUnion s.powersetCard by
    ext t; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun ht ↦ ⟨t.card, by have := Finset.card_le_card ht; omega, ht, rfl⟩,
      fun ⟨_, _, ht, _⟩ ↦ ht⟩,
    Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Ck hCk ↦ ?_
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hCk
  have hne : (∏ i ∈ Ck, w i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
    have := Finset.mem_Icc.mp (hsub hi); exact Nat.cast_ne_zero.mpr (by omega)
  have hcoeff : (∏ i ∈ Ck, a i) * (∏ i ∈ s \ Ck, w i) =
      (∏ i ∈ s, w i) * (∏ i ∈ Ck, a i / w i) := by
    rw [Finset.prod_div_distrib, ← Finset.prod_sdiff hsub]; field_simp [hne]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, ← map_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_sdiff_of_subset hsub, hs_card, hcard, ← map_prod, ← hcoeff,
    map_mul]; ring

private theorem coeff_sum_range_C_mul_X_pow (f : ℕ → ℝ) {n k : ℕ} (hk : k < n) :
    (∑ j ∈ Finset.range n, C (f j) * X ^ j).coeff k = f k := by
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Finset.mem_range.mpr hk]

/-- Generating-polynomial identity for `unluckyCircleFormula` (`1 ≤ n`). -/
theorem unluckyCircleFormula_generatingPoly {n : ℕ} (hn : 1 ≤ n) :
    oeisGeneratingPoly n = ∑ k ∈ Finset.range n, C (unluckyCircleFormula n k) * X ^ k := by
  have h := prod_Icc_smul_add hn (Nat.le_succ n) X 1
  simp only [Polynomial.smul_eq_C_mul, mul_one, one_pow, prod_Icc_sub_succ n] at h
  rw [oeisGeneratingPoly_eq_prod_unlucky_lucky]
  simpa [Polynomial.smul_eq_C_mul, unluckyCircleFormula_def] using h

/-- Circular unlucky-car sum-of-products formula: for `1 ≤ n`, `k < n`, and any `p : ℝ`,
`expectedCircleUnlucky n p k = unluckyCircleFormula n k`. -/
theorem expectedCircleUnlucky_eq_formula {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n) (p : ℝ) :
    expectedCircleUnlucky n p k = unluckyCircleFormula n k := by
  have hc := congrArg (fun P : ℝ[X] ↦ P.coeff k)
    ((oeisGeneratingPoly_eq_sum hn p).symm.trans (unluckyCircleFormula_generatingPoly hn))
  rwa [coeff_sum_range_C_mul_X_pow _ hk, coeff_sum_range_C_mul_X_pow _ hk] at hc

/-- Summing over all `(n + 1) ^ n` circular preference vectors `α : Fin n → Fin (n + 1)` without
fixing the leading preference yields `(n + 1) * unluckyCircleFormula n k`. -/
theorem sum_univ_circleUnluckyCount_eq {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n) (p : ℝ) :
    (∑ α : Fin n → Fin (n + 1), ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin n → Bool ↦ circleUnluckyCount α ω = k), coinWeight p ω) =
      ((n + 1 : ℕ) : ℝ) * unluckyCircleFormula n k := by
  rw [sum_univ_circle_unlucky_eq_rec hn p k, ← expectedPartialUnlucky_eq_rec n n p,
    ← expectedCircleUnlucky_def, expectedCircleUnlucky_eq_formula hn hk p]

/-- Probability under `circleParkingMeasure (n + 1) n p` (`p ∈ Set.Icc 0 1`) of observing `k < n`
unlucky cars equals `unluckyCircleFormula n k / (n + 1) ^ (n - 1)`. -/
theorem circleParkingMeasure_real_unluckyCount_eq {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (circleParkingMeasure (n + 1) n p).real {x | circleUnluckyCount x.1 x.2 = k} =
      unluckyCircleFormula n k / ((n + 1 : ℝ) ^ (n - 1)) := by
  classical
  rw [circleParkingMeasure_def, prod_unif_coinVec_real_apply (n + 1) n (Nat.succ_pos n) hp
    (fun α ω ↦ circleUnluckyCount α ω = k), sum_univ_circleUnluckyCount_eq hn hk p,
    show (((n + 1 : ℕ) : ℝ) ^ n) = (((n + 1 : ℕ) : ℝ) ^ (n - 1)) * ((n + 1 : ℕ) : ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast; have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1) ^ (n - 1) ≠ 0 := by positivity
  field_simp

/-- Asymptotic of the `k = 0` circular all-lucky probability via Robbins's Stirling bounds:
`(unluckyCircleFormula n 0 / (n + 1) ^ (n - 1)) / (√(2 * π * n) * (n + 1) * exp (-(n + 1))) → 1`. -/
theorem unluckyCircleFormula_zero_div_pow_tendsto :
    Tendsto (fun n : ℕ ↦ (unluckyCircleFormula n 0 / ((n + 1 : ℝ) ^ (n - 1))) /
      (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1))))
      atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ n) atTop (𝓝 (Real.exp (-1))) := by
    have h0 := (Real.tendsto_one_add_div_pow_exp 1).inv₀ (Real.exp_ne_zero 1)
    rw [← Real.exp_neg] at h0; refine h0.congr' ?_; filter_upwards [Ici_mem_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Set.mem_Ici.mp hn
    rw [← inv_pow]; congr 1; field_simp [hn_pos.ne']
  have hexp0 : Tendsto Real.exp (𝓝 0) (𝓝 1) := by
    simpa [Real.exp_zero] using Real.continuous_exp.tendsto 0
  have hfac : Tendsto (fun n : ℕ ↦ (n.factorial : ℝ) /
      (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ Real.exp (1 / (12 * (n : ℝ) + 1)))
      (h := fun n : ℕ ↦ Real.exp (1 / (12 * (n : ℝ))))
      (hexp0.comp (tendsto_const_nhds.div_atTop
        ((hnat.const_mul_atTop (by norm_num : (0 : ℝ) < 12)).atTop_add tendsto_const_nhds)))
      (hexp0.comp (tendsto_const_nhds.div_atTop (hnat.const_mul_atTop (by norm_num)))) ?_ ?_ <;>
    · filter_upwards [Ici_mem_atTop 1] with n hn
      have hn1 : 1 ≤ n := Set.mem_Ici.mp hn; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hd : 0 < Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
      first
      | (rw [le_div_iff₀ hd, mul_comm]; exact (Real.stirling_robbins_lt_factorial hn1).le)
      | (rw [div_le_iff₀ hd, mul_comm]; exact (Real.factorial_lt_stirling_robbins hn1).le)
  have hlim := ((hfac.mul hpow).mul (tendsto_const_nhds (x := Real.exp 1)))
  rw [one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hlim
  refine hlim.congr' ?_; filter_upwards [Ici_mem_atTop 1] with n hn
  have hn1 : 1 ≤ n := Set.mem_Ici.mp hn; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpow_split : ((n : ℝ) + 1) ^ n = ((n : ℝ) + 1) ^ (n - 1) * ((n : ℝ) + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hn1]
  have hexp_pow : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  rw [unluckyCircleFormula_zero, div_pow, div_pow, hpow_split, hexp_pow, Real.exp_neg, Real.exp_add]
  have hs_ne : Real.sqrt (2 * Real.pi * (n : ℝ)) ≠ 0 := by positivity
  have h1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hs_ne, Real.exp_ne_zero 1, Real.exp_ne_zero (n : ℝ), hn_pos.ne', h1_ne]

/-- One-way full-parking unlucky expectation via Pollak's circular coupling: for `1 ≤ n`, `k < n`,
and every `p : ℝ`, the expected number of `α₀ : Fin n → Fin n` satisfying `OneWayAllPark α₀ ω`
with `k` unlucky cars equals `unluckyCircleFormula n k`. -/
theorem sum_oneWayAllPark_unluckyCount_eq {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n) (p : ℝ) :
    (∑ α₀ : Fin n → Fin n, ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin n → Bool ↦ OneWayAllPark α₀ ω ∧ oneWayUnluckyCount α₀ ω = k),
      coinWeight p ω) = unluckyCircleFormula n k := by
  classical
  let P : Fin (n + 1) → (Fin n → Fin (n + 1)) → (Fin n → Bool) → Prop :=
    fun i α ω ↦ i ∉ circleOccupiedFinal α ω ∧ circleUnluckyCount α ω = k
  let S : Fin (n + 1) → ℝ := fun i ↦
    ∑ α : Fin n → Fin (n + 1), ∑ ω ∈ Finset.univ.filter (P i α), coinWeight p ω
  have hS_const (i : Fin (n + 1)) : S i = S 0 := by
    let e := Equiv.arrowCongr (Equiv.refl (Fin n)) (circleShiftEquiv (N := n + 1) i.1)
    refine (Fintype.sum_equiv e (fun α ↦ ∑ ω ∈ Finset.univ.filter (P 0 α), coinWeight p ω)
      (fun β ↦ ∑ ω ∈ Finset.univ.filter (P i β), coinWeight p ω) fun α ↦ ?_).symm
    have hi0 : circleShift i.1 (0 : Fin (n + 1)) = i :=
      Fin.ext (by rw [val_circleShift]; simp [Nat.mod_eq_of_lt i.2])
    rw [show e α = circleShift i.1 ∘ α from funext fun r ↦ circleShiftEquiv_apply i.1 (α r)]
    congr 1; ext ω; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
      circleOccupiedFinal_def, circleOccupiedBefore_circleShift, circleUnluckyCount_circleShift,
      Finset.mem_image]
    exact and_congr_left fun _ ↦
      ⟨fun h0 ⟨a, ha, he⟩ ↦ h0 (circleShift_injective i.1 (he.trans hi0.symm) ▸ ha),
        fun h0 hm ↦ h0 ⟨0, hm, hi0⟩⟩
  have hsum : ∑ i : Fin (n + 1), S i = ((n + 1 : ℕ) : ℝ) * unluckyCircleFormula n k := by
    simp only [S, Finset.sum_filter]; rw [Finset.sum_comm]
    simp_rw [show ∀ α : Fin n → Fin (n + 1),
        (∑ i : Fin (n + 1), ∑ ω : Fin n → Bool, if P i α ω then coinWeight p ω else 0) =
          ∑ ω ∈ Finset.univ.filter (fun ω ↦ circleUnluckyCount α ω = k), coinWeight p ω from
      fun α ↦ by
        rw [Finset.sum_comm, Finset.sum_filter]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hck : circleUnluckyCount α ω = k
        · obtain ⟨u, hu, hu_uniq⟩ := existsUnique_notMem_circleOccupiedFinal α ω
          have hset : (Finset.univ.filter fun i : Fin (n + 1) ↦ i ∉ circleOccupiedFinal α ω) =
              {u} := by ext i; simpa using ⟨hu_uniq i, fun h ↦ h ▸ hu⟩
          simp only [P, hck, and_true, ← Finset.sum_filter, hset, Finset.sum_singleton, ↓reduceIte]
        · simp [P, hck], sum_univ_circleUnluckyCount_eq hn hk p]
  have hS_last : S (Fin.last n) = unluckyCircleFormula n k := by
    apply mul_left_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)
    rw [← hsum]; simp_rw [fun i : Fin (n + 1) ↦ (hS_const i).trans (hS_const (Fin.last n)).symm,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hS_last]
  simp_rw [show ∀ α₀ : Fin n → Fin n, (∑ ω ∈ Finset.univ.filter
        (fun ω ↦ OneWayAllPark α₀ ω ∧ oneWayUnluckyCount α₀ ω = k), coinWeight p ω) =
      ∑ ω ∈ Finset.univ.filter (P (Fin.last n) (Fin.castSucc ∘ α₀)), coinWeight p ω from
    fun α₀ ↦ by
      congr 1; ext ω; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
        last_notMem_circleOccupiedFinal_castSucc_iff]
      exact and_congr_right fun hall ↦ by rw [circleUnluckyCount_castSucc_of_oneWayAllPark hall]]
  rw [← Finset.sum_image (f := fun α ↦ ∑ ω ∈ Finset.univ.filter (P (Fin.last n) α), coinWeight p ω)
    (g := fun α₀ : Fin n → Fin n ↦ Fin.castSucc ∘ α₀)
    (fun _ _ _ _ h ↦ funext fun r ↦ Fin.castSucc_inj.mp (congrFun h r))]
  refine Finset.sum_subset (Finset.subset_univ _) fun α _ hnot ↦ ?_
  rw [Finset.mem_image] at hnot; push Not at hnot; refine Finset.sum_eq_zero fun ω hω ↦ ?_
  obtain ⟨α₀, hα₀, _⟩ := (last_notMem_circleOccupiedFinal_iff α ω).mp (Finset.mem_filter.mp hω).2.1
  exact absurd hα₀.symm (hnot α₀ (Finset.mem_univ _))

/-- At `p = 1`, the number of classical parking functions `α ∈ parkingFunctions n` with `k < n`
unlucky cars equals `unluckyCircleFormula n k`. -/
theorem card_parkingFunctions_unluckyCount_eq {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n) :
    (((parkingFunctions n).filter
        fun α ↦ oneWayUnluckyCount α (fun _ ↦ true) = k).card : ℝ) = unluckyCircleFormula n k := by
  classical
  let ω₀ : Fin n → Bool := fun _ ↦ true
  rw [← sum_oneWayAllPark_unluckyCount_eq hn hk 1]
  have hcw (ω : Fin n → Bool) : coinWeight 1 ω = if ω = ω₀ then 1 else 0 := by
    by_cases h : ω = ω₀
    · subst h; simp [ω₀, coinWeight_def]
    · obtain ⟨r, hr⟩ := Function.ne_iff.mp h
      have hrf : ω r = false := by cases hw : ω r <;> simp_all [ω₀]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, coinWeight_def]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hrf])
  simp_rw [Finset.sum_filter, hcw]
  have hrow (α : Fin n → Fin n) : (∑ ω : Fin n → Bool,
      if OneWayAllPark α ω ∧ oneWayUnluckyCount α ω = k then if ω = ω₀ then (1 : ℝ) else 0
      else 0) = if α ∈ (parkingFunctions n).filter (fun α ↦ oneWayUnluckyCount α ω₀ = k) then
        1 else 0 := by
    rw [Finset.sum_eq_single ω₀ (fun ω _ hne ↦ by simp [hne]) (by simp)]
    simp [ω₀, mem_parkingFunctions, oneWayAllPark_const_true_iff_isParkingFunction]
  simp_rw [hrow, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul,
    mul_one]; rfl

/-- Diaconis–Hicks lucky-car generating polynomial: for `1 ≤ n`, summing `X ^ L(α)` over
`α ∈ parkingFunctions n` equals `X * ∏ i ∈ Finset.Icc 1 (n - 1), (C i + (n - i + 1) • X)`. -/
theorem sum_parkingFunctions_X_pow_luckyCount {n : ℕ} (hn : 1 ≤ n) :
    (∑ α ∈ parkingFunctions n, (X : ℝ[X]) ^ (oneWayLuckyCount α (fun _ ↦ true))) =
      X * ∏ i ∈ Finset.Icc 1 (n - 1), (C (i : ℝ) + ((n - i + 1 : ℕ) : ℝ) • X) := by
  classical
  let ω₀ : Fin n → Bool := fun _ ↦ true
  let F : ℕ → Finset (Fin n → Fin n) :=
    fun k ↦ (parkingFunctions n).filter fun α ↦ oneWayUnluckyCount α ω₀ = k
  have hpart : (Finset.range n).biUnion F = parkingFunctions n := by
    ext α; simp only [Finset.mem_biUnion, Finset.mem_range, F, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hα, _⟩ ↦ hα, fun hα ↦ ⟨oneWayUnluckyCount α ω₀, ?_, hα, rfl⟩⟩
    have := oneWayLuckyCount_add_oneWayUnluckyCount α ω₀
    have hl : 1 ≤ oneWayLuckyCount α ω₀ := Finset.card_pos.mpr
      ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isOneWayLucky_zero hn α ω₀⟩⟩
    omega
  rw [← hpart, Finset.sum_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun α ha hb ↦
    hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)]
  have hLHS : ∀ k ∈ Finset.range n, (∑ α ∈ F k, (X : ℝ[X]) ^ (oneWayLuckyCount α ω₀)) =
      C (unluckyCircleFormula n k) * X ^ (n - k) := fun k hk ↦ by
    have hpow : ∀ α ∈ F k, (X : ℝ[X]) ^ (oneWayLuckyCount α ω₀) = X ^ (n - k) := fun α hα ↦ by
      have := (Finset.mem_filter.mp hα).2; have := oneWayLuckyCount_add_oneWayUnluckyCount α ω₀
      congr 1; omega
    rw [Finset.sum_congr rfl hpow, Finset.sum_const, nsmul_eq_mul, ← map_natCast C,
      card_parkingFunctions_unluckyCount_eq hn (Finset.mem_range.mp hk)]
  have hbij : (∏ i ∈ Finset.Icc 1 (n - 1), (C (i : ℝ) + ((n - i + 1 : ℕ) : ℝ) • X)) =
      ∏ m ∈ Finset.Icc 2 n,
        (((m - 1 : ℕ) : ℝ) • (1 : ℝ[X]) + ((n + 1 - (m - 1) : ℕ) : ℝ) • X) :=
    Finset.prod_bij (fun i _ ↦ i + 1) (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ⟨m - 1, by simp only [Finset.mem_Icc] at hm ⊢; omega,
        by simp only [Finset.mem_Icc] at hm; omega⟩) fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        simp [Polynomial.smul_eq_C_mul, show n - i + 1 = n + 1 - i by omega]
  rw [Finset.sum_congr rfl hLHS, hbij, prod_Icc_smul_add hn (Nat.le_succ n) 1 X,
    prod_Icc_sub_succ n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [one_pow, mul_one, ← unluckyCircleFormula_def,
    show n - k = 1 + (n - 1 - k) by have := Finset.mem_range.mp hk; omega, pow_add]; ring

/-! ### One-way formula discrepancy, `n = 3` counterexample, and sharp repairs -/

/-- Sum-of-products formula `\mathcal{U}_n(k)` with denominator `n - (i - 1)`. -/
noncomputable def unluckyOneWayFormula (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * ∑ Ck ∈ (Finset.Icc 2 n).powersetCard k,
    ∏ i ∈ Ck, ((i - 1 : ℕ) : ℝ) / ((n - (i - 1) : ℕ) : ℝ)

/-- Definitional unfolding of `unluckyOneWayFormula`. -/
theorem unluckyOneWayFormula_def (n k : ℕ) :
    unluckyOneWayFormula n k = (n.factorial : ℝ) * ∑ Ck ∈ (Finset.Icc 2 n).powersetCard k,
      ∏ i ∈ Ck, ((i - 1 : ℕ) : ℝ) / ((n - (i - 1) : ℕ) : ℝ) := by rfl

/-- Zero-unlucky base value `\mathcal{U}_n(0) = n!`. -/
@[simp, grind =] theorem unluckyOneWayFormula_zero (n : ℕ) :
    unluckyOneWayFormula n 0 = (n.factorial : ℝ) := by simp [unluckyOneWayFormula_def]

/-- At `n = 3, k = 2`, `unluckyOneWayFormula 3 2 = 6`. -/
theorem unluckyOneWayFormula_three_two : unluckyOneWayFormula 3 2 = 6 := by
  rw [unluckyOneWayFormula_def, show (Finset.Icc 2 3).powersetCard 2 = {{2, 3}} by decide,
    Finset.sum_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num [Nat.factorial]

private theorem card_oneWayUnluckyCount_fin3_two : ∀ ω : Fin 3 → Bool,
    (Finset.univ.filter fun α : Fin 3 → Fin 3 ↦ oneWayUnluckyCount α ω = 2).card = 5 := by decide

/-- On the one-way street `Fin 3`, the expected number of `α : Fin 3 → Fin 3` with
`oneWayUnluckyCount α ω = 2` equals `5` for every `p : ℝ`. -/
theorem sum_oneWayUnluckyCount_fin3_two (p : ℝ) :
    (∑ α : Fin 3 → Fin 3, ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin 3 → Bool ↦ oneWayUnluckyCount α ω = 2), coinWeight p ω) = 5 := by
  simp only [Finset.sum_filter]; rw [Finset.sum_comm]
  simp_rw [show ∀ ω : Fin 3 → Bool, (∑ α : Fin 3 → Fin 3,
      if oneWayUnluckyCount α ω = 2 then coinWeight p ω else 0) = 5 * coinWeight p ω from fun ω ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, card_oneWayUnluckyCount_fin3_two ω, nsmul_eq_mul]
    norm_num, ← Finset.mul_sum, sum_coinWeight, mul_one]

/-- On the one-way street `Fin 3`, the expected number of `α : Fin 3 → Fin 3` satisfying
`OneWayAllPark α ω` and `oneWayUnluckyCount α ω = 2` equals `2` for every `p : ℝ`. -/
theorem sum_oneWayAllPark_unluckyCount_fin3_two (p : ℝ) :
    (∑ α : Fin 3 → Fin 3, ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin 3 → Bool ↦ OneWayAllPark α ω ∧ oneWayUnluckyCount α ω = 2),
      coinWeight p ω) = 2 := by
  rw [sum_oneWayAllPark_unluckyCount_eq (by decide : 1 ≤ 3) (by decide : 2 < 3) p,
    unluckyCircleFormula_def, show (Finset.Icc 2 3).powersetCard 2 = {{2, 3}} by decide,
    Finset.sum_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num [Nat.factorial]

/-- Counterexample to `unluckyOneWayFormula` on the one-way street `Fin 3` at `k = 2` for every
`p ∈ Set.Icc 0 1`: expected counts are `5` on `[3]^3` and `2` on `OneWayAllPark`, neither equal to
`unluckyOneWayFormula 3 2 = 6`. -/
theorem oneWayUnluckyFormula_counterexample_fin3 {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    27 * (oneWayParkingMeasure 3 3 p).real {x | oneWayUnluckyCount x.1 x.2 = 2} = 5 ∧
      27 * (oneWayParkingMeasure 3 3 p).real
        {x | OneWayAllPark x.1 x.2 ∧ oneWayUnluckyCount x.1 x.2 = 2} = 2 ∧
      27 * (oneWayParkingMeasure 3 3 p).real {x | oneWayUnluckyCount x.1 x.2 = 2} ≠
        unluckyOneWayFormula 3 2 ∧
      27 * (oneWayParkingMeasure 3 3 p).real
        {x | OneWayAllPark x.1 x.2 ∧ oneWayUnluckyCount x.1 x.2 = 2} ≠
        unluckyOneWayFormula 3 2 := by
  classical
  have h1 : 27 * (oneWayParkingMeasure 3 3 p).real {x | oneWayUnluckyCount x.1 x.2 = 2} = 5 := by
    rw [oneWayParkingMeasure_def, prod_unif_coinVec_real_apply 3 3 (by decide) hp
      (fun α ω ↦ oneWayUnluckyCount α ω = 2), sum_oneWayUnluckyCount_fin3_two p]; norm_num
  have h2 : 27 * (oneWayParkingMeasure 3 3 p).real
      {x | OneWayAllPark x.1 x.2 ∧ oneWayUnluckyCount x.1 x.2 = 2} = 2 := by
    rw [oneWayParkingMeasure_def, prod_unif_coinVec_real_apply 3 3 (by decide) hp
      (fun α ω ↦ OneWayAllPark α ω ∧ oneWayUnluckyCount α ω = 2),
      sum_oneWayAllPark_unluckyCount_fin3_two p]; norm_num
  refine ⟨h1, h2, ?_, ?_⟩ <;> rw [unluckyOneWayFormula_three_two] <;>
    [rw [h1]; rw [h2]] <;> norm_num

/-- Inner generating polynomial `∏ i ∈ Finset.Icc 2 n, ((i - 1) X + (n - (i - 1)))` producing the
Khidr–El-Desouky / OEIS A071208 triangular array (`1` when `n ≤ 1`). -/
noncomputable def oeisA071208Poly (n : ℕ) : ℝ[X] :=
  ∏ i ∈ Finset.Icc 2 n, (((i - 1 : ℕ) : ℝ) • X + C ((n - (i - 1) : ℕ) : ℝ))

/-- Definitional unfolding of `oeisA071208Poly`. -/
theorem oeisA071208Poly_def (n : ℕ) : oeisA071208Poly n =
    ∏ i ∈ Finset.Icc 2 n, (((i - 1 : ℕ) : ℝ) • X + C ((n - (i - 1) : ℕ) : ℝ)) := by rfl

/-- Generating polynomial identity for `unluckyOneWayFormula` (`1 ≤ n`). -/
theorem unluckyOneWayFormula_generatingPoly {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) • oeisA071208Poly n = ∑ k ∈ Finset.range n, C (unluckyOneWayFormula n k) * X ^ k := by
  have h := prod_Icc_smul_add hn le_rfl X 1
  simp only [Polynomial.smul_eq_C_mul, mul_one, one_pow, prod_Icc_sub_self hn] at h
  have hn_fac : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hn)
  rw [oeisA071208Poly_def, show ∏ i ∈ Finset.Icc 2 n,
      (((i - 1 : ℕ) : ℝ) • X + C ((n - (i - 1) : ℕ) : ℝ)) =
    ∏ i ∈ Finset.Icc 2 n, (C ((i - 1 : ℕ) : ℝ) * X + C ((n - (i - 1) : ℕ) : ℝ)) by
      simp [Polynomial.smul_eq_C_mul], h, Polynomial.smul_eq_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← mul_assoc, ← map_mul, ← mul_assoc, hn_fac, unluckyOneWayFormula_def]

/-- Sharp circular `[n]^n` repair for `unluckyOneWayFormula` on the circular street `Fin n`. -/
theorem sum_circle_fin_unluckyCount_eq {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n) (p : ℝ) :
    (∑ α : Fin n → Fin n, ∑ ω ∈ Finset.univ.filter
        (fun ω : Fin n → Bool ↦ circleUnluckyCount α ω = k), coinWeight p ω) =
      unluckyOneWayFormula n k := by
  rw [sum_univ_circle_unlucky_eq_rec hn p k]
  have hpoly : (∑ j ∈ Finset.range n, C ((n : ℝ) * (circleUnluckyRec n n j : ℝ)) * X ^ j) =
      ∑ j ∈ Finset.range n, C (unluckyOneWayFormula n j) * X ^ j := by
    rw [← unluckyOneWayFormula_generatingPoly hn, oeisA071208Poly_def,
      prod_Icc_circleUnluckyRec hn le_rfl, Polynomial.smul_eq_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← map_mul]
  have hc := congrArg (fun P : ℝ[X] ↦ P.coeff k) hpoly
  rwa [coeff_sum_range_C_mul_X_pow _ hk, coeff_sum_range_C_mul_X_pow _ hk] at hc

private theorem prod_Icc_linear_eq_sum_stirlingFirst (m : ℕ) (y z : ℝ[X]) :
    (∏ i ∈ Finset.Icc 1 m, (y + (i : ℝ) • z)) = ∑ j ∈ Finset.range (m + 1),
      C (Nat.stirlingFirst (m + 1) (j + 1) : ℝ) * y ^ j * z ^ (m - j) := by
  induction m with
  | zero => simp [Nat.stirlingFirst_self]
  | succ r ih =>
    rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), ih, mul_comm, Polynomial.smul_eq_C_mul]
    have h0 := Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self (r + 1))
    have hres := @poly_rec_mul_step r (fun j ↦ (Nat.stirlingFirst (r + 1) (j + 1) : ℝ))
      (fun j ↦ (Nat.stirlingFirst (r + 2) (j + 1) : ℝ)) ((r + 1 : ℕ) : ℝ) 1 y z
      (by simp [h0]) (by simp [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero])
      fun k ↦ by exact_mod_cast (by rw [Nat.stirlingFirst_succ_succ (r + 1) (k + 1)]; ring :
        Nat.stirlingFirst (r + 2) (k + 1 + 1) =
          (r + 1) * Nat.stirlingFirst (r + 1) (k + 1 + 1) + 1 * Nat.stirlingFirst (r + 1) (k + 1))
    simpa [map_one, one_mul, add_comm y _] using hres

/-- Expansion of `oeisA071208Poly n` in unsigned Stirling numbers of the first kind. -/
theorem oeisA071208Poly_eq_sum_stirlingFirst {n : ℕ} (hn : 1 ≤ n) :
    oeisA071208Poly n = ∑ j ∈ Finset.range n,
      C ((Nat.stirlingFirst n (j + 1) * n ^ j : ℕ) : ℝ) * (X - 1) ^ (n - 1 - j) := by
  have hbij : oeisA071208Poly n = ∏ i ∈ Finset.Icc 1 (n - 1), (C (n : ℝ) + (i : ℝ) • (X - 1)) := by
    rw [oeisA071208Poly_def]; refine Finset.prod_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun i hi ↦ ⟨i + 1, by simp only [Finset.mem_Icc] at hi ⊢; omega, by omega⟩) fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk; simp_rw [Polynomial.smul_eq_C_mul]
    rw [Nat.cast_sub (by omega : k - 1 ≤ n), map_sub]; ring
  rw [hbij, prod_Icc_linear_eq_sum_stirlingFirst (n - 1) (C (n : ℝ)) (X - 1),
    Nat.sub_add_cancel hn]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_pow, ← map_mul, Nat.cast_mul, Nat.cast_pow]

/-! ### Weighted Pascal's triangle, sample calculation, and explicit triangular arrays -/

/-- Sample weighted Pascal calculation (`n = 4, i = 3, k = 1`): `E_4(3, 1) = 11`. -/
theorem expectedPartialUnlucky_four_three_one (p : ℝ) : expectedPartialUnlucky 4 3 p 1 = 11 := by
  rw [expectedPartialUnlucky_eq_rec]; norm_num [circleUnluckyRec]

/-- Limiting empty-street entry (`n = 4, i = 0, k = 0`): `E_4(0, 0) = 0`. -/
theorem expectedPartialUnlucky_four_zero_zero (p : ℝ) : expectedPartialUnlucky 4 0 p 0 = 0 :=
  expectedPartialUnlucky_zero_left 4 p 0

/-- Limiting last-row identity (`i = n`): `expectedPartialUnlucky n n p k` equals
`unluckyCircleFormula n k`. -/
theorem expectedPartialUnlucky_self_eq_formula {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n) (p : ℝ) :
    expectedPartialUnlucky n n p k = unluckyCircleFormula n k :=
  expectedCircleUnlucky_eq_formula hn hk p

/-- Limiting all-lucky entry (`n = 4, i = 4, k = 0`): `E_4(4, 0) = 4! = 24`. -/
theorem expectedPartialUnlucky_four_four_zero (p : ℝ) :
    expectedPartialUnlucky 4 4 p 0 = (Nat.factorial 4 : ℝ) ∧
      expectedPartialUnlucky 4 4 p 0 = 24 := by
  rw [expectedPartialUnlucky_self_eq_formula (by decide : 1 ≤ 4) (by decide : 0 < 4) p,
    unluckyCircleFormula_zero]; exact ⟨rfl, by norm_num [Nat.factorial]⟩

/-- Characterization of when both weights `(n + 1) - (i - 1)` and `i - 1` equal `1`, together with
`E_3(2, 0) = 3` at `n = 3, i = 2`. -/
theorem weightedPascal_weights_eq_one_iff (n i : ℕ) (p : ℝ) :
    ((n + 1 - (i - 1) = 1 ∧ i - 1 = 1) ↔ n = 1 ∧ i = 2) ∧ expectedPartialUnlucky 3 2 p 0 = 3 :=
  ⟨by omega, by rw [expectedPartialUnlucky_eq_rec]; norm_num [circleUnluckyRec]⟩

/-- Explicit Pascal triangular array for `0 ≤ d ≤ n ≤ 4` (`0` for `n < d`). -/
def pascalTableFin5 (n d : Fin 5) : ℕ := match n.1, d.1 with
  | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1
  | 4, 0 => 1 | 4, 1 => 4 | 4, 2 => 6 | 4, 3 => 4 | 4, 4 => 1 | _, _ => 0

/-- Definitional unfolding of `pascalTableFin5`. -/
theorem pascalTableFin5_def (n d : Fin 5) : pascalTableFin5 n d = match n.1, d.1 with
    | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1
    | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1
    | 4, 0 => 1 | 4, 1 => 4 | 4, 2 => 6 | 4, 3 => 4 | 4, 4 => 1 | _, _ => 0 := by rfl

/-- Every entry of `pascalTableFin5` equals the binomial coefficient `n.1.choose d.1`. -/
theorem pascalTableFin5_eq_choose : ∀ n d : Fin 5, pascalTableFin5 n d = n.1.choose d.1 := by decide

/-- Pascal's recurrence on `pascalTableFin5` for `1 ≤ n.1` and `1 ≤ d.1`. -/
theorem pascalTableFin5_rec {n d : Fin 5} (hn : 1 ≤ n.1) (hd : 1 ≤ d.1) :
    pascalTableFin5 n d = pascalTableFin5 ⟨n.1 - 1, by omega⟩ d +
      pascalTableFin5 ⟨n.1 - 1, by omega⟩ ⟨d.1 - 1, by omega⟩ := by
  simp_rw [pascalTableFin5_eq_choose]
  obtain ⟨n', hn'⟩ : ∃ n', n.1 = n' + 1 := ⟨n.1 - 1, by omega⟩
  obtain ⟨d', hd'⟩ : ∃ d', d.1 = d' + 1 := ⟨d.1 - 1, by omega⟩
  simp only [hn', hd', Nat.add_sub_cancel]; rw [Nat.choose_succ_succ, add_comm]

/-- Explicit OEIS A220884 triangular array for `0 ≤ j ≤ i ≤ 5` (`0` for `i ≤ j` when `1 ≤ i`). -/
def oeisTableFin6 (i j : Fin 6) : ℕ := match i.1, j.1 with
  | 0, 0 => 1 | 1, 0 => 1 | 2, 0 => 2 | 2, 1 => 1 | 3, 0 => 6 | 3, 1 => 8 | 3, 2 => 2
  | 4, 0 => 24 | 4, 1 => 58 | 4, 2 => 37 | 4, 3 => 6
  | 5, 0 => 120 | 5, 1 => 444 | 5, 2 => 504 | 5, 3 => 204 | 5, 4 => 24 | _, _ => 0

/-- Definitional unfolding of `oeisTableFin6`. -/
theorem oeisTableFin6_def (i j : Fin 6) : oeisTableFin6 i j = match i.1, j.1 with
    | 0, 0 => 1 | 1, 0 => 1 | 2, 0 => 2 | 2, 1 => 1 | 3, 0 => 6 | 3, 1 => 8 | 3, 2 => 2
    | 4, 0 => 24 | 4, 1 => 58 | 4, 2 => 37 | 4, 3 => 6
    | 5, 0 => 120 | 5, 1 => 444 | 5, 2 => 504 | 5, 3 => 204 | 5, 4 => 24 | _, _ => 0 := by rfl

private theorem circleUnluckyRec_eq_oeisTableFin6 :
    ∀ i j : Fin 6, 1 ≤ i.1 → circleUnluckyRec (i.1 + 1) i.1 j.1 = oeisTableFin6 i j := by decide

/-- Every row `1 ≤ i ≤ 5` of `oeisTableFin6` equals `expectedCircleUnlucky i p j` for all
`p : ℝ`. -/
theorem expectedCircleUnlucky_eq_oeisTableFin6 (i j : Fin 6) (hi : 1 ≤ i.1) (p : ℝ) :
    expectedCircleUnlucky i.1 p j.1 = (oeisTableFin6 i j : ℝ) := by
  rw [expectedCircleUnlucky_def, expectedPartialUnlucky_eq_rec,
    circleUnluckyRec_eq_oeisTableFin6 i j hi]

/-- Every entry `0 ≤ i, j ≤ 5` of `oeisTableFin6` (including `i = 0`) equals both
`unluckyCircleFormula i j` and `(oeisGeneratingPoly i).coeff j`. -/
theorem unluckyCircleFormula_and_coeff_eq_oeisTableFin6 (i j : Fin 6) :
    unluckyCircleFormula i.1 j.1 = (oeisTableFin6 i j : ℝ) ∧
      (oeisGeneratingPoly i.1).coeff j.1 = (oeisTableFin6 i j : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hi1
  · obtain rfl : i = 0 := Fin.ext hi0.symm
    rcases eq_or_ne j 0 with rfl | hj
    · simp [oeisTableFin6_def, unluckyCircleFormula_def]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
      have htab : ∀ x : Fin 6, x ≠ 0 → oeisTableFin6 0 x = 0 := by decide
      have he : (Finset.Icc 2 0).powersetCard j.1 = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp [hjpos])
      rw [htab j hj, unluckyCircleFormula_def, show (0 : Fin 6).1 = 0 from rfl, he]
      simp [Polynomial.coeff_one, Fin.val_eq_zero_iff, hj]
  · rw [unluckyCircleFormula_generatingPoly hi1]
    by_cases hlt : j.1 < i.1
    · rw [coeff_sum_range_C_mul_X_pow _ hlt, ← expectedCircleUnlucky_eq_formula hi1 hlt 1,
        expectedCircleUnlucky_eq_oeisTableFin6 i j hi1 1]; exact ⟨rfl, rfl⟩
    · have htab : oeisTableFin6 i j = 0 := by
        rw [← circleUnluckyRec_eq_oeisTableFin6 i j hi1]
        exact circleUnluckyRec_eq_zero_of_le (le_of_not_gt hlt)
      have hc0 : (∑ k ∈ Finset.range i.1, C (unluckyCircleFormula i.1 k) * X ^ k).coeff j.1 =
          0 := by simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hlt]
      rw [hc0, unluckyCircleFormula_eq_zero_of_le hi1 (le_of_not_gt hlt), htab]; simp

/-- Explicit weighted Pascal triangular array for `n = 4` and `0 ≤ i, k ≤ 4`. -/
def weightedPascalTableFin5 (i k : Fin 5) : ℕ := match i.1, k.1 with
  | 1, 0 => 1 | 2, 0 => 4 | 2, 1 => 1 | 3, 0 => 12 | 3, 1 => 11 | 3, 2 => 2
  | 4, 0 => 24 | 4, 1 => 58 | 4, 2 => 37 | 4, 3 => 6 | _, _ => 0

/-- Definitional unfolding of `weightedPascalTableFin5`. -/
theorem weightedPascalTableFin5_def (i k : Fin 5) :
    weightedPascalTableFin5 i k = match i.1, k.1 with
    | 1, 0 => 1 | 2, 0 => 4 | 2, 1 => 1 | 3, 0 => 12 | 3, 1 => 11 | 3, 2 => 2
    | 4, 0 => 24 | 4, 1 => 58 | 4, 2 => 37 | 4, 3 => 6 | _, _ => 0 := by rfl

private theorem circleUnluckyRec_five_eq_table :
    ∀ i k : Fin 5, circleUnluckyRec 5 i.1 k.1 = weightedPascalTableFin5 i k := by decide

/-- Every entry `0 ≤ i, k ≤ 4` of `weightedPascalTableFin5` equals `expectedPartialUnlucky 4 i p k`
for every `p : ℝ`. -/
theorem expectedPartialUnlucky_four_eq_table (i k : Fin 5) (p : ℝ) :
    expectedPartialUnlucky 4 i.1 p k.1 = (weightedPascalTableFin5 i k : ℝ) := by
  rw [expectedPartialUnlucky_eq_rec, circleUnluckyRec_five_eq_table i k]

end

end Papers.arxiv_2211_00536
