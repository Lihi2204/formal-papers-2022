module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Saki, Usef Faghihi, "A Fundamental
   Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning", arXiv:2205.15016 (v1),
   https://arxiv.org/abs/2205.15016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15016.Foundations
public import Papers.arxiv_2205_15016.DiscretePFL
public import Papers.arxiv_2205_15016.DiscreteConditional
public import PaperLib.Order.Lattice.ParametricTriangularNorm

import TauCeti.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Some Models of the Probabilistic Fuzzy Logic Framework (Sections 8–8.3)

Formalization of Sections 8–8.3 (`\label{Some Models of our PFL Framework}`, lines 803–1035) of
Amir Saki and Usef Faghihi, *"A Fundamental Probabilistic Fuzzy Logic Framework Suitable for Causal
Reasoning"* (`arXiv:2205.15016v1`), including concrete probability-space realizations and
counterexamples for the Standard Model Golden Property discrepancy. Sections 8.4–8.8 continue in
`Papers.«arxiv-2205.15016».ExtendedModels`.

## Main declarations

* **Standard Models (Section 8)**: `stdCondProb`, `stdCondProbNot`, `stdMultiCondProb`,
  `stdJointWeight`, `stdXiX`, `stdXiY`, `stdJointMeasure`,
  `stdJointMeasure_satisfiesGoldenProperty_at_nonbase`,
  `stdJointMeasure_satisfiesGoldenProperty_at_base_iff`,
  `stdJointMeasure_product_satisfiesGoldenProperty`, `counterexample_stdModel_golden_godel`,
  `counterexample_stdModel_golden_lukasiewicz`.
* **Classic Model (Section 8.1)**: `fuzzyCard`, `classicProb`, `classicProbUnit`,
  `classicCondProb`, `classicModel_prob_omegaIsA`, `classicModel_integral_xiRV`,
  `classicProb_add_compl_eq_one_iff`.
* **Classic Probability Based Model (Section 8.2)**: `classicProbBasedProb`,
  `classicProbBasedUnit`, `classicProbBased_prob_omegaIsA`, `stdProbBasedCondProb`,
  `nonStdProbBasedCondProb`, `nonStdProbBasedCondProb_bayes`.
* **Simple Fuzzy Model & Reproductive Capability Example (Section 8.3)**: `simpleFuzzyProb`,
  `simpleFuzzyCondProb`, `simpleFuzzy_prob_omegaIsA`, `simpleFuzzy_integral_xiRV`, `reproEarly`,
  `reproNormal`, `reproLate`, `reproBlockProb`, `reproIntervalProb`, `reproDayProb`,
  `reproMeasure`, `reproRV`, `repro_sum_early`, `repro_sum_normal`, `repro_sum_late`,
  `repro_sum_approx`, `repro_exp_early`, `repro_exp_normal`, `repro_exp_late`,
  `repro_exp_approx`, `repro_condProb_normal_given_early_57`,
  `repro_condProb_early_given_not_normal_57`, `repro_condProb_early_given_normal_57`,
  `repro_joint_57_eq`, `repro_joint_57_approx`, `exists_repro_experiment_star_of_attr`,
  `exists_repro_experiment_star_early`, `exists_repro_experiment_star_normal`,
  `exists_repro_experiment_star_late`.

## Source correspondence

* Section 8 (lines 808–837): Standard Models (`stdCondProb`, `stdCondProbNot`,
  `stdMultiCondProb`, `stdJointWeight`, `stdJointMeasure`, and Golden Property analysis).
* Section 8.1 (lines 838–884, Proposition on line 852): Classic Model (`fuzzyCard`, `classicProb`,
  `classicCondProb`, `classicProb_add_compl_eq_one_iff`, using canonical `_root_.fuzzyCompl`).
* Section 8.2 (lines 886–896): Classic Probability Based Model (`classicProbBasedProb`,
  `stdProbBasedCondProb`, `nonStdProbBasedCondProb`, `nonStdProbBasedCondProb_bayes`).
* Section 8.3 (lines 897–1035, Example `\ref{exreproductive}`, Table `\ref{speciestable}`, Figure
  `\ref{fuzzyreproductive}`): Simple Fuzzy Model (`simpleFuzzyProb`, `simpleFuzzyCondProb`,
  `reproEarly`, `reproNormal`, `reproLate`, `reproIntervalProb`, `reproDayProb`, `reproMeasure`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_15016

section Helpers

private lemma cond_real_div {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {s : Set Ω₀} (hs : MeasurableSet s) (t : Set Ω₀) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, div_eq_inv_mul]
private lemma cond_real_inter_mul {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {s : Set Ω₀} (hs : MeasurableSet s) (t : Set Ω₀) :
    (P[|s]).real t * P.real s = P.real (s ∩ t) := by
  have h := congrArg ENNReal.toReal (cond_mul_eq_inter hs t P)
  simpa only [ENNReal.toReal_mul, ← measureReal_def] using h
private lemma cond_real_le_one {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {s : Set Ω₀} (hs : MeasurableSet s) (t : Set Ω₀) :
    (P[|s]).real t ≤ 1 := by
  by_cases h0 : P s = 0
  · rw [measureReal_def, cond_apply hs, h0]; simp
  · have hprob : IsProbabilityMeasure (P[|s]) := cond_isProbabilityMeasure h0
    exact measureReal_le_one
private lemma toMeasure_real_ofFintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw₀ : ∀ a, 0 ≤ w a)
    (hw₁ : ∑ a : α, ENNReal.ofReal (w a) = 1) (A : Set α) :
    (PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) hw₁).toMeasure.real A =
      ∑ a : α, A.indicator w a := by
  let p := PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) hw₁
  have hmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hne : ∀ a ∈ Finset.univ, A.indicator (⇑p) a ≠ ⊤ := fun a _ ↦ by
    by_cases ha : a ∈ A <;> simp [ha, PMF.apply_ne_top]
  rw [measureReal_def, PMF.toMeasure_apply (p := p) hmeas, tsum_fintype, ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ A <;> simp [p, ha, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₀ a)]
private instance instMeasurableSingletonClassFin2Prod :
    MeasurableSingletonClass (Fin 2 × Fin 2) where
  measurableSet_singleton ω := by
    rw [← Set.singleton_prod_singleton]
    exact (measurableSet_singleton ω.1).prod (measurableSet_singleton ω.2)
private lemma sum_range_ten_nat : ∑ j ∈ Finset.range 10, (j : ℝ) = 45 := by
  norm_num [Finset.sum_range_succ]
private lemma sum_range_ten_sq : ∑ j ∈ Finset.range 10, ((j : ℝ) ^ 2) = 285 := by
  norm_num [Finset.sum_range_succ]
private lemma sum_range_ten_affine (a b c : ℝ) :
    ∑ j ∈ Finset.range 10, (a + b * (j : ℝ)) * (c / 10) = c * (a + 9 / 2 * b) := by
  have h : ∀ j ∈ Finset.range 10,
      (a + b * (j : ℝ)) * (c / 10) = (c / 10) * a + (c / 10 * b) * (j : ℝ) := fun j _ ↦ by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, sum_range_ten_nat]; ring
private lemma sum_range_ten_quad (a b d c : ℝ) :
    ∑ j ∈ Finset.range 10, (a + b * (j : ℝ) + d * (j : ℝ) ^ 2) * (c / 10) =
      c * (a + 9 / 2 * b + 57 / 2 * d) := by
  have h : ∀ j ∈ Finset.range 10,
      (a + b * (j : ℝ) + d * (j : ℝ) ^ 2) * (c / 10) =
        ((c / 10) * a + (c / 10 * b) * (j : ℝ)) + (c / 10 * d) * (j : ℝ) ^ 2 :=
    fun j _ ↦ by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_range_ten_nat,
    sum_range_ten_sq]; ring
private lemma sum_range_mul_ten (n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.range (10 * n), f x =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range 10, f (10 * k + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun k ↦ ∑ j ∈ Finset.range 10, f (10 * k + j)) n]
private lemma sum_range_20_eq (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range 20, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

end Helpers

/-! ### Section 8: Standard Models -/

section StandardModels

/-- Subjective conditional probability
$\mathbb{P}_T(y_0\text{ is } B \mid x_0\text{ is } A) = T(p_B, p_A) / p_A$ in a Standard Model. -/
def stdCondProb (T : TNorm) (pA pB : unitInterval) : ℝ := (T pB pA : ℝ) / (pA : ℝ)
@[simp, grind =] theorem stdCondProb_apply (T : TNorm) (pA pB : unitInterval) :
    stdCondProb T pA pB = (T pB pA : ℝ) / (pA : ℝ) := rfl
theorem stdCondProb_nonneg (T : TNorm) (pA pB : unitInterval) : 0 ≤ stdCondProb T pA pB :=
  div_nonneg (T pB pA).2.1 pA.2.1
theorem stdCondProb_le_one (T : TNorm) (pA pB : unitInterval) : stdCondProb T pA pB ≤ 1 := by
  by_cases hpA : (pA : ℝ) = 0
  · rw [stdCondProb_apply, hpA, div_zero]; exact zero_le_one
  · exact (div_le_one (lt_of_le_of_ne pA.2.1 (Ne.symm hpA))).mpr (T.le_right pB pA)
theorem stdCondProb_mul (T : TNorm) {pA : unitInterval} (hpA : 0 < (pA : ℝ))
    (pB : unitInterval) : stdCondProb T pA pB * (pA : ℝ) = (T pB pA : ℝ) :=
  div_mul_cancel₀ _ hpA.ne'
theorem stdCondProb_bayes (T : TNorm) {pA pB : unitInterval} (hpA : 0 < (pA : ℝ))
    (hpB : 0 < (pB : ℝ)) :
    stdCondProb T pA pB * (pA : ℝ) = stdCondProb T pB pA * (pB : ℝ) := by
  rw [stdCondProb_mul T hpA pB, stdCondProb_mul T hpB pA, T.comm]

/-- Subjective conditional probability
$\mathbb{P}_T(y_0\text{ is } B \mid \neg(x_0\text{ is } A)) = (p_B - T(p_B, p_A)) / (1 - p_A)$
determined by Bayes' rule in a Standard Model. -/
def stdCondProbNot (T : TNorm) (pA pB : unitInterval) : ℝ :=
  ((pB : ℝ) - (T pB pA : ℝ)) / (1 - (pA : ℝ))
@[simp, grind =] theorem stdCondProbNot_apply (T : TNorm) (pA pB : unitInterval) :
    stdCondProbNot T pA pB = ((pB : ℝ) - (T pB pA : ℝ)) / (1 - (pA : ℝ)) := rfl
theorem stdCondProbNot_nonneg (T : TNorm) (pA pB : unitInterval) : 0 ≤ stdCondProbNot T pA pB :=
  div_nonneg (sub_nonneg.mpr (T.le_left pB pA)) (sub_nonneg.mpr pA.2.2)
theorem stdCondProbNot_le_one (T : TNorm) {pA pB : unitInterval}
    (hL : TNorm.lukasiewicz pA pB ≤ T pA pB) : stdCondProbNot T pA pB ≤ 1 := by
  by_cases hpA : (pA : ℝ) = 1
  · rw [stdCondProbNot_apply, hpA, sub_self, div_zero]; exact zero_le_one
  · have hpos : 0 < 1 - (pA : ℝ) := sub_pos.mpr (lt_of_le_of_ne pA.2.2 hpA)
    have hL' : (pA : ℝ) + (pB : ℝ) - 1 ≤ (T pB pA : ℝ) := by
      have h1 : (TNorm.lukasiewicz pA pB : ℝ) ≤ (T pA pB : ℝ) := hL
      rw [TNorm.coe_lukasiewicz, T.comm pA pB] at h1
      exact le_trans (le_max_right 0 _) h1
    rw [stdCondProbNot_apply, div_le_one hpos]; linarith
theorem stdCondProb_total_prob (T : TNorm) {pA : unitInterval} (hpA₀ : 0 < (pA : ℝ))
    (hpA₁ : (pA : ℝ) < 1) (pB : unitInterval) :
    stdCondProb T pA pB * (pA : ℝ) + stdCondProbNot T pA pB * (1 - (pA : ℝ)) = (pB : ℝ) := by
  have hne : 1 - (pA : ℝ) ≠ 0 := sub_ne_zero.mpr hpA₁.ne'
  rw [stdCondProb_mul T hpA₀ pB, stdCondProbNot_apply, div_mul_cancel₀ _ hne]; ring

/-- Multi-event $n$-ary conjunction conditional probability
$T(\mathrm{ys} \mathbin{++} \mathrm{xs}) / T(\mathrm{xs})$ in a Standard Model. -/
def stdMultiCondProb (T : TNorm) (ys xs : List unitInterval) : ℝ :=
  (T.prodList (ys ++ xs) : ℝ) / (T.prodList xs : ℝ)
@[simp, grind =] theorem stdMultiCondProb_apply (T : TNorm) (ys xs : List unitInterval) :
    stdMultiCondProb T ys xs = (T.prodList (ys ++ xs) : ℝ) / (T.prodList xs : ℝ) := rfl
theorem stdMultiCondProb_eq_stdCondProb (T : TNorm) (ys xs : List unitInterval) :
    stdMultiCondProb T ys xs = stdCondProb T (T.prodList xs) (T.prodList ys) := by
  rw [stdMultiCondProb_apply, TNorm.prodList_append, stdCondProb_apply]
theorem stdMultiCondProb_nonneg (T : TNorm) (ys xs : List unitInterval) :
    0 ≤ stdMultiCondProb T ys xs := by
  rw [stdMultiCondProb_eq_stdCondProb]; exact stdCondProb_nonneg T _ _
theorem stdMultiCondProb_le_one (T : TNorm) (ys xs : List unitInterval) :
    stdMultiCondProb T ys xs ≤ 1 := by
  rw [stdMultiCondProb_eq_stdCondProb]; exact stdCondProb_le_one T _ _

/-- Four-cell joint weight table for $(\xi_{x,A}, \xi_{y,B})$ on `Fin 2 × Fin 2`. -/
def stdJointWeight (T : TNorm) (a b : unitInterval) (q : Fin 2 × Fin 2) : ℝ :=
  if q.1 = 1 then
    if q.2 = 1 then (T a b : ℝ) else (a : ℝ) - (T a b : ℝ)
  else
    if q.2 = 1 then (b : ℝ) - (T a b : ℝ) else 1 - (a : ℝ) - (b : ℝ) + (T a b : ℝ)
@[simp, grind =] theorem stdJointWeight_apply (T : TNorm) (a b : unitInterval) (q : Fin 2 × Fin 2) :
    stdJointWeight T a b q =
      if q.1 = 1 then
        if q.2 = 1 then (T a b : ℝ) else (a : ℝ) - (T a b : ℝ)
      else
        if q.2 = 1 then (b : ℝ) - (T a b : ℝ) else 1 - (a : ℝ) - (b : ℝ) + (T a b : ℝ) := rfl
theorem stdJointWeight_zero_zero_nonneg_iff (T : TNorm) (a b : unitInterval) :
    0 ≤ stdJointWeight T a b (0, 0) ↔ TNorm.lukasiewicz a b ≤ T a b := by
  rw [stdJointWeight_apply]
  simp only [zero_ne_one, ↓reduceIte, ← Subtype.coe_le_coe, TNorm.coe_lukasiewicz]
  refine ⟨fun h ↦ max_le (T a b).2.1 (by linarith), fun h ↦ ?_⟩
  linarith [le_max_right (0 : ℝ) ((a : ℝ) + (b : ℝ) - 1)]
theorem stdJointWeight_nonneg {T : TNorm} {a b : unitInterval}
    (hL : TNorm.lukasiewicz a b ≤ T a b) (q : Fin 2 × Fin 2) :
    0 ≤ stdJointWeight T a b q := by
  rcases q with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> dsimp [stdJointWeight]
  · simpa [stdJointWeight] using (stdJointWeight_zero_zero_nonneg_iff T a b).mpr hL
  · exact sub_nonneg.mpr (T.le_right a b)
  · exact sub_nonneg.mpr (T.le_left a b)
  · exact (T a b).2.1
theorem stdJointWeight_sum_eq_one (T : TNorm) (a b : unitInterval) :
    stdJointWeight T a b (0, 0) + stdJointWeight T a b (0, 1) +
      stdJointWeight T a b (1, 0) + stdJointWeight T a b (1, 1) = 1 := by
  simp only [stdJointWeight_apply, zero_ne_one, ↓reduceIte]; ring

/-- For $T_{\mathrm{D}}$, the $(0, 0)$ weight is $-1/2 < 0$ at $a = b = 3/4$, showing
Łukasiewicz dominance $T_{\mathrm{L}} \le T$ is sharp. -/
theorem not_stdJointWeight_zero_zero_nonneg_drastic :
    stdJointWeight TNorm.drastic threeQuartersUnitInterval threeQuartersUnitInterval (0, 0) =
      -(1 / 2 : ℝ) := by
  classical
  have hmax : max threeQuartersUnitInterval threeQuartersUnitInterval ≠ 1 := by
    rw [max_self]; intro h
    have hval := congrArg Subtype.val h
    rw [coe_threeQuartersUnitInterval] at hval; norm_num at hval
  simp only [stdJointWeight_apply, zero_ne_one, ↓reduceIte,
    TNorm.drastic_eq_zero_of_max_ne_one hmax, coe_threeQuartersUnitInterval, Set.Icc.coe_zero]
  norm_num

/-- Realization of $\xi_{x,A}$ on `Fin 2 × Fin 2` (`x` at `q.1 = 1`, `xA` at `q.1 = 0`). -/
def stdXiX (x xA : ℝ) (q : Fin 2 × Fin 2) : ℝ := if q.1 = 1 then x else xA
@[simp, grind =] theorem stdXiX_apply (x xA : ℝ) (q : Fin 2 × Fin 2) :
    stdXiX x xA q = if q.1 = 1 then x else xA := rfl

/-- Realization of $\xi_{y,B}$ on `Fin 2 × Fin 2` (`y` at `q.2 = 1`, `yB` at `q.2 = 0`). -/
def stdXiY (y yB : ℝ) (q : Fin 2 × Fin 2) : ℝ := if q.2 = 1 then y else yB
@[simp, grind =] theorem stdXiY_apply (y yB : ℝ) (q : Fin 2 × Fin 2) :
    stdXiY y yB q = if q.2 = 1 then y else yB := rfl

theorem stdJointWeight_ofReal_sum (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) :
    ∑ q : Fin 2 × Fin 2, ENNReal.ofReal (stdJointWeight T a b q) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ stdJointWeight_nonneg hL q),
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsum := stdJointWeight_sum_eq_one T a b
  rw [show (stdJointWeight T a b (0, 0) + stdJointWeight T a b (0, 1)) +
    (stdJointWeight T a b (1, 0) + stdJointWeight T a b (1, 1)) = 1 by linarith, ENNReal.ofReal_one]

/-- Canonical four-cell joint probability measure on `Fin 2 × Fin 2` for a Standard Model. -/
def stdJointMeasure (T : TNorm) (a b : unitInterval) (hL : TNorm.lukasiewicz a b ≤ T a b) :
    Measure (Fin 2 × Fin 2) :=
  (PMF.ofFintype (fun q ↦ ENNReal.ofReal (stdJointWeight T a b q))
    (stdJointWeight_ofReal_sum T a b hL)).toMeasure
/-- `stdJointMeasure T a b hL` is a probability measure on `Fin 2 × Fin 2`. -/
instance stdJointMeasure_isProbabilityMeasure (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) :
    IsProbabilityMeasure (stdJointMeasure T a b hL) :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma stdJointMeasure_real (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) (A : Set (Fin 2 × Fin 2)) :
    (stdJointMeasure T a b hL).real A =
      A.indicator (stdJointWeight T a b) (0, 0) + A.indicator (stdJointWeight T a b) (0, 1) +
        A.indicator (stdJointWeight T a b) (1, 0) + A.indicator (stdJointWeight T a b) (1, 1) := by
  unfold stdJointMeasure
  rw [toMeasure_real_ofFintype _ (stdJointWeight_nonneg hL),
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring

private lemma stdXiX_preimage_other {x xA α : ℝ} (hαx : α ≠ x) (hαA : α ≠ xA) :
    stdXiX x xA ⁻¹' {α} = ∅ := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [stdXiX, hαx.symm, hαA.symm]
private lemma stdXiY_preimage_other {y yB β : ℝ} (hβy : β ≠ y) (hβB : β ≠ yB) :
    stdXiY y yB ⁻¹' {β} = ∅ := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [stdXiY, hβy.symm, hβB.symm]
theorem stdJointMeasure_prob_xiX_eq (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) {x xA : ℝ} (hx : x ≠ xA) :
    (stdJointMeasure T a b hL).real (stdXiX x xA ⁻¹' {x}) = (a : ℝ) := by
  rw [stdJointMeasure_real]; simp only [mem_preimage, mem_singleton_iff, stdXiX_apply,
    zero_ne_one, ↓reduceIte, hx.symm, not_false_eq_true, indicator_of_notMem, indicator_of_mem,
    stdJointWeight_apply, zero_add]; ring
theorem stdJointMeasure_prob_xiX_base (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) {x xA : ℝ} (hx : x ≠ xA) :
    (stdJointMeasure T a b hL).real (stdXiX x xA ⁻¹' {xA}) = 1 - (a : ℝ) := by
  rw [stdJointMeasure_real]; simp only [mem_preimage, mem_singleton_iff, stdXiX_apply,
    zero_ne_one, ↓reduceIte, hx, not_false_eq_true, indicator_of_notMem, indicator_of_mem,
    stdJointWeight_apply, add_zero]; ring
theorem stdJointMeasure_prob_xiY_eq (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) {y yB : ℝ} (hy : y ≠ yB) :
    (stdJointMeasure T a b hL).real (stdXiY y yB ⁻¹' {y}) = (b : ℝ) := by
  rw [stdJointMeasure_real]; simp only [mem_preimage, mem_singleton_iff, stdXiY_apply,
    zero_ne_one, ↓reduceIte, hy.symm, not_false_eq_true, indicator_of_notMem, indicator_of_mem,
    stdJointWeight_apply, zero_add]; ring
theorem stdJointMeasure_prob_inter_eq_eq (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) {x xA y yB : ℝ} (hx : x ≠ xA) (hy : y ≠ yB) :
    (stdJointMeasure T a b hL).real (stdXiX x xA ⁻¹' {x} ∩ stdXiY y yB ⁻¹' {y}) = (T a b : ℝ) := by
  rw [stdJointMeasure_real]; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff,
    stdXiX_apply, stdXiY_apply, zero_ne_one, ↓reduceIte, hx.symm, hy.symm, false_and, and_false,
    not_false_eq_true, indicator_of_notMem, and_self, indicator_of_mem, stdJointWeight_apply,
    zero_add]
theorem stdJointMeasure_prob_inter_base_eq (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) {x xA y yB : ℝ} (hx : x ≠ xA) (hy : y ≠ yB) :
    (stdJointMeasure T a b hL).real (stdXiX x xA ⁻¹' {xA} ∩ stdXiY y yB ⁻¹' {y}) =
      (b : ℝ) - (T a b : ℝ) := by
  rw [stdJointMeasure_real]; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff,
    stdXiX_apply, stdXiY_apply, zero_ne_one, ↓reduceIte, hx, hy.symm, and_false, false_and,
    not_false_eq_true, indicator_of_notMem, and_self, indicator_of_mem, stdJointWeight_apply,
    zero_add, add_zero]
theorem stdJointMeasure_condProb_xiY_given_xiX_eq (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) {x xA y yB : ℝ} (hx : x ≠ xA) (hy : y ≠ yB) :
    ((stdJointMeasure T a b hL)[|stdXiX x xA ⁻¹' {x}]).real (stdXiY y yB ⁻¹' {y}) =
      stdCondProb T a b := by
  rw [cond_real_div (Set.toFinite _).measurableSet, stdJointMeasure_prob_inter_eq_eq T a b hL hx hy,
    stdJointMeasure_prob_xiX_eq T a b hL hx, stdCondProb_apply, T.comm]
theorem stdJointMeasure_condProb_xiY_given_xiX_base (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) {x xA y yB : ℝ} (hx : x ≠ xA) (hy : y ≠ yB) :
    ((stdJointMeasure T a b hL)[|stdXiX x xA ⁻¹' {xA}]).real (stdXiY y yB ⁻¹' {y}) =
      stdCondProbNot T a b := by
  rw [cond_real_div (Set.toFinite _).measurableSet,
    stdJointMeasure_prob_inter_base_eq T a b hL hx hy,
    stdJointMeasure_prob_xiX_base T a b hL hx, stdCondProbNot_apply, T.comm]

/-- **Repaired Golden Property at non-base conditioning value ($\alpha = x \neq x_A$)**:
in a Standard Model with any $t$-norm $T$, the conditional distribution of $\xi_{y,B}$ given
$\xi_{x,A} = x$ unconditionally satisfies the Golden Property with respect to $y_B$. -/
theorem stdJointMeasure_satisfiesGoldenProperty_at_nonbase (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) {x xA y yB : ℝ} (hx : x ≠ xA) (hy : y ≠ yB) :
    SatisfiesGoldenProperty (stdJointMeasure T a b hL) (stdXiY y yB) (stdXiX x xA) T x yB := by
  rw [satisfiesGoldenProperty_iff]; intro z hzB; by_cases hzy : z = y
  · subst hzy
    rw [stdJointMeasure_condProb_xiY_given_xiX_eq T a b hL hx hy, stdCondProb_apply,
      show eventProb (stdJointMeasure T a b hL) (stdXiX x xA ⁻¹' {x}) = a from
        Subtype.ext (stdJointMeasure_prob_xiX_eq T a b hL hx),
      show eventProb (stdJointMeasure T a b hL) (stdXiY z yB ⁻¹' {z}) = b from
        Subtype.ext (stdJointMeasure_prob_xiY_eq T a b hL hy),
      stdJointMeasure_prob_xiX_eq T a b hL hx]
  · rw [stdXiY_preimage_other hzy hzB, eventProb_empty, T.zero_left, Set.Icc.coe_zero,
      zero_div, measureReal_empty]

/-- **Golden Property characterization at the base value ($\alpha = x_A$)**:
for $x \neq x_A$, $y \neq y_B$, and $a < 1$, the conditional distribution of $\xi_{y,B}$ given
$\xi_{x,A} = x_A$ satisfies the Golden Property with respect to $y_B$ iff
$T(b, 1 - a) = b - T(a, b)$. -/
theorem stdJointMeasure_satisfiesGoldenProperty_at_base_iff (T : TNorm) (a b : unitInterval)
    (hL : TNorm.lukasiewicz a b ≤ T a b) {x xA y yB : ℝ} (hx : x ≠ xA) (hy : y ≠ yB)
    (ha : (a : ℝ) < 1) :
    SatisfiesGoldenProperty (stdJointMeasure T a b hL) (stdXiY y yB) (stdXiX x xA) T xA yB ↔
      (T b (unitInterval.symm a) : ℝ) = (b : ℝ) - (T a b : ℝ) := by
  rw [satisfiesGoldenProperty_iff]
  have hevX : eventProb (stdJointMeasure T a b hL) (stdXiX x xA ⁻¹' {xA}) =
      unitInterval.symm a :=
    Subtype.ext (by rw [coe_eventProb, coe_symm_eq, stdJointMeasure_prob_xiX_base T a b hL hx])
  have hpos : 0 < 1 - (a : ℝ) := sub_pos.mpr ha
  refine ⟨fun hG ↦ ?_, fun heq z hzB ↦ ?_⟩
  · have h := hG y hy
    rw [stdJointMeasure_condProb_xiY_given_xiX_base T a b hL hx hy, stdCondProbNot_apply, hevX,
      show eventProb (stdJointMeasure T a b hL) (stdXiY y yB ⁻¹' {y}) = b from
        Subtype.ext (stdJointMeasure_prob_xiY_eq T a b hL hy),
      stdJointMeasure_prob_xiX_base T a b hL hx, T.comm b a] at h
    exact (mul_right_cancel₀ hpos.ne' ((div_eq_div_iff hpos.ne' hpos.ne').mp h)).symm
  · by_cases hzy : z = y
    · subst hzy
      rw [stdJointMeasure_condProb_xiY_given_xiX_base T a b hL hx hy, stdCondProbNot_apply, hevX,
        show eventProb (stdJointMeasure T a b hL) (stdXiY z yB ⁻¹' {z}) = b from
          Subtype.ext (stdJointMeasure_prob_xiY_eq T a b hL hy),
        stdJointMeasure_prob_xiX_base T a b hL hx, T.comm b a, heq]
    · rw [stdXiY_preimage_other hzy hzB, eventProb_empty, T.zero_left, Set.Icc.coe_zero,
        zero_div, measureReal_empty]

/-- For $T_{\mathrm{P}}$, the conditional distribution of $\xi_{y,B}$ given $\xi_{x,A} = \alpha$
satisfies the Golden Property with respect to $y_B$ for all $\alpha$. -/
theorem stdJointMeasure_product_satisfiesGoldenProperty (a b : unitInterval)
    {x xA y yB : ℝ} (hx : x ≠ xA) (hy : y ≠ yB) (ha : (a : ℝ) < 1) (α : ℝ) :
    SatisfiesGoldenProperty
      (stdJointMeasure TNorm.product a b (TNorm.lukasiewicz_le_product a b))
      (stdXiY y yB) (stdXiX x xA) TNorm.product α yB := by
  let hL := TNorm.lukasiewicz_le_product a b
  by_cases hαx : α = x
  · subst hαx; exact stdJointMeasure_satisfiesGoldenProperty_at_nonbase TNorm.product a b hL hx hy
  · by_cases hαA : α = xA
    · subst hαA
      rw [stdJointMeasure_satisfiesGoldenProperty_at_base_iff TNorm.product a b hL hx hy ha,
        TNorm.coe_product, coe_symm_eq, TNorm.coe_product]; ring
    · rw [satisfiesGoldenProperty_iff]; intro z _
      rw [stdXiX_preimage_other hαx hαA, cond_empty]; simp

/-- Counterexample for the Golden Property under Gödel $t$-norm $T_{\mathrm{G}}$: for $a = 1/2$,
$b = 2/5$, $x = y = 1$, $x_A = y_B = 0$, Golden Property fails at $\alpha = 0$ ($0 \neq 4/5$). -/
theorem counterexample_stdModel_golden_godel :
    let a : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let b : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
    let hL : TNorm.lukasiewicz a b ≤ TNorm.godel a b :=
      le_trans (TNorm.lukasiewicz_le_product a b) (TNorm.product_le_godel a b)
    ¬ SatisfiesGoldenProperty (stdJointMeasure TNorm.godel a b hL)
        (stdXiY 1 0) (stdXiX 1 0) TNorm.godel 0 0 := by
  intro a b hL
  rw [stdJointMeasure_satisfiesGoldenProperty_at_base_iff TNorm.godel a b hL
    one_ne_zero one_ne_zero (by dsimp [a]; norm_num),
    TNorm.coe_godel, coe_symm_eq, TNorm.coe_godel]; dsimp [a, b]; norm_num

/-- Counterexample for the Golden Property under Łukasiewicz $t$-norm $T_{\mathrm{L}}$: for
$a = 1/2$, $b = 1/2$, $x = y = 1$, $x_A = y_B = 0$, Golden Property fails at $\alpha = 0$
($1 \neq 0$). -/
theorem counterexample_stdModel_golden_lukasiewicz :
    let a : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let b : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ¬ SatisfiesGoldenProperty (stdJointMeasure TNorm.lukasiewicz a b le_rfl)
        (stdXiY 1 0) (stdXiX 1 0) TNorm.lukasiewicz 0 0 := by
  intro a b
  rw [stdJointMeasure_satisfiesGoldenProperty_at_base_iff TNorm.lukasiewicz a b le_rfl
    one_ne_zero one_ne_zero (by dsimp [a]; norm_num),
    TNorm.coe_lukasiewicz, coe_symm_eq, TNorm.coe_lukasiewicz]; dsimp [a, b]; norm_num

end StandardModels

/-! ### Section 8.1: Classic Model -/

section ClassicModel

/-- Fuzzy cardinality $\|\widetilde{A}\| = \sum_{x \in S} \mu_A(x)$ on finite support `S`. -/
def fuzzyCard {α : Type*} (S : Finset α) (A : FuzzyAttribute α) : ℝ := ∑ x ∈ S, (A x : ℝ)
@[simp, grind =] theorem fuzzyCard_apply {α : Type*} (S : Finset α) (A : FuzzyAttribute α) :
    fuzzyCard S A = ∑ x ∈ S, (A x : ℝ) := rfl
theorem fuzzyCard_nonneg {α : Type*} (S : Finset α) (A : FuzzyAttribute α) :
    0 ≤ fuzzyCard S A := Finset.sum_nonneg fun x _ ↦ (A x).2.1
theorem fuzzyCard_pos_of_mem_pos {α : Type*} {S : Finset α} {A : FuzzyAttribute α} {x : α}
    (hx : x ∈ S) (hpos : 0 < (A x : ℝ)) : 0 < fuzzyCard S A :=
  lt_of_lt_of_le hpos (Finset.single_le_sum (fun y _ ↦ (A y).2.1) hx)

/-- Fuzzy cardinality of the canonical fuzzy complement `_root_.fuzzyCompl A`:
$\|\widetilde{A}^C\| = |S| - \|\widetilde{A}\|$. -/
theorem fuzzyCard_fuzzyCompl {α : Type*} (S : Finset α) (A : FuzzyAttribute α) :
    fuzzyCard S (_root_.fuzzyCompl A) = (S.card : ℝ) - fuzzyCard S A := by
  simp only [fuzzyCard_apply, fuzzyCompl_apply, coe_symm_eq, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Classic Model subjective probability
$\mathbb{P}(x \text{ is } A) = \mu_A(x) / \|\widetilde{A}\|$. -/
def classicProb {α : Type*} (S : Finset α) (A : FuzzyAttribute α) (x : α) : ℝ :=
  (A x : ℝ) / fuzzyCard S A
@[simp, grind =] theorem classicProb_apply {α : Type*} (S : Finset α) (A : FuzzyAttribute α)
    (x : α) : classicProb S A x = (A x : ℝ) / fuzzyCard S A := rfl
theorem classicProb_nonneg {α : Type*} (S : Finset α) (A : FuzzyAttribute α) (x : α) :
    0 ≤ classicProb S A x := div_nonneg (A x).2.1 (fuzzyCard_nonneg S A)
theorem classicProb_le_one {α : Type*} {S : Finset α} {A : FuzzyAttribute α} {x : α}
    (hx : x ∈ S) : classicProb S A x ≤ 1 := by
  by_cases hc : fuzzyCard S A = 0
  · rw [classicProb_apply, hc, div_zero]; exact zero_le_one
  · rw [classicProb_apply, div_le_one (lt_of_le_of_ne (fuzzyCard_nonneg S A) (Ne.symm hc))]
    exact Finset.single_le_sum (fun y _ ↦ (A y).2.1) hx
theorem sum_classicProb_eq_one {α : Type*} {S : Finset α} {A : FuzzyAttribute α}
    (hpos : 0 < fuzzyCard S A) : ∑ x ∈ S, classicProb S A x = 1 := by
  simp only [classicProb_apply, ← Finset.sum_div, ← fuzzyCard_apply, div_self hpos.ne']

/-- Unit-interval packaging of `classicProb S A x` for `x ∈ S`. -/
def classicProbUnit {α : Type*} (S : Finset α) (A : FuzzyAttribute α) {x : α} (hx : x ∈ S) :
    unitInterval :=
  ⟨classicProb S A x, classicProb_nonneg S A x, classicProb_le_one hx⟩
@[simp, grind =] theorem coe_classicProbUnit {α : Type*} (S : Finset α) (A : FuzzyAttribute α)
    {x : α} (hx : x ∈ S) : (classicProbUnit S A hx : ℝ) = classicProb S A x := rfl

/-- Standard conditional probability in the Classic Model. -/
def classicCondProb (T : TNorm) {α β : Type*} (S : Finset α) (S' : Finset β)
    (A : FuzzyAttribute α) (B : FuzzyAttribute β) {x₀ : α} {y₀ : β}
    (hx₀ : x₀ ∈ S) (hy₀ : y₀ ∈ S') : ℝ :=
  stdCondProb T (classicProbUnit S A hx₀) (classicProbUnit S' B hy₀)
@[simp, grind =] theorem classicCondProb_apply (T : TNorm) {α β : Type*} (S : Finset α)
    (S' : Finset β) (A : FuzzyAttribute α) (B : FuzzyAttribute β) {x₀ : α} {y₀ : β}
    (hx₀ : x₀ ∈ S) (hy₀ : y₀ ∈ S') :
    classicCondProb T S S' A B hx₀ hy₀ =
      (T (classicProbUnit S' B hy₀) (classicProbUnit S A hx₀) : ℝ) / classicProb S A x₀ := rfl

/-- Classic Model formula for $\mathbb{P}(\Omega\text{ is } A)$. -/
theorem classicModel_prob_omegaIsA {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (A : FuzzyAttribute ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x))
    (hmodel : ∀ x ∈ S, P.real (E x) = classicProb S A x)
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    P.real (omegaIsA X E) =
      (fuzzyCard S A)⁻¹ * ∑ x ∈ S, (A x : ℝ) * P.real (X ⁻¹' {x}) := by
  rw [prob_omegaIsA_eq_sum hX hX_mem hE hind, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hmodel x hx, classicProb_apply, div_eq_inv_mul]; ring

/-- Classic Model formula for $\mathbb{E}(\xi_{X,A})$. -/
theorem classicModel_integral_xiRV {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (xA : ℝ) (A : FuzzyAttribute ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x))
    (hmodel : ∀ x ∈ S, P.real (E x) = classicProb S A x)
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    ∫ ω, xiRV X xA E ω ∂P =
      xA + (fuzzyCard S A)⁻¹ * ∑ x ∈ S, (x - xA) * (A x : ℝ) * P.real (X ⁻¹' {x}) := by
  rw [integral_xiRV hX hX_mem xA hE hind, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hmodel x hx, classicProb_apply, div_eq_inv_mul]; ring

private lemma crisp_singleton_of_pair {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v)
    (A : FuzzyAttribute α) (hsum : (A u : ℝ) + (A v : ℝ) = 1) (h0 : A u = 0) :
    ∃ x₁ ∈ ({u, v} : Finset α), A x₁ = 1 ∧ ∀ x ∈ ({u, v} : Finset α), x ≠ x₁ → A x = 0 := by
  have hv1 : A v = 1 := Subtype.ext (by rw [h0, Set.Icc.coe_zero, zero_add] at hsum; exact hsum)
  refine ⟨v, by simp, hv1, fun x hxS hne ↦ ?_⟩
  rcases Finset.mem_insert.mp hxS with rfl | hxS'
  · exact h0
  · exact absurd (Finset.mem_singleton.mp hxS') hne

/-- Characterization of complement additivity in the Classic Model: for a proper fuzzy attribute
`A` with nonempty support on `S`, $\mathbb{P}(x\text{ is } A) + \mathbb{P}(x\text{ is not } A) = 1$
for all $x \in S$ iff $|S| = 2$ and $\widetilde{A}$ is a crisp singleton on $S$. -/
theorem classicProb_add_compl_eq_one_iff {α : Type*} (S : Finset α) (A : FuzzyAttribute α)
    (hproper : ∃ xA ∈ S, A xA = 0) (hsupp : ∃ x₁ ∈ S, 0 < (A x₁ : ℝ)) :
    (∀ x ∈ S, classicProb S A x + classicProb S (_root_.fuzzyCompl A) x = 1) ↔
      S.card = 2 ∧ ∃ x₁ ∈ S, A x₁ = 1 ∧ ∀ x ∈ S, x ≠ x₁ → A x = 0 := by
  classical
  rcases hproper with ⟨xA, hxAS, hxA0⟩; rcases hsupp with ⟨x₁, hx₁S, hx₁_pos⟩
  refine ⟨fun hall ↦ ?_, ?_⟩
  · have hc_pos : 0 < fuzzyCard S A := fuzzyCard_pos_of_mem_pos hx₁S hx₁_pos
    have hnc_pos : 0 < fuzzyCard S (_root_.fuzzyCompl A) := fuzzyCard_pos_of_mem_pos hxAS
      (by rw [fuzzyCompl_apply, coe_symm_eq, hxA0, Set.Icc.coe_zero, sub_zero]; exact zero_lt_one)
    rw [fuzzyCard_fuzzyCompl] at hnc_pos
    set N : ℝ := (S.card : ℝ); set c : ℝ := fuzzyCard S A
    have hquad : ∀ x ∈ S, (A x : ℝ) * (N - 2 * c) = c * (N - c - 1) := by
      intro x hx; have hx_eq := hall x hx
      rw [classicProb_apply, classicProb_apply, fuzzyCard_fuzzyCompl, fuzzyCompl_apply,
        coe_symm_eq] at hx_eq
      change (A x : ℝ) / c + (1 - (A x : ℝ)) / (N - c) = 1 at hx_eq
      have hclear := (div_eq_one_iff_eq (mul_ne_zero hc_pos.ne' hnc_pos.ne')).mp
        ((div_add_div _ _ hc_pos.ne' hnc_pos.ne').symm.trans hx_eq)
      linarith [show (A x : ℝ) * (N - 2 * c) - c * (N - c - 1) =
        ((A x : ℝ) * (N - c) + c * (1 - (A x : ℝ))) - c * (N - c) by ring]
    have hsum : c * (N - 2 * c) = N * (c * (N - c - 1)) := by
      have h := Finset.sum_congr rfl hquad
      rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at h; exact h
    have hN2 : N = 2 := by
      have hfac : c * (N - 2) * (N - c) = 0 := by
        linarith [show c * (N - 2) * (N - c) = N * (c * (N - c - 1)) - c * (N - 2 * c) by ring]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with hc0 | hN
        · exact absurd hc0 hc_pos.ne'
        · linarith
      · exact absurd h2 hnc_pos.ne'
    have hcard : S.card = 2 := Nat.cast_injective (by simpa [N] using hN2)
    have hc1 : c = 1 := by
      have hxA_quad := hquad xA hxAS
      rw [hxA0, Set.Icc.coe_zero, zero_mul, hN2] at hxA_quad
      rcases mul_eq_zero.mp (by linarith : c * (1 - c) = 0) with hc0 | h1c
      · exact absurd hc0 hc_pos.ne'
      · linarith
    rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
    have hc_uv : (A u : ℝ) + (A v : ℝ) = 1 := by
      have h := hc1
      rw [show c = fuzzyCard {u, v} A from rfl, fuzzyCard_apply, Finset.sum_pair huv] at h; exact h
    rcases Finset.mem_insert.mp hxAS with rfl | hxAS'
    · exact ⟨hcard, crisp_singleton_of_pair huv A hc_uv hxA0⟩
    · rw [Finset.mem_singleton.mp hxAS'] at hxA0
      obtain ⟨y₁, hy₁, hy₁1, hz⟩ := crisp_singleton_of_pair huv.symm A (by linarith) hxA0
      rw [Finset.pair_comm v u] at hy₁
      exact ⟨hcard, y₁, hy₁, hy₁1, fun x hxS hne ↦ hz x (by rwa [Finset.pair_comm v u]) hne⟩
  · rintro ⟨hcard, y₁, hy₁S, hy₁_one, hzero⟩ x hxS
    rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
    have hc1 : fuzzyCard {u, v} A = 1 := by
      rw [fuzzyCard_apply, Finset.sum_pair huv]
      rcases Finset.mem_insert.mp hy₁S with rfl | hy₁S'
      · rw [hy₁_one, hzero v (by simp) huv.symm, Set.Icc.coe_one, Set.Icc.coe_zero, add_zero]
      · rw [Finset.mem_singleton.mp hy₁S'] at hy₁_one hzero
        rw [hzero u (by simp) huv, hy₁_one, Set.Icc.coe_zero, Set.Icc.coe_one, zero_add]
    have hnc1 : fuzzyCard {u, v} (_root_.fuzzyCompl A) = 1 := by
      rw [fuzzyCard_fuzzyCompl, hcard, hc1]; norm_num
    rw [classicProb_apply, classicProb_apply, hc1, hnc1, div_one, div_one, fuzzyCompl_apply,
      coe_symm_eq]; ring

end ClassicModel

/-! ### Section 8.2: Classic Probability Based Model -/

section ClassicProbBasedModel

/-- Classic Probability Based Model subjective probability
$\mathbb{P}(x_0\text{ is } A) = \mu_A(x_0)\mathbb{P}(X = x_0)$. -/
def classicProbBasedProb {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (X : Ω₀ → ℝ) (A : FuzzyAttribute ℝ) (x₀ : ℝ) : ℝ :=
  (A x₀ : ℝ) * P.real (X ⁻¹' {x₀})
@[simp, grind =] theorem classicProbBasedProb_apply {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) (X : Ω₀ → ℝ) (A : FuzzyAttribute ℝ) (x₀ : ℝ) :
    classicProbBasedProb P X A x₀ = (A x₀ : ℝ) * P.real (X ⁻¹' {x₀}) := rfl
theorem classicProbBasedProb_nonneg {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (X : Ω₀ → ℝ) (A : FuzzyAttribute ℝ) (x₀ : ℝ) :
    0 ≤ classicProbBasedProb P X A x₀ := mul_nonneg (A x₀).2.1 measureReal_nonneg
theorem classicProbBasedProb_le_one {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    [IsProbabilityMeasure P] (X : Ω₀ → ℝ) (A : FuzzyAttribute ℝ) (x₀ : ℝ) :
    classicProbBasedProb P X A x₀ ≤ 1 := by
  calc classicProbBasedProb P X A x₀ ≤ 1 * 1 :=
        mul_le_mul (A x₀).2.2 measureReal_le_one measureReal_nonneg zero_le_one
    _ = 1 := one_mul 1

/-- Unit-interval packaging of `classicProbBasedProb` on a probability space. -/
def classicProbBasedUnit {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    [IsProbabilityMeasure P] (X : Ω₀ → ℝ) (A : FuzzyAttribute ℝ) (x₀ : ℝ) : unitInterval :=
  ⟨classicProbBasedProb P X A x₀, classicProbBasedProb_nonneg P X A x₀,
    classicProbBasedProb_le_one P X A x₀⟩
@[simp, grind =] theorem coe_classicProbBasedUnit {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] (X : Ω₀ → ℝ) (A : FuzzyAttribute ℝ) (x₀ : ℝ) :
    (classicProbBasedUnit P X A x₀ : ℝ) = classicProbBasedProb P X A x₀ := rfl

/-- Classic Probability Based Model formula for $\mathbb{P}(\Omega\text{ is } A)$. -/
theorem classicProbBased_prob_omegaIsA {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (A : FuzzyAttribute ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x))
    (hmodel : ∀ x ∈ S, P.real (E x) = classicProbBasedProb P X A x)
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    P.real (omegaIsA X E) = ∑ x ∈ S, (A x : ℝ) * (P.real (X ⁻¹' {x})) ^ 2 := by
  rw [prob_omegaIsA_eq_sum hX hX_mem hE hind]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hmodel x hx, classicProbBasedProb_apply]; ring

/-- Standard conditional probability in the Classic Probability Based Model. -/
def stdProbBasedCondProb {Ω₀ : Type*} [MeasurableSpace Ω₀] (T : TNorm) (P : Measure Ω₀)
    [IsProbabilityMeasure P] (X Y : Ω₀ → ℝ) (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) : ℝ :=
  stdCondProb T (classicProbBasedUnit P X A x₀) (classicProbBasedUnit P Y B y₀)
@[simp, grind =] theorem stdProbBasedCondProb_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] (T : TNorm)
    (P : Measure Ω₀) [IsProbabilityMeasure P] (X Y : Ω₀ → ℝ)
    (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) :
    stdProbBasedCondProb T P X Y A B x₀ y₀ =
      (T (classicProbBasedUnit P Y B y₀) (classicProbBasedUnit P X A x₀) : ℝ) /
        classicProbBasedProb P X A x₀ := rfl

/-- Non-standard conditional probability in the Classic Probability Based Model. -/
def nonStdProbBasedCondProb {Ω₀ : Type*} [MeasurableSpace Ω₀] (T : TNorm) (P : Measure Ω₀)
    (X Y : Ω₀ → ℝ) (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) : ℝ :=
  ((T (B y₀) (A x₀) : ℝ) / (A x₀ : ℝ)) * (P[|X ⁻¹' {x₀}]).real (Y ⁻¹' {y₀})
@[simp, grind =] theorem nonStdProbBasedCondProb_apply {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (T : TNorm) (P : Measure Ω₀) (X Y : Ω₀ → ℝ) (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) :
    nonStdProbBasedCondProb T P X Y A B x₀ y₀ =
      ((T (B y₀) (A x₀) : ℝ) / (A x₀ : ℝ)) * (P[|X ⁻¹' {x₀}]).real (Y ⁻¹' {y₀}) := rfl
theorem nonStdProbBasedCondProb_nonneg {Ω₀ : Type*} [MeasurableSpace Ω₀] (T : TNorm)
    (P : Measure Ω₀) (X Y : Ω₀ → ℝ) (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) :
    0 ≤ nonStdProbBasedCondProb T P X Y A B x₀ y₀ :=
  mul_nonneg (stdCondProb_nonneg T (A x₀) (B y₀)) measureReal_nonneg
theorem nonStdProbBasedCondProb_le_one {Ω₀ : Type*} [MeasurableSpace Ω₀] (T : TNorm)
    (P : Measure Ω₀) [IsFiniteMeasure P] {X : Ω₀ → ℝ} (hX : Measurable X) (Y : Ω₀ → ℝ)
    (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) :
    nonStdProbBasedCondProb T P X Y A B x₀ y₀ ≤ 1 := by
  calc nonStdProbBasedCondProb T P X Y A B x₀ y₀ ≤ 1 * 1 :=
        mul_le_mul (stdCondProb_le_one T (A x₀) (B y₀))
          (cond_real_le_one (hX (measurableSet_singleton x₀)) _) measureReal_nonneg zero_le_one
    _ = 1 := one_mul 1

/-- Bayes' symmetry rule for `nonStdProbBasedCondProb`. -/
theorem nonStdProbBasedCondProb_bayes {Ω₀ : Type*} [MeasurableSpace Ω₀] (T : TNorm)
    (P : Measure Ω₀) [IsFiniteMeasure P] {X Y : Ω₀ → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (A B : FuzzyAttribute ℝ) {x₀ y₀ : ℝ} (hA : 0 < (A x₀ : ℝ)) (hB : 0 < (B y₀ : ℝ)) :
    nonStdProbBasedCondProb T P X Y A B x₀ y₀ * classicProbBasedProb P X A x₀ =
      nonStdProbBasedCondProb T P Y X B A y₀ x₀ * classicProbBasedProb P Y B y₀ := by
  have hterm : ∀ {U V : Ω₀ → ℝ} (hU : Measurable U) (C D : FuzzyAttribute ℝ) (u v : ℝ),
      0 < (C u : ℝ) → ((T (D v) (C u) : ℝ) / (C u : ℝ)) * (P[|U ⁻¹' {u}]).real (V ⁻¹' {v}) *
        ((C u : ℝ) * P.real (U ⁻¹' {u})) = (T (D v) (C u) : ℝ) * P.real (U ⁻¹' {u} ∩ V ⁻¹' {v}) :=
    fun hU C D u v hC ↦ by
      rw [mul_mul_mul_comm, div_mul_cancel₀ _ hC.ne',
        cond_real_inter_mul (hU (measurableSet_singleton u))]
  simp only [nonStdProbBasedCondProb_apply, classicProbBasedProb_apply]
  rw [hterm hX A B x₀ y₀ hA, hterm hY B A y₀ x₀ hB, T.comm, Set.inter_comm]

end ClassicProbBasedModel

/-! ### Section 8.3: Simple Fuzzy Model & Reproductive Capability Example -/

section SimpleFuzzyModel

/-- Simple Fuzzy Model subjective probability $\mathbb{P}(x_0\text{ is } A) = \mu_A(x_0)$. -/
def simpleFuzzyProb (A : FuzzyAttribute ℝ) (x₀ : ℝ) : ℝ := (A x₀ : ℝ)
@[simp, grind =] theorem simpleFuzzyProb_apply (A : FuzzyAttribute ℝ) (x₀ : ℝ) :
    simpleFuzzyProb A x₀ = (A x₀ : ℝ) := rfl

/-- Simple Fuzzy Model standard conditional probability
$\mathbb{P}(y_0\text{ is } B \mid x_0\text{ is } A) = T(\mu_B(y_0), \mu_A(x_0)) / \mu_A(x_0)$. -/
def simpleFuzzyCondProb (T : TNorm) (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) : ℝ :=
  stdCondProb T (A x₀) (B y₀)
@[simp, grind =] theorem simpleFuzzyCondProb_apply (T : TNorm) (A B : FuzzyAttribute ℝ)
    (x₀ y₀ : ℝ) :
    simpleFuzzyCondProb T A B x₀ y₀ = (T (B y₀) (A x₀) : ℝ) / (A x₀ : ℝ) := rfl
theorem simpleFuzzyCondProb_nonneg (T : TNorm) (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) :
    0 ≤ simpleFuzzyCondProb T A B x₀ y₀ := stdCondProb_nonneg T (A x₀) (B y₀)
theorem simpleFuzzyCondProb_le_one (T : TNorm) (A B : FuzzyAttribute ℝ) (x₀ y₀ : ℝ) :
    simpleFuzzyCondProb T A B x₀ y₀ ≤ 1 := stdCondProb_le_one T (A x₀) (B y₀)

/-- Simple Fuzzy Model formula for $\mathbb{P}(\Omega\text{ is } A)$. -/
theorem simpleFuzzy_prob_omegaIsA {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (A : FuzzyAttribute ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x))
    (hmodel : ∀ x ∈ S, P.real (E x) = simpleFuzzyProb A x)
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    P.real (omegaIsA X E) = ∑ x ∈ S, (A x : ℝ) * P.real (X ⁻¹' {x}) := by
  rw [prob_omegaIsA_eq_sum hX hX_mem hE hind]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [hmodel x hx, simpleFuzzyProb_apply]

/-- Simple Fuzzy Model formula for $\mathbb{E}(\xi_{X,A})$. -/
theorem simpleFuzzy_integral_xiRV {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Ω₀ → ℝ} {S : Finset ℝ} (hX : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ S) (xA : ℝ) (A : FuzzyAttribute ℝ) {E : ℝ → Set Ω₀}
    (hE : ∀ x, MeasurableSet (E x))
    (hmodel : ∀ x ∈ S, P.real (E x) = simpleFuzzyProb A x)
    (hind : ∀ x ∈ S, P.real (E x ∩ X ⁻¹' {x}) = P.real (E x) * P.real (X ⁻¹' {x})) :
    ∫ ω, xiRV X xA E ω ∂P =
      xA + ∑ x ∈ S, (x - xA) * (A x : ℝ) * P.real (X ⁻¹' {x}) := by
  rw [integral_xiRV hX hX_mem xA hE hind]; congr 1
  exact Finset.sum_congr rfl fun x hx ↦ by rw [hmodel x hx, simpleFuzzyProb_apply]

/-- Fuzzy attribute "early" reproductive capability on `[0, 199]`. -/
def reproEarly (x : ℝ) : unitInterval :=
  ⟨if 0 ≤ x ∧ x ≤ 40 then 1 else if 40 < x ∧ x ≤ 100 then (100 - x) / 60 else 0, by
    split_ifs <;> constructor <;> linarith⟩
@[simp, grind =] theorem coe_reproEarly (x : ℝ) :
    (reproEarly x : ℝ) = if 0 ≤ x ∧ x ≤ 40 then 1
      else if 40 < x ∧ x ≤ 100 then (100 - x) / 60 else 0 := rfl

private lemma coe_reproEarly_of_Icc_left {x : ℝ} (h0 : 0 ≤ x) (h40 : x ≤ 40) :
    (reproEarly x : ℝ) = 1 := by rw [coe_reproEarly, ite_eq_left ⟨h0, h40⟩]
private lemma coe_reproEarly_of_Icc_mid {x : ℝ} (h40 : 40 ≤ x) (h100 : x ≤ 100) :
    (reproEarly x : ℝ) = (100 - x) / 60 := by
  rw [coe_reproEarly]; split_ifs with h1 h2
  · have hx : x = 40 := le_antisymm h1.2 h40; subst hx; norm_num
  · rfl
  · exfalso; exact h2 ⟨lt_of_le_of_ne h40 (fun h ↦ h1 ⟨by linarith, by linarith⟩), h100⟩
private lemma coe_reproEarly_of_ge_100 {x : ℝ} (h100 : 100 ≤ x) :
    (reproEarly x : ℝ) = 0 := by
  rw [coe_reproEarly]; split_ifs with h1 h2
  · linarith
  · have hx : x = 100 := le_antisymm h2.2 h100; subst hx; norm_num
  · rfl

/-- Fuzzy attribute "normal" reproductive capability on `[0, 199]`. -/
def reproNormal (x : ℝ) : unitInterval :=
  ⟨if 0 ≤ x ∧ x ≤ 80 then x / 80
   else if 80 < x ∧ x ≤ 120 then 1
   else if 120 < x ∧ x ≤ 200 then (200 - x) / 80
   else 0, by split_ifs <;> constructor <;> linarith⟩
@[simp, grind =] theorem coe_reproNormal (x : ℝ) :
    (reproNormal x : ℝ) = if 0 ≤ x ∧ x ≤ 80 then x / 80
      else if 80 < x ∧ x ≤ 120 then 1
      else if 120 < x ∧ x ≤ 200 then (200 - x) / 80 else 0 := rfl
private lemma coe_reproNormal_of_Icc_left {x : ℝ} (h0 : 0 ≤ x) (h80 : x ≤ 80) :
    (reproNormal x : ℝ) = x / 80 := by rw [coe_reproNormal, ite_eq_left ⟨h0, h80⟩]
private lemma coe_reproNormal_of_Icc_mid {x : ℝ} (h80 : 80 ≤ x) (h120 : x ≤ 120) :
    (reproNormal x : ℝ) = 1 := by
  rw [coe_reproNormal]; split_ifs with h1 h2 h3
  · have hx : x = 80 := le_antisymm h1.2 h80; subst hx; norm_num
  · rfl
  · exfalso; linarith [h3.1]
  · exfalso; exact h2 ⟨lt_of_le_of_ne h80 (fun h ↦ h1 ⟨by linarith, by linarith⟩), h120⟩
private lemma coe_reproNormal_of_Icc_right {x : ℝ} (h120 : 120 ≤ x) (h200 : x ≤ 200) :
    (reproNormal x : ℝ) = (200 - x) / 80 := by
  rw [coe_reproNormal]; split_ifs with h1 h2 h3
  · linarith
  · have hx : x = 120 := le_antisymm h2.2 h120; subst hx; norm_num
  · rfl
  · exfalso; exact h3 ⟨lt_of_le_of_ne h120 (fun h ↦ h2 ⟨by linarith, by linarith⟩), h200⟩

/-- Fuzzy attribute "late" reproductive capability on `[0, 199]`. -/
def reproLate (x : ℝ) : unitInterval :=
  ⟨if 100 ≤ x ∧ x ≤ 160 then (x - 100) / 60
   else if 160 < x ∧ x ≤ 200 then 1 else 0, by split_ifs <;> constructor <;> linarith⟩
@[simp, grind =] theorem coe_reproLate (x : ℝ) :
    (reproLate x : ℝ) = if 100 ≤ x ∧ x ≤ 160 then (x - 100) / 60
      else if 160 < x ∧ x ≤ 200 then 1 else 0 := rfl
private lemma coe_reproLate_of_le_100 {x : ℝ} (h100 : x ≤ 100) :
    (reproLate x : ℝ) = 0 := by
  rw [coe_reproLate]; split_ifs with h1 h2
  · have hx : x = 100 := le_antisymm h100 h1.1; subst hx; norm_num
  · linarith
  · rfl
private lemma coe_reproLate_of_Icc_mid {x : ℝ} (h100 : 100 ≤ x) (h160 : x ≤ 160) :
    (reproLate x : ℝ) = (x - 100) / 60 := by rw [coe_reproLate, ite_eq_left ⟨h100, h160⟩]
private lemma coe_reproLate_of_Icc_right {x : ℝ} (h160 : 160 ≤ x) (h200 : x ≤ 200) :
    (reproLate x : ℝ) = 1 := by
  rw [coe_reproLate]; split_ifs with h1 h2
  · have hx : x = 160 := le_antisymm h1.2 h160; subst hx; norm_num
  · rfl
  · exfalso; exact h2 ⟨lt_of_le_of_ne h160 (fun h ↦ h1 ⟨by linarith, by linarith⟩), h200⟩

/-- Tabulated probabilities for the twenty ten-day reproductive-capability intervals. -/
abbrev reproTable : List ℝ :=
  [0, 3 / 2000, 1 / 500, 1 / 200, 1 / 50, 1 / 20, 17 / 200, 21 / 200, 13 / 100, 27 / 200,
   3 / 25, 1 / 10, 3 / 40, 3 / 50, 1 / 25, 3 / 100, 1 / 50, 7 / 500, 13 / 2000, 1 / 1000]
/-- Table of interval probabilities indexed by `k : ℕ` (`0` for `k ≥ 20`). -/
def reproBlockProb (k : ℕ) : ℝ := reproTable.getD k 0
@[simp, grind =] theorem reproBlockProb_apply (k : ℕ) :
    reproBlockProb k = reproTable.getD k 0 := rfl

/-- Interval probabilities for the 20 ten-day intervals `[0, 9], ..., [190, 199]`. -/
def reproIntervalProb (k : Fin 20) : ℝ := reproBlockProb k.val
@[simp, grind =] theorem reproIntervalProb_apply (k : Fin 20) :
    reproIntervalProb k = reproBlockProb k.val := rfl
theorem reproIntervalProb_nonneg (k : Fin 20) : 0 ≤ reproIntervalProb k := by
  fin_cases k <;> norm_num [reproIntervalProb_apply, reproBlockProb_apply]
theorem sum_reproIntervalProb_eq_one : ∑ k : Fin 20, reproIntervalProb k = 1 := by
  rw [Finset.sum_fin_eq_sum_range, Finset.sum_congr rfl fun k hk ↦
    show (if h : k < 20 then reproIntervalProb ⟨k, h⟩ else 0) = reproBlockProb k by
      simp [Finset.mem_range.mp hk], sum_range_20_eq]
  norm_num [reproBlockProb_apply]

/-- Daily probability mass function `p(x)` on `ℕ` (supported on `0 ≤ x < 200`). -/
def reproDayProb (x : ℕ) : ℝ := if x < 200 then reproBlockProb (x / 10) / 10 else 0
@[simp, grind =] theorem reproDayProb_apply (x : ℕ) :
    reproDayProb x = if x < 200 then reproBlockProb (x / 10) / 10 else 0 := rfl
theorem reproDayProb_nonneg (x : ℕ) : 0 ≤ reproDayProb x := by
  rw [reproDayProb_apply]; split_ifs with h
  · exact div_nonneg (reproIntervalProb_nonneg ⟨x / 10, by omega⟩) (by norm_num)
  · exact le_rfl
private lemma reproDayProb_block {k : ℕ} (hk : k < 20) {j : ℕ} (hj : j < 10) :
    reproDayProb (10 * k + j) = reproBlockProb k / 10 := by
  have hlt : 10 * k + j < 200 := by omega
  have hdiv : (10 * k + j) / 10 = k := by omega
  rw [reproDayProb_apply, ite_eq_left hlt, hdiv]
theorem sum_reproDayProb_eq_one : ∑ x ∈ Finset.range 200, reproDayProb x = 1 := by
  rw [sum_range_mul_ten 20]
  have hinner : ∀ k ∈ Finset.range 20,
      (∑ j ∈ Finset.range 10, reproDayProb (10 * k + j)) = reproBlockProb k := by
    intro k hk
    have hcongr : ∑ j ∈ Finset.range 10, reproDayProb (10 * k + j) =
        ∑ _j ∈ Finset.range 10, (reproBlockProb k / 10) :=
      Finset.sum_congr rfl fun j hj ↦
        reproDayProb_block (Finset.mem_range.mp hk) (Finset.mem_range.mp hj)
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hinner, sum_range_20_eq]; norm_num [reproBlockProb_apply]

/-- Exact values and Gödel $t$-norm conditional probabilities at day `57`. -/
theorem coe_reproEarly_57 : (reproEarly 57 : ℝ) = 43 / 60 := by
  rw [coe_reproEarly_of_Icc_mid (by norm_num) (by norm_num)]; norm_num
theorem coe_reproNormal_57 : (reproNormal 57 : ℝ) = 57 / 80 := by
  rw [coe_reproNormal_of_Icc_left (by norm_num) (by norm_num)]
theorem reproDayProb_57 : reproDayProb 57 = 1 / 200 := by
  rw [reproDayProb_apply, ite_eq_left (by norm_num)]; norm_num [reproBlockProb_apply]
/-- Gödel $t$-norm conditional probability
$\mathbb{P}(57\text{ is normal} \mid 57\text{ is early}) = 171/172$. -/
theorem repro_condProb_normal_given_early_57 :
    simpleFuzzyCondProb TNorm.godel reproEarly reproNormal 57 57 = 171 / 172 := by
  rw [simpleFuzzyCondProb_apply, TNorm.coe_godel, coe_reproNormal_57, coe_reproEarly_57]; norm_num
/-- Gödel $t$-norm conditional probability
$\mathbb{P}(57\text{ is early} \mid \neg(57\text{ is normal})) = 1/69$. -/
theorem repro_condProb_early_given_not_normal_57 :
    stdCondProbNot TNorm.godel (reproNormal 57) (reproEarly 57) = 1 / 69 := by
  rw [stdCondProbNot_apply, TNorm.coe_godel, coe_reproNormal_57, coe_reproEarly_57]; norm_num
/-- Gödel $t$-norm conditional probability
$\mathbb{P}(57\text{ is early} \mid 57\text{ is normal}) = 1$. -/
theorem repro_condProb_early_given_normal_57 :
    simpleFuzzyCondProb TNorm.godel reproNormal reproEarly 57 57 = 1 := by
  rw [simpleFuzzyCondProb_apply, TNorm.coe_godel, coe_reproNormal_57, coe_reproEarly_57]; norm_num
/-- Exact joint day-57 weight
$\mathbb{P}(57\text{ is normal} \mid 57\text{ is early}) p(57) = 171/34400$. -/
theorem repro_joint_57_eq :
    simpleFuzzyCondProb TNorm.godel reproEarly reproNormal 57 57 * reproDayProb 57 =
      171 / 34400 := by
  rw [repro_condProb_normal_given_early_57, reproDayProb_57]; norm_num
/-- Decimal approximation bound $|171 / 34400 - 0.00497093| < 10^{-8}$. -/
theorem repro_joint_57_approx : |(171 : ℝ) / 34400 - 0.00497093| < 1 / 10 ^ 8 := by norm_num

private lemma sum_repro_interval (f g : ℕ → ℝ)
    (hg : ∀ k < 20, ∑ j ∈ Finset.range 10, f (10 * k + j) * reproDayProb (10 * k + j) =
      reproBlockProb k * g k) :
    ∑ x ∈ Finset.range 200, f x * reproDayProb x =
      reproBlockProb 0 * g 0 + reproBlockProb 1 * g 1 + reproBlockProb 2 * g 2 +
      reproBlockProb 3 * g 3 + reproBlockProb 4 * g 4 + reproBlockProb 5 * g 5 +
      reproBlockProb 6 * g 6 + reproBlockProb 7 * g 7 + reproBlockProb 8 * g 8 +
      reproBlockProb 9 * g 9 + reproBlockProb 10 * g 10 + reproBlockProb 11 * g 11 +
      reproBlockProb 12 * g 12 + reproBlockProb 13 * g 13 + reproBlockProb 14 * g 14 +
      reproBlockProb 15 * g 15 + reproBlockProb 16 * g 16 + reproBlockProb 17 * g 17 +
      reproBlockProb 18 * g 18 + reproBlockProb 19 * g 19 := by
  rw [sum_range_mul_ten 20, Finset.sum_congr rfl fun k hk ↦ hg k (Finset.mem_range.mp hk),
    sum_range_20_eq]

private lemma sum_repro_affine_piece {k : ℕ} (hk : k < 20) (f : ℕ → ℝ) (a b : ℝ)
    (hf : ∀ j < 10, f (10 * k + j) = a + b * (j : ℝ)) :
    ∑ j ∈ Finset.range 10, f (10 * k + j) * reproDayProb (10 * k + j) =
      reproBlockProb k * (a + 9 / 2 * b) := by
  have hj : ∀ j ∈ Finset.range 10,
      f (10 * k + j) * reproDayProb (10 * k + j) = (a + b * (j : ℝ)) * (reproBlockProb k / 10) :=
    fun j hj ↦ by rw [hf j (Finset.mem_range.mp hj), reproDayProb_block hk (Finset.mem_range.mp hj)]
  rw [Finset.sum_congr rfl hj, sum_range_ten_affine]

private lemma sum_repro_const_piece {k : ℕ} (hk : k < 20) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ j < 10, f (10 * k + j) = c) :
    ∑ j ∈ Finset.range 10, f (10 * k + j) * reproDayProb (10 * k + j) =
      reproBlockProb k * c := by
  simpa using sum_repro_affine_piece hk f c 0 (fun j hj ↦ by simp [hf j hj])

private lemma sum_repro_quad_piece {k : ℕ} (hk : k < 20) (f : ℕ → ℝ) (a b d : ℝ)
    (hf : ∀ j < 10, f (10 * k + j) = a + b * (j : ℝ) + d * (j : ℝ) ^ 2) :
    ∑ j ∈ Finset.range 10, f (10 * k + j) * reproDayProb (10 * k + j) =
      reproBlockProb k * (a + 9 / 2 * b + 57 / 2 * d) := by
  have hj : ∀ j ∈ Finset.range 10,
      f (10 * k + j) * reproDayProb (10 * k + j) =
        (a + b * (j : ℝ) + d * (j : ℝ) ^ 2) * (reproBlockProb k / 10) :=
    fun j hj ↦ by rw [hf j (Finset.mem_range.mp hj), reproDayProb_block hk (Finset.mem_range.mp hj)]
  rw [Finset.sum_congr rfl hj, sum_range_ten_quad]

/-- Exact value $\mathbb{P}(\Omega \text{ is early}) = 4939 / 24000$ in the reproductive
capability example. -/
theorem repro_sum_early :
    ∑ x ∈ Finset.range 200, (reproEarly (x : ℝ) : ℝ) * reproDayProb x = 4939 / 24000 := by
  let f : ℕ → ℝ := fun x ↦ (reproEarly (x : ℝ) : ℝ)
  rw [sum_repro_interval f
    (fun k ↦ if k < 4 then 1 else if k < 10 then (191 - 20 * (k : ℝ)) / 120 else 0)]
  · norm_num [reproBlockProb_apply]
  · intro k hk; split_ifs with h4 h10
    · exact sum_repro_const_piece hk f 1 fun j hj ↦
        coe_reproEarly_of_Icc_left (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : 10 * k + j ≤ 40))
    · rw [sum_repro_affine_piece hk f ((100 - 10 * (k : ℝ)) / 60) (-1 / 60) (fun j hj ↦ by
        simp only [f]
        rw [coe_reproEarly_of_Icc_mid (by exact_mod_cast (by omega : 40 ≤ 10 * k + j))
          (by exact_mod_cast (by omega : 10 * k + j ≤ 100))]; push_cast; ring)]; ring
    · exact sum_repro_const_piece hk f 0 fun j hj ↦
        coe_reproEarly_of_ge_100 (by exact_mod_cast (by omega : 100 ≤ 10 * k + j))
/-- Exact value $\mathbb{P}(\Omega \text{ is normal}) = 35157 / 40000$ in the reproductive
capability example. -/
theorem repro_sum_normal :
    ∑ x ∈ Finset.range 200, (reproNormal (x : ℝ) : ℝ) * reproDayProb x = 35157 / 40000 := by
  let f : ℕ → ℝ := fun x ↦ (reproNormal (x : ℝ) : ℝ)
  rw [sum_repro_interval f
    (fun k ↦ if k < 8 then (20 * (k : ℝ) + 9) / 160
      else if k < 12 then 1 else (391 - 20 * (k : ℝ)) / 160)]
  · norm_num [reproBlockProb_apply]
  · intro k hk; split_ifs with h8 h12
    · rw [sum_repro_affine_piece hk f ((10 * (k : ℝ)) / 80) (1 / 80) (fun j hj ↦ by
        simp only [f]; rw [coe_reproNormal_of_Icc_left (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : 10 * k + j ≤ 80))]; push_cast; ring)]; ring
    · exact sum_repro_const_piece hk f 1 fun j hj ↦
        coe_reproNormal_of_Icc_mid (by exact_mod_cast (by omega : 80 ≤ 10 * k + j))
          (by exact_mod_cast (by omega : 10 * k + j ≤ 120))
    · rw [sum_repro_affine_piece hk f ((200 - 10 * (k : ℝ)) / 80) (-1 / 80) (fun j hj ↦ by
        simp only [f]
        rw [coe_reproNormal_of_Icc_right (by exact_mod_cast (by omega : 120 ≤ 10 * k + j))
          (by exact_mod_cast (by omega : 10 * k + j ≤ 200))]; push_cast; ring)]; ring
/-- Exact value $\mathbb{P}(\Omega \text{ is late}) = 4721 / 24000$ in the reproductive
capability example. -/
theorem repro_sum_late :
    ∑ x ∈ Finset.range 200, (reproLate (x : ℝ) : ℝ) * reproDayProb x = 4721 / 24000 := by
  let f : ℕ → ℝ := fun x ↦ (reproLate (x : ℝ) : ℝ)
  rw [sum_repro_interval f
    (fun k ↦ if k < 10 then 0 else if k < 16 then (20 * (k : ℝ) - 191) / 120 else 1)]
  · norm_num [reproBlockProb_apply]
  · intro k hk; split_ifs with h10 h16
    · exact sum_repro_const_piece hk f 0 fun j hj ↦
        coe_reproLate_of_le_100 (by exact_mod_cast (by omega : 10 * k + j ≤ 100))
    · rw [sum_repro_affine_piece hk f ((10 * (k : ℝ) - 100) / 60) (1 / 60) (fun j hj ↦ by
        simp only [f]
        rw [coe_reproLate_of_Icc_mid (by exact_mod_cast (by omega : 100 ≤ 10 * k + j))
          (by exact_mod_cast (by omega : 10 * k + j ≤ 160))]; push_cast; ring)]; ring
    · exact sum_repro_const_piece hk f 1 fun j hj ↦
        coe_reproLate_of_Icc_right (by exact_mod_cast (by omega : 160 ≤ 10 * k + j))
          (by exact_mod_cast (by omega : 10 * k + j ≤ 200))
/-- Decimal approximation bounds for $\mathbb{P}(\Omega \text{ is } A)$,
$\mathbb{P}(\Omega \text{ is } B)$, and $\mathbb{P}(\Omega \text{ is } C)$ in the reproductive
capability example. -/
theorem repro_sum_approx :
    |(4939 : ℝ) / 24000 - 0.2057917| < 1 / 10 ^ 7 ∧ (35157 : ℝ) / 40000 = 0.878925 ∧
      |(4721 : ℝ) / 24000 - 0.1967083| < 1 / 10 ^ 7 := by norm_num
/-- Exact value $\mathbb{E}(\xi_{X,\text{early}}) = 2233373 / 24000$ in the reproductive
capability example. -/
theorem repro_exp_early :
    100 + ∑ x ∈ Finset.range 200, ((x : ℝ) - 100) * (reproEarly (x : ℝ) : ℝ) * reproDayProb x =
      2233373 / 24000 := by
  let f : ℕ → ℝ := fun x ↦ ((x : ℝ) - 100) * (reproEarly (x : ℝ) : ℝ)
  rw [sum_repro_interval f
    (fun k ↦ if k < 4 then (20 * (k : ℝ) - 191) / 2
      else if k < 10 then
        -((200 * (10 - (k : ℝ)) ^ 2 - 180 * (10 - (k : ℝ)) + 57) / 120)
      else 0)]
  · norm_num [reproBlockProb_apply]
  · intro k hk; split_ifs with h4 h10
    · rw [sum_repro_affine_piece hk f (10 * (k : ℝ) - 100) 1 (fun j hj ↦ by
        simp only [f]; rw [coe_reproEarly_of_Icc_left (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : 10 * k + j ≤ 40))]; push_cast; ring)]; ring
    · rw [sum_repro_quad_piece hk f (-(100 - 10 * (k : ℝ)) ^ 2 / 60)
        (2 * (100 - 10 * (k : ℝ)) / 60) (-1 / 60) (fun j hj ↦ by
          simp only [f]
          rw [coe_reproEarly_of_Icc_mid (by exact_mod_cast (by omega : 40 ≤ 10 * k + j))
            (by exact_mod_cast (by omega : 10 * k + j ≤ 100))]; push_cast; ring)]; ring
    · exact sum_repro_const_piece hk f 0 fun j hj ↦ by
        simp only [f]
        rw [coe_reproEarly_of_ge_100 (by exact_mod_cast (by omega : 100 ≤ 10 * k + j))]; ring
/-- Exact value $\mathbb{E}(\xi_{X,\text{normal}}) = 4425981 / 40000$ in the reproductive
capability example. -/
theorem repro_exp_normal :
    200 + ∑ x ∈ Finset.range 200, ((x : ℝ) - 200) * (reproNormal (x : ℝ) : ℝ) * reproDayProb x =
      4425981 / 40000 := by
  let f : ℕ → ℝ := fun x ↦ ((x : ℝ) - 200) * (reproNormal (x : ℝ) : ℝ)
  rw [sum_repro_interval f
    (fun k ↦ if k < 8 then (1000 * (k : ℝ) ^ 2 - 19100 * (k : ℝ) - 8715) / 800
      else if k < 12 then (20 * (k : ℝ) - 391) / 2
      else -((200 * (20 - (k : ℝ)) ^ 2 - 180 * (20 - (k : ℝ)) + 57) / 160))]
  · norm_num [reproBlockProb_apply]
  · intro k hk; split_ifs with h8 h12
    · rw [sum_repro_quad_piece hk f ((10 * (k : ℝ) - 200) * (10 * (k : ℝ)) / 80)
        ((20 * (k : ℝ) - 200) / 80) (1 / 80) (fun j hj ↦ by
          simp only [f]; rw [coe_reproNormal_of_Icc_left (Nat.cast_nonneg _)
            (by exact_mod_cast (by omega : 10 * k + j ≤ 80))]; push_cast; ring)]; ring
    · rw [sum_repro_affine_piece hk f (10 * (k : ℝ) - 200) 1 (fun j hj ↦ by
        simp only [f]
        rw [coe_reproNormal_of_Icc_mid (by exact_mod_cast (by omega : 80 ≤ 10 * k + j))
          (by exact_mod_cast (by omega : 10 * k + j ≤ 120))]; push_cast; ring)]; ring
    · rw [sum_repro_quad_piece hk f (-(200 - 10 * (k : ℝ)) ^ 2 / 80)
        (2 * (200 - 10 * (k : ℝ)) / 80) (-1 / 80) (fun j hj ↦ by
          simp only [f]
          rw [coe_reproNormal_of_Icc_right (by exact_mod_cast (by omega : 120 ≤ 10 * k + j))
            (by exact_mod_cast (by omega : 10 * k + j ≤ 200))]; push_cast; ring)]; ring
/-- Exact value $\mathbb{E}(\xi_{X,\text{late}}) = 2596127 / 24000$ in the reproductive
capability example. -/
theorem repro_exp_late :
    100 + ∑ x ∈ Finset.range 200, ((x : ℝ) - 100) * (reproLate (x : ℝ) : ℝ) * reproDayProb x =
      2596127 / 24000 := by
  let f : ℕ → ℝ := fun x ↦ ((x : ℝ) - 100) * (reproLate (x : ℝ) : ℝ)
  rw [sum_repro_interval f
    (fun k ↦ if k < 10 then 0
      else if k < 16 then
        (200 * ((k : ℝ) - 10) ^ 2 + 180 * ((k : ℝ) - 10) + 57) / 120
      else (20 * (k : ℝ) - 191) / 2)]
  · norm_num [reproBlockProb_apply]
  · intro k hk; split_ifs with h10 h16
    · exact sum_repro_const_piece hk f 0 fun j hj ↦ by
        simp only [f]
        rw [coe_reproLate_of_le_100 (by exact_mod_cast (by omega : 10 * k + j ≤ 100))]; ring
    · rw [sum_repro_quad_piece hk f ((10 * (k : ℝ) - 100) ^ 2 / 60)
        (2 * (10 * (k : ℝ) - 100) / 60) (1 / 60) (fun j hj ↦ by
          simp only [f]
          rw [coe_reproLate_of_Icc_mid (by exact_mod_cast (by omega : 100 ≤ 10 * k + j))
            (by exact_mod_cast (by omega : 10 * k + j ≤ 160))]; push_cast; ring)]; ring
    · rw [sum_repro_affine_piece hk f (10 * (k : ℝ) - 100) 1 (fun j hj ↦ by
        simp only [f]
        rw [coe_reproLate_of_Icc_right (by exact_mod_cast (by omega : 160 ≤ 10 * k + j))
          (by exact_mod_cast (by omega : 10 * k + j ≤ 200))]; push_cast; ring)]; ring
/-- Decimal approximation bounds for $\mathbb{E}(\xi_{X,A})$, $\mathbb{E}(\xi_{X,B})$,
and $\mathbb{E}(\xi_{X,C})$ in the reproductive capability example. -/
theorem repro_exp_approx :
    |(2233373 : ℝ) / 24000 - 93.0572083| < 1 / 10 ^ 7 ∧ (4425981 : ℝ) / 40000 = 110.649525 ∧
      |(2596127 : ℝ) / 24000 - 108.1719583| < 1 / 10 ^ 7 := by norm_num
/-- PMF normalization of `reproDayProb` over `Fin 200`. -/
theorem reproDayProb_fin200_sum :
    ∑ d : Fin 200, ENNReal.ofReal (reproDayProb d.val) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ ↦ reproDayProb_nonneg d.val),
    show ∑ d : Fin 200, reproDayProb d.val = ∑ x ∈ Finset.range 200, reproDayProb x by
      rw [Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [Finset.mem_range.mp hx],
    sum_reproDayProb_eq_one, ENNReal.ofReal_one]
/-- Probability measure on `Fin 200` realizing the reproductive capability distribution. -/
def reproMeasure : Measure (Fin 200) :=
  (PMF.ofFintype (fun d : Fin 200 ↦ ENNReal.ofReal (reproDayProb d.val))
    reproDayProb_fin200_sum).toMeasure
/-- `reproMeasure` is a probability measure on `Fin 200`. -/
instance reproMeasure_isProbabilityMeasure : IsProbabilityMeasure reproMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Inclusion random variable `X(d) = d` on `Fin 200` for the reproductive capability example. -/
def reproRV (d : Fin 200) : ℝ := (d.val : ℝ)
@[simp, grind =] theorem reproRV_apply (d : Fin 200) : reproRV d = (d.val : ℝ) := rfl

/-- Canonical Experiment ($\star$) realization of the reproductive capability distribution for any
fuzzy attribute `A` vanishing at `xA ∈ {0, ..., 200}`. -/
theorem exists_repro_experiment_star_of_attr (A : FuzzyAttribute ℝ) {xA : ℝ}
    (hxA : xA ∈ (Finset.range 201).image Nat.cast) (hA_base : A xA = 0) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (X : Ω₀ → ℝ) (E : ℝ → Set Ω₀),
      Measurable X ∧ (∀ ω, X ω ∈ (Finset.range 201).image Nat.cast) ∧
      (∀ x, MeasurableSet (E x)) ∧ E xA = ∅ ∧
      P.real (omegaIsA X E) = ∑ x ∈ Finset.range 200, (A (x : ℝ) : ℝ) * reproDayProb x ∧
      ∫ ω, xiRV X xA E ω ∂P =
        xA + ∑ x ∈ Finset.range 200, ((x : ℝ) - xA) * (A (x : ℝ) : ℝ) * reproDayProb x := by
  let S : Finset ℝ := (Finset.range 201).image Nat.cast
  let w : ↥S → ℝ := fun s ↦ reproDayProb (Nat.floor s.1)
  have hw₁ : ∑ s : ↥S, w s = 1 := by
    rw [Finset.sum_coe_sort S (fun x ↦ reproDayProb (Nat.floor x)),
      Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h),
      Finset.sum_congr rfl (fun n _ ↦ congrArg reproDayProb (Nat.floor_natCast n)),
      Finset.sum_range_succ, sum_reproDayProb_eq_one, reproDayProb_apply,
      ite_eq_right (Nat.lt_irrefl 200), add_zero]
  rcases exists_canonical_experiment_star S hxA w (fun s ↦ reproDayProb_nonneg (Nat.floor s.1))
    hw₁ (fun s ↦ (A s.1 : ℝ)) (fun s ↦ (A s.1).2.1) (fun s ↦ (A s.1).2.2)
    (by rw [hA_base, Set.Icc.coe_zero]) with
    ⟨P, E, hprob, hE_meas, hE_base, hrv, _, hE_prob, hind⟩
  have hsum_200 : ∀ g : ℝ → ℝ, ∑ x ∈ S, g x * P.real (canonicalRV S ⁻¹' {x}) =
      ∑ n ∈ Finset.range 200, g (n : ℝ) * reproDayProb n := by
    intro g; rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
    have hcongr : ∑ n ∈ Finset.range 201, g (n : ℝ) * P.real (canonicalRV S ⁻¹' {(n : ℝ)}) =
        ∑ n ∈ Finset.range 201, g (n : ℝ) * reproDayProb n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hrv ⟨(n : ℝ), Finset.mem_image_of_mem Nat.cast hn⟩]
      exact congrArg (g (n : ℝ) * reproDayProb ·) (Nat.floor_natCast n)
    rw [hcongr, Finset.sum_range_succ, reproDayProb_apply, ite_eq_right (Nat.lt_irrefl 200),
      mul_zero, add_zero]
  refine ⟨↥S × (↥S → Bool), inferInstance, P, hprob, canonicalRV S, E,
    measurable_canonicalRV S, canonicalRV_mem S, hE_meas, hE_base, ?_, ?_⟩
  · rw [simpleFuzzy_prob_omegaIsA (measurable_canonicalRV S) (canonicalRV_mem S) A hE_meas
      (fun x hx ↦ hE_prob hx) (fun x _ ↦ hind x _)]; exact hsum_200 (fun x ↦ (A x : ℝ))
  · rw [simpleFuzzy_integral_xiRV (measurable_canonicalRV S) (canonicalRV_mem S) xA A hE_meas
      (fun x hx ↦ hE_prob hx) (fun x _ ↦ hind x _)]
    have hprod : ∑ x ∈ S, (x - xA) * (A x : ℝ) * P.real (canonicalRV S ⁻¹' {x}) =
        ∑ x ∈ S, ((x - xA) * (A x : ℝ)) * P.real (canonicalRV S ⁻¹' {x}) := rfl
    rw [hprod, hsum_200 (fun x ↦ (x - xA) * (A x : ℝ))]

private lemma exists_repro_experiment_star_eval {A : FuzzyAttribute ℝ} {xA pVal eVal : ℝ}
    (hxA : xA ∈ (Finset.range 201).image Nat.cast) (hA0 : A xA = 0)
    (hp : ∑ x ∈ Finset.range 200, (A (x : ℝ) : ℝ) * reproDayProb x = pVal)
    (he : xA + ∑ x ∈ Finset.range 200, ((x : ℝ) - xA) * (A (x : ℝ) : ℝ) * reproDayProb x = eVal) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (X : Ω₀ → ℝ) (E : ℝ → Set Ω₀),
      P.real (omegaIsA X E) = pVal ∧ ∫ ω, xiRV X xA E ω ∂P = eVal := by
  rcases exists_repro_experiment_star_of_attr A hxA hA0 with
    ⟨Ω₀, inst, P, hp', X, E, _, _, _, _, hP, hE⟩
  exact ⟨Ω₀, inst, P, hp', X, E, hP.trans hp, hE.trans he⟩
/-- Canonical Experiment ($\star$) realization for `reproEarly`
(`P = 4939/24000`, `E = 2233373/24000`). -/
theorem exists_repro_experiment_star_early :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (X : Ω₀ → ℝ) (E : ℝ → Set Ω₀),
      P.real (omegaIsA X E) = 4939 / 24000 ∧ ∫ ω, xiRV X 100 E ω ∂P = 2233373 / 24000 :=
  exists_repro_experiment_star_eval (Finset.mem_image.mpr ⟨100, by simp, by norm_num⟩)
    (Subtype.ext (coe_reproEarly_of_ge_100 le_rfl)) repro_sum_early repro_exp_early
/-- Canonical Experiment ($\star$) realization for `reproNormal`
(`P = 35157/40000`, `E = 4425981/40000`). -/
theorem exists_repro_experiment_star_normal :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (X : Ω₀ → ℝ) (E : ℝ → Set Ω₀),
      P.real (omegaIsA X E) = 35157 / 40000 ∧ ∫ ω, xiRV X 200 E ω ∂P = 4425981 / 40000 :=
  exists_repro_experiment_star_eval
    (Finset.mem_image.mpr ⟨200, Finset.mem_range.mpr (by omega), by norm_num⟩)
    (Subtype.ext (by rw [coe_reproNormal_of_Icc_right (by norm_num) le_rfl]; norm_num))
    repro_sum_normal repro_exp_normal
/-- Canonical Experiment ($\star$) realization for `reproLate`
(`P = 4721/24000`, `E = 2596127/24000`). -/
theorem exists_repro_experiment_star_late :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (X : Ω₀ → ℝ) (E : ℝ → Set Ω₀),
      P.real (omegaIsA X E) = 4721 / 24000 ∧ ∫ ω, xiRV X 100 E ω ∂P = 2596127 / 24000 :=
  exists_repro_experiment_star_eval (Finset.mem_image.mpr ⟨100, by simp, by norm_num⟩)
    (Subtype.ext (coe_reproLate_of_le_100 le_rfl)) repro_sum_late repro_exp_late

end SimpleFuzzyModel

end Papers.arxiv_2205_15016
