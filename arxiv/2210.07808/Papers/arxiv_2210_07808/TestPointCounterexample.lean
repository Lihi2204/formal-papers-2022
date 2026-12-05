module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Optimal AdaBoost
   Converges", arXiv:2210.07808 (v1), https://arxiv.org/abs/2210.07808. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07808.AsymptoticDynamics
public import Papers.arxiv_2210_07808.Counterexamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Test-Point Divergence Counterexample to Literal Theorem 2 (`arXiv:2210.07808v1`)

Explicit `OptimalAdaBoostOrbit` witness `testPointDivergenceOrbit` on `Fin 4` with $n = 3$
training examples (`0`, `1`, `2`) and one unseen test point `3`, demonstrating that even when
$A_t \to \infty$, all normalized margins $\overline{\mathrm{mar}}_{t,i}$ converge, and all
dichotomy weights $\lambda_{t,\mu}$ converge, the normalized classifier $f_t(3)$ at an unseen point
can oscillate indefinitely and fail to converge.

This refutes the literal global claim of Theorem 2 (`\label{thm:AB_conv}`, `main.tex:411–416`)
off the training set and proves sharpness of the training-feature hypothesis-injectivity assumption
in `tendsto_normClassifier_of_tendsto_dichotomyCoeff`.

## Source correspondence

In `main.tex` (`arXiv:2210.07808v1`):
- Proposition 6 / Tie-breaking baseline: `tieOscillationOrbit_tendsto_normMargin`,
  `tieOscillationOrbit_tendsto_dichotomyCoeff`.
- Theorem 2 (`\label{thm:AB_conv}`, `main.tex:411–416`):
  `testPointDivergenceOrbit_margins_and_dichotomies_converge`,
  `testPointDivergenceOrbit_not_tendsto_testPoint`.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Finset

namespace Papers.arxiv_2210_07808

/-! ### 1. Margin and dichotomy convergence on `tieOscillationOrbit` -/

private lemma tieOscillationOrbit_learningCoeff_antitone {k : ℕ} (hk : 1 ≤ k) :
    tieOscillationOrbit.learningCoeff (k + 1) ≤ tieOscillationOrbit.learningCoeff k := by
  rw [tieOscillationOrbit_learningCoeff (k + 1), tieOscillationOrbit_learningCoeff k]
  have hk0 : k ≠ 0 := by omega
  have hk1 : k + 1 ≠ 0 := by omega
  simp only [hk0, hk1, ↓reduceIte]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) hk_pos]
  push_cast
  nlinarith

private noncomputable def tieAltRem (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 (t + 1),
    (if Even k then (-1 : ℝ) else 1) * tieOscillationOrbit.learningCoeff k

private lemma tieAltRem_bounds_even (m : ℕ) :
    0 ≤ tieAltRem (2 * m) ∧
      tieAltRem (2 * m) + tieOscillationOrbit.learningCoeff (2 * m + 1) ≤
        tieOscillationOrbit.learningCoeff 1 := by
  induction m with
  | zero =>
    have h0 : tieAltRem 0 = 0 := by simp [tieAltRem]
    rw [mul_zero, zero_add, h0, zero_add]
    exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    have hsucc : tieAltRem (2 * (m + 1)) =
        tieAltRem (2 * m) + tieOscillationOrbit.learningCoeff (2 * m + 1) -
          tieOscillationOrbit.learningCoeff (2 * m + 2) := by
      dsimp [tieAltRem]
      have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by ring
      have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by ring
      rw [h1, Finset.sum_Ico_succ_top (by omega), h2, Finset.sum_Ico_succ_top (by omega)]
      have hodd : ¬ Even (2 * m + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr ⟨m, by ring⟩
      have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
      simp only [hodd, hev, ↓reduceIte]
      ring
    have hle1 : tieOscillationOrbit.learningCoeff (2 * m + 2) ≤
        tieOscillationOrbit.learningCoeff (2 * m + 1) :=
      tieOscillationOrbit_learningCoeff_antitone (by omega)
    have hle2 : tieOscillationOrbit.learningCoeff (2 * m + 3) ≤
        tieOscillationOrbit.learningCoeff (2 * m + 2) :=
      tieOscillationOrbit_learningCoeff_antitone (by omega)
    rw [hsucc]
    refine ⟨by linarith [ih.1], ?_⟩
    have h3 : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
    rw [h3]
    linarith [ih.2]

private lemma tieAltRem_bounds (t : ℕ) :
    0 ≤ tieAltRem t ∧ tieAltRem t ≤ tieOscillationOrbit.learningCoeff 1 := by
  rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hev : 2 * m = m + m := by ring
    rw [← hev]
    have hb := tieAltRem_bounds_even m
    exact ⟨hb.1, by linarith [tieOscillationOrbit.learningCoeff_nonneg (2 * m + 1)]⟩
  · subst hm
    have hsucc : tieAltRem (2 * m + 1) =
        tieAltRem (2 * m) + tieOscillationOrbit.learningCoeff (2 * m + 1) := by
      dsimp [tieAltRem]
      rw [show 2 * m + 1 + 1 = (2 * m + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
      have hodd : ¬ Even (2 * m + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr ⟨m, by ring⟩
      simp only [hodd, ↓reduceIte, one_mul]
    rw [hsucc]
    have hb := tieAltRem_bounds_even m
    exact ⟨by linarith [hb.1, tieOscillationOrbit.learningCoeff_nonneg (2 * m + 1)], hb.2⟩

private lemma tieOscillationOrbit_margin_zero_add_two (t : ℕ) :
    tieOscillationOrbit.margin t 0 + tieOscillationOrbit.margin t 2 = 0 := by
  rw [tieOscillationOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff,
    tieOscillationOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  erw [tieOscillationOrbit_mistakeSign_eq k 0, tieOscillationOrbit_mistakeSign_eq k 2]
  split_ifs <;> norm_num [mistakeSign_def]

private lemma tieOscillationOrbit_abs_margin_zero_le (t : ℕ) :
    |tieOscillationOrbit.margin t 0| ≤
      tieOscillationOrbit.learningCoeff 0 + tieOscillationOrbit.learningCoeff 1 := by
  have heq : tieOscillationOrbit.margin t 0 =
      tieOscillationOrbit.learningCoeff 0 - tieAltRem t := by
    rw [tieOscillationOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff,
      ← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos t), Finset.sum_range_one, tieAltRem]
    have h0 : tieOscillationOrbit.mistakeSign 0 0 * tieOscillationOrbit.learningCoeff 0 =
        tieOscillationOrbit.learningCoeff 0 := by
      erw [tieOscillationOrbit_mistakeSign_eq 0 0]
      have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩
      norm_num [hev0, mistakeSign_def]
    rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    erw [tieOscillationOrbit_mistakeSign_eq k 0]
    split_ifs <;> norm_num [mistakeSign_def]
  rw [heq, abs_le]
  have hb := tieAltRem_bounds t
  constructor <;> linarith [tieOscillationOrbit.learningCoeff_nonneg 0]

/-- All normalized margins converge on `tieOscillationOrbit` ($\overline{\mathrm{mar}}_{t,0}
\to 0$, $\overline{\mathrm{mar}}_{t,1} \to 1$, $\overline{\mathrm{mar}}_{t,2} \to 0$) even though
$I(V) = \emptyset$. -/
theorem tieOscillationOrbit_tendsto_normMargin :
    Tendsto (fun t ↦ tieOscillationOrbit.normMargin t 0) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ tieOscillationOrbit.normMargin t 1) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ tieOscillationOrbit.normMargin t 2) atTop (𝓝 0) := by
  set C := tieOscillationOrbit.learningCoeff 0 + tieOscillationOrbit.learningCoeff 1
  have hlimC : Tendsto (fun t ↦ C / tieOscillationOrbit.normConst t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tieOscillationOrbit_tendsto_normConst
  have hlimC_neg : Tendsto (fun t ↦ -(C / tieOscillationOrbit.normConst t)) atTop (𝓝 0) := by
    simpa using hlimC.neg
  have h0 : Tendsto (fun t ↦ tieOscillationOrbit.normMargin t 0) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimC_neg hlimC ?_ ?_
    · filter_upwards with t
      have hAt := tieOscillationOrbit.normConst_pos t
      have hle := (abs_le.mp (tieOscillationOrbit_abs_margin_zero_le t)).1
      rw [OptimalAdaBoostOrbit.normMargin_def, ← neg_div]
      exact div_le_div_of_nonneg_right hle hAt.le
    · filter_upwards with t
      have hAt := tieOscillationOrbit.normConst_pos t
      have hle := (abs_le.mp (tieOscillationOrbit_abs_margin_zero_le t)).2
      rw [OptimalAdaBoostOrbit.normMargin_def]
      exact div_le_div_of_nonneg_right hle hAt.le
  have h1 : Tendsto (fun t ↦ tieOscillationOrbit.normMargin t 1) atTop (𝓝 1) := by
    simp_rw [tieOscillationOrbit_normMargin_one]
    exact tendsto_const_nhds
  have h2 : Tendsto (fun t ↦ tieOscillationOrbit.normMargin t 2) atTop (𝓝 0) := by
    have heq : (fun t ↦ tieOscillationOrbit.normMargin t 2) =
        fun t ↦ -tieOscillationOrbit.normMargin t 0 := by
      ext t
      have hadd := tieOscillationOrbit_margin_zero_add_two t
      rw [OptimalAdaBoostOrbit.normMargin_def, OptimalAdaBoostOrbit.normMargin_def,
        show tieOscillationOrbit.margin t 2 = -tieOscillationOrbit.margin t 0 by linarith,
        neg_div]
    rw [heq]
    simpa using h0.neg
  exact ⟨h0, h1, h2⟩

/-- All dichotomy coefficients converge on `tieOscillationOrbit`: $\lambda_{t,\mu_{\mathrm{even}}}
\to 1/2$, $\lambda_{t,\mu_{\mathrm{odd}}} \to 1/2$, and all other dichotomies stay identically
$0$. -/
theorem tieOscillationOrbit_tendsto_dichotomyCoeff (μ : Fin 3 → Bool) :
    Tendsto (fun t ↦ tieOscillationOrbit.dichotomyCoeff t μ) atTop
      (𝓝 (if μ = ![true, true, false] ∨ μ = ![false, true, true] then (1 / 2 : ℝ) else 0)) := by
  classical
  let μEven : Fin tieOscillationOrbit.numExamples → Bool := ![true, true, false]
  let μOdd : Fin tieOscillationOrbit.numExamples → Bool := ![false, true, true]
  have hne_eo : μEven ≠ μOdd := by
    intro h
    have h0 := congrFun h (0 : Fin 3)
    simp [μEven, μOdd] at h0
  have hsel_eq : ∀ k : ℕ,
      (fun i ↦ tieOscillationOrbit.selectedHyp k (tieOscillationOrbit.features i)) =
        if Even k then μEven else μOdd := by
    intro k
    ext i
    exact congrFun (tieOscillationOrbit_selectedHyp_eq k) i
  have hsum : ∀ t : ℕ,
      tieOscillationOrbit.dichotomyCoeff t μEven +
        tieOscillationOrbit.dichotomyCoeff t μOdd = 1 := by
    intro t
    erw [OptimalAdaBoostOrbit.dichotomyCoeff_def, OptimalAdaBoostOrbit.dichotomyCoeff_def,
      ← add_div, OptimalAdaBoostOrbit.dichotomyWeightSum_def,
      OptimalAdaBoostOrbit.dichotomyWeightSum_def, ← Finset.sum_add_distrib]
    have htot : (∑ k ∈ Finset.range (t + 1),
        ((if (fun i ↦ tieOscillationOrbit.selectedHyp k (tieOscillationOrbit.features i)) = μEven
            then tieOscillationOrbit.learningCoeff k else 0) +
          (if (fun i ↦ tieOscillationOrbit.selectedHyp k (tieOscillationOrbit.features i)) = μOdd
            then tieOscillationOrbit.learningCoeff k else 0))) =
        tieOscillationOrbit.normConst t := by
      rw [OptimalAdaBoostOrbit.normConst_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [hsel_eq k]
      by_cases hev : Even k
      · rw [ite_eq_left hev, ite_eq_left rfl, ite_eq_right hne_eo, add_zero]
      · rw [ite_eq_right hev, ite_eq_right hne_eo.symm, ite_eq_left rfl, zero_add]
    rw [htot, div_self (tieOscillationOrbit.normConst_pos t).ne']
  have hdiff : ∀ t : ℕ,
      tieOscillationOrbit.dichotomyCoeff t μEven -
        tieOscillationOrbit.dichotomyCoeff t μOdd =
      tieOscillationOrbit.normMargin t 0 := by
    intro t
    erw [OptimalAdaBoostOrbit.dichotomyCoeff_def, OptimalAdaBoostOrbit.dichotomyCoeff_def,
      ← sub_div, OptimalAdaBoostOrbit.normMargin_def,
      OptimalAdaBoostOrbit.dichotomyWeightSum_def, OptimalAdaBoostOrbit.dichotomyWeightSum_def,
      ← Finset.sum_sub_distrib, tieOscillationOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff]
    refine congrArg (· / tieOscillationOrbit.normConst t)
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp only [hsel_eq k]
    erw [tieOscillationOrbit_mistakeSign_eq k 0]
    by_cases hev : Even k
    · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left rfl, ite_eq_right hne_eo,
        sub_zero, mistakeSign_def]
      norm_num
    · rw [ite_eq_right hev, ite_eq_right hev, ite_eq_right hne_eo.symm, ite_eq_left rfl,
        zero_sub, mistakeSign_def]
      norm_num
  by_cases h1 : μ = ![true, true, false]
  · subst h1
    simp only [true_or, ↓reduceIte]
    have heq : (fun t ↦ tieOscillationOrbit.dichotomyCoeff t ![true, true, false]) =
        fun t ↦ (1 + tieOscillationOrbit.normMargin t 0) / 2 := by
      ext t
      linarith [hsum t, hdiff t]
    rw [heq]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      tieOscillationOrbit_tendsto_normMargin.1).div_const 2
  · by_cases h2 : μ = ![false, true, true]
    · subst h2
      simp only [or_true, ↓reduceIte]
      have heq : (fun t ↦ tieOscillationOrbit.dichotomyCoeff t ![false, true, true]) =
          fun t ↦ (1 - tieOscillationOrbit.normMargin t 0) / 2 := by
        ext t
        linarith [hsum t, hdiff t]
      rw [heq]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        tieOscillationOrbit_tendsto_normMargin.1).div_const 2
    · simp only [h1, h2, or_self, ↓reduceIte]
      have hnot : (μ : Fin tieOscillationOrbit.numExamples → Bool) ∉
          tieOscillationOrbit.dichotomies := by
        intro hmem
        rcases (tieOscillationOrbit.mem_dichotomies_iff μ).mp hmem with ⟨hyp, hmem_hyp, heq_hyp⟩
        rw [tieOscillationOrbit_hypotheses_eq] at hmem_hyp
        have hfeat : (fun i : Fin 3 ↦ hyp i) = μ := heq_hyp
        rcases Set.mem_insert_iff.mp hmem_hyp with rfl | hmem_hyp
        · exact h1 (by simpa using hfeat.symm)
        · exact h2 (by simpa [Set.mem_singleton_iff.mp hmem_hyp] using hfeat.symm)
      have hzero : ∀ t : ℕ, tieOscillationOrbit.dichotomyCoeff t μ = 0 := fun t ↦
        tieOscillationOrbit.dichotomyCoeff_eq_zero_of_notMem_dichotomies t hnot
      simp_rw [hzero]
      exact tendsto_const_nhds

/-! ### 2. Test-point divergence orbit on `Fin 4` -/

/-- Block endpoints $B_0 = 0$, $B_{m+1} = (B_m + 2)^4$ for `testPointDivergenceOrbit`. -/
def testBlockBound : ℕ → ℕ
  | 0 => 0
  | m + 1 => (testBlockBound m + 2) ^ 4

private lemma testBlockBound_lt_succ (m : ℕ) : testBlockBound m < testBlockBound (m + 1) := by
  dsimp [testBlockBound]
  have h1 : 1 ≤ testBlockBound m + 2 := by omega
  have h2 : testBlockBound m + 2 ≤ (testBlockBound m + 2) ^ 4 :=
    Nat.le_self_pow (by decide : 4 ≠ 0) (testBlockBound m + 2)
  omega

private lemma testBlockBound_strictMono : StrictMono testBlockBound :=
  strictMono_nat_of_lt_succ testBlockBound_lt_succ

private lemma le_testBlockBound (m : ℕ) : m ≤ testBlockBound m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (testBlockBound_lt_succ m))

private lemma one_lt_testBlockBound {m : ℕ} (hm : 1 ≤ m) : 16 ≤ testBlockBound m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk : (testBlockBound 0 + 2) ^ 4 ≤ (testBlockBound k + 2) ^ 4 := by
    refine Nat.pow_le_pow_left ?_ 4
    exact Nat.add_le_add_right (testBlockBound_strictMono.monotone (Nat.zero_le k)) 2
  simpa [testBlockBound] using hk

/-- Block-parity bit controlling unseen test point `3` at iteration `t`. -/
def testBit (t : ℕ) : Bool :=
  decide (Even (((Finset.range (t + 2)).filter (fun k ↦ testBlockBound k ≤ t)).card - 1))

private lemma testBit_eq_of_mem_Ico {m t : ℕ} (hm0 : testBlockBound m ≤ t)
    (hm1 : t < testBlockBound (m + 1)) :
    testBit t = decide (Even m) := by
  have hfilt : (Finset.range (t + 2)).filter (fun k ↦ testBlockBound k ≤ t) =
      Finset.range (m + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨_, hkt⟩
      by_contra! hle
      have hge := testBlockBound_strictMono.monotone hle
      omega
    · intro hkm
      have hk_le : testBlockBound k ≤ testBlockBound m :=
        testBlockBound_strictMono.monotone (Nat.lt_succ_iff.mp hkm)
      have hk_t : k ≤ t := le_trans (le_testBlockBound k) (le_trans hk_le hm0)
      exact ⟨by omega, le_trans hk_le hm0⟩
  dsimp [testBit]
  rw [hfilt, Finset.card_range, Nat.add_sub_cancel]

/-- Even training dichotomy extending with `true` on test point `3`. -/
def testHypEvenT : Fin 4 → Bool := ![true, true, false, true]

/-- Even training dichotomy extending with `false` on test point `3`. -/
def testHypEvenF : Fin 4 → Bool := ![true, true, false, false]

/-- Odd training dichotomy extending with `true` on test point `3`. -/
def testHypOddT : Fin 4 → Bool := ![false, true, true, true]

/-- Odd training dichotomy extending with `false` on test point `3`. -/
def testHypOddF : Fin 4 → Bool := ![false, true, true, false]

/-- Selected hypothesis at iteration `t` of `testPointDivergenceOrbit`. -/
def testSel (t : ℕ) : Fin 4 → Bool :=
  if Even t then (if testBit t then testHypEvenT else testHypEvenF)
  else (if testBit t then testHypOddT else testHypOddF)

private lemma testSel_three (t : ℕ) : testSel t 3 = testBit t := by
  dsimp [testSel]
  by_cases hb : testBit t <;> split_ifs <;>
    simp [testHypEvenT, testHypEvenF, testHypOddT, testHypOddF, hb]

private lemma testHyp_mistakeSign_castSucc (h : Fin 4 → Bool) :
    (∀ i : Fin 3, mistakeSign (fun _ ↦ true) h Fin.castSucc i =
        mistakeSign (fun _ ↦ true) (fun j : Fin 3 ↦ h j.castSucc) id i) := by
  intro i
  rfl

private lemma testSel_mistakeSign (t : ℕ) (i : Fin 3) :
    mistakeSign (fun _ ↦ true) (testSel t) Fin.castSucc i =
      tieOscillationOrbit.mistakeSign t i := by
  erw [tieOscillationOrbit_mistakeSign_eq]
  dsimp [testSel]
  fin_cases i <;> split_ifs <;>
    simp [mistakeSign_def, testHypEvenT, testHypEvenF, testHypOddT, testHypOddF]

private lemma testHyp_mem_mistakeSign (h : Fin 4 → Bool)
    (hh : h ∈ ({testHypEvenT, testHypEvenF, testHypOddT, testHypOddF} : Set (Fin 4 → Bool))) :
    (fun i : Fin 3 ↦ h i.castSucc) = ![true, true, false] ∨
      (fun i : Fin 3 ↦ h i.castSucc) = ![false, true, true] := by
  rcases hh with rfl | rfl | rfl | rfl
  · left; ext i; fin_cases i <;> rfl
  · left; ext i; fin_cases i <;> rfl
  · right; ext i; fin_cases i <;> rfl
  · right; ext i; fin_cases i <;> rfl

/-- Four-point Optimal AdaBoost orbit (`3` training examples `0, 1, 2` and one unseen test point
`3`) whose training dynamics match `tieOscillationOrbit` ($A_t \to \infty$, all normalized
margins converge, and all dichotomy weights converge), yet $f_t(3)$ diverges. -/
noncomputable def testPointDivergenceOrbit : OptimalAdaBoostOrbit (Fin 4) :=
  OptimalAdaBoostOrbit.ofRationalUpdate 3 (by decide) Fin.castSucc (fun _ ↦ true)
    {testHypEvenT, testHypEvenF, testHypOddT, testHypOddF} testSel
    (fun t i ↦ tieOscillationOrbit.weight t i)
    (fun i ↦ tieOscillationOrbit_weight_zero i)
    (fun t ↦ tieOscillationOrbit_sum_weight_eq_one t)
    (fun t ↦ by dsimp [testSel]; split_ifs <;> simp)
    (fun t h hh ↦ by
      have hsel : (∑ i : Fin 3, tieOscillationOrbit.weight t i *
            mistakeSign (fun _ ↦ true) (testSel t) Fin.castSucc i) =
          tieOscillationOrbit.edge t := by
        rw [tieOscillationOrbit_edge_eq_fin3 t]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [testSel_mistakeSign t i]
      rw [hsel]
      have hcast : (∑ i : Fin 3, tieOscillationOrbit.weight t i *
            mistakeSign (fun _ ↦ true) h Fin.castSucc i) =
          ∑ i : Fin 3, tieOscillationOrbit.weight t i *
            mistakeSign (fun _ ↦ true) (fun j : Fin 3 ↦ h j.castSucc) id i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [testHyp_mistakeSign_castSucc]
      rw [hcast]
      exact tieOscillationOrbit_edge_optimal_fin3 t (testHyp_mem_mistakeSign h hh))
    (fun t ↦ by
      have hsel : (∑ i : Fin 3, tieOscillationOrbit.weight t i *
            mistakeSign (fun _ ↦ true) (testSel t) Fin.castSucc i) =
          tieOscillationOrbit.edge t := by
        rw [tieOscillationOrbit_edge_eq_fin3 t]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [testSel_mistakeSign t i]
      rw [hsel]
      exact tieOscillationOrbit.edge_pos' t)
    (fun t ↦ by
      have hsel : (∑ i : Fin 3, tieOscillationOrbit.weight t i *
            mistakeSign (fun _ ↦ true) (testSel t) Fin.castSucc i) =
          tieOscillationOrbit.edge t := by
        rw [tieOscillationOrbit_edge_eq_fin3 t]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [testSel_mistakeSign t i]
      rw [hsel]
      exact tieOscillationOrbit.edge_lt_one' t)
    (fun t i ↦ by
      have hsel : (∑ j : Fin 3, tieOscillationOrbit.weight t j *
            mistakeSign (fun _ ↦ true) (testSel t) Fin.castSucc j) =
          tieOscillationOrbit.edge t := by
        rw [tieOscillationOrbit_edge_eq_fin3 t]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [testSel_mistakeSign t j]
      rw [hsel, testSel_mistakeSign t i]
      exact tieOscillationOrbit_weight_succ_eq_div t i)

/-- On `testPointDivergenceOrbit`, $A_t \to \infty$, every normalized margin converges, and every
dichotomy coefficient converges. -/
theorem testPointDivergenceOrbit_margins_and_dichotomies_converge :
    Tendsto testPointDivergenceOrbit.normConst atTop atTop ∧
      (∀ i : Fin 3, ∃ L : ℝ, Tendsto (fun t ↦ testPointDivergenceOrbit.normMargin t i)
        atTop (𝓝 L)) ∧
      (∀ μ : Fin 3 → Bool, ∃ L : ℝ, Tendsto (fun t ↦ testPointDivergenceOrbit.dichotomyCoeff t μ)
        atTop (𝓝 L)) := by
  have hedge : ∀ t : ℕ, testPointDivergenceOrbit.edge t = tieOscillationOrbit.edge t := by
    intro t
    rw [testPointDivergenceOrbit, OptimalAdaBoostOrbit.edge_ofRationalUpdate t,
      tieOscillationOrbit_edge_eq_fin3 t]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [testSel_mistakeSign t i]
  have hα : ∀ k : ℕ,
      testPointDivergenceOrbit.learningCoeff k = tieOscillationOrbit.learningCoeff k := fun k ↦ by
    rw [OptimalAdaBoostOrbit.learningCoeff_def, OptimalAdaBoostOrbit.learningCoeff_def, hedge k]
  have hnorm : ∀ t : ℕ,
      testPointDivergenceOrbit.normConst t = tieOscillationOrbit.normConst t := fun t ↦ by
    rw [OptimalAdaBoostOrbit.normConst_def, OptimalAdaBoostOrbit.normConst_def]
    exact Finset.sum_congr rfl fun k _ ↦ hα k
  have hmar : ∀ t : ℕ, ∀ i : Fin 3,
      testPointDivergenceOrbit.normMargin t i = tieOscillationOrbit.normMargin t i := by
    intro t i
    erw [OptimalAdaBoostOrbit.normMargin_def, OptimalAdaBoostOrbit.normMargin_def, hnorm t,
      testPointDivergenceOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff,
      tieOscillationOrbit.margin_eq_sum_mistakeSign_mul_learningCoeff]
    refine congrArg (· / tieOscillationOrbit.normConst t) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hms : testPointDivergenceOrbit.mistakeSign k i =
        mistakeSign (fun _ ↦ true) (testSel k) Fin.castSucc i := rfl
    rw [hms, testSel_mistakeSign k i, hα k]
  have hdich : ∀ t : ℕ, ∀ μ : Fin 3 → Bool,
      testPointDivergenceOrbit.dichotomyCoeff t μ = tieOscillationOrbit.dichotomyCoeff t μ := by
    intro t μ
    erw [OptimalAdaBoostOrbit.dichotomyCoeff_def, OptimalAdaBoostOrbit.dichotomyCoeff_def,
      hnorm t, OptimalAdaBoostOrbit.dichotomyWeightSum_def,
      OptimalAdaBoostOrbit.dichotomyWeightSum_def]
    refine congrArg (· / tieOscillationOrbit.normConst t) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hsel_eq : (fun i : Fin 3 ↦ testPointDivergenceOrbit.selectedHyp k
          (testPointDivergenceOrbit.features i)) =
        fun i : Fin 3 ↦ tieOscillationOrbit.selectedHyp k (tieOscillationOrbit.features i) := by
      ext i
      dsimp [testPointDivergenceOrbit]
      rw [OptimalAdaBoostOrbit.selectedHyp_ofRationalUpdate,
        OptimalAdaBoostOrbit.features_ofRationalUpdate]
      change testSel k i.castSucc = tieOscillationOrbit.selectedHyp k i
      rw [tieOscillationOrbit_selectedHyp_eq k]
      dsimp [testSel]
      fin_cases i <;> split_ifs <;>
        simp [testHypEvenT, testHypEvenF, testHypOddT, testHypOddF]
    change (if (fun i : Fin 3 ↦ testPointDivergenceOrbit.selectedHyp k
            (testPointDivergenceOrbit.features i)) = μ
          then testPointDivergenceOrbit.learningCoeff k else 0) =
        if (fun i : Fin 3 ↦ tieOscillationOrbit.selectedHyp k
            (tieOscillationOrbit.features i)) = μ
        then tieOscillationOrbit.learningCoeff k else 0
    rw [hsel_eq, hα k]
  refine ⟨?_, fun i ↦ ?_, fun μ ↦ ?_⟩
  · have hnorm' : testPointDivergenceOrbit.normConst = tieOscillationOrbit.normConst :=
      funext hnorm
    rw [hnorm']
    exact tieOscillationOrbit_tendsto_normConst
  · have hmar_i : (fun t ↦ testPointDivergenceOrbit.normMargin t i) =
        fun t ↦ tieOscillationOrbit.normMargin t i := funext fun t ↦ hmar t i
    rw [hmar_i]
    fin_cases i
    · exact ⟨0, tieOscillationOrbit_tendsto_normMargin.1⟩
    · exact ⟨1, tieOscillationOrbit_tendsto_normMargin.2.1⟩
    · exact ⟨0, tieOscillationOrbit_tendsto_normMargin.2.2⟩
  · have hdich_μ : (fun t ↦ testPointDivergenceOrbit.dichotomyCoeff t μ) =
        fun t ↦ tieOscillationOrbit.dichotomyCoeff t μ := funext fun t ↦ hdich t μ
    rw [hdich_μ]
    exact ⟨_, tieOscillationOrbit_tendsto_dichotomyCoeff μ⟩

/-- Counterexample to literal Theorem 2 (`main.tex:411–416`) off the training set: on
`testPointDivergenceOrbit`, $f_t(3)$ diverges even though $A_t \to \infty$ and all normalized
margins and dichotomy coefficients converge. -/
theorem testPointDivergenceOrbit_not_tendsto_testPoint :
    ¬ ∃ L : ℝ, Tendsto (fun t ↦ testPointDivergenceOrbit.normClassifier t 3) atTop (𝓝 L) := by
  have hedge : ∀ t : ℕ, testPointDivergenceOrbit.edge t = tieOscillationOrbit.edge t := by
    intro t
    rw [testPointDivergenceOrbit, OptimalAdaBoostOrbit.edge_ofRationalUpdate t,
      tieOscillationOrbit_edge_eq_fin3 t]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [testSel_mistakeSign t i]
  have hα : ∀ k : ℕ,
      testPointDivergenceOrbit.learningCoeff k = tieOscillationOrbit.learningCoeff k := fun k ↦ by
    rw [OptimalAdaBoostOrbit.learningCoeff_def, OptimalAdaBoostOrbit.learningCoeff_def, hedge k]
  have hnorm : ∀ t : ℕ,
      testPointDivergenceOrbit.normConst t = tieOscillationOrbit.normConst t := fun t ↦ by
    rw [OptimalAdaBoostOrbit.normConst_def, OptimalAdaBoostOrbit.normConst_def]
    exact Finset.sum_congr rfl fun k _ ↦ hα k
  have hA_bound : ∀ m : ℕ, 1 ≤ m →
      4 * testPointDivergenceOrbit.normConst (testBlockBound m - 1) ≤
        testPointDivergenceOrbit.normConst (testBlockBound (m + 1) - 1) := by
    intro m hm
    have hm16 := one_lt_testBlockBound hm
    have ha_le : testPointDivergenceOrbit.normConst (testBlockBound m - 1) ≤
        Real.log ((testBlockBound m : ℝ) + 2) := by
      rw [hnorm, tieOscillationOrbit_normConst]
      have hpos : (0 : ℝ) < (((testBlockBound m - 1 : ℕ) : ℝ) + 1) *
          (((testBlockBound m - 1 : ℕ) : ℝ) + 2) := by positivity
      have hle_prod : (((testBlockBound m - 1 : ℕ) : ℝ) + 1) *
          (((testBlockBound m - 1 : ℕ) : ℝ) + 2) ≤ ((testBlockBound m : ℝ) + 2) ^ 2 := by
        have hcast : ((testBlockBound m - 1 : ℕ) : ℝ) + 1 = testBlockBound m := by
          have : testBlockBound m - 1 + 1 = testBlockBound m := by omega
          exact_mod_cast this
        nlinarith [show (0 : ℝ) ≤ testBlockBound m by positivity]
      have hlog : Real.log ((((testBlockBound m - 1 : ℕ) : ℝ) + 1) *
            (((testBlockBound m - 1 : ℕ) : ℝ) + 2)) ≤
          Real.log (((testBlockBound m : ℝ) + 2) ^ 2) := Real.log_le_log hpos hle_prod
      rw [Real.log_pow] at hlog
      norm_num at hlog
      linarith
    have hb_ge : 4 * Real.log ((testBlockBound m : ℝ) + 2) ≤
        testPointDivergenceOrbit.normConst (testBlockBound (m + 1) - 1) := by
      rw [hnorm, tieOscillationOrbit_normConst]
      have hpos : (0 : ℝ) < ((testBlockBound m : ℝ) + 2) ^ 4 := by positivity
      have hbm1 : testBlockBound m + 2 ≤ testBlockBound (m + 1) := by
        dsimp [testBlockBound]
        have : 1 ≤ testBlockBound m + 2 := by omega
        exact Nat.le_self_pow (by decide : 4 ≠ 0) (testBlockBound m + 2)
      have hge_prod : (((testBlockBound m : ℝ) + 2) ^ 4) ^ 2 ≤
          (((testBlockBound (m + 1) - 1 : ℕ) : ℝ) + 1) *
            (((testBlockBound (m + 1) - 1 : ℕ) : ℝ) + 2) := by
        have hcast : ((testBlockBound (m + 1) - 1 : ℕ) : ℝ) + 1 = testBlockBound (m + 1) := by
          have : testBlockBound (m + 1) - 1 + 1 = testBlockBound (m + 1) := by omega
          exact_mod_cast this
        have hpow : ((testBlockBound m : ℝ) + 2) ^ 4 = testBlockBound (m + 1) := by
          dsimp [testBlockBound]
          push_cast
          rfl
        nlinarith [show (0 : ℝ) ≤ testBlockBound (m + 1) by positivity]
      have hlog : Real.log ((((testBlockBound m : ℝ) + 2) ^ 4) ^ 2) ≤
          Real.log ((((testBlockBound (m + 1) - 1 : ℕ) : ℝ) + 1) *
            (((testBlockBound (m + 1) - 1 : ℕ) : ℝ) + 2)) :=
        Real.log_le_log (by positivity) hge_prod
      rw [Real.log_pow, Real.log_pow] at hlog
      norm_num at hlog
      linarith
    linarith
  have hblock_val : ∀ m : ℕ, 1 ≤ m →
      (Even m →
        (1 / 2 : ℝ) ≤ testPointDivergenceOrbit.normClassifier (testBlockBound (m + 1) - 1) 3) ∧
      (¬ Even m →
        testPointDivergenceOrbit.normClassifier (testBlockBound (m + 1) - 1) 3 ≤ -(1 / 2 : ℝ)) := by
    intro m hm
    have hm16 := one_lt_testBlockBound hm
    set a := testBlockBound m - 1
    set b := testBlockBound (m + 1) - 1
    have hab : a + 1 ≤ b := by
      have := testBlockBound_lt_succ m
      omega
    have hsplit_F : testPointDivergenceOrbit.combinedClassifier b 3 =
        testPointDivergenceOrbit.combinedClassifier a 3 +
          ∑ k ∈ Finset.Ico (a + 1) (b + 1),
            testPointDivergenceOrbit.learningCoeff k * signVal (testBit k) := by
      rw [OptimalAdaBoostOrbit.combinedClassifier_def, OptimalAdaBoostOrbit.combinedClassifier_def,
        ← Finset.sum_range_add_sum_Ico _ (by omega : a + 1 ≤ b + 1)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [testPointDivergenceOrbit, OptimalAdaBoostOrbit.selectedHyp_ofRationalUpdate,
        testSel_three]
    have hsplit_A : testPointDivergenceOrbit.normConst b =
        testPointDivergenceOrbit.normConst a +
          ∑ k ∈ Finset.Ico (a + 1) (b + 1), testPointDivergenceOrbit.learningCoeff k := by
      rw [OptimalAdaBoostOrbit.normConst_def, OptimalAdaBoostOrbit.normConst_def,
        ← Finset.sum_range_add_sum_Ico _ (by omega : a + 1 ≤ b + 1)]
    have hsum_sign : ∑ k ∈ Finset.Ico (a + 1) (b + 1),
          testPointDivergenceOrbit.learningCoeff k * signVal (testBit k) =
        signVal (decide (Even m)) * (testPointDivergenceOrbit.normConst b -
          testPointDivergenceOrbit.normConst a) := by
      have hcongr : ∑ k ∈ Finset.Ico (a + 1) (b + 1),
            testPointDivergenceOrbit.learningCoeff k * signVal (testBit k) =
          ∑ k ∈ Finset.Ico (a + 1) (b + 1),
            signVal (decide (Even m)) * testPointDivergenceOrbit.learningCoeff k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hbit : testBit k = decide (Even m) :=
          testBit_eq_of_mem_Ico (by omega) (by omega)
        rw [hbit, mul_comm]
      rw [hcongr, ← Finset.mul_sum]
      congr 1
      linarith [hsplit_A]
    have hFa_abs : |testPointDivergenceOrbit.combinedClassifier a 3| ≤
        testPointDivergenceOrbit.normConst a := by
      rw [OptimalAdaBoostOrbit.combinedClassifier_def, OptimalAdaBoostOrbit.normConst_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_mul, abs_of_pos (testPointDivergenceOrbit.learningCoeff_pos k), abs_signVal, mul_one]
    have hAb_pos : 0 < testPointDivergenceOrbit.normConst b :=
      testPointDivergenceOrbit.normConst_pos b
    have h4 : 4 * testPointDivergenceOrbit.normConst a ≤ testPointDivergenceOrbit.normConst b :=
      hA_bound m hm
    constructor
    · intro hev
      have hsig : signVal (decide (Even m)) = 1 := by simp [hev]
      rw [OptimalAdaBoostOrbit.normClassifier_def, le_div_iff₀ hAb_pos, hsplit_F, hsum_sign, hsig,
        one_mul]
      linarith [(abs_le.mp hFa_abs).1]
    · intro hodd
      have hsig : signVal (decide (Even m)) = -1 := by simp [hodd]
      rw [OptimalAdaBoostOrbit.normClassifier_def, div_le_iff₀ hAb_pos, hsplit_F, hsum_sign, hsig,
        neg_one_mul]
      linarith [(abs_le.mp hFa_abs).2]
  rintro ⟨L, hL⟩
  have hev1 : ∀ᶠ t in atTop, testPointDivergenceOrbit.normClassifier t 3 < L + 1 / 4 :=
    hL.eventually (Iio_mem_nhds (by linarith))
  rcases eventually_atTop.mp hev1 with ⟨N₁, hN₁⟩
  have hev2 : ∀ᶠ t in atTop, L - 1 / 4 < testPointDivergenceOrbit.normClassifier t 3 :=
    hL.eventually (Ioi_mem_nhds (by linarith))
  rcases eventually_atTop.mp hev2 with ⟨N₂, hN₂⟩
  set N := max N₁ N₂
  set m₁ := 2 * (N + 1)
  set m₂ := 2 * (N + 1) + 1
  have ht₁ : N₁ ≤ testBlockBound (m₁ + 1) - 1 := by
    have := le_testBlockBound (m₁ + 1)
    have := one_lt_testBlockBound (by omega : 1 ≤ m₁ + 1)
    omega
  have ht₂ : N₂ ≤ testBlockBound (m₂ + 1) - 1 := by
    have := le_testBlockBound (m₂ + 1)
    have := one_lt_testBlockBound (by omega : 1 ≤ m₂ + 1)
    omega
  have hge := (hblock_val m₁ (by omega)).1 ⟨N + 1, by ring⟩
  have hle := (hblock_val m₂ (by omega)).2 (by
    rw [Nat.even_add_one]
    exact not_not.mpr ⟨N + 1, by ring⟩)
  linarith [hN₁ _ ht₁, hN₂ _ ht₂]

end Papers.arxiv_2210_07808
