module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengjing Chen, Huaijin Liang, Wei Wang,
   Xiaodong Yan, "Long bet will lose: demystifying seemingly fair gambling via two-armed
   Futurity bandit", arXiv:2212.11766 (v1), https://arxiv.org/abs/2212.11766. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2212_11766.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stochastic Sample-Path Events and Cesàro Profit Limits

This module establishes the sample-path characterization and exact cylinder-event probabilities of
the $J = 2$ Futurity refund event, verifies the single-arm fairness calibration, and proves the
Cesàro asymptotic limits for single-arm, deterministic periodic, and i.i.d. random mixing
strategies on the two-armed Futurity slot machine.

## Main declarations

* `Papers.arxiv_2212_11766.failurePointer_le_one`,
  `Papers.arxiv_2212_11766.mem_futurityAwardEvent_iff_last_win`,
  `Papers.arxiv_2212_11766.measurableSet_futurityAwardEvent`,
  `Papers.arxiv_2212_11766.futurityGameMeasure_real_futurityAwardEvent`: sample-path
  decomposition of the $J = 2$ Futurity refund event by the index of the most recent win and its
  exact cylinder probability under `futurityGameMeasure`.
* `Papers.arxiv_2212_11766.singleArmFuturityProb_eq_div`,
  `Papers.arxiv_2212_11766.two_mul_singleArmFuturityProb`,
  `Papers.arxiv_2212_11766.singleArmPlayerMeanRevenue_fair`,
  `Papers.arxiv_2212_11766.tendsto_singleArmA_futurityProb`,
  `Papers.arxiv_2212_11766.tendsto_singleArmA_casinoProfit_zero`,
  `Papers.arxiv_2212_11766.tendsto_singleArmB_casinoProfit_zero`: closed-form single-arm
  Futurity refund rate and zero asymptotic casino profit under fair single-arm rewards.
* `Papers.arxiv_2212_11766.tendsto_periodic_futurityProb`,
  `Papers.arxiv_2212_11766.tendsto_periodic_casinoProfit`: Cesàro convergence of per-coup
  Futurity refund probabilities to `patternFuturityProb` and per-coup expected casino profit to
  `patternCasinoProfit` for any non-empty periodic strategy.
* `Papers.arxiv_2212_11766.tendsto_randomStrategy_casinoProfit`: Cesàro convergence of per-coup
  expected casino profit under i.i.d. random arm mixing to `randomStrategyCasinoProfit`.

## Source correspondence

* `arXiv:2212.11766v1`, Section "Results" (, `reconstruction.tex:250-256, 289-292`)
  and Section "Method" (`reconstruction.tex:625-632`).

## Formalization Notes

* In `reconstruction.tex:629` and `reconstruction.tex:291`, the displayed differences reverse the
  sign between player net expectation and casino profit expectation (`1 - \mu^*`); the theorems
  `tendsto_periodic_casinoProfit` and `tendsto_randomStrategy_casinoProfit` establish convergence
  of the casino's expected per-coup profit to `patternCasinoProfit` and
  `randomStrategyCasinoProfit`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_11766

open MeasureTheory ProbabilityTheory Filter

/-! ### Sample-path characterization and cylinder probability -/

/-- Under Futurity threshold $J = 2$, the consecutive-failure pointer before coup `n` never exceeds
`1`. -/
theorem failurePointer_le_one (ω : ℕ → Bool) (n : ℕ) : failurePointer ω n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [failurePointer_succ]; split_ifs <;> omega

private lemma failurePointer_eq_zero_and_one_iff (ω : ℕ → Bool) (n : ℕ) :
    (failurePointer ω n = 0 ↔
      (Even n ∧ ∀ i < n, ω i = false) ∨
        ∃ k, 2 * k + 1 ≤ n ∧ ω (n - 1 - 2 * k) = true ∧
          ∀ i, n - 1 - 2 * k < i → i < n → ω i = false) ∧
    (failurePointer ω n = 1 ↔
      (Odd n ∧ ∀ i < n, ω i = false) ∨
        ∃ k, 2 * k + 2 ≤ n ∧ ω (n - 2 - 2 * k) = true ∧
          ∀ i, n - 2 - 2 * k < i → i < n → ω i = false) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle := failurePointer_le_one ω n
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨?_, ?_⟩ <;> rw [failurePointer_succ]
    · refine ⟨fun hfp ↦ ?_, ?_⟩
      · cases hωn : ω n
        · simp only [hωn, Bool.false_eq_true, ↓reduceIte] at hfp
          have hfp1 : failurePointer ω n = 1 := by split_ifs at hfp; omega
          rcases ih1.mp hfp1 with ⟨hodd, hall⟩ | ⟨k, hk, htrue, htail⟩
          · exact Or.inl ⟨hodd.add_one, fun i hi ↦
              (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hall i) (· ▸ hωn)⟩
          · refine Or.inr ⟨k + 1, by omega, ?_, fun i hi1 hi2 ↦
              (Nat.lt_succ_iff_lt_or_eq.mp hi2).elim (htail i (by omega)) (· ▸ hωn)⟩
            rwa [show n + 1 - 1 - 2 * (k + 1) = n - 2 - 2 * k by omega]
        · exact Or.inr ⟨0, by omega, by simpa using hωn, fun i hi1 hi2 ↦ by omega⟩
      · rintro (⟨heven, hall⟩ | ⟨k, hk, htrue, htail⟩)
        · have hωn : ω n = false := hall n (Nat.lt_succ_self n)
          have hodd : Odd n := by simpa [Nat.even_add_one, Nat.not_even_iff_odd] using heven
          have hfp1 := ih1.mpr (Or.inl ⟨hodd, fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)⟩)
          simp [hωn, hfp1]
        · rcases k with _ | k
          · have hωn : ω n = true := by simpa using htrue
            simp [hωn]
          · have hωn : ω n = false := htail n (by omega) (Nat.lt_succ_self n)
            have hfp1 : failurePointer ω n = 1 := by
              refine ih1.mpr (Or.inr ⟨k, by omega, ?_,
                fun i hi1 hi2 ↦ htail i (by omega) (Nat.lt_succ_of_lt hi2)⟩)
              rwa [show n - 2 - 2 * k = n + 1 - 1 - 2 * (k + 1) by omega]
            simp [hωn, hfp1]
    · refine ⟨fun hfp ↦ ?_, ?_⟩
      · cases hωn : ω n
        · simp only [hωn, Bool.false_eq_true, ↓reduceIte] at hfp
          have hfp0 : failurePointer ω n = 0 := by split_ifs at hfp; omega
          rcases ih0.mp hfp0 with ⟨heven, hall⟩ | ⟨k, hk, htrue, htail⟩
          · exact Or.inl ⟨heven.add_one, fun i hi ↦
              (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hall i) (· ▸ hωn)⟩
          · refine Or.inr ⟨k, by omega, ?_, fun i hi1 hi2 ↦
              (Nat.lt_succ_iff_lt_or_eq.mp hi2).elim (htail i (by omega)) (· ▸ hωn)⟩
            rwa [show n + 1 - 2 - 2 * k = n - 1 - 2 * k by omega]
        · simp [hωn] at hfp
      · rintro (⟨hodd, hall⟩ | ⟨k, hk, htrue, htail⟩)
        · have hωn : ω n = false := hall n (Nat.lt_succ_self n)
          have heven : Even n := by simpa [Nat.odd_add_one, Nat.not_odd_iff_even] using hodd
          have hfp0 := ih0.mpr (Or.inl ⟨heven, fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)⟩)
          simp [hωn, hfp0]
        · have hωn : ω n = false := htail n (by omega) (Nat.lt_succ_self n)
          have hfp0 : failurePointer ω n = 0 := by
            refine ih0.mpr (Or.inr ⟨k, by omega, ?_,
              fun i hi1 hi2 ↦ htail i (by omega) (Nat.lt_succ_of_lt hi2)⟩)
            rwa [show n - 1 - 2 * k = n + 1 - 2 - 2 * k by omega]
          simp [hωn, hfp0]

/-- A sample path `ω` triggers the $J = 2$ Futurity refund at coup `n` if and only if either `n` is
odd and every coup up to `n` fails, or the most recent win up to `n` occurred an even positive
number `2 * k` of coups earlier followed exclusively by failures through coup `n`. -/
theorem mem_futurityAwardEvent_iff_last_win (n : ℕ) (ω : ℕ → Bool) :
    ω ∈ futurityAwardEvent n ↔
      (Odd n ∧ ∀ i ≤ n, ω i = false) ∨
        ∃ k ≥ 1, 2 * k ≤ n ∧ ω (n - 2 * k) = true ∧
          ∀ i, n - 2 * k < i → i ≤ n → ω i = false := by
  rw [mem_futurityAwardEvent_iff]
  have h1 := (failurePointer_eq_zero_and_one_iff ω n).2
  refine ⟨?_, ?_⟩
  · rintro ⟨hωn, hfp⟩
    rcases h1.mp (by omega) with ⟨hodd, hall⟩ | ⟨k, hk, htrue, htail⟩
    · exact Or.inl ⟨hodd, fun i hi ↦ (lt_or_eq_of_le hi).elim (hall i) (· ▸ hωn)⟩
    · refine Or.inr ⟨k + 1, by omega, by omega, ?_, fun i hi1 hi2 ↦
        (lt_or_eq_of_le hi2).elim (htail i (by omega)) (· ▸ hωn)⟩
      rwa [show n - 2 * (k + 1) = n - 2 - 2 * k by omega]
  · rintro (⟨hodd, hall⟩ | ⟨k, hk1, hkn, htrue, htail⟩)
    · have hfp1 := h1.mpr (Or.inl ⟨hodd, fun i hi ↦ hall i hi.le⟩)
      exact ⟨hall n le_rfl, by omega⟩
    · have hfp1 : failurePointer ω n = 1 := by
        refine h1.mpr (Or.inr ⟨k - 1, by omega, ?_, fun i hi1 hi2 ↦ htail i (by omega) hi2.le⟩)
        rwa [show n - 2 - 2 * (k - 1) = n - 2 * k by omega]
      exact ⟨htail n (by omega) le_rfl, by omega⟩

private def allFailCyl (n : ℕ) : Set (ℕ → Bool) :=
  (Finset.Icc 0 n : Set ℕ).pi fun _ ↦ {false}

private def winThenFailCyl (n k : ℕ) : Set (ℕ → Bool) :=
  (Finset.Icc (n - 2 * k) n : Set ℕ).pi fun i ↦ if i = n - 2 * k then {true} else {false}

private lemma measurableSet_allFailCyl (n : ℕ) : MeasurableSet (allFailCyl n) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

private lemma measurableSet_winThenFailCyl (n k : ℕ) : MeasurableSet (winThenFailCyl n k) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

private lemma futurityAwardEvent_eq_union (n : ℕ) :
    futurityAwardEvent n =
      (if Odd n then allFailCyl n else ∅) ∪
        ⋃ k ∈ Finset.Icc 1 (n / 2), winThenFailCyl n k := by
  ext ω
  rw [mem_futurityAwardEvent_iff_last_win]
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro (⟨hodd, hall⟩ | ⟨k, hk1, hkn, htrue, htail⟩)
    · left; simp only [hodd, ↓reduceIte]; intro i hi
      exact hall i (Finset.mem_Icc.mp hi).2
    · refine Or.inr ⟨k, ⟨hk1, by omega⟩, fun i hi ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi
      by_cases heq : i = n - 2 * k
      · simp [heq, htrue]
      · simp [heq, htail i (by omega) hi.2]
  · rintro (hleft | ⟨k, ⟨hk1, hk2⟩, hcyl⟩)
    · by_cases hodd : Odd n
      · simp only [hodd, ↓reduceIte] at hleft
        exact Or.inl ⟨hodd, fun i hi ↦ by simpa using hleft i (by simp [hi])⟩
      · simp [hodd] at hleft
    · refine Or.inr ⟨k, hk1, by omega, by simpa using hcyl (n - 2 * k) (by simp), ?_⟩
      intro i hi1 hi2
      have hne : i ≠ n - 2 * k := by omega
      simpa [hne] using hcyl i (by simp [hi1.le, hi2])

/-- The Futurity refund event at coup `n` is measurable in the product $\sigma$-algebra on
`ℕ → Bool`. -/
theorem measurableSet_futurityAwardEvent (n : ℕ) : MeasurableSet (futurityAwardEvent n) := by
  rw [futurityAwardEvent_eq_union]
  refine MeasurableSet.union (by split_ifs; exacts [measurableSet_allFailCyl n, .empty]) ?_
  exact Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_winThenFailCyl n k

private lemma coupBernoulliMeasure_real_true {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (coupBernoulliMeasure p hp).real {true} = p := by
  rw [Measure.real, coupBernoulliMeasure_def,
    bernoulliMeasure_apply_of_mem_of_notMem ⟨p, hp⟩ MeasurableSet.of_discrete
      (Set.mem_singleton true) (by simp)]
  simp

private lemma coupBernoulliMeasure_real_false {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (coupBernoulliMeasure p hp).real {false} = 1 - p := by
  rw [Measure.real, coupBernoulliMeasure_def,
    bernoulliMeasure_apply_of_notMem_of_mem ⟨p, hp⟩ MeasurableSet.of_discrete
      (by simp) (Set.mem_singleton false)]
  simp [unitInterval.symm]

private lemma futurityGameMeasure_real_pi (D : ℕ → Arm) {pA pB : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ℕ) (t : ℕ → Set Bool) :
    (futurityGameMeasure D pA pB hpA hpB).real ((s : Set ℕ).pi t) =
      ∏ i ∈ s,
        (coupBernoulliMeasure (armWinProb pA pB (D i))
          (armWinProb_mem_Icc hpA hpB (D i))).real (t i) := by
  rw [Measure.real, futurityGameMeasure_def,
    Measure.infinitePi_pi _ (fun i _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_prod]
  rfl

/-- Exact probability of receiving the $J = 2$ Futurity refund at coup `n` under deterministic arm
schedule `D` and arm win probabilities `pA, pB ∈ [0, 1]`. -/
theorem futurityGameMeasure_real_futurityAwardEvent (D : ℕ → Arm) {pA pB : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (futurityGameMeasure D pA pB hpA hpB).real (futurityAwardEvent n) =
      (if Odd n then ∏ i ∈ Finset.Icc 0 n, armFailProb pA pB (D i) else 0) +
        ∑ k ∈ Finset.Icc 1 (n / 2),
          armWinProb pA pB (D (n - 2 * k)) *
            ∏ i ∈ Finset.Icc (n - 2 * k + 1) n, armFailProb pA pB (D i) := by
  have hmeas_r : MeasurableSet (⋃ k ∈ Finset.Icc 1 (n / 2), winThenFailCyl n k) :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_winThenFailCyl n k
  have hdisj_lr : Disjoint (if Odd n then allFailCyl n else ∅)
      (⋃ k ∈ Finset.Icc 1 (n / 2), winThenFailCyl n k) := by
    rw [Set.disjoint_left]; intro ω h1 h2
    split_ifs at h1
    · rcases Set.mem_iUnion₂.mp h2 with ⟨k, _, hcyl⟩
      have hle : n - 2 * k ≤ n := Nat.sub_le _ _
      have hf : ω (n - 2 * k) = false := by simpa using h1 (n - 2 * k) (by simp [hle])
      have ht : ω (n - 2 * k) = true := by simpa using hcyl (n - 2 * k) (by simp)
      exact Bool.false_ne_true (hf.symm.trans ht)
    · exact h1
  have hdisj_k : (Finset.Icc 1 (n / 2) : Set ℕ).PairwiseDisjoint (winThenFailCyl n) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Set.disjoint_left]; intro ω hω1 hω2
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ht : ω (n - 2 * k₁) = true := by simpa using hω1 (n - 2 * k₁) (by simp)
      have hne_i : n - 2 * k₁ ≠ n - 2 * k₂ := by omega
      have hf : ω (n - 2 * k₁) = false := by
        simpa [hne_i] using hω2 (n - 2 * k₁) (by simp; omega)
      exact Bool.false_ne_true (hf.symm.trans ht)
    · have ht : ω (n - 2 * k₂) = true := by simpa using hω2 (n - 2 * k₂) (by simp)
      have hne_i : n - 2 * k₂ ≠ n - 2 * k₁ := by omega
      have hf : ω (n - 2 * k₂) = false := by
        simpa [hne_i] using hω1 (n - 2 * k₂) (by simp; omega)
      exact Bool.false_ne_true (hf.symm.trans ht)
  rw [futurityAwardEvent_eq_union,
    measureReal_union hdisj_lr hmeas_r (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_biUnion_finset hdisj_k (fun k _ ↦ measurableSet_winThenFailCyl n k)
      (fun _ _ ↦ measure_ne_top _ _)]
  congr 1
  · split_ifs
    · rw [allFailCyl, futurityGameMeasure_real_pi]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [coupBernoulliMeasure_real_false, armFailProb_def]
    · simp
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    rw [winThenFailCyl, futurityGameMeasure_real_pi]
    have hIcc : Finset.Icc (n - 2 * k) n =
        insert (n - 2 * k) (Finset.Icc (n - 2 * k + 1) n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    congr 1
    · simp [coupBernoulliMeasure_real_true]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ n - 2 * k := by simp only [Finset.mem_Icc] at hi; omega
      simp [hne, coupBernoulliMeasure_real_false, armFailProb_def]

/-! ### Single-arm fairness and Cesàro limits -/

/-- Simplified rational form $(1 - p)^2 / (2 - p)$ of the single-arm asymptotic Futurity award
probability $p^\circ(p)$ for $p \in (0, 1)$. -/
theorem singleArmFuturityProb_eq_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    singleArmFuturityProb p = (1 - p) ^ 2 / (2 - p) := by
  rw [singleArmFuturityProb_def, show 1 - (1 - p) ^ 2 = p * (2 - p) by ring]
  have hp_ne : p ≠ 0 := hp0.ne'
  have h2p_ne : 2 - p ≠ 0 := by linarith
  field_simp

/-- Twice the single-arm asymptotic Futurity award probability equals `futurityConvexFun (1 - p)`
for $p \in (0, 1)$. -/
theorem two_mul_singleArmFuturityProb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 * singleArmFuturityProb p = futurityConvexFun (1 - p) := by
  rw [singleArmFuturityProb_eq_div hp0 hp1, futurityConvexFun_def]; ring

/-- With the fair single-arm win payout `fairWinReward p = (3 - 2p)/(2 - p)`, the player's
asymptotic expected per-coup revenue on a single arm with winning probability $p \in (0, 1)$ equals
the `1`-coin entry fee. -/
theorem singleArmPlayerMeanRevenue_fair {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    singleArmPlayerMeanRevenue p (fairWinReward p) = 1 := by
  rw [singleArmPlayerMeanRevenue_def, fairWinReward_def, singleArmFuturityProb_eq_div hp0 hp1]
  have h2p_ne : 2 - p ≠ 0 := by linarith
  field_simp; ring

private lemma one_sub_mul_fairWinReward {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 - p * fairWinReward p = 2 * singleArmFuturityProb p := by
  have h := singleArmPlayerMeanRevenue_fair hp0 hp1
  rw [singleArmPlayerMeanRevenue_def] at h; linarith

private lemma sum_Icc_succ_add (f : ℕ → ℝ) (a m : ℕ) :
    ∑ i ∈ Finset.Icc (a + 1) (a + m), f i = ∑ u ∈ Finset.range m, f (a + 1 + u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]; ring_nf

private lemma prod_Icc_succ_add (f : ℕ → ℝ) (a m : ℕ) :
    ∏ i ∈ Finset.Icc (a + 1) (a + m), f i = ∏ u ∈ Finset.range m, f (a + 1 + u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]; ring_nf

private lemma tendsto_constArm_futurityAwardEvent (a : Arm) {pA pB : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    (ha0 : 0 < armWinProb pA pB a) (ha1 : armWinProb pA pB a < 1) :
    Tendsto
      (fun n : ℕ ↦ (futurityGameMeasure (fun _ ↦ a) pA pB hpA hpB).real (futurityAwardEvent n))
      atTop (nhds (singleArmFuturityProb (armWinProb pA pB a))) := by
  let p := armWinProb pA pB a
  let q := 1 - p
  have hq0 : 0 < q := sub_pos.mpr ha1
  have hq1 : q < 1 := by dsimp [q, p]; linarith
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hform : ∀ n : ℕ,
      (futurityGameMeasure (fun _ ↦ a) pA pB hpA hpB).real (futurityAwardEvent n) =
        (if Odd n then q ^ (n + 1) else 0) +
          p * q ^ 2 * (((q ^ 2) ^ (n / 2) - 1) / (q ^ 2 - 1)) := by
    intro n
    rw [futurityGameMeasure_real_futurityAwardEvent]
    congr 1
    · split_ifs
      · simp [armFailProb_def, p, q, Nat.card_Icc]
      · rfl
    · simp only [armFailProb_def]
      rw [show Finset.Icc 1 (n / 2) = Finset.Icc (0 + 1) (0 + n / 2) by simp, sum_Icc_succ_add]
      have hterm : ∑ u ∈ Finset.range (n / 2),
          armWinProb pA pB a *
            ∏ _i ∈ Finset.Icc (n - 2 * (0 + 1 + u) + 1) n, (1 - armWinProb pA pB a) =
          ∑ u ∈ Finset.range (n / 2), p * q ^ 2 * (q ^ 2) ^ u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu_lt := Finset.mem_range.mp hu
        have hcard : (Finset.Icc (n - 2 * (0 + 1 + u) + 1) n).card = 2 * (u + 1) := by
          rw [Nat.card_Icc]; omega
        dsimp [p, q]
        rw [Finset.prod_const, hcard, pow_mul, pow_succ]; ring
      rw [hterm, ← Finset.mul_sum, geom_sum_eq hq2_lt.ne]
  simp_rw [hform]
  have hodd_zero : Tendsto (fun n : ℕ ↦ if Odd n then q ^ (n + 1) else 0) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs; exacts [le_rfl, by positivity])
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1)
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hpow_zero : Tendsto (fun n : ℕ ↦ (q ^ 2) ^ (n / 2)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq2_nn hq2_lt).comp hdiv_atTop
  have hmain : Tendsto (fun n : ℕ ↦ p * q ^ 2 * (((q ^ 2) ^ (n / 2) - 1) / (q ^ 2 - 1)))
      atTop (nhds (p * q ^ 2 * ((0 - 1) / (q ^ 2 - 1)))) :=
    Tendsto.const_mul _ ((hpow_zero.sub tendsto_const_nhds).div_const _)
  have htarget : 0 + p * q ^ 2 * ((0 - 1) / (q ^ 2 - 1)) = singleArmFuturityProb p := by
    rw [singleArmFuturityProb_def]
    have h1 : 1 - q ^ 2 ≠ 0 := by linarith
    have h2 : q ^ 2 - 1 ≠ 0 := by linarith
    field_simp [q]; ring
  rw [← htarget]
  exact hodd_zero.add hmain

/-- Under constant play of `armA` with winning probability $p_A \in (0, 1)$, the Cesàro average of
the Futurity refund probabilities converges to `singleArmFuturityProb pA`. -/
theorem tendsto_singleArmA_futurityProb {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA < 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            (futurityGameMeasure (fun _ ↦ Arm.armA) pA pB ⟨hpA0.le, hpA1.le⟩ hpB).real
              (futurityAwardEvent n))
      Filter.atTop (nhds (singleArmFuturityProb pA)) := by
  simpa using (tendsto_constArm_futurityAwardEvent Arm.armA ⟨hpA0.le, hpA1.le⟩ hpB
    (by simpa using hpA0) (by simpa using hpA1)).cesaro

private lemma integral_coupCasinoProfit (D : ℕ → Arm) (uA uB : ℝ) {pA pB : ℝ}
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∫ ω, coupCasinoProfit D uA uB n ω ∂futurityGameMeasure D pA pB hpA hpB =
      1 - armWinProb pA pB (D n) * armReward uA uB (D n) -
        2 * (futurityGameMeasure D pA pB hpA hpB).real (futurityAwardEvent n) := by
  let μ := futurityGameMeasure D pA pB hpA hpB
  let winSet : Set (ℕ → Bool) := (({n} : Finset ℕ) : Set ℕ).pi fun _ ↦ {true}
  have hmeas_win : MeasurableSet winSet :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
  have hmeas_fut : MeasurableSet (futurityAwardEvent n) := measurableSet_futurityAwardEvent n
  have hwin_ind : (fun ω : ℕ → Bool ↦ if ω n then armReward uA uB (D n) else 0) =
      winSet.indicator (fun _ ↦ armReward uA uB (D n)) := by
    ext ω; cases hω : ω n <;> simp [winSet, hω]
  have hint_one : Integrable (fun _ : ℕ → Bool ↦ (1 : ℝ)) μ := integrable_const 1
  have hint_win : Integrable (winSet.indicator fun _ ↦ armReward uA uB (D n)) μ :=
    (integrable_const _).indicator hmeas_win
  have hint_fut : Integrable ((futurityAwardEvent n).indicator fun _ ↦ (2 : ℝ)) μ :=
    (integrable_const _).indicator hmeas_fut
  have hint_wf : Integrable (fun ω ↦ winSet.indicator (fun _ ↦ armReward uA uB (D n)) ω +
      (futurityAwardEvent n).indicator (fun _ ↦ (2 : ℝ)) ω) μ := hint_win.add hint_fut
  have heq : (fun ω ↦ coupCasinoProfit D uA uB n ω) =
      fun ω ↦ (1 : ℝ) -
        (winSet.indicator (fun _ ↦ armReward uA uB (D n)) ω +
          (futurityAwardEvent n).indicator (fun _ ↦ (2 : ℝ)) ω) := by
    ext ω; rw [coupCasinoProfit_def, coupPlayerPayout_def, ← hwin_ind]
  change ∫ ω, coupCasinoProfit D uA uB n ω ∂μ = _
  rw [heq, integral_sub hint_one hint_wf, integral_add hint_win hint_fut,
    integral_const, integral_indicator hmeas_win, setIntegral_const,
    integral_indicator hmeas_fut, setIntegral_const]
  have hwin_prob : μ.real winSet = armWinProb pA pB (D n) := by
    rw [futurityGameMeasure_real_pi, Finset.prod_singleton, coupBernoulliMeasure_real_true]
  simp only [probReal_univ, smul_eq_mul, one_mul, hwin_prob]; ring

/-- Under constant play of `armA` with fair win payouts and $p_A \in (0, 1)$, the casino's
asymptotic Cesàro expected profit per coup is `0`. -/
theorem tendsto_singleArmA_casinoProfit_zero {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA < 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, coupCasinoProfit (fun _ ↦ Arm.armA) (fairWinReward pA) (fairWinReward pB) n ω
              ∂futurityGameMeasure (fun _ ↦ Arm.armA) pA pB ⟨hpA0.le, hpA1.le⟩ hpB)
      Filter.atTop (nhds 0) := by
  let hpA : pA ∈ Set.Icc (0 : ℝ) 1 := ⟨hpA0.le, hpA1.le⟩
  change Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
    ∫ ω, coupCasinoProfit (fun _ ↦ Arm.armA) (fairWinReward pA) (fairWinReward pB) n ω
      ∂futurityGameMeasure (fun _ ↦ Arm.armA) pA pB hpA hpB) _ _
  refine Tendsto.cesaro ?_
  have hfun : (fun n : ℕ ↦
      ∫ ω, coupCasinoProfit (fun _ ↦ Arm.armA) (fairWinReward pA) (fairWinReward pB) n ω
        ∂futurityGameMeasure (fun _ ↦ Arm.armA) pA pB hpA hpB) =
      fun n ↦ 2 * singleArmFuturityProb pA -
        2 * (futurityGameMeasure (fun _ ↦ Arm.armA) pA pB hpA hpB).real
          (futurityAwardEvent n) := by
    ext n; rw [integral_coupCasinoProfit]; simp [one_sub_mul_fairWinReward hpA0 hpA1]
  rw [hfun, show (0 : ℝ) = 2 * singleArmFuturityProb pA - 2 * singleArmFuturityProb pA by ring]
  refine tendsto_const_nhds.sub (Tendsto.const_mul 2 ?_)
  simpa using tendsto_constArm_futurityAwardEvent Arm.armA hpA hpB
    (by simpa using hpA0) (by simpa using hpA1)

/-- Under constant play of `armB` with fair win payouts and $p_B \in (0, 1)$, the casino's
asymptotic Cesàro expected profit per coup is `0`. -/
theorem tendsto_singleArmB_casinoProfit_zero {pA pB : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, coupCasinoProfit (fun _ ↦ Arm.armB) (fairWinReward pA) (fairWinReward pB) n ω
              ∂futurityGameMeasure (fun _ ↦ Arm.armB) pA pB hpA ⟨hpB0.le, hpB1.le⟩)
      Filter.atTop (nhds 0) := by
  let hpB : pB ∈ Set.Icc (0 : ℝ) 1 := ⟨hpB0.le, hpB1.le⟩
  change Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
    ∫ ω, coupCasinoProfit (fun _ ↦ Arm.armB) (fairWinReward pA) (fairWinReward pB) n ω
      ∂futurityGameMeasure (fun _ ↦ Arm.armB) pA pB hpA hpB) _ _
  refine Tendsto.cesaro ?_
  have hfun : (fun n : ℕ ↦
      ∫ ω, coupCasinoProfit (fun _ ↦ Arm.armB) (fairWinReward pA) (fairWinReward pB) n ω
        ∂futurityGameMeasure (fun _ ↦ Arm.armB) pA pB hpA hpB) =
      fun n ↦ 2 * singleArmFuturityProb pB -
        2 * (futurityGameMeasure (fun _ ↦ Arm.armB) pA pB hpA hpB).real
          (futurityAwardEvent n) := by
    ext n; rw [integral_coupCasinoProfit]; simp [one_sub_mul_fairWinReward hpB0 hpB1]
  rw [hfun, show (0 : ℝ) = 2 * singleArmFuturityProb pB - 2 * singleArmFuturityProb pB by ring]
  refine tendsto_const_nhds.sub (Tendsto.const_mul 2 ?_)
  simpa using tendsto_constArm_futurityAwardEvent Arm.armB hpA hpB
    (by simpa using hpB0) (by simpa using hpB1)

/-! ### Periodic strategy Cesàro limits -/

private lemma count_armA_add_count_armB (W : List Arm) :
    W.count Arm.armA + W.count Arm.armB = W.length := by
  induction W with
  | nil => simp
  | cons a tl ih => cases a <;> simp <;> omega

private lemma periodic_add_mul {α : Type*} {f : ℕ → α} {L : ℕ} (hf : ∀ n, f (n + L) = f n)
    (n t : ℕ) : f (n + t * L) = f n := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, ← Nat.add_assoc, hf, ih]

private lemma sum_range_periodic_shift {f : ℕ → ℝ} {L : ℕ} (hf : ∀ n, f (n + L) = f n)
    (a : ℕ) : ∑ u ∈ Finset.range L, f (a + u) = ∑ u ∈ Finset.range L, f u := by
  induction a with
  | zero => simp
  | succ a ih =>
    have heq : ∑ x ∈ Finset.range L, f (a + x) + f (a + L) =
        ∑ x ∈ Finset.range L, f (a + 1 + x) + f a := by
      calc ∑ x ∈ Finset.range L, f (a + x) + f (a + L)
          = ∑ x ∈ Finset.range (L + 1), f (a + x) :=
            (Finset.sum_range_succ (fun u ↦ f (a + u)) L).symm
        _ = ∑ x ∈ Finset.range L, f (a + (x + 1)) + f (a + 0) :=
            Finset.sum_range_succ' (fun u ↦ f (a + u)) L
        _ = ∑ x ∈ Finset.range L, f (a + 1 + x) + f a := by
            congr 1
            exact Finset.sum_congr rfl fun u _ ↦ by ring_nf
    linarith [hf a, ih]

private lemma prod_range_periodic_shift {f : ℕ → ℝ} {L : ℕ} (hf : ∀ n, f (n + L) = f n)
    (a : ℕ) : ∏ u ∈ Finset.range L, f (a + u) = ∏ u ∈ Finset.range L, f u := by
  induction a with
  | zero => simp
  | succ a ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hLpos.ne'
      have h1 : ∏ u ∈ Finset.range (m + 1), f (a + 1 + u) =
          (∏ u ∈ Finset.range m, f (a + 1 + u)) * f (a + (m + 1)) := by
        rw [Finset.prod_range_succ]; ring_nf
      have h2 := Finset.prod_range_succ' (fun u ↦ f (a + u)) m
      have hrew : ∏ u ∈ Finset.range m, f (a + (u + 1)) =
          ∏ u ∈ Finset.range m, f (a + 1 + u) :=
        Finset.prod_congr rfl fun u _ ↦ by ring_nf
      rw [h1, hf a, ← ih, h2, hrew]; rfl

private lemma prod_range_mul_periodic {f : ℕ → ℝ} {L : ℕ} (hf : ∀ n, f (n + L) = f n)
    (a m : ℕ) : ∏ u ∈ Finset.range (m * L), f (a + u) = (∏ u ∈ Finset.range L, f u) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    have hrew : (∏ x ∈ Finset.range L, f (a + (m * L + x))) =
        ∏ x ∈ Finset.range L, f ((a + m * L) + x) :=
      Finset.prod_congr rfl fun x _ ↦ by ring_nf
    rw [hrew, prod_range_periodic_shift hf]

private lemma sum_range_periodicArm (W : List Arm) (g : Arm → ℝ) :
    ∑ u ∈ Finset.range W.length, g (periodicArm W u) =
      (W.count Arm.armA : ℝ) * g Arm.armA + (W.count Arm.armB : ℝ) * g Arm.armB := by
  have hget : ∑ u ∈ Finset.range W.length, g (periodicArm W u) =
      ∑ u ∈ Finset.range W.length, g (W.getD u Arm.armA) :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [periodicArm_def, Nat.mod_eq_of_lt (Finset.mem_range.mp hu)]
  rw [hget]; clear hget
  induction W with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    cases a <;> simp <;> ring

private lemma prod_range_periodicArm (W : List Arm) (g : Arm → ℝ) :
    ∏ u ∈ Finset.range W.length, g (periodicArm W u) =
      g Arm.armA ^ W.count Arm.armA * g Arm.armB ^ W.count Arm.armB := by
  have hget : ∏ u ∈ Finset.range W.length, g (periodicArm W u) =
      ∏ u ∈ Finset.range W.length, g (W.getD u Arm.armA) :=
    Finset.prod_congr rfl fun u hu ↦ by
      rw [periodicArm_def, Nat.mod_eq_of_lt (Finset.mem_range.mp hu)]
  rw [hget]; clear hget
  induction W with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    cases a <;> simp [pow_succ] <;> ring

private lemma tendsto_cesaro_periodic {f : ℕ → ℝ} {L : ℕ} (hL : 0 < L)
    (hf : ∀ n, f (n + L) = f n) :
    Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, f n)
      atTop (nhds ((L : ℝ)⁻¹ * ∑ j ∈ Finset.range L, f j)) := by
  let S := ∑ j ∈ Finset.range L, f j
  let B := ∑ j ∈ Finset.range L, |f j|
  have hmul : ∀ q : ℕ, ∑ n ∈ Finset.range (q * L), f n = (q : ℝ) * S := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hper : ∑ x ∈ Finset.range L, f (q * L + x) = S :=
        Finset.sum_congr rfl fun x _ ↦ by rw [Nat.add_comm]; exact periodic_add_mul hf x q
      rw [hper]; push_cast; ring
  have hS_le : |S| ≤ B := Finset.abs_sum_le_sum_abs _ _
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hM))
  have hdecomp : M = (M / L) * L + M % L := by have := Nat.div_add_mod M L; nlinarith
  have hsum_M : ∑ n ∈ Finset.range M, f n =
      ((M / L : ℕ) : ℝ) * S + ∑ j ∈ Finset.range (M % L), f j := by
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_range_add, hmul]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm]; exact periodic_add_mul hf j (M / L)
  let R := ∑ j ∈ Finset.range (M % L), f j
  have hR_le : |R| ≤ B := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.mod_lt M hL).le)
      fun _ _ _ ↦ abs_nonneg _)
  have hM_cast : (M : ℝ) = ((M / L : ℕ) : ℝ) * (L : ℝ) + ((M % L : ℕ) : ℝ) := by
    exact_mod_cast hdecomp
  have hdiff : (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, f n - (L : ℝ)⁻¹ * S =
      (M : ℝ)⁻¹ * (R - ((M % L : ℕ) : ℝ) * ((L : ℝ)⁻¹ * S)) := by
    rw [hsum_M]; have := hM_pos.ne'; have := hL_pos.ne'
    field_simp; linear_combination -S * hM_cast
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
  have hmod_le : ((M % L : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.mod_lt M hL).le
  have hnum_le : |R - ((M % L : ℕ) : ℝ) * ((L : ℝ)⁻¹ * S)| ≤ 2 * B := by
    calc |R - ((M % L : ℕ) : ℝ) * ((L : ℝ)⁻¹ * S)|
        ≤ |R| + |((M % L : ℕ) : ℝ) * ((L : ℝ)⁻¹ * S)| := abs_sub _ _
      _ = |R| + ((M % L : ℕ) : ℝ) * ((L : ℝ)⁻¹ * |S|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (M % L) : (0 : ℝ) ≤ ↑(M % L)),
            abs_of_pos (inv_pos.mpr hL_pos)]
      _ ≤ B + (L : ℝ) * ((L : ℝ)⁻¹ * B) := by gcongr
      _ = 2 * B := by have := hL_pos.ne'; field_simp; ring
  have hM_gt : 2 * B / ε < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_trans (le_max_left _ _) hM)
  have hbound : (M : ℝ)⁻¹ * (2 * B) < ε := by
    rw [div_lt_iff₀ hε] at hM_gt; rw [inv_mul_lt_iff₀ hM_pos]; linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hM_pos.le)) hbound

private lemma tendsto_cesaro_eventually_periodic {f : ℕ → ℝ} {L N : ℕ} (hL : 0 < L)
    (hf : ∀ n ≥ N * L, f (n + L) = f n) :
    Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, f n)
      atTop (nhds ((L : ℝ)⁻¹ * ∑ j ∈ Finset.range L, f (N * L + j))) := by
  let g : ℕ → ℝ := fun n ↦ f (N * L + n % L)
  have hg_per : ∀ n, g (n + L) = g n := fun n ↦ by simp [g, Nat.add_mod_right]
  have hfg : ∀ n ≥ N * L, f n = g n := by
    intro n hn
    let q := (n - N * L) / L
    have hmod : (n - N * L) % L = n % L := by
      conv_rhs => rw [show n = (n - N * L) + N * L by omega, Nat.add_mul_mod_self_right]
    have hdecomp : n = (N * L + n % L) + q * L := by
      have hdiv : L * q + (n - N * L) % L = n - N * L := Nat.div_add_mod (n - N * L) L
      rw [hmod, Nat.mul_comm] at hdiv; omega
    have hiter : ∀ t : ℕ, f ((N * L + n % L) + t * L) = f (N * L + n % L) := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, ← Nat.add_assoc, hf _ (by omega), ih]
    conv_lhs => rw [hdecomp]
    exact hiter q
  have hg_lim : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, g n)
      atTop (nhds ((L : ℝ)⁻¹ * ∑ j ∈ Finset.range L, f (N * L + j))) := by
    have hsum : ∑ j ∈ Finset.range L, g j = ∑ j ∈ Finset.range L, f (N * L + j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [g, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
    rw [← hsum]; exact tendsto_cesaro_periodic hL hg_per
  have hdiff_zero : Tendsto (fun n : ℕ ↦ f n - g n) atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (N * L)] with n hn
    exact (sub_eq_zero.mpr (hfg n hn)).symm
  have hadd := hg_lim.add hdiff_zero.cesaro
  rw [add_zero] at hadd
  refine hadd.congr fun M ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma tendsto_cesaro_of_approx {a : ℕ → ℝ} {l : ℝ}
    (h : ∀ δ > 0, ∃ (b : ℕ → ℝ) (l' : ℝ) (T : ℕ),
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, b n) atTop (nhds l') ∧
        |l' - l| < δ ∧ ∀ n ≥ T, |a n - b n| ≤ δ) :
    Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, a n) atTop (nhds l) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨b, l', T, hb_lim, hl', htail⟩ := h (ε / 4) (by linarith)
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hb_lim) (ε / 4) (by linarith)
  let C := ∑ n ∈ Finset.range T, |a n - b n|
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (C / (ε / 4))
  refine ⟨max (max M₁ M₂) (max T 1), fun M hM ↦ ?_⟩
  have hM_M1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
  have hM_M2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
  have hM_T : T ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
  have hM_pos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)))
  have hC_lt : (M : ℝ)⁻¹ * C < ε / 4 := by
    have hgt : C / (ε / 4) < (M : ℝ) := lt_of_lt_of_le hM₂ (by exact_mod_cast hM_M2)
    rw [div_lt_iff₀ (by linarith)] at hgt; rw [inv_mul_lt_iff₀ hM_pos]; linarith
  have hab_diff : |(M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, a n -
      (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, b n| < ε / 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
    have hsum_le : |∑ n ∈ Finset.range M, (a n - b n)| ≤ C + (M : ℝ) * (ε / 4) := by
      calc |∑ n ∈ Finset.range M, (a n - b n)|
          ≤ ∑ n ∈ Finset.range M, |a n - b n| := Finset.abs_sum_le_sum_abs _ _
        _ = C + ∑ n ∈ Finset.Ico T M, |a n - b n| := (Finset.sum_range_add_sum_Ico _ hM_T).symm
        _ ≤ C + ∑ _n ∈ Finset.Ico T M, (ε / 4) := by
            gcongr with n hn; exact htail n (Finset.mem_Ico.mp hn).1
        _ = C + ((M - T : ℕ) : ℝ) * (ε / 4) := by simp
        _ ≤ C + (M : ℝ) * (ε / 4) := by
            have : ((M - T : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M T
            nlinarith
    calc (M : ℝ)⁻¹ * |∑ n ∈ Finset.range M, (a n - b n)|
        ≤ (M : ℝ)⁻¹ * (C + (M : ℝ) * (ε / 4)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hM_pos.le)
      _ = (M : ℝ)⁻¹ * C + ε / 4 := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
      _ < ε / 2 := by linarith
  have hb_dist : |(M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, b n - l'| < ε / 4 := by
    simpa [Real.dist_eq] using hM₁ M hM_M1
  rw [Real.dist_eq]
  have htri1 := abs_sub_le ((M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, a n)
    ((M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, b n) l
  have htri2 := abs_sub_le ((M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, b n) l' l
  linarith

private def periodicTruncatedProb (W : List Arm) (pA pB : ℝ) (N n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (N * W.length),
    armWinProb pA pB (periodicArm W (n - 2 * k)) *
      ∏ i ∈ Finset.Icc (n - 2 * k + 1) n, armFailProb pA pB (periodicArm W i)

private lemma periodicTruncatedProb_periodic (W : List Arm) (pA pB : ℝ) (N : ℕ)
    {n : ℕ} (hn : 2 * N * W.length ≤ n) :
    periodicTruncatedProb W pA pB N (n + W.length) = periodicTruncatedProb W pA pB N n := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h2k : 2 * k ≤ n := by simp only [Finset.mem_Icc] at hk; nlinarith
  rw [show n + W.length - 2 * k = (n - 2 * k) + W.length by omega, periodicArm_add_length]
  congr 1
  have h1 : Finset.Icc ((n - 2 * k) + W.length + 1) (n + W.length) =
      Finset.Icc (((n - 2 * k) + W.length) + 1) (((n - 2 * k) + W.length) + 2 * k) := by
    congr 1; omega
  have h2 : Finset.Icc (n - 2 * k + 1) n =
      Finset.Icc ((n - 2 * k) + 1) ((n - 2 * k) + 2 * k) := by congr 1; omega
  rw [h1, h2, prod_Icc_succ_add, prod_Icc_succ_add]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [show (n - 2 * k) + W.length + 1 + u = ((n - 2 * k) + 1 + u) + W.length by ring,
    periodicArm_add_length]

private lemma sum_period_periodicTruncatedProb (W : List Arm) (pA pB : ℝ) (N : ℕ) :
    ∑ u ∈ Finset.range W.length, periodicTruncatedProb W pA pB N (2 * N * W.length + u) =
      (∑ k ∈ Finset.Icc 1 W.length,
        ∑ j ∈ Finset.Icc 1 W.length,
          stepWinProb W pA pB j *
            ∏ i ∈ Finset.Icc (j + 1) (j + 2 * k), stepFailProb W pA pB i) *
        ∑ t ∈ Finset.range N,
          (((1 - pA) ^ W.count Arm.armA * (1 - pB) ^ W.count Arm.armB) ^ 2) ^ t := by
  let L := W.length
  let qf : ℕ → ℝ := fun m ↦ armFailProb pA pB (periodicArm W m)
  let hkFun : ℕ → ℕ → ℝ := fun k m ↦
    armWinProb pA pB (periodicArm W m) * ∏ i ∈ Finset.Icc (m + 1) (m + 2 * k), qf i
  have hqf_per : ∀ m, qf (m + L) = qf m := fun m ↦ by simp [qf, L]
  have hterm_per : ∀ k m, hkFun k (m + L) = hkFun k m := by
    intro k m; dsimp [hkFun]
    rw [periodicArm_add_length, prod_Icc_succ_add, prod_Icc_succ_add]; congr 1
    exact Finset.prod_congr rfl fun u _ ↦ by
      rw [show m + L + 1 + u = (m + 1 + u) + L by ring, hqf_per]
  have hstep_sum : ∀ k : ℕ, ∑ u ∈ Finset.range L, hkFun k u =
      ∑ j ∈ Finset.Icc 1 L, stepWinProb W pA pB j *
        ∏ i ∈ Finset.Icc (j + 1) (j + 2 * k), stepFailProb W pA pB i := by
    intro k
    rw [show Finset.Icc 1 L = Finset.Icc (0 + 1) (0 + L) by simp [L], sum_Icc_succ_add]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [hkFun]
    rw [show 0 + 1 + u = u + 1 by ring, stepWinProb_def, Nat.add_sub_cancel,
      prod_Icc_succ_add, prod_Icc_succ_add]
    congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    dsimp [qf]
    rw [show u + 1 + 1 + v = (u + 1 + v) + 1 by ring, stepFailProb_def, stepWinProb_def,
      Nat.add_sub_cancel, armFailProb_def]
  simp only [periodicTruncatedProb]; rw [Finset.sum_comm]
  have hinner : ∑ k ∈ Finset.Icc 1 (N * L),
      ∑ u ∈ Finset.range L,
        armWinProb pA pB (periodicArm W (2 * N * L + u - 2 * k)) *
          ∏ i ∈ Finset.Icc (2 * N * L + u - 2 * k + 1) (2 * N * L + u), qf i =
      ∑ k ∈ Finset.Icc 1 (N * L),
        ∑ j ∈ Finset.Icc 1 L, stepWinProb W pA pB j *
          ∏ i ∈ Finset.Icc (j + 1) (j + 2 * k), stepFailProb W pA pB i := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h2k : 2 * k ≤ 2 * N * L := by simp only [Finset.mem_Icc] at hk; nlinarith
    let a := 2 * N * L - 2 * k
    have hrew : (∑ u ∈ Finset.range L,
        armWinProb pA pB (periodicArm W (2 * N * L + u - 2 * k)) *
          ∏ i ∈ Finset.Icc (2 * N * L + u - 2 * k + 1) (2 * N * L + u), qf i) =
        ∑ u ∈ Finset.range L, hkFun k (a + u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [hkFun]
      rw [show 2 * N * L + u - 2 * k = a + u by omega,
        show 2 * N * L + u = a + u + 2 * k by omega]
    rw [hrew, sum_range_periodic_shift (hterm_per k) a, hstep_sum k]
  change (∑ k ∈ Finset.Icc 1 (N * L), _) = _
  rw [hinner]; clear hinner
  let P := (1 - pA) ^ W.count Arm.armA * (1 - pB) ^ W.count Arm.armB
  have hprod_period : ∏ u ∈ Finset.range L, qf u = P := by
    simpa [qf, L, P] using prod_range_periodicArm W (armFailProb pA pB)
  have htail_prod : ∀ a t : ℕ,
      ∏ i ∈ Finset.Icc (a + 1) (a + (2 * t) * L), stepFailProb W pA pB i = (P ^ 2) ^ t := by
    intro a t
    rw [prod_Icc_succ_add]
    have hrew : (∏ u ∈ Finset.range ((2 * t) * L), stepFailProb W pA pB (a + 1 + u)) =
        ∏ u ∈ Finset.range ((2 * t) * L), qf (a + u) :=
      Finset.prod_congr rfl fun u _ ↦ by
        rw [show a + 1 + u = (a + u) + 1 by ring, stepFailProb_def, stepWinProb_def,
          Nat.add_sub_cancel, ← armFailProb_def]
    rw [hrew, prod_range_mul_periodic hqf_per a (2 * t), hprod_period, pow_mul]
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 ((N + 1) * L) =
        Finset.Icc 1 (N * L) ∪ Finset.Icc (N * L + 1) (N * L + L) := by
      rw [Nat.succ_mul]; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (N * L)) (Finset.Icc (N * L + 1) (N * L + L)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [sum_Icc_succ_add, show Finset.Icc 1 W.length = Finset.Icc (0 + 1) (0 + L) by simp [L],
      sum_Icc_succ_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let k₀ := 0 + 1 + u
    have hk_eq : j + 2 * (N * L + 1 + u) = (j + 2 * k₀) + (2 * N) * L := by
      dsimp [k₀]; ring
    have hIcc_split : Finset.Icc (j + 1) (j + 2 * (N * L + 1 + u)) =
        Finset.Icc (j + 1) (j + 2 * k₀) ∪
          Finset.Icc (j + 2 * k₀ + 1) ((j + 2 * k₀) + (2 * N) * L) := by
      rw [hk_eq]; ext i; simp only [Finset.mem_Icc, Finset.mem_union]; dsimp [k₀]; omega
    have hIcc_disj : Disjoint (Finset.Icc (j + 1) (j + 2 * k₀))
        (Finset.Icc (j + 2 * k₀ + 1) ((j + 2 * k₀) + (2 * N) * L)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_Icc] at hi1 hi2; omega
    rw [hIcc_split, Finset.prod_union hIcc_disj, htail_prod (j + 2 * k₀) N, mul_assoc]

/-- Under any non-empty periodic strategy `W` and arm win probabilities $p_A, p_B \in (0, 1)$, the
Cesàro average of the per-coup Futurity refund probabilities converges to
`patternFuturityProb W pA pB`. -/
theorem tendsto_periodic_futurityProb {W : List Arm} (hW : W ≠ []) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            (futurityGameMeasure (periodicArm W) pA pB ⟨hpA0.le, hpA1.le⟩ ⟨hpB0.le, hpB1.le⟩).real
              (futurityAwardEvent n))
      Filter.atTop (nhds (patternFuturityProb W pA pB)) := by
  let hpA : pA ∈ Set.Icc (0 : ℝ) 1 := ⟨hpA0.le, hpA1.le⟩
  let hpB : pB ∈ Set.Icc (0 : ℝ) 1 := ⟨hpB0.le, hpB1.le⟩
  let L := W.length
  have hL : 0 < L := List.length_pos_of_ne_nil hW
  let r := W.count Arm.armA
  let s := W.count Arm.armB
  have hrs : r + s = L := count_armA_add_count_armB W
  let qMax := max (1 - pA) (1 - pB)
  have hqMax0 : 0 < qMax := lt_of_lt_of_le (sub_pos.mpr hpA1) (le_max_left _ _)
  have hqMax1 : qMax < 1 := max_lt (by linarith) (by linarith)
  have hqMax2_nn : 0 ≤ qMax ^ 2 := sq_nonneg qMax
  have hqMax2_lt : qMax ^ 2 < 1 := by nlinarith
  let P2 := ((1 - pA) ^ r * (1 - pB) ^ s) ^ 2
  have hP_lt : (1 - pA) ^ r * (1 - pB) ^ s < 1 := by
    have hrs_pos : 0 < r + s := hrs ▸ hL
    rcases (by omega : 0 < r ∨ 0 < s) with hr | hs
    · calc (1 - pA) ^ r * (1 - pB) ^ s ≤ (1 - pA) ^ r * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith))
              (pow_nonneg (by linarith) _)
        _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (by linarith) (by linarith) hr.ne'
    · calc (1 - pA) ^ r * (1 - pB) ^ s ≤ 1 * (1 - pB) ^ s :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith) (by linarith))
              (pow_nonneg (by linarith) _)
        _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (by linarith) (by linarith) hs.ne'
  have hP2_nn : 0 ≤ P2 := sq_nonneg _
  have hP2_lt : P2 < 1 := by
    have hP_nn : 0 ≤ (1 - pA) ^ r * (1 - pB) ^ s :=
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    dsimp [P2]; nlinarith
  let baseSum := ∑ k ∈ Finset.Icc 1 (r + s),
    ∑ j ∈ Finset.Icc 1 (r + s),
      stepWinProb W pA pB j * ∏ i ∈ Finset.Icc (j + 1) (j + 2 * k), stepFailProb W pA pB i
  let lN : ℕ → ℝ := fun N ↦
    (1 / ((r + s : ℕ) : ℝ)) * baseSum * ∑ t ∈ Finset.range N, P2 ^ t
  have hlN_lim : Tendsto lN atTop (nhds (patternFuturityProb W pA pB)) := by
    rw [patternFuturityProb_def]; dsimp only
    refine Tendsto.const_mul ((1 / ((r + s : ℕ) : ℝ)) * baseSum) ?_
    have hgeom : ∀ N : ℕ, ∑ t ∈ Finset.range N, P2 ^ t = (1 - P2 ^ N) / (1 - P2) := by
      intro N; rw [geom_sum_eq hP2_lt.ne]
      have : 1 - P2 ≠ 0 := by linarith
      have : P2 - 1 ≠ 0 := by linarith
      field_simp; ring
    simp_rw [hgeom]
    have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hP2_nn hP2_lt
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).div_const (1 - P2)
    rwa [sub_zero] at hlim
  have htail_lim : Tendsto
      (fun N : ℕ ↦ ((qMax ^ 2) ^ L) ^ N * (1 + 1 / (1 - qMax ^ 2))) atTop (nhds 0) := by
    have hqL_lt : (qMax ^ 2) ^ L < 1 := pow_lt_one₀ hqMax2_nn hqMax2_lt hL.ne'
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hqMax2_nn L) hqL_lt).mul_const
      (1 + 1 / (1 - qMax ^ 2))
    rwa [zero_mul] at h
  change Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
    (futurityGameMeasure (periodicArm W) pA pB hpA hpB).real (futurityAwardEvent n)) _ _
  refine tendsto_cesaro_of_approx fun δ hδ ↦ ?_
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlN_lim) δ hδ
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htail_lim) δ hδ
  let N := max (max N₁ N₂) 1
  refine ⟨periodicTruncatedProb W pA pB N, lN N, 2 * N * L, ?_, ?_, ?_⟩
  · have hces := tendsto_cesaro_eventually_periodic (N := 2 * N) hL
      (fun n hn ↦ periodicTruncatedProb_periodic W pA pB N hn)
    have hval : (L : ℝ)⁻¹ *
        ∑ j ∈ Finset.range L, periodicTruncatedProb W pA pB N (2 * N * L + j) = lN N := by
      have hsum := sum_period_periodicTruncatedProb W pA pB N
      dsimp [lN, baseSum, P2, L, r, s] at hsum ⊢
      rw [hsum, hrs, one_div]; ring
    rwa [hval] at hces
  · exact Real.dist_eq _ _ ▸ hN₁ N (le_trans (le_max_left _ _) (le_max_left _ _))
  · intro n hn
    have herr_lt : ((qMax ^ 2) ^ L) ^ N * (1 + 1 / (1 - qMax ^ 2)) < δ := by
      have hdist := hN₂ N (le_trans (le_max_right _ _) (le_max_left _ _))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (pow_nonneg (pow_nonneg hqMax2_nn _) _) (by positivity))] at hdist
    rw [futurityGameMeasure_real_futurityAwardEvent]
    have hNL : 2 * (N * L) ≤ n := by nlinarith
    have hsplit : Finset.Icc 1 (n / 2) =
        Finset.Icc 1 (N * L) ∪ Finset.Icc (N * L + 1) (N * L + (n / 2 - N * L)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (N * L))
        (Finset.Icc (N * L + 1) (N * L + (n / 2 - N * L))) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hfail_nn : ∀ a, 0 ≤ armFailProb pA pB a := fun a ↦ by
      cases a <;> simp [armFailProb_def] <;> linarith
    have hfail_le : ∀ a, armFailProb pA pB a ≤ qMax := fun a ↦ by cases a <;> simp [qMax]
    have hwin_nn : ∀ a, 0 ≤ armWinProb pA pB a := fun a ↦ by cases a <;> simp <;> linarith
    have hwin_le : ∀ a, armWinProb pA pB a ≤ 1 := fun a ↦ by cases a <;> simp <;> linarith
    have hodd_nn : 0 ≤
        (if Odd n then ∏ i ∈ Finset.Icc 0 n, armFailProb pA pB (periodicArm W i) else 0) := by
      split_ifs; exacts [Finset.prod_nonneg fun _ _ ↦ hfail_nn _, le_rfl]
    have hodd_le :
        (if Odd n then ∏ i ∈ Finset.Icc 0 n, armFailProb pA pB (periodicArm W i) else 0) ≤
          ((qMax ^ 2) ^ L) ^ N := by
      rw [show ((qMax ^ 2) ^ L) ^ N = qMax ^ (2 * N * L) by rw [← pow_mul, ← pow_mul]; ring_nf]
      split_ifs
      · calc ∏ i ∈ Finset.Icc 0 n, armFailProb pA pB (periodicArm W i)
            ≤ ∏ _i ∈ Finset.Icc 0 n, qMax := by
              gcongr with i _
              · exact fun _ _ ↦ hfail_nn _
              · exact hfail_le _
          _ = qMax ^ (n + 1) := by simp [Nat.card_Icc]
          _ ≤ qMax ^ (2 * N * L) := pow_le_pow_of_le_one hqMax0.le hqMax1.le (by omega)
      · exact pow_nonneg hqMax0.le _
    let remSum := ∑ k ∈ Finset.Icc (N * L + 1) (N * L + (n / 2 - N * L)),
      armWinProb pA pB (periodicArm W (n - 2 * k)) *
        ∏ i ∈ Finset.Icc (n - 2 * k + 1) n, armFailProb pA pB (periodicArm W i)
    have hrem_nn : 0 ≤ remSum := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hwin_nn _) (Finset.prod_nonneg fun _ _ ↦ hfail_nn _)
    have hrem_le : remSum ≤ ((qMax ^ 2) ^ L) ^ N * (1 / (1 - qMax ^ 2)) := by
      calc remSum
          ≤ ∑ k ∈ Finset.Icc (N * L + 1) (N * L + (n / 2 - N * L)), (qMax ^ 2) ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [Finset.mem_Icc] at hk
            have hcard : (Finset.Icc (n - 2 * k + 1) n).card = 2 * k := by
              rw [Nat.card_Icc]; omega
            have hprod_le : ∏ i ∈ Finset.Icc (n - 2 * k + 1) n,
                armFailProb pA pB (periodicArm W i) ≤
                ∏ _i ∈ Finset.Icc (n - 2 * k + 1) n, qMax := by
              gcongr with i _
              · exact fun _ _ ↦ hfail_nn _
              · exact hfail_le _
            calc armWinProb pA pB (periodicArm W (n - 2 * k)) *
                  ∏ i ∈ Finset.Icc (n - 2 * k + 1) n, armFailProb pA pB (periodicArm W i)
                ≤ 1 * ∏ _i ∈ Finset.Icc (n - 2 * k + 1) n, qMax :=
                  mul_le_mul (hwin_le _) hprod_le
                    (Finset.prod_nonneg fun _ _ ↦ hfail_nn _) zero_le_one
              _ = (qMax ^ 2) ^ k := by rw [one_mul, Finset.prod_const, hcard, pow_mul]
        _ = (qMax ^ 2) ^ (N * L + 1) * ∑ t ∈ Finset.range (n / 2 - N * L), (qMax ^ 2) ^ t := by
            rw [sum_Icc_succ_add, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ pow_add (qMax ^ 2) (N * L + 1) t
        _ ≤ ((qMax ^ 2) ^ L) ^ N * (1 / (1 - qMax ^ 2)) := by
            have h1 : (qMax ^ 2) ^ (N * L + 1) ≤ ((qMax ^ 2) ^ L) ^ N := by
              rw [show ((qMax ^ 2) ^ L) ^ N = (qMax ^ 2) ^ (N * L) by rw [← pow_mul, mul_comm]]
              exact pow_le_pow_of_le_one hqMax2_nn hqMax2_lt.le (Nat.le_succ _)
            have h2 : ∑ t ∈ Finset.range (n / 2 - N * L), (qMax ^ 2) ^ t ≤
                1 / (1 - qMax ^ 2) := by
              rw [geom_sum_eq hqMax2_lt.ne]
              have hden : 0 < 1 - qMax ^ 2 := sub_pos.mpr hqMax2_lt
              rw [show (qMax ^ 2) ^ (n / 2 - N * L) - 1 =
                  -(1 - (qMax ^ 2) ^ (n / 2 - N * L)) by ring,
                show qMax ^ 2 - 1 = -(1 - qMax ^ 2) by ring,
                neg_div_neg_eq, div_le_div_iff_of_pos_right hden]
              linarith [pow_nonneg hqMax2_nn (n / 2 - N * L)]
            exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hqMax2_nn _)
              (pow_nonneg (pow_nonneg hqMax2_nn _) _)
    change |((if Odd n then ∏ i ∈ Finset.Icc 0 n, armFailProb pA pB (periodicArm W i) else 0) +
        (periodicTruncatedProb W pA pB N n + remSum)) - periodicTruncatedProb W pA pB N n| ≤ δ
    rw [show ((if Odd n then ∏ i ∈ Finset.Icc 0 n, armFailProb pA pB (periodicArm W i) else 0) +
          (periodicTruncatedProb W pA pB N n + remSum)) - periodicTruncatedProb W pA pB N n =
        (if Odd n then ∏ i ∈ Finset.Icc 0 n, armFailProb pA pB (periodicArm W i) else 0) + remSum
        by ring, abs_of_nonneg (add_nonneg hodd_nn hrem_nn)]
    linarith

/-- Under any non-empty periodic strategy `W`, fair single-arm win payouts, and arm win
probabilities $p_A, p_B \in (0, 1)$, the Cesàro average of the casino's expected profit per coup
converges to `patternCasinoProfit W pA pB`. -/
theorem tendsto_periodic_casinoProfit {W : List Arm} (hW : W ≠ []) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, coupCasinoProfit (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω
              ∂futurityGameMeasure (periodicArm W) pA pB ⟨hpA0.le, hpA1.le⟩ ⟨hpB0.le, hpB1.le⟩)
      Filter.atTop (nhds (patternCasinoProfit W pA pB)) := by
  let hpA : pA ∈ Set.Icc (0 : ℝ) 1 := ⟨hpA0.le, hpA1.le⟩
  let hpB : pB ∈ Set.Icc (0 : ℝ) 1 := ⟨hpB0.le, hpB1.le⟩
  let L := W.length
  have hL : 0 < L := List.length_pos_of_ne_nil hW
  let g : Arm → ℝ := fun a ↦ singleArmFuturityProb (armWinProb pA pB a)
  have hstep : ∀ n : ℕ,
      ∫ ω, coupCasinoProfit (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω
          ∂futurityGameMeasure (periodicArm W) pA pB hpA hpB =
        2 * g (periodicArm W n) -
          2 * (futurityGameMeasure (periodicArm W) pA pB hpA hpB).real (futurityAwardEvent n) := by
    intro n; rw [integral_coupCasinoProfit]
    cases periodicArm W n <;>
      simp [g, one_sub_mul_fairWinReward hpA0 hpA1, one_sub_mul_fairWinReward hpB0 hpB1]
  have hper_lim : Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, g (periodicArm W n))
      atTop (nhds ((L : ℝ)⁻¹ *
        ((W.count Arm.armA : ℝ) * singleArmFuturityProb pA +
          (W.count Arm.armB : ℝ) * singleArmFuturityProb pB))) := by
    have h := tendsto_cesaro_periodic hL (f := fun n ↦ g (periodicArm W n)) (fun n ↦ by simp [L])
    have hsum : ∑ j ∈ Finset.range L, g (periodicArm W j) =
        (W.count Arm.armA : ℝ) * singleArmFuturityProb pA +
          (W.count Arm.armB : ℝ) * singleArmFuturityProb pB := by
      simpa [L, g] using sum_range_periodicArm W g
    rwa [hsum] at h
  have hcomb := (hper_lim.const_mul 2).sub
    ((tendsto_periodic_futurityProb hW hpA0 hpA1 hpB0 hpB1).const_mul 2)
  have htarget : 2 * ((L : ℝ)⁻¹ *
      ((W.count Arm.armA : ℝ) * singleArmFuturityProb pA +
        (W.count Arm.armB : ℝ) * singleArmFuturityProb pB)) -
      2 * patternFuturityProb W pA pB = patternCasinoProfit W pA pB := by
    rw [patternCasinoProfit_def]; dsimp only
    have hrs : ((W.count Arm.armA + W.count Arm.armB : ℕ) : ℝ) = (L : ℝ) := by
      exact_mod_cast count_armA_add_count_armB W
    rw [hrs]; have := Nat.cast_ne_zero (R := ℝ).mpr hL.ne'; field_simp
  rw [htarget] at hcomb
  change Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
    ∫ ω, coupCasinoProfit (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω
      ∂futurityGameMeasure (periodicArm W) pA pB hpA hpB) _ _
  refine hcomb.congr fun M ↦ ?_
  simp_rw [hstep]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-! ### Random strategy Cesàro limit -/

private lemma randomCoupMeasure_real_armA_true {pGamma pA pB : ℝ}
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) :
    (randomCoupMeasure pGamma pA pB hpG hpA hpB).real {(Arm.armA, true)} = pGamma * pA := by
  rw [Measure.real, randomCoupMeasure_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (fun x : Bool × Bool × Bool ↦
      if x.1 then (Arm.armA, x.2.1) else (Arm.armB, x.2.2)) ⁻¹' {(Arm.armA, true)} =
      ({true} : Set Bool) ×ˢ (({true} : Set Bool) ×ˢ Set.univ) := by
    ext ⟨bG, bA, bB⟩; cases bG <;> cases bA <;> simp
  rw [hpre, Measure.prod_prod, Measure.prod_prod]
  simp only [ENNReal.toReal_mul, measure_univ, mul_one]
  rw [← Measure.real, ← Measure.real, coupBernoulliMeasure_real_true,
    coupBernoulliMeasure_real_true]

private lemma randomCoupMeasure_real_armB_true {pGamma pA pB : ℝ}
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) :
    (randomCoupMeasure pGamma pA pB hpG hpA hpB).real {(Arm.armB, true)} =
      (1 - pGamma) * pB := by
  rw [Measure.real, randomCoupMeasure_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (fun x : Bool × Bool × Bool ↦
      if x.1 then (Arm.armA, x.2.1) else (Arm.armB, x.2.2)) ⁻¹' {(Arm.armB, true)} =
      ({false} : Set Bool) ×ˢ (Set.univ ×ˢ ({true} : Set Bool)) := by
    ext ⟨bG, bA, bB⟩; cases bG <;> cases bB <;> simp
  rw [hpre, Measure.prod_prod, Measure.prod_prod]
  simp only [ENNReal.toReal_mul, measure_univ, one_mul]
  rw [← Measure.real, ← Measure.real, coupBernoulliMeasure_real_false,
    coupBernoulliMeasure_real_true]

private lemma randomCoupMeasure_map_snd {pGamma pA pB : ℝ}
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    (hpBar : pGamma * pA + (1 - pGamma) * pB ∈ Set.Icc (0 : ℝ) 1) :
    (randomCoupMeasure pGamma pA pB hpG hpA hpB).map Prod.snd =
      coupBernoulliMeasure (pGamma * pA + (1 - pGamma) * pB) hpBar := by
  let κ := randomCoupMeasure pGamma pA pB hpG hpA hpB
  let μBar := coupBernoulliMeasure (pGamma * pA + (1 - pGamma) * pB) hpBar
  have hprob : IsProbabilityMeasure (κ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have htrue : (κ.map Prod.snd).real {true} = μBar.real {true} := by
    rw [map_measureReal_apply measurable_snd MeasurableSet.of_discrete]
    have hpre : (Prod.snd : Arm × Bool → Bool) ⁻¹' {true} =
        {(Arm.armA, true)} ∪ {(Arm.armB, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [hpre, measureReal_union (by simp) MeasurableSet.of_discrete
        (measure_ne_top _ _) (measure_ne_top _ _),
      randomCoupMeasure_real_armA_true, randomCoupMeasure_real_armB_true,
      coupBernoulliMeasure_real_true]
  have hfalse : (κ.map Prod.snd).real {false} = μBar.real {false} := by
    have h1 : (κ.map Prod.snd).real {true} + (κ.map Prod.snd).real {false} = 1 := by
      rw [← measureReal_union (by simp) MeasurableSet.of_discrete
          (measure_ne_top _ _) (measure_ne_top _ _),
        show ({true} : Set Bool) ∪ {false} = Set.univ by ext b; cases b <;> simp, probReal_univ]
    have h2 : μBar.real {true} + μBar.real {false} = 1 := by
      rw [coupBernoulliMeasure_real_true, coupBernoulliMeasure_real_false]; ring
    linarith
  ext s _
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ s) (measure_ne_top _ s)]
  change (κ.map Prod.snd).real s = μBar.real s
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · rw [show s = Set.univ by ext b; cases b <;> simp [ht, hf], probReal_univ, probReal_univ]
  · rw [show s = {true} by ext b; cases b <;> simp [ht, hf], htrue]
  · rw [show s = {false} by ext b; cases b <;> simp [ht, hf], hfalse]
  · simp [show s = ∅ by ext b; cases b <;> simp [ht, hf]]

private lemma randomStrategyMeasure_map_snd {pGamma pA pB : ℝ}
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    (hpBar : pGamma * pA + (1 - pGamma) * pB ∈ Set.Icc (0 : ℝ) 1) :
    (randomStrategyMeasure pGamma pA pB hpG hpA hpB).map (fun ω k ↦ (ω k).2) =
      futurityGameMeasure (fun _ ↦ Arm.armA) (pGamma * pA + (1 - pGamma) * pB) pB hpBar hpB := by
  rw [randomStrategyMeasure_def, futurityGameMeasure_def,
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_snd)]
  congr 1; ext n; simp [randomCoupMeasure_map_snd hpG hpA hpB hpBar]

private lemma integral_randomCoupCasinoProfit (uA uB : ℝ) {pGamma pA pB : ℝ}
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1)
    (hpBar : pGamma * pA + (1 - pGamma) * pB ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∫ ω, randomCoupCasinoProfit uA uB n ω ∂randomStrategyMeasure pGamma pA pB hpG hpA hpB =
      1 - (pGamma * pA * uA + (1 - pGamma) * pB * uB) -
        2 * (futurityGameMeasure (fun _ ↦ Arm.armA)
          (pGamma * pA + (1 - pGamma) * pB) pB hpBar hpB).real (futurityAwardEvent n) := by
  let ν := randomStrategyMeasure pGamma pA pB hpG hpA hpB
  let setA : Set (ℕ → Arm × Bool) := (fun ω : ℕ → Arm × Bool ↦ ω n) ⁻¹' {(Arm.armA, true)}
  let setB : Set (ℕ → Arm × Bool) := (fun ω : ℕ → Arm × Bool ↦ ω n) ⁻¹' {(Arm.armB, true)}
  let setF : Set (ℕ → Arm × Bool) := (fun ω : ℕ → Arm × Bool ↦ fun k ↦ (ω k).2) ⁻¹'
    futurityAwardEvent n
  have hmeas_eval : Measurable (fun ω : ℕ → Arm × Bool ↦ ω n) := measurable_pi_apply n
  have hmeas_proj : Measurable (fun ω : ℕ → Arm × Bool ↦ fun k ↦ (ω k).2) :=
    measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hmeasA : MeasurableSet setA := hmeas_eval MeasurableSet.of_discrete
  have hmeasB : MeasurableSet setB := hmeas_eval MeasurableSet.of_discrete
  have hmeasF : MeasurableSet setF := hmeas_proj (measurableSet_futurityAwardEvent n)
  have hwin_eq : (fun ω : ℕ → Arm × Bool ↦ if (ω n).2 then armReward uA uB (ω n).1 else 0) =
      fun ω ↦ setA.indicator (fun _ ↦ uA) ω + setB.indicator (fun _ ↦ uB) ω := by
    ext ω; rcases hω : ω n with ⟨a, b⟩; cases a <;> cases b <;> simp [setA, setB, hω]
  have hfut_eq : (fun ω : ℕ → Arm × Bool ↦
      (futurityAwardEvent n).indicator (fun _ ↦ (2 : ℝ)) (fun k ↦ (ω k).2)) =
      setF.indicator (fun _ ↦ (2 : ℝ)) := by
    ext ω; by_cases hmem : (fun k ↦ (ω k).2) ∈ futurityAwardEvent n <;> simp [setF, hmem]
  have hint1 : Integrable (fun _ : ℕ → Arm × Bool ↦ (1 : ℝ)) ν := integrable_const 1
  have hintA : Integrable (setA.indicator fun _ ↦ uA) ν := (integrable_const uA).indicator hmeasA
  have hintB : Integrable (setB.indicator fun _ ↦ uB) ν := (integrable_const uB).indicator hmeasB
  have hintF : Integrable (setF.indicator fun _ ↦ (2 : ℝ)) ν :=
    (integrable_const 2).indicator hmeasF
  have hintAB : Integrable (fun ω ↦ setA.indicator (fun _ ↦ uA) ω +
      setB.indicator (fun _ ↦ uB) ω) ν := hintA.add hintB
  have hintABF : Integrable (fun ω ↦ (setA.indicator (fun _ ↦ uA) ω +
      setB.indicator (fun _ ↦ uB) ω) + setF.indicator (fun _ ↦ (2 : ℝ)) ω) ν := hintAB.add hintF
  have heq : (fun ω ↦ randomCoupCasinoProfit uA uB n ω) =
      fun ω ↦ (1 : ℝ) -
        ((setA.indicator (fun _ ↦ uA) ω + setB.indicator (fun _ ↦ uB) ω) +
          setF.indicator (fun _ ↦ (2 : ℝ)) ω) := by
    ext ω
    rw [randomCoupCasinoProfit_def, randomCoupPlayerPayout_def,
      congr_fun hwin_eq ω, congr_fun hfut_eq ω]
  change ∫ ω, randomCoupCasinoProfit uA uB n ω ∂ν = _
  rw [heq, integral_sub hint1 hintABF, integral_add hintAB hintF, integral_add hintA hintB,
    integral_const, integral_indicator hmeasA, setIntegral_const,
    integral_indicator hmeasB, setIntegral_const,
    integral_indicator hmeasF, setIntegral_const]
  have heval_map : ν.map (fun ω : ℕ → Arm × Bool ↦ ω n) =
      randomCoupMeasure pGamma pA pB hpG hpA hpB := by
    dsimp [ν]; rw [randomStrategyMeasure_def]; exact Measure.infinitePi_map_eval _ n
  have hprobA : ν.real setA = pGamma * pA := by
    have := map_measureReal_apply hmeas_eval (μ := ν)
      (MeasurableSet.of_discrete (s := {(Arm.armA, true)}))
    rw [heval_map, randomCoupMeasure_real_armA_true] at this; exact this.symm
  have hprobB : ν.real setB = (1 - pGamma) * pB := by
    have := map_measureReal_apply hmeas_eval (μ := ν)
      (MeasurableSet.of_discrete (s := {(Arm.armB, true)}))
    rw [heval_map, randomCoupMeasure_real_armB_true] at this; exact this.symm
  have hprobF : ν.real setF =
      (futurityGameMeasure (fun _ ↦ Arm.armA)
        (pGamma * pA + (1 - pGamma) * pB) pB hpBar hpB).real (futurityAwardEvent n) := by
    have := map_measureReal_apply hmeas_proj (μ := ν) (measurableSet_futurityAwardEvent n)
    rw [randomStrategyMeasure_map_snd hpG hpA hpB hpBar] at this; exact this.symm
  simp only [probReal_univ, smul_eq_mul, one_mul, hprobA, hprobB, hprobF]; ring

/-- Under an i.i.d. random mixing strategy choosing `armA` with probability $p_\gamma \in [0, 1]$
and `armB` with probability $1 - p_\gamma$ at each coup, with fair single-arm win payouts and
$p_A, p_B \in (0, 1)$, the Cesàro average of the casino's expected profit per coup converges to
`randomStrategyCasinoProfit pGamma pA pB`. -/
theorem tendsto_randomStrategy_casinoProfit {pGamma pA pB : ℝ}
    (hpG : pGamma ∈ Set.Icc (0 : ℝ) 1) (hpA0 : 0 < pA) (hpA1 : pA < 1)
    (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, randomCoupCasinoProfit (fairWinReward pA) (fairWinReward pB) n ω
              ∂randomStrategyMeasure pGamma pA pB hpG ⟨hpA0.le, hpA1.le⟩ ⟨hpB0.le, hpB1.le⟩)
      Filter.atTop (nhds (randomStrategyCasinoProfit pGamma pA pB)) := by
  let hpA : pA ∈ Set.Icc (0 : ℝ) 1 := ⟨hpA0.le, hpA1.le⟩
  let hpB : pB ∈ Set.Icc (0 : ℝ) 1 := ⟨hpB0.le, hpB1.le⟩
  let pBar := pGamma * pA + (1 - pGamma) * pB
  have hpBar0 : 0 < pBar := by
    have hm : 0 < min pA pB := lt_min hpA0 hpB0
    have h1 := mul_le_mul_of_nonneg_left (min_le_left pA pB) hpG.1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right pA pB) (sub_nonneg.mpr hpG.2)
    dsimp [pBar]; linarith
  have hpBar1 : pBar < 1 := by
    have hM : max pA pB < 1 := max_lt hpA1 hpB1
    have h1 := mul_le_mul_of_nonneg_left (le_max_left pA pB) hpG.1
    have h2 := mul_le_mul_of_nonneg_left (le_max_right pA pB) (sub_nonneg.mpr hpG.2)
    dsimp [pBar]; linarith
  let hpBar : pBar ∈ Set.Icc (0 : ℝ) 1 := ⟨hpBar0.le, hpBar1.le⟩
  refine Tendsto.cesaro ?_
  have hfun : (fun n : ℕ ↦
      ∫ ω, randomCoupCasinoProfit (fairWinReward pA) (fairWinReward pB) n ω
        ∂randomStrategyMeasure pGamma pA pB hpG hpA hpB) =
      fun n ↦ pGamma * futurityConvexFun (1 - pA) +
        (1 - pGamma) * futurityConvexFun (1 - pB) -
        2 * (futurityGameMeasure (fun _ ↦ Arm.armA) pBar pB hpBar hpB).real
          (futurityAwardEvent n) := by
    ext n
    rw [integral_randomCoupCasinoProfit (fairWinReward pA) (fairWinReward pB) hpG hpA hpB hpBar n]
    have hconst : 1 - (pGamma * pA * fairWinReward pA + (1 - pGamma) * pB * fairWinReward pB) =
        pGamma * futurityConvexFun (1 - pA) + (1 - pGamma) * futurityConvexFun (1 - pB) := by
      calc 1 - (pGamma * pA * fairWinReward pA + (1 - pGamma) * pB * fairWinReward pB)
          = pGamma * (1 - pA * fairWinReward pA) +
              (1 - pGamma) * (1 - pB * fairWinReward pB) := by ring
        _ = pGamma * futurityConvexFun (1 - pA) + (1 - pGamma) * futurityConvexFun (1 - pB) := by
            rw [one_sub_mul_fairWinReward hpA0 hpA1, one_sub_mul_fairWinReward hpB0 hpB1,
              two_mul_singleArmFuturityProb hpA0 hpA1, two_mul_singleArmFuturityProb hpB0 hpB1]
    rw [hconst]
  rw [hfun, show randomStrategyCasinoProfit pGamma pA pB =
      pGamma * futurityConvexFun (1 - pA) + (1 - pGamma) * futurityConvexFun (1 - pB) -
        2 * singleArmFuturityProb pBar by
    rw [randomStrategyCasinoProfit_def, two_mul_singleArmFuturityProb hpBar0 hpBar1]
    congr 2; dsimp [pBar]; ring]
  refine tendsto_const_nhds.sub (Tendsto.const_mul 2 ?_)
  simpa using tendsto_constArm_futurityAwardEvent Arm.armA hpBar hpB
    (by simpa using hpBar0) (by simpa using hpBar1)

end Papers.arxiv_2212_11766
