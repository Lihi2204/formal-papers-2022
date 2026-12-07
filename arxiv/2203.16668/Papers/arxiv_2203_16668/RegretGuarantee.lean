module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v2), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16668.EarlyEpochEquivalence
public import Papers.arxiv_2203_16668.OracleEvent
public import Papers.arxiv_2203_16668.MartingaleConcentration

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Cumulative Regret Guarantees for HTEIGW (`Theorem 1`)

This module formalizes the cumulative regret guarantees of `HTEIGW` (`Theorem 1` and its dyadic
epoch schedule specializations), both deterministically along conditional expected regret sequences
and probabilistically on the canonical sequential Ionescu–Tulcea trajectory space
`hteigwTrajMeasure`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.roundCondRegret`, `Papers.arxiv_2203_16668.cumCondRegret`,
  `Papers.arxiv_2203_16668.roundRandomizedRegret`,
  `Papers.arxiv_2203_16668.cumRandomizedRegret`,
  `Papers.arxiv_2203_16668.cumCondRegret_eq_cumRandomizedRegret`: round-by-round and cumulative
  expected conditional regret and finite-context randomized policy regret.
- `Papers.arxiv_2203_16668.hteigw_safe_regret_bound`,
  `Papers.arxiv_2203_16668.hteigw_general_regret_bound`,
  `Papers.arxiv_2203_16668.hteigw_realized_regret_bound`: deterministic cumulative conditional
  and realized regret bounds (`Theorem 1`, Cases 1 and 2).
- `Papers.arxiv_2203_16668.measurableSet_noTriggerSafetyCheck`,
  `Papers.arxiv_2203_16668.noTriggerSafetyCheck_event_compl_eq_empty`: measurability of the
  non-triggering safety subroutine `fun _ _ ↦ none` and exact satisfaction of the safety-check
  bounds (`Assumptions 2` and `3`, Appendix B.5) under realizability ($B = 0$, $m^* = \top$).
- `Papers.arxiv_2203_16668.hteigw_traj_regret_bound`,
  `Papers.arxiv_2203_16668.hteigw_realizable_traj_regret_bound`: full probabilistic cumulative
  realized regret bounds (`Theorem 1`) on `hteigwTrajMeasure` with probability $\ge 1 - \delta$
  (requiring $\gamma_m \le 2\gamma_{m+1}$ for $m \ge 2$, without any per-epoch rate antitonicity
  assumption).
- `Papers.arxiv_2203_16668.dyadic_parametric_gamma_ratio`,
  `Papers.arxiv_2203_16668.hteigw_dyadic_regret_bound`,
  `Papers.arxiv_2203_16668.hteigw_dyadic_traj_regret_bound`: dyadic epoch schedule
  specializations.
- `Papers.arxiv_2203_16668.union_bound_inv_sq_le`,
  `Papers.arxiv_2203_16668.erratum_appendix_b9_batch_index`,
  `Papers.arxiv_2203_16668.erratum_lemma1_confidence_index`: finite-horizon union bound and
  verified index-mismatch analyses for Appendix B.4 and Appendix B.9 of `arXiv:2203.16668v2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v2`):
- Section 5:
  `hteigw_general_regret_bound`, `hteigw_realized_regret_bound`, `hteigw_traj_regret_bound`,
  `hteigw_dyadic_regret_bound`, `hteigw_dyadic_traj_regret_bound`.
- Appendix B.5:
  `noTriggerSafetyCheck_event_compl_eq_empty` and the safety-check hypotheses of
  `hteigw_traj_regret_bound`.
- Appendix B.9: Case 1 ($T \le \tau_{m^* + 1}$) and Case 2
  ($T > \tau_{m^* + 1}$) proof of `Theorem 1`.

## Formalization Notes

- Appendix B.9 display equations write
  $\tau_{m(t)-1} - \tau_{m(t)-1}$ ($= 0$) instead of the preceding batch length
  $\tau_{m(t)-1} - \tau_{m(t)-2}$ (`erratum_appendix_b9_batch_index`).
- Appendix B.4 (`Lemma 1`, ) writes $\delta' / m^2$ where
  $\sum_{m \ge 1} \frac{\delta/2}{m^2} = \frac{\pi^2}{12}\delta > \frac{\delta}{2}$, whereas
  Algorithm 1's index $\frac{\delta/2}{(m+1)^2}$ satisfies $\sum_{m \ge 1}
  \frac{\delta/2}{(m+1)^2} = (\frac{\pi^2}{6} - 1)\frac{\delta}{2} < \frac{\delta}{2}$
  (`erratum_lemma1_confidence_index`).
- Appendix B.8 (`Lemma 6` and `Lemma 7`, inherited by `Theorem 1`) omits the learning-rate growth
  condition $\gamma_m \le 2\gamma_{m+1}$ ($m \ge 2$), which is strictly needed for general epoch
  schedules (`erratum_lemma6_gamma_ratio_counterexample` in `EarlyEpochCounterexamples.lean`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Preorder
open scoped ENNReal BigOperators

namespace Papers.arxiv_2203_16668

/-! ### 1. Deterministic Cumulative Conditional and Realized Regret Bounds -/

section CumulativeRegret

/-- Expected conditional regret at round $t \ge 1$ under epoch schedule $\tau$ and epoch-indexed
action-selection Markov kernels $p : \mathbb{N} \to \mathrm{Kernel}\ \mathcal{X}\ \mathcal{A}$:
$\mathbb{E}_{x \sim D_{\mathcal{X}}}\big[\sum_{a \in \mathcal{A}} p_{m(t)}(a \mid x)
(f^*(x, \pi^*(x)) - f^*(x, a))\big]$. -/
def roundCondRegret {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (p : ℕ → Kernel X A) (t : ℕ) : ℝ :=
  roundCondRegretKernel D (p (epochOfRound τ hτ t))

/-- Definitional unfolding of `roundCondRegret`. -/
theorem roundCondRegret_def {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (p : ℕ → Kernel X A) (t : ℕ) :
    roundCondRegret D τ hτ p t = roundCondRegretKernel D (p (epochOfRound τ hτ t)) := by rfl

/-- Cumulative expected conditional regret over rounds $t = 1, \dots, T$. -/
def cumCondRegret {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (p : ℕ → Kernel X A) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, roundCondRegret D τ hτ p t

/-- Definitional unfolding of `cumCondRegret`. -/
theorem cumCondRegret_def {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (p : ℕ → Kernel X A) (T : ℕ) :
    cumCondRegret D τ hτ p T = ∑ t ∈ Finset.Icc 1 T, roundCondRegret D τ hτ p t := by rfl

/-- Randomized-policy expected regret at round $t \ge 1$ on finite context spaces:
$\sum_{\pi \in \Psi} Q_{m(t)}(\pi)\,\mathrm{Reg}(\pi)$. -/
def roundRandomizedRegret {X : Type*} [Fintype X] [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (p : ℕ → Kernel X A) (t : ℕ) : ℝ := by
  classical
  exact ∑ π : X → A, policyProductProb (p (epochOfRound τ hτ t)) π * trueInstRegret D π

/-- Cumulative randomized-policy expected regret over rounds $t = 1, \dots, T$ on finite context
spaces. -/
def cumRandomizedRegret {X : Type*} [Fintype X] [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (p : ℕ → Kernel X A) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, roundRandomizedRegret D τ hτ p t

/-- Equivalence of cumulative expected conditional regret and cumulative randomized-policy regret
on finite context spaces. -/
theorem cumCondRegret_eq_cumRandomizedRegret
    {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (p : ℕ → Kernel X A) [∀ m, IsMarkovKernel (p m)] (T : ℕ) :
    cumCondRegret D τ hτ p T = cumRandomizedRegret D τ hτ p T := by
  classical
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [roundCondRegret, roundRandomizedRegret]
  rw [roundCondRegretKernel_def]
  convert condExpectedRegret_eq_sum_policyProductProb D (p (epochOfRound τ hτ t))

/-- Per-round expected conditional regret lies in $[0, 1]$ for any Markov kernel family. -/
theorem roundCondRegret_le_one {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (p : ℕ → Kernel X A) [∀ m, IsMarkovKernel (p m)] (t : ℕ) :
    roundCondRegret D τ hτ p t ≤ 1 :=
  (roundCondRegretKernel_mem_Icc D (p (epochOfRound τ hτ t))).2

private lemma two_add_five_fifteen_div_igw_eq
    {A : Type*} [Fintype A] [Nonempty A]
    (τ : ℕ → ℕ) (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) {m : ℕ} (hm2 : 2 ≤ m)
    (hξ : 0 < ξ (τ (m - 1) - τ (m - 2)) (δConf / (2 * ((m : ℕ) : ℝ) ^ 2))) :
    (2 + 5.15) * (Fintype.card A : ℝ) / igwLearningRate (Fintype.card A) ξ δConf τ m =
      (2 + 5.15) * √(8 * (Fintype.card A : ℝ) *
        ξ (τ (m - 1) - τ (m - 2)) (δConf / (2 * ((m : ℕ) : ℝ) ^ 2))) := by
  let k := m - 1
  have hk1 : 1 ≤ k := by omega
  have hmk : k + 1 = m := by omega
  have hkm1 : k - 1 = m - 2 := by omega
  have hξk : 0 < ξ (τ k - τ (k - 1)) (δConf / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    rwa [hmk, hkm1]
  have hcal := sqrt_card_div_two_mul_igwLearningRate_succ (Fintype.card_pos (α := A))
    ξ δConf τ hk1 hξk
  rw [hmk, hkm1] at hcal
  set γm := igwLearningRate (Fintype.card A) ξ δConf τ m
  set K : ℝ := (Fintype.card A : ℝ)
  set r : ℝ := ξ (τ (m - 1) - τ (m - 2)) (δConf / (2 * ((m : ℕ) : ℝ) ^ 2))
  have hK_nn : 0 ≤ K := Nat.cast_nonneg _
  have h2s2 : 2 * √(2 : ℝ) = √8 := by
    rw [← Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
    simp [show (2 : ℝ) * 2 * 2 = 8 by norm_num]
  have hγm_pos : 0 < γm :=
    igwLearningRate_pos Fintype.card_pos ξ δConf τ m fun _ ↦ hξ
  calc
    (2 + 5.15) * K / γm
      = (2 + 5.15) * 2 * √K * (√K / (2 * γm)) := by
          rw [mul_assoc ((2 + 5.15) * 2) √K (√K / (2 * γm)),
            mul_div_assoc', Real.mul_self_sqrt hK_nn]
          field_simp
    _ = (2 + 5.15) * 2 * √K * √(2 * r) := by rw [hcal]
    _ = (2 + 5.15) * ((2 * √(2 : ℝ)) * (√K * √r)) := by
          rw [Real.sqrt_mul (by norm_num)]
          ring
    _ = (2 + 5.15) * (√8 * √(K * r)) := by
          rw [h2s2, Real.sqrt_mul hK_nn]
    _ = (2 + 5.15) * √(8 * K * r) := by
          rw [← Real.sqrt_mul (by norm_num), mul_assoc]

/-- Per-round expected conditional regret bound for $m(t) \ge 2$ in safe epochs:
$\mathrm{roundCondRegret}\ D\ \tau\ h\tau\ p\ t \le (2 + 5.15)\sqrt{8 K \cdot
\xi\big(\tau_{m(t)-1} - \tau_{m(t)-2},\, \frac{\delta_{\mathrm{conf}}}{2 m(t)^2}\big)}$. -/
theorem roundCondRegret_safe_le
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (ξ : ℕ → ℝ → ℝ) (δConf : ℝ)
    {M : ℕ}
    {gHat : ℕ → X → A → ℝ}
    (hgHat1 : gHat 1 = 0)
    (hgHat : ∀ m, 1 ≤ m → m ≤ M → IsBoundedMeasurableModel (gHat m))
    (hξ_pos : ∀ m, 1 ≤ m → m < M →
      0 < ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m → m < M →
      igwLearningRate (Fintype.card A) ξ δConf τ m ≤
        2 * igwLearningRate (Fintype.card A) ξ δConf τ (m + 1))
    (hReg : ∀ m, (hm1' : 1 ≤ m) → (hmM' : m < M) →
      rLossExcessRiskCanonical D
        (hteigwKernel (gHat m) (hgHat m hm1' (Nat.le_of_lt hmM')).measurable
          (igwLearningRate (Fintype.card A) ξ δConf τ m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δConf τ m))
        (gHat (m + 1)) ≤
      2 * ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (p : ℕ → Kernel X A)
    (hp : ∀ m, (hm1 : 1 ≤ m) → (hmM : m ≤ M) →
      p m = hteigwKernel (gHat m) (hgHat m hm1 hmM).measurable
        (igwLearningRate (Fintype.card A) ξ δConf τ m)
        (igwLearningRate_nonneg (Fintype.card A) ξ δConf τ m))
    {t : ℕ} (ht2 : 2 ≤ epochOfRound τ hτ t) (htM : epochOfRound τ hτ t ≤ M) :
    roundCondRegret D τ hτ p t ≤
      (2 + 5.15) * √(8 * (Fintype.card A : ℝ) *
        ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
          (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) := by
  let m := epochOfRound τ hτ t
  have hm1 : 1 ≤ m := by omega
  have h1 := hteigwKernel_trueRegret_le D τ ξ δConf hgHat1 hgHat hξ_pos hγ_ratio
    hReg hm1 htM
  rw [roundCondRegret_def]
  change roundCondRegretKernel D (p m) ≤ _
  rw [hp m hm1 htM, roundCondRegretKernel_def]
  have hξ_m : 0 < ξ (τ (m - 1) - τ (m - 2)) (δConf / (2 * ((m : ℕ) : ℝ) ^ 2)) := by
    have hk := hξ_pos (m - 1) (by omega) (by omega)
    rwa [show m - 1 + 1 = m by omega] at hk
  exact h1.trans_eq (two_add_five_fifteen_div_igw_eq τ ξ δConf ht2 hξ_m)

private lemma sum_Icc_le_split {f : ℕ → ℝ} (hf : ∀ t, f t ≤ 1) (hf0 : ∀ t, 0 ≤ f t) (T a b : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, f t ≤
      (a : ℝ) + ∑ t ∈ Finset.Icc (a + 1) (min T b), f t +
        ∑ t ∈ Finset.Icc (min T b + 1) T, f t := by
  by_cases hTa : T ≤ a
  · have h2 : Finset.Icc (a + 1) (min T b) = ∅ := Finset.Icc_eq_empty (by omega)
    have h3_nn : 0 ≤ ∑ t ∈ Finset.Icc (min T b + 1) T, f t :=
      Finset.sum_nonneg fun t _ ↦ hf0 t
    rw [h2, Finset.sum_empty, add_zero]
    have hfirst : ∑ t ∈ Finset.Icc 1 T, f t ≤ (a : ℝ) := by
      calc
        ∑ t ∈ Finset.Icc 1 T, f t
          ≤ ∑ _t ∈ Finset.Icc 1 T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ hf t
        _ = (T : ℝ) := by simp
        _ ≤ (a : ℝ) := Nat.cast_le.mpr hTa
    linarith
  · push Not at hTa
    by_cases hab : a ≤ min T b
    · have h12 : Finset.Icc 1 (min T b) = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (min T b) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj12 : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (min T b)) :=
        Finset.disjoint_left.mpr fun t h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      have h123 : Finset.Icc 1 T = Finset.Icc 1 (min T b) ∪ Finset.Icc (min T b + 1) T := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj123 : Disjoint (Finset.Icc 1 (min T b)) (Finset.Icc (min T b + 1) T) :=
        Finset.disjoint_left.mpr fun t h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      rw [h123, Finset.sum_union hdisj123, h12, Finset.sum_union hdisj12]
      have hfirst : ∑ t ∈ Finset.Icc 1 a, f t ≤ (a : ℝ) := by
        calc
          ∑ t ∈ Finset.Icc 1 a, f t
            ≤ ∑ _t ∈ Finset.Icc 1 a, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ hf t
          _ = (a : ℝ) := by simp
      linarith
    · have hmin_eq : min T b = b := min_eq_right (by omega)
      have hmid_emp : Finset.Icc (a + 1) (min T b) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hmid_emp, Finset.sum_empty, add_zero]
      have h12 : Finset.Icc 1 T = Finset.Icc 1 b ∪ Finset.Icc (b + 1) T := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 b) (Finset.Icc (b + 1) T) :=
        Finset.disjoint_left.mpr fun t h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      rw [hmin_eq, h12, Finset.sum_union hdisj]
      have hfirst : ∑ t ∈ Finset.Icc 1 b, f t ≤ (a : ℝ) := by
        calc
          ∑ t ∈ Finset.Icc 1 b, f t
            ≤ ∑ _t ∈ Finset.Icc 1 b, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ hf t
          _ = (b : ℝ) := by simp
          _ ≤ (a : ℝ) := Nat.cast_le.mpr (by omega)
      linarith

/-- Safe-regime cumulative expected regret bound (`Theorem 1`, Case 1): when $m(T) \le M$,
every round lies in a safe epoch and cumulative expected conditional regret satisfies
$\mathrm{Reg}_{\mathrm{cond}}(T) \le \tau_1 + (2 + 5.15) \sum_{t = \tau_1 + 1}^T
\sqrt{8 K \cdot \xi(\tau_{m(t)-1} - \tau_{m(t)-2},\, \frac{\delta_{\mathrm{conf}}}{2 m(t)^2})}$. -/
theorem hteigw_safe_regret_bound
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ) (ξ : ℕ → ℝ → ℝ) (δConf : ℝ)
    {M : ℕ}
    {gHat : ℕ → X → A → ℝ}
    (hgHat1 : gHat 1 = 0)
    (hgHat : ∀ m, 1 ≤ m → m ≤ M → IsBoundedMeasurableModel (gHat m))
    (hξ_pos : ∀ m, 1 ≤ m → m < M →
      0 < ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m → m < M →
      igwLearningRate (Fintype.card A) ξ δConf τ m ≤
        2 * igwLearningRate (Fintype.card A) ξ δConf τ (m + 1))
    (hReg : ∀ m, (hm1' : 1 ≤ m) → (hmM' : m < M) →
      rLossExcessRiskCanonical D
        (hteigwKernel (gHat m) (hgHat m hm1' (Nat.le_of_lt hmM')).measurable
          (igwLearningRate (Fintype.card A) ξ δConf τ m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δConf τ m))
        (gHat (m + 1)) ≤
      2 * ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (p : ℕ → Kernel X A) [∀ m, IsMarkovKernel (p m)]
    (hp : ∀ m, (hm1 : 1 ≤ m) → (hmM : m ≤ M) →
      p m = hteigwKernel (gHat m) (hgHat m hm1 hmM).measurable
        (igwLearningRate (Fintype.card A) ξ δConf τ m)
        (igwLearningRate_nonneg (Fintype.card A) ξ δConf τ m))
    {T : ℕ} (hTM : epochOfRound τ hτ T ≤ M) :
    cumCondRegret D τ hτ p T ≤
      (τ 1 : ℝ) +
        (2 + 5.15) * ∑ t ∈ Finset.Icc (τ 1 + 1) T,
          √(8 * (Fintype.card A : ℝ) *
            ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
              (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) := by
  have hsplit := sum_Icc_le_split (roundCondRegret_le_one D τ hτ p)
    (fun t ↦ (roundCondRegretKernel_mem_Icc D (p (epochOfRound τ hτ t))).1) T (τ 1) T
  have hmin : min T T = T := min_self T
  have hempty : Finset.Icc (min T T + 1) T = ∅ := by
    rw [hmin]
    exact Finset.Icc_eq_empty (by omega)
  rw [hempty, hmin, Finset.sum_empty, add_zero] at hsplit
  have hmid :
      ∑ t ∈ Finset.Icc (τ 1 + 1) T, roundCondRegret D τ hτ p t ≤
        (2 + 5.15) * ∑ t ∈ Finset.Icc (τ 1 + 1) T,
          √(8 * (Fintype.card A : ℝ) *
            ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
              (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    have ht2 : 2 ≤ epochOfRound τ hτ t := two_le_epochOfRound τ hτ0 hτ ht.1
    have htM : epochOfRound τ hτ t ≤ M := (epochOfRound_monotone τ hτ ht.2).trans hTM
    exact roundCondRegret_safe_le D τ hτ ξ δConf hgHat1 hgHat hξ_pos hγ_ratio
      hReg p hp ht2 htM
  rw [cumCondRegret_def]
  linarith

/-- General cumulative expected regret bound (`Theorem 1`) over any horizon $T \in \mathbb{N}$:
combining early-epoch IGW control up to $\tau_M$ with the post-safe-epoch safety bound
$C_{\mathrm{safe}} \sqrt{KB}$ on subsequent rounds yields
$\mathrm{Reg}_{\mathrm{cond}}(T) \le \tau_1 + (2 + 5.15) \sum_{t = \tau_1 + 1}^{\min(T, \tau_M)}
\sqrt{8 K \cdot \xi(\tau_{m(t)-1} - \tau_{m(t)-2},\, \frac{\delta_{\mathrm{conf}}}{2 m(t)^2})} +
C_{\mathrm{safe}} \sqrt{KB} (T - \min(T, \tau_M))$. -/
theorem hteigw_general_regret_bound
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ) (ξ : ℕ → ℝ → ℝ) (δConf : ℝ)
    {M : ℕ} (hM1 : 1 ≤ M)
    {gHat : ℕ → X → A → ℝ}
    (hgHat1 : gHat 1 = 0)
    (hgHat : ∀ m, 1 ≤ m → m ≤ M → IsBoundedMeasurableModel (gHat m))
    (hξ_pos : ∀ m, 1 ≤ m → m < M →
      0 < ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m → m < M →
      igwLearningRate (Fintype.card A) ξ δConf τ m ≤
        2 * igwLearningRate (Fintype.card A) ξ δConf τ (m + 1))
    (hReg : ∀ m, (hm1' : 1 ≤ m) → (hmM' : m < M) →
      rLossExcessRiskCanonical D
        (hteigwKernel (gHat m) (hgHat m hm1' (Nat.le_of_lt hmM')).measurable
          (igwLearningRate (Fintype.card A) ξ δConf τ m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δConf τ m))
        (gHat (m + 1)) ≤
      2 * ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (p : ℕ → Kernel X A) [∀ m, IsMarkovKernel (p m)]
    (hp : ∀ m, (hm1 : 1 ≤ m) → (hmM : m ≤ M) →
      p m = hteigwKernel (gHat m) (hgHat m hm1 hmM).measurable
        (igwLearningRate (Fintype.card A) ξ δConf τ m)
        (igwLearningRate_nonneg (Fintype.card A) ξ δConf τ m))
    {C_safe B : ℝ}
    (hPostSafe : ∀ t, τ M < t →
      roundCondRegret D τ hτ p t ≤ C_safe * √((Fintype.card A : ℝ) * B))
    (T : ℕ) :
    cumCondRegret D τ hτ p T ≤
      (τ 1 : ℝ) +
        (2 + 5.15) * ∑ t ∈ Finset.Icc (τ 1 + 1) (min T (τ M)),
          √(8 * (Fintype.card A : ℝ) *
            ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
              (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) +
        C_safe * √((Fintype.card A : ℝ) * B) * ((T - min T (τ M) : ℕ) : ℝ) := by
  have hτ1M : τ 1 ≤ τ M := hτ.monotone hM1
  have hsplit := sum_Icc_le_split (roundCondRegret_le_one D τ hτ p)
    (fun t ↦ (roundCondRegretKernel_mem_Icc D (p (epochOfRound τ hτ t))).1) T (τ 1) (τ M)
  have hmid :
      ∑ t ∈ Finset.Icc (τ 1 + 1) (min T (τ M)), roundCondRegret D τ hτ p t ≤
        (2 + 5.15) * ∑ t ∈ Finset.Icc (τ 1 + 1) (min T (τ M)),
          √(8 * (Fintype.card A : ℝ) *
            ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
              (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    have ht2 : 2 ≤ epochOfRound τ hτ t := two_le_epochOfRound τ hτ0 hτ ht.1
    have ht_le_tauM : t ≤ τ M := ht.2.trans ((min_le_right T (τ M)).trans (by omega))
    have htM : epochOfRound τ hτ t ≤ M := by
      rw [epochOfRound_def]
      exact Nat.find_le ht_le_tauM
    exact roundCondRegret_safe_le D τ hτ ξ δConf hgHat1 hgHat hξ_pos hγ_ratio
      hReg p hp ht2 htM
  have hlate :
      ∑ t ∈ Finset.Icc (min T (τ M) + 1) T, roundCondRegret D τ hτ p t ≤
        C_safe * √((Fintype.card A : ℝ) * B) * ((T - min T (τ M) : ℕ) : ℝ) := by
    calc
      ∑ t ∈ Finset.Icc (min T (τ M) + 1) T, roundCondRegret D τ hτ p t
        ≤ ∑ _t ∈ Finset.Icc (min T (τ M) + 1) T,
            (C_safe * √((Fintype.card A : ℝ) * B)) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rw [Finset.mem_Icc] at ht
            exact hPostSafe t (by omega)
      _ = C_safe * √((Fintype.card A : ℝ) * B) * ((T - min T (τ M) : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
            have hsub : T + 1 - (min T (τ M) + 1) = T - min T (τ M) := by omega
            rw [hsub]
  rw [cumCondRegret_def]
  linarith

/-- Deterministic realized cumulative regret bound (`Theorem 1`): whenever realized reward
deviations from expected conditional regret satisfy
$\mathrm{Reg}_{\mathrm{CB}}(T) - \mathrm{Reg}_{\mathrm{cond}}(T) \le \sqrt{8 T \log(2/\delta)}$,
realized cumulative regret satisfies the full `Theorem 1` bound. -/
theorem hteigw_realized_regret_bound
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ) (ξ : ℕ → ℝ → ℝ) (δConf δ : ℝ)
    {M : ℕ} (hM1 : 1 ≤ M)
    {gHat : ℕ → X → A → ℝ}
    (hgHat1 : gHat 1 = 0)
    (hgHat : ∀ m, 1 ≤ m → m ≤ M → IsBoundedMeasurableModel (gHat m))
    (hξ_pos : ∀ m, 1 ≤ m → m < M →
      0 < ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m → m < M →
      igwLearningRate (Fintype.card A) ξ δConf τ m ≤
        2 * igwLearningRate (Fintype.card A) ξ δConf τ (m + 1))
    (hReg : ∀ m, (hm1' : 1 ≤ m) → (hmM' : m < M) →
      rLossExcessRiskCanonical D
        (hteigwKernel (gHat m) (hgHat m hm1' (Nat.le_of_lt hmM')).measurable
          (igwLearningRate (Fintype.card A) ξ δConf τ m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δConf τ m))
        (gHat (m + 1)) ≤
      2 * ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (p : ℕ → Kernel X A) [∀ m, IsMarkovKernel (p m)]
    (hp : ∀ m, (hm1 : 1 ≤ m) → (hmM : m ≤ M) →
      p m = hteigwKernel (gHat m) (hgHat m hm1 hmM).measurable
        (igwLearningRate (Fintype.card A) ξ δConf τ m)
        (igwLearningRate_nonneg (Fintype.card A) ξ δConf τ m))
    {C_safe B : ℝ} (hC_safe : 0 ≤ C_safe)
    (hPostSafe : ∀ t, τ M < t →
      roundCondRegret D τ hτ p t ≤ C_safe * √((Fintype.card A : ℝ) * B))
    (T : ℕ) (regCB : ℝ)
    (hMartingale : regCB - cumCondRegret D τ hτ p T ≤ √(8 * (T : ℝ) * Real.log (2 / δ))) :
    regCB ≤
      √(8 * (T : ℝ) * Real.log (2 / δ)) +
        (τ 1 : ℝ) +
        (2 + 5.15) * ∑ t ∈ Finset.Icc (τ 1 + 1) T,
          √(8 * (Fintype.card A : ℝ) *
            ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
              (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) +
        C_safe * √((Fintype.card A : ℝ) * B) * (T : ℝ) := by
  have hgen := hteigw_general_regret_bound D τ hτ0 hτ ξ δConf hM1 hgHat1 hgHat hξ_pos hγ_ratio
    hReg p hp hPostSafe T
  have hsum_ext :
      ∑ t ∈ Finset.Icc (τ 1 + 1) (min T (τ M)),
        √(8 * (Fintype.card A : ℝ) *
          ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
            (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) ≤
      ∑ t ∈ Finset.Icc (τ 1 + 1) T,
        √(8 * (Fintype.card A : ℝ) *
          ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
            (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (min_le_left T (τ M)))
      fun _ _ _ ↦ Real.sqrt_nonneg _
  have hT_sub : ((T - min T (τ M) : ℕ) : ℝ) ≤ (T : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le T (min T (τ M)))
  have hpost_le : C_safe * √((Fintype.card A : ℝ) * B) * ((T - min T (τ M) : ℕ) : ℝ) ≤
      C_safe * √((Fintype.card A : ℝ) * B) * (T : ℝ) :=
    mul_le_mul_of_nonneg_left hT_sub (mul_nonneg hC_safe (Real.sqrt_nonneg _))
  linarith

end CumulativeRegret

/-! ### 2. Full Probabilistic Trajectory Regret Guarantees on `hteigwTrajMeasure` -/

section TrajectoryRegret

/-- Measurability of the non-triggering safety check `fun _ _ ↦ none`. -/
theorem measurableSet_noTriggerSafetyCheck {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (t : ℕ) (v : Option ℕ) :
    MeasurableSet ((fun (_ : (Fin t → X × A × unitInterval)) ↦ (none : Option ℕ)) ⁻¹' {v}) := by
  by_cases hv : v = none
  · subst hv
    simp
  · have hemp : ((fun (_ : Fin t → X × A × unitInterval) ↦ (none : Option ℕ)) ⁻¹' {v}) = ∅ := by
      ext d; simp [Ne.symm hv]
    rw [hemp]
    exact MeasurableSet.empty

/-- Under model realizability ($B = 0$) and nonnegative estimation rates, `m^* = ⊤` and the
non-triggering safety subroutine `fun _ _ ↦ none` has empty failure complement on `eventReg`
(`Assumptions 2` and `3`, Appendix B.5,  and
) with $C_{\mathrm{safe}} = 0$. -/
theorem noTriggerSafetyCheck_event_compl_eq_empty {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ))
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (ξ : ℕ → ℝ → ℝ) (δConf C₀ : ℝ)
    (hB0 : rLossMisspecification D 𝒢 = 0)
    (hξ_nn : ∀ n, 1 ≤ n → 0 ≤ ξ (τ n - τ (n - 1)) (δConf / (2 * ((n + 1 : ℕ) : ℝ) ^ 2))) :
    {ω : Π k : ℕ, TrajState X A k |
      ω ∈ eventReg D 𝒢 τ oracle hOracleMeas (fun _ _ ↦ none) ξ δConf C₀ →
        (∀ t : ℕ, 1 ≤ t →
          (epochOfRound τ hτ t : WithTop ℕ) ≤
            safeThresholdEpoch ξ δConf τ C₀ (rLossMisspecification D 𝒢) + 1 →
          isSafeThrough (fun _ _ ↦ none) ω (t - 1)) ∧
        (∀ t : ℕ, 1 ≤ t →
          safeThresholdEpoch ξ δConf τ C₀ (rLossMisspecification D 𝒢) + 1 <
            (epochOfRound τ hτ t : WithTop ℕ) →
          trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas (fun _ _ ↦ none) ξ δConf ω t ≤
            0 * √((Fintype.card A : ℝ) * rLossMisspecification D 𝒢))}ᶜ = ∅ := by
  have hmStar_top : safeThresholdEpoch ξ δConf τ C₀ (rLossMisspecification D 𝒢) = ⊤ := by
    rw [hB0]
    exact safeThresholdEpoch_zero_eq_top hξ_nn
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    Classical.not_not]
  intro _
  refine ⟨fun _ _ _ ↦ (isSafeThrough_iff _ _ _).mpr fun _ _ _ ↦ rfl, fun t _ hlt ↦ ?_⟩
  rw [hmStar_top] at hlt
  exact absurd hlt (not_lt_of_ge le_top)

private lemma outer_union_three_ge_one_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {E₁ E₂ E₃ G : Set Ω} {d₁ d₂ d₃ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃)
    (hc₁ : P E₁ᶜ ≤ ENNReal.ofReal d₁)
    (hc₂ : P E₂ᶜ ≤ ENNReal.ofReal d₂)
    (hc₃ : P E₃ᶜ ≤ ENNReal.ofReal d₃)
    (hsub : E₁ ∩ E₂ ∩ E₃ ⊆ G) :
    1 - ENNReal.ofReal (d₁ + d₂ + d₃) ≤ P G := by
  have hcompl_sub : Gᶜ ⊆ E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, Classical.not_not] at hnot
    exact hω (hsub ⟨⟨hnot.1.1, hnot.1.2⟩, hnot.2⟩)
  have hcompl_le : P Gᶜ ≤ ENNReal.ofReal (d₁ + d₂ + d₃) := by
    calc
      P Gᶜ ≤ P (E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ) := measure_mono hcompl_sub
      _ ≤ P (E₁ᶜ ∪ E₂ᶜ) + P E₃ᶜ := measure_union_le _ _
      _ ≤ (P E₁ᶜ + P E₂ᶜ) + P E₃ᶜ := add_le_add_left (measure_union_le _ _) _
      _ ≤ ENNReal.ofReal d₁ + ENNReal.ofReal d₂ + ENNReal.ofReal d₃ :=
          add_le_add (add_le_add hc₁ hc₂) hc₃
      _ = ENNReal.ofReal (d₁ + d₂ + d₃) := by
          rw [← ENNReal.ofReal_add hd₁ hd₂, ← ENNReal.ofReal_add (add_nonneg hd₁ hd₂) hd₃]
  have huniv : (1 : ℝ≥0∞) ≤ P G + P Gᶜ := by
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (G ∪ Gᶜ) := by rw [Set.union_compl_self]
      _ ≤ P G + P Gᶜ := measure_union_le G Gᶜ
  exact tsub_le_iff_right.mpr (huniv.trans (add_le_add_right hcompl_le (P G)))

/-- Full probabilistic sequential trajectory regret guarantee (`Theorem 1`,
):
when `oracle` satisfies the class-membership and finite-sample excess-risk conditions of
`Assumption 1` over a bounded measurable model class $\mathcal{G}$,
the per-epoch estimation rate is positive, the learning-rate doubling condition
$\gamma_m \le 2\gamma_{m+1}$ ($m \ge 2$) holds, and `safetyCheck` satisfies `Assumptions 2` and `3`
( and ), then for any horizon
$T \in \mathbb{N}$, with probability at least
$1 - (\delta_{\mathrm{conf}} / 2 + \delta_{\mathrm{az}} / 2 + \delta_{\mathrm{safe}})$ under
`hteigwTrajMeasure` (in particular, $\ge 1 - \delta$ when
$\delta_{\mathrm{conf}} = \delta_{\mathrm{az}} = \delta$ and $\delta_{\mathrm{safe}} = 0$, or when
$\delta_{\mathrm{conf}} = \delta_{\mathrm{az}} = \delta / 2$ and
$\delta_{\mathrm{safe}} = \delta / 2$), realized cumulative regret satisfies
$$\mathrm{Reg}_{\mathrm{CB}}(T) \le \sqrt{8 T \log(2 / \delta_{\mathrm{az}})} + \tau_1 +
(2 + 5.15) \sum_{t = \tau_1 + 1}^T \sqrt{8 K \cdot
\xi\big(\tau_{m(t)-1} - \tau_{m(t)-2},\, \frac{\delta_{\mathrm{conf}}}{2 m(t)^2}\big)} +
C_{\mathrm{safe}} \sqrt{K B}\, T.$$ -/
theorem hteigw_traj_regret_bound
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ))
    (h𝒢_bm : ∀ g ∈ 𝒢, IsBoundedMeasurableModel g)
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (C₀ : ℝ)
    {δConf : ℝ} (hδConf_pos : 0 < δConf) (hδConf_le : δConf ≤ 2)
    (horacle_mem : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ 𝒟 : Fin n → X × A × unitInterval, oracle n 𝒟 ∈ 𝒢)
    (horacle_rate : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        1 - ENNReal.ofReal ζ ≤
          (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
            {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
              ξ n ζ + C₀ * rLossMisspecification D 𝒢})
    (hξ_pos : ∀ m, 1 ≤ m →
      0 < ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m →
      igwLearningRate (Fintype.card A) ξ δConf τ m ≤
        2 * igwLearningRate (Fintype.card A) ξ δConf τ (m + 1))
    {C_safe δSafe : ℝ} (hC_safe : 0 ≤ C_safe) (hδSafe : 0 ≤ δSafe)
    (hsafety_bound :
      hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
        {ω | ω ∈ eventReg D 𝒢 τ oracle hOracleMeas safetyCheck ξ δConf C₀ →
          (∀ t : ℕ, 1 ≤ t →
            (epochOfRound τ hτ t : WithTop ℕ) ≤
              safeThresholdEpoch ξ δConf τ C₀ (rLossMisspecification D 𝒢) + 1 →
            isSafeThrough safetyCheck ω (t - 1)) ∧
          (∀ t : ℕ, 1 ≤ t →
            safeThresholdEpoch ξ δConf τ C₀ (rLossMisspecification D 𝒢) + 1 <
              (epochOfRound τ hτ t : WithTop ℕ) →
            trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t ≤
              C_safe * √((Fintype.card A : ℝ) * rLossMisspecification D 𝒢))}ᶜ ≤
        ENNReal.ofReal δSafe)
    (T : ℕ) {δAz : ℝ} (hδAz_pos : 0 < δAz) (hδAz_le : δAz ≤ 2) :
    1 - ENNReal.ofReal (δConf / 2 + δAz / 2 + δSafe) ≤
      hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf
        {ω | realizedCumRegret D T ω ≤
          Real.sqrt (8 * (T : ℝ) * Real.log (2 / δAz)) +
            (τ 1 : ℝ) +
            (2 + 5.15) * ∑ t ∈ Finset.Icc (τ 1 + 1) T,
              √(8 * (Fintype.card A : ℝ) *
                ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
                  (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) +
            C_safe * √((Fintype.card A : ℝ) * rLossMisspecification D 𝒢) * (T : ℝ)} := by
  let B := rLossMisspecification D 𝒢
  let mStar := safeThresholdEpoch ξ δConf τ C₀ B
  let E₁ := eventReg D 𝒢 τ oracle hOracleMeas safetyCheck ξ δConf C₀
  let E₂ : Set (Π k : ℕ, TrajState X A k) :=
    {ω | realizedCumRegret D T ω ≤
      trajCondCumRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf T ω +
        Real.sqrt (8 * (T : ℝ) * Real.log (2 / δAz))}
  let E₃ : Set (Π k : ℕ, TrajState X A k) :=
    {ω | ω ∈ E₁ →
      (∀ t : ℕ, 1 ≤ t → (epochOfRound τ hτ t : WithTop ℕ) ≤ mStar + 1 →
        isSafeThrough safetyCheck ω (t - 1)) ∧
      (∀ t : ℕ, 1 ≤ t → mStar + 1 < (epochOfRound τ hτ t : WithTop ℕ) →
        trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t ≤
          C_safe * √((Fintype.card A : ℝ) * B))}
  refine outer_union_three_ge_one_sub _ (by positivity) (by positivity) hδSafe
    (prob_compl_eventReg_le_half D 𝒢 τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ C₀
      δConf hδConf_pos hδConf_le horacle_rate)
    (prob_compl_realizedCumRegret_le_half D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas
      ξ δConf T hδAz_pos hδAz_le)
    hsafety_bound ?_
  rintro ω ⟨⟨hω₁, hω₂⟩, hω₃⟩
  obtain ⟨hsafe_early, hpost_late⟩ := hω₃ hω₁
  have hgHat_bm : ∀ m, IsBoundedMeasurableModel (trajModel τ oracle ω m) := by
    intro m
    cases m with
    | zero =>
      rw [trajModel_zero]
      exact isBoundedMeasurableModel_zero
    | succ k =>
      cases k with
      | zero =>
        rw [trajModel_one]
        exact isBoundedMeasurableModel_zero
      | succ j =>
        have hpos_batch : 1 ≤ τ (j + 1) - τ j := by
          have hlt : τ j < τ (j + 1) := hτ (by omega : j < j + 1)
          omega
        have hmem : trajModel τ oracle ω (j + 2) ∈ 𝒢 := by
          rw [show j + 2 = (j + 1) + 1 by omega, trajModel_succ τ oracle ω (by omega)]
          exact horacle_mem
            (trajEpochKernel τ oracle hOracleMeas ξ δConf ω 1) (τ (j + 1) - τ j) hpos_batch _
        exact h𝒢_bm _ hmem
  have hround_le_one : ∀ t,
      trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t ≤ 1 := by
    intro t
    cases t with
    | zero =>
      rw [trajCondRoundRegret_zero]
      norm_num
    | succ n =>
      rw [trajCondRoundRegret_succ]
      exact (roundCondRegretKernel_mem_Icc D _).2
  have hround_nonneg : ∀ t,
      0 ≤ trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t := by
    intro t
    cases t with
    | zero =>
      rw [trajCondRoundRegret_zero]
    | succ n =>
      rw [trajCondRoundRegret_succ]
      exact (roundCondRegretKernel_mem_Icc D _).1
  have hround_safe : ∀ t : ℕ, τ 1 + 1 ≤ t →
      (epochOfRound τ hτ t : WithTop ℕ) ≤ mStar + 1 →
      trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t ≤
        (2 + 5.15) * √(8 * (Fintype.card A : ℝ) *
          ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
            (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) := by
    intro t ht_gt1 hmt_le
    let mt := epochOfRound τ hτ t
    have hmt2 : 2 ≤ mt := two_le_epochOfRound τ hτ0 hτ ht_gt1
    have hmt1 : 1 ≤ mt := by omega
    have ht1 : 1 ≤ t := by omega
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, (Nat.sub_add_cancel ht1).symm⟩
    have hsafe_n : isSafeThrough safetyCheck ω n := hsafe_early (n + 1) ht1 hmt_le
    have hReg_mt : ∀ m, (hm1' : 1 ≤ m) → (hmM' : m < mt) →
        rLossExcessRiskCanonical D
          (hteigwKernel (trajModel τ oracle ω m) (hgHat_bm m).measurable
            (igwLearningRate (Fintype.card A) ξ δConf τ m)
            (igwLearningRate_nonneg (Fintype.card A) ξ δConf τ m))
          (trajModel τ oracle ω (m + 1)) ≤
        2 * ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
      intro m hm1' hmM'
      have htau_m_le_n : τ m ≤ n := by
        have hmono : τ m ≤ τ (mt - 1) := hτ.monotone (by omega : m ≤ mt - 1)
        have hpred : τ (mt - 1) < n + 1 := tau_pred_lt_of_pos τ hτ0 hτ ht1
        omega
      have hsafe_taum : isSafeThrough safetyCheck ω (τ m) :=
        isSafeThrough_mono htau_m_le_n hsafe_n
      have hm_le_last : (m : WithTop ℕ) ≤ lastSafeEpoch τ safetyCheck ω :=
        (coe_le_lastSafeEpoch_iff τ hτ safetyCheck ω hm1').mpr hsafe_taum
      have hm_le_mStar : (m : WithTop ℕ) ≤ mStar := by
        have hm1_le : ((m + 1 : ℕ) : WithTop ℕ) ≤ (mt : WithTop ℕ) :=
          Nat.cast_le.mpr (by omega : m + 1 ≤ mt)
        have h1 : (m : WithTop ℕ) + 1 ≤ mStar + 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using hm1_le.trans hmt_le
        cases hmS : mStar with
        | top => exact le_top
        | coe s =>
          rw [hmS] at h1
          have h1' : ((m + 1 : ℕ) : WithTop ℕ) ≤ ((s + 1 : ℕ) : WithTop ℕ) := by
            simpa [Nat.cast_add, Nat.cast_one] using h1
          have hnat : m + 1 ≤ s + 1 := Nat.cast_le.mp h1'
          exact Nat.cast_le.mpr (by omega)
      have hev := (mem_eventReg_iff D 𝒢 τ oracle hOracleMeas safetyCheck ξ δConf C₀ ω).mp hω₁
        m hm1' (le_min hm_le_mStar hm_le_last)
      have hker_eq : hteigwKernel (trajModel τ oracle ω m) (hgHat_bm m).measurable
          (igwLearningRate (Fintype.card A) ξ δConf τ m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δConf τ m) =
          trajEpochKernel τ oracle hOracleMeas ξ δConf ω m := by
        rw [trajEpochKernel_def]
      rwa [hker_eq]
    have htrue := hteigwKernel_trueRegret_le D τ ξ δConf (trajModel_one τ oracle ω)
      (fun m _ _ ↦ hgHat_bm m) (fun m hm1' _ ↦ hξ_pos m hm1')
      (fun m hm2' _ ↦ hγ_ratio m hm2') hReg_mt hmt1 (le_rfl : mt ≤ mt)
    have hact_eq := trajActiveKernel_eq_trajEpochKernel_of_safe τ hτ0 hτ oracle hOracleMeas
      safetyCheck ξ δConf n ω hsafe_n
    rw [trajCondRoundRegret_succ, hact_eq, trajEpochKernel_def, roundCondRegretKernel_def]
    have hξ_mt : 0 < ξ (τ (mt - 1) - τ (mt - 2)) (δConf / (2 * ((mt : ℕ) : ℝ) ^ 2)) := by
      have hk := hξ_pos (mt - 1) (by omega)
      rwa [show mt - 1 + 1 = mt by omega] at hk
    exact htrue.trans_eq (two_add_five_fifteen_div_igw_eq τ ξ δConf hmt2 hξ_mt)
  let Tcut := roundEpochCutoff τ mStar T
  have hTcut_le : Tcut ≤ T := roundEpochCutoff_le τ mStar T
  have hsplit := sum_Icc_le_split hround_le_one hround_nonneg T (τ 1) Tcut
  have hmin_eq : min T Tcut = Tcut := min_eq_right hTcut_le
  rw [hmin_eq] at hsplit
  have hmid :
      ∑ t ∈ Finset.Icc (τ 1 + 1) Tcut,
        trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t ≤
      (2 + 5.15) * ∑ t ∈ Finset.Icc (τ 1 + 1) T,
        √(8 * (Fintype.card A : ℝ) *
          ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
            (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) := by
    calc
      ∑ t ∈ Finset.Icc (τ 1 + 1) Tcut,
          trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t
        ≤ ∑ t ∈ Finset.Icc (τ 1 + 1) Tcut,
            (2 + 5.15) * √(8 * (Fintype.card A : ℝ) *
              ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
                (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rw [Finset.mem_Icc] at ht
            exact hround_safe t ht.1
              (epochOfRound_coe_le_succ_of_le_roundEpochCutoff τ hτ ht.2)
      _ = (2 + 5.15) * ∑ t ∈ Finset.Icc (τ 1 + 1) Tcut,
            √(8 * (Fintype.card A : ℝ) *
              ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
                (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) := by
            rw [← Finset.mul_sum]
      _ ≤ (2 + 5.15) * ∑ t ∈ Finset.Icc (τ 1 + 1) T,
            √(8 * (Fintype.card A : ℝ) *
              ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
                (δConf / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right hTcut_le) fun _ _ _ ↦ Real.sqrt_nonneg _
  have hlate :
      ∑ t ∈ Finset.Icc (Tcut + 1) T,
        trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t ≤
      C_safe * √((Fintype.card A : ℝ) * B) * (T : ℝ) := by
    have hgt_mStar : ∀ t ∈ Finset.Icc (Tcut + 1) T,
        mStar + 1 < (epochOfRound τ hτ t : WithTop ℕ) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      cases hmS : mStar with
      | top =>
        have hcut_eq : Tcut = T := by simp [Tcut, hmS]
        omega
      | coe s =>
        have hcut_eq : Tcut = min T (τ (s + 1)) := by simp [Tcut, hmS]
        have htau_lt : τ (s + 1) < t := by omega
        have hlt_ep : s + 1 < epochOfRound τ hτ t := by
          by_contra hle
          push Not at hle
          have h1 := (le_tau_epochOfRound τ hτ t).trans (hτ.monotone hle)
          omega
        have hcoe : (((s + 1 : ℕ) : WithTop ℕ)) < (epochOfRound τ hτ t : WithTop ℕ) :=
          Nat.cast_lt.mpr hlt_ep
        simpa [Nat.cast_add, Nat.cast_one] using hcoe
    calc
      ∑ t ∈ Finset.Icc (Tcut + 1) T,
          trajCondRoundRegret D τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf ω t
        ≤ ∑ _t ∈ Finset.Icc (Tcut + 1) T, (C_safe * √((Fintype.card A : ℝ) * B)) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht1 : 1 ≤ t := by rw [Finset.mem_Icc] at ht; omega
            exact hpost_late t ht1 (hgt_mStar t ht)
      _ = C_safe * √((Fintype.card A : ℝ) * B) * ((T - Tcut : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
            have hsub : T + 1 - (Tcut + 1) = T - Tcut := by omega
            rw [hsub]
      _ ≤ C_safe * √((Fintype.card A : ℝ) * B) * (T : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le T Tcut))
              (mul_nonneg hC_safe (Real.sqrt_nonneg _))
  simp only [Set.mem_ofPred_eq] at hω₂ ⊢
  rw [trajCondCumRegret_def] at hω₂
  linarith

/-- Realizable-model probabilistic trajectory regret bound (`Theorem 1` under $B = 0$):
with the non-triggering subroutine `fun _ _ ↦ none` and
$\delta_{\mathrm{conf}} = \delta \in (0, 2]$, with probability at least $1 - \delta$ under
`hteigwTrajMeasure`, realized cumulative regret satisfies the sublinear estimation-rate bound with
zero misspecification overhead. -/
theorem hteigw_realizable_traj_regret_bound
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ))
    (h𝒢_bm : ∀ g ∈ 𝒢, IsBoundedMeasurableModel g)
    (hB0 : rLossMisspecification D 𝒢 = 0)
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (ξ : ℕ → ℝ → ℝ) (C₀ : ℝ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 2)
    (horacle_mem : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ 𝒟 : Fin n → X × A × unitInterval, oracle n 𝒟 ∈ 𝒢)
    (horacle_rate : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        1 - ENNReal.ofReal ζ ≤
          (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
            {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
              ξ n ζ + C₀ * rLossMisspecification D 𝒢})
    (hξ_pos : ∀ m, 1 ≤ m →
      0 < ξ (τ m - τ (m - 1)) (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m →
      igwLearningRate (Fintype.card A) ξ δ τ m ≤
        2 * igwLearningRate (Fintype.card A) ξ δ τ (m + 1))
    (T : ℕ) :
    1 - ENNReal.ofReal δ ≤
      hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas
        (fun _ _ ↦ none) (fun t v ↦ measurableSet_noTriggerSafetyCheck t v) ξ δ
        {ω | realizedCumRegret D T ω ≤
          Real.sqrt (8 * (T : ℝ) * Real.log (2 / δ)) +
            (τ 1 : ℝ) +
            (2 + 5.15) * ∑ t ∈ Finset.Icc (τ 1 + 1) T,
              √(8 * (Fintype.card A : ℝ) *
                ξ (τ (epochOfRound τ hτ t - 1) - τ (epochOfRound τ hτ t - 2))
                  (δ / (2 * ((epochOfRound τ hτ t : ℕ) : ℝ) ^ 2)))} := by
  have hemp := noTriggerSafetyCheck_event_compl_eq_empty D 𝒢 τ hτ0 hτ oracle hOracleMeas
    ξ δ C₀ hB0 (fun n hn ↦ (hξ_pos n hn).le)
  have hmain := hteigw_traj_regret_bound D 𝒢 h𝒢_bm τ hτ0 hτ oracle hOracleMeas
    (fun _ _ ↦ none) (fun t v ↦ measurableSet_noTriggerSafetyCheck t v)
    ξ C₀ hδ_pos hδ_le horacle_mem horacle_rate hξ_pos hγ_ratio le_rfl le_rfl
    (by rw [hemp, measure_empty]; simp) T hδ_pos hδ_le
  have hsum_δ : δ / 2 + δ / 2 + 0 = δ := by ring
  rw [hsum_δ] at hmain
  simpa only [zero_mul, add_zero] using hmain

end TrajectoryRegret

/-! ### 3. Dyadic Epoch Schedule Specializations (`dyadicTau`) -/

section DyadicSchedule

private lemma log_div_log_le_four_of_two_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {m : ℕ} (hm : 2 ≤ m) :
    Real.log (2 * ((m + 1 : ℕ) : ℝ) ^ 2 / δ) ≤
      4 * Real.log (2 * ((m : ℕ) : ℝ) ^ 2 / δ) := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden_pos : 0 < 2 * ((m : ℝ) ^ 2) / δ := by positivity
  have hnum_ge : 8 ≤ 2 * ((m : ℝ) ^ 2) / δ := by
    have h1 : (8 : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
    calc
      (8 : ℝ) ≤ 2 * (m : ℝ) ^ 2 := h1
      _ = (2 * (m : ℝ) ^ 2) / 1 := (div_one _).symm
      _ ≤ (2 * (m : ℝ) ^ 2) / δ := div_le_div_of_nonneg_left (by positivity) hδ0 hδ1
  have hlog_ge : Real.log 8 ≤ Real.log (2 * ((m : ℝ) ^ 2) / δ) :=
    Real.log_le_log (by norm_num) hnum_ge
  have hrat_le : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hnum_le : 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / δ ≤ 4 * (2 * ((m : ℝ) ^ 2) / δ) := by
    rw [show 4 * (2 * ((m : ℝ) ^ 2) / δ) = 2 * (4 * (m : ℝ) ^ 2) / δ by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_le (by norm_num)) hδ0.le
  calc
    Real.log (2 * ((m + 1 : ℕ) : ℝ) ^ 2 / δ)
      ≤ Real.log (4 * (2 * ((m : ℝ) ^ 2) / δ)) :=
        Real.log_le_log (by positivity) hnum_le
    _ = Real.log 4 + Real.log (2 * ((m : ℝ) ^ 2) / δ) :=
        Real.log_mul (by norm_num) hden_pos.ne'
    _ ≤ 3 * Real.log (2 * ((m : ℝ) ^ 2) / δ) + Real.log (2 * ((m : ℝ) ^ 2) / δ) := by
        have hlog4_le : Real.log 4 ≤ 3 * Real.log 8 := by
          rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 8) 3]
          exact Real.log_le_log (by norm_num) (by norm_num)
        linarith
    _ = 4 * Real.log (2 * ((m : ℝ) ^ 2) / δ) := by ring

/-- Under the dyadic epoch schedule `dyadicTau` ($\tau_m = 2^m - 1$) and parametric estimation
rate $\xi(n, \zeta) = \frac{c_1 + c_2 \log(1/\zeta)}{n}$ ($c_1 \ge 0$, $c_2 > 0$), the learning
rate ratio condition $\gamma_m \le 2\gamma_{m+1}$ holds unconditionally across all epochs
$m \ge 2$ whenever $\delta \in (0, 1]$. -/
theorem dyadic_parametric_gamma_ratio
    (K : ℕ) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) (hm : 2 ≤ m) :
    igwLearningRate K (fun n ζ ↦ (c₁ + c₂ * Real.log (1 / ζ)) / n) δ dyadicTau m ≤
      2 * igwLearningRate K (fun n ζ ↦ (c₁ + c₂ * Real.log (1 / ζ)) / n)
        δ dyadicTau (m + 1) := by
  let ξ : ℕ → ℝ → ℝ := fun n ζ ↦ (c₁ + c₂ * Real.log (1 / ζ)) / n
  have hm1_pos : 1 ≤ m - 1 := by omega
  rw [show m = (m - 1) + 1 by omega,
    igwLearningRate_succ K ξ δ dyadicTau hm1_pos,
    igwLearningRate_succ K ξ δ dyadicTau (by omega)]
  rw [show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega]
  rw [mul_left_comm 2 (Real.sqrt (1 / 8))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (1 / 8 : ℝ))
  have htwo : 2 * Real.sqrt ((K : ℝ) / ξ (dyadicTau m - dyadicTau (m - 1))
      (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))) =
      Real.sqrt (4 * ((K : ℝ) / ξ (dyadicTau m - dyadicTau (m - 1))
        (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [htwo]
  refine Real.sqrt_le_sqrt ?_
  have hbatch1 := dyadicTau_batch_size hm1_pos
  rw [show m - 1 - 1 = m - 2 by omega] at hbatch1
  rw [dyadicTau_batch_size (by omega : 1 ≤ m), hbatch1]
  have hlog_num : Real.log (1 / (δ / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))) =
      Real.log (2 * ((m + 1 : ℕ) : ℝ) ^ 2 / δ) := by rw [one_div_div]
  have hlog_den : Real.log (1 / (δ / (2 * ((m : ℕ) : ℝ) ^ 2))) =
      Real.log (2 * ((m : ℕ) : ℝ) ^ 2 / δ) := by rw [one_div_div]
  have hlog_bound := log_div_log_le_four_of_two_le hδ0 hδ1 hm
  have hden_pos : 0 < Real.log (2 * ((m : ℝ) ^ 2) / δ) := by
    have h1 : (8 : ℝ) ≤ 2 * (m : ℝ) ^ 2 / δ := by
      have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have h2 : (8 : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
      calc
        (8 : ℝ) ≤ 2 * (m : ℝ) ^ 2 := h2
        _ = (2 * (m : ℝ) ^ 2) / 1 := (div_one _).symm
        _ ≤ (2 * (m : ℝ) ^ 2) / δ := div_le_div_of_nonneg_left (by positivity) hδ0 hδ1
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 8)).trans_le (Real.log_le_log (by norm_num) h1)
  have hpow : ((2 : ℝ) ^ (m - 1)) = 2 * ((2 : ℝ) ^ (m - 2)) := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
    subst hk
    simp [pow_succ']
  dsimp only [ξ]
  rw [hlog_num, hlog_den]
  push_cast
  rw [hpow]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hlog_num_pos : 0 < Real.log (2 * ((m : ℝ) + 1) ^ 2 / δ) := by
    have h1 : (8 : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 / δ := by
      have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have h2 : (8 : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by nlinarith
      calc
        (8 : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 := h2
        _ = (2 * ((m : ℝ) + 1) ^ 2) / 1 := (div_one _).symm
        _ ≤ (2 * ((m : ℝ) + 1) ^ 2) / δ := div_le_div_of_nonneg_left (by positivity) hδ0 hδ1
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 8)).trans_le (Real.log_le_log (by norm_num) h1)
  rw [← mul_div_assoc 4 (K : ℝ), div_le_div_iff₀ (by positivity) (by positivity)]
  have hlog_le' : Real.log (2 * ((m : ℝ) + 1) ^ 2 / δ) ≤
      4 * Real.log (2 * (m : ℝ) ^ 2 / δ) := by exact_mod_cast hlog_bound
  have hnum_bound : c₁ + c₂ * Real.log (2 * ((m : ℝ) + 1) ^ 2 / δ) ≤
      4 * (c₁ + c₂ * Real.log (2 * (m : ℝ) ^ 2 / δ)) := by nlinarith
  calc
    (K : ℝ) * ((c₁ + c₂ * Real.log (2 * ((m : ℝ) + 1) ^ 2 / δ)) / (2 * (2 : ℝ) ^ (m - 2)))
      ≤ (K : ℝ) * (4 * (c₁ + c₂ * Real.log (2 * (m : ℝ) ^ 2 / δ)) /
          (1 * (2 : ℝ) ^ (m - 2))) := by
          gcongr
          norm_num
    _ = 4 * (K : ℝ) * ((c₁ + c₂ * Real.log (2 * (m : ℝ) ^ 2 / δ)) / (2 : ℝ) ^ (m - 2)) := by
          ring

/-- Deterministic dyadic-schedule regret guarantee (`Theorem 1` under `dyadicTau`
$\tau_m = 2^m - 1$). -/
theorem hteigw_dyadic_regret_bound
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ)
    {M : ℕ} (hM1 : 1 ≤ M)
    {gHat : ℕ → X → A → ℝ}
    (hgHat1 : gHat 1 = 0)
    (hgHat : ∀ m, 1 ≤ m → m ≤ M → IsBoundedMeasurableModel (gHat m))
    (hξ_pos : ∀ m, 1 ≤ m → m < M →
      0 < ξ (2 ^ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m → m < M →
      igwLearningRate (Fintype.card A) ξ δConf dyadicTau m ≤
        2 * igwLearningRate (Fintype.card A) ξ δConf dyadicTau (m + 1))
    (hReg : ∀ m, (hm1' : 1 ≤ m) → (hmM' : m < M) →
      rLossExcessRiskCanonical D
        (hteigwKernel (gHat m) (hgHat m hm1' (Nat.le_of_lt hmM')).measurable
          (igwLearningRate (Fintype.card A) ξ δConf dyadicTau m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δConf dyadicTau m))
        (gHat (m + 1)) ≤
      2 * ξ (2 ^ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (p : ℕ → Kernel X A) [∀ m, IsMarkovKernel (p m)]
    (hp : ∀ m, (hm1 : 1 ≤ m) → (hmM : m ≤ M) →
      p m = hteigwKernel (gHat m) (hgHat m hm1 hmM).measurable
        (igwLearningRate (Fintype.card A) ξ δConf dyadicTau m)
        (igwLearningRate_nonneg (Fintype.card A) ξ δConf dyadicTau m))
    {C_safe B : ℝ}
    (hPostSafe : ∀ t, 2 ^ M - 1 < t →
      roundCondRegret D dyadicTau strictMono_dyadicTau p t ≤ C_safe * √((Fintype.card A : ℝ) * B))
    (T : ℕ) :
    cumCondRegret D dyadicTau strictMono_dyadicTau p T ≤
      1 +
        (2 + 5.15) * ∑ t ∈ Finset.Icc 2 (min T (2 ^ M - 1)),
          √(8 * (Fintype.card A : ℝ) *
            ξ (2 ^ (epochOfRound dyadicTau strictMono_dyadicTau t - 2))
              (δConf / (2 * ((epochOfRound dyadicTau strictMono_dyadicTau t : ℕ) : ℝ) ^ 2))) +
        C_safe * √((Fintype.card A : ℝ) * B) * ((T - min T (2 ^ M - 1) : ℕ) : ℝ) := by
  have hξ_pos' : ∀ m, 1 ≤ m → m < M →
      0 < ξ (dyadicTau m - dyadicTau (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
    intro m hm1 hmM
    rw [dyadicTau_batch_size hm1]
    exact hξ_pos m hm1 hmM
  have hReg' : ∀ m, (hm1' : 1 ≤ m) → (hmM' : m < M) →
      rLossExcessRiskCanonical D
        (hteigwKernel (gHat m) (hgHat m hm1' (Nat.le_of_lt hmM')).measurable
          (igwLearningRate (Fintype.card A) ξ δConf dyadicTau m)
          (igwLearningRate_nonneg (Fintype.card A) ξ δConf dyadicTau m))
        (gHat (m + 1)) ≤
      2 * ξ (dyadicTau m - dyadicTau (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
    intro m hm1' hmM'
    rw [dyadicTau_batch_size hm1']
    exact hReg m hm1' hmM'
  have hPostSafe' : ∀ t, dyadicTau M < t →
      roundCondRegret D dyadicTau strictMono_dyadicTau p t ≤
        C_safe * √((Fintype.card A : ℝ) * B) := by
    intro t ht
    rw [dyadicTau_def] at ht
    exact hPostSafe t ht
  have hgen := hteigw_general_regret_bound D dyadicTau dyadicTau_zero strictMono_dyadicTau ξ δConf
    hM1 hgHat1 hgHat hξ_pos' hγ_ratio hReg' p hp hPostSafe' T
  rw [dyadicTau_one, dyadicTau_def M] at hgen
  have hsum_eq :
      ∑ t ∈ Finset.Icc (1 + 1) (min T (2 ^ M - 1)),
        √(8 * (Fintype.card A : ℝ) *
          ξ (dyadicTau (epochOfRound dyadicTau strictMono_dyadicTau t - 1) -
              dyadicTau (epochOfRound dyadicTau strictMono_dyadicTau t - 2))
            (δConf / (2 * ((epochOfRound dyadicTau strictMono_dyadicTau t : ℕ) : ℝ) ^ 2))) =
      ∑ t ∈ Finset.Icc 2 (min T (2 ^ M - 1)),
        √(8 * (Fintype.card A : ℝ) *
          ξ (2 ^ (epochOfRound dyadicTau strictMono_dyadicTau t - 2))
            (δConf / (2 * ((epochOfRound dyadicTau strictMono_dyadicTau t : ℕ) : ℝ) ^ 2))) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    have hm2 : 2 ≤ epochOfRound dyadicTau strictMono_dyadicTau t :=
      two_le_epochOfRound dyadicTau dyadicTau_zero strictMono_dyadicTau
        (by rw [dyadicTau_one]; exact ht.1)
    have hm1 : 1 ≤ epochOfRound dyadicTau strictMono_dyadicTau t - 1 := by omega
    have hbatch := dyadicTau_batch_size hm1
    rw [show epochOfRound dyadicTau strictMono_dyadicTau t - 1 - 1 =
      epochOfRound dyadicTau strictMono_dyadicTau t - 2 by omega] at hbatch
    rw [hbatch]
  simpa only [hsum_eq, Nat.cast_one] using hgen

/-- Full probabilistic dyadic-schedule trajectory regret guarantee (`Theorem 1` under
`dyadicTau` $\tau_m = 2^m - 1$) on `hteigwTrajMeasure`. -/
theorem hteigw_dyadic_traj_regret_bound
    {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ))
    (h𝒢_bm : ∀ g ∈ 𝒢, IsBoundedMeasurableModel g)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (C₀ : ℝ)
    {δConf : ℝ} (hδConf_pos : 0 < δConf) (hδConf_le : δConf ≤ 2)
    (horacle_mem : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ 𝒟 : Fin n → X × A × unitInterval, oracle n 𝒟 ∈ 𝒢)
    (horacle_rate : ∀ (p : Kernel X A) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
      ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
        1 - ENNReal.ofReal ζ ≤
          (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
            {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
              ξ n ζ + C₀ * rLossMisspecification D 𝒢})
    (hξ_pos : ∀ m, 1 ≤ m →
      0 < ξ (2 ^ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))
    (hγ_ratio : ∀ m, 2 ≤ m →
      igwLearningRate (Fintype.card A) ξ δConf dyadicTau m ≤
        2 * igwLearningRate (Fintype.card A) ξ δConf dyadicTau (m + 1))
    {C_safe δSafe : ℝ} (hC_safe : 0 ≤ C_safe) (hδSafe : 0 ≤ δSafe)
    (hsafety_bound :
      hteigwTrajMeasure D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
        safetyCheck hSafetyMeas ξ δConf
        {ω | ω ∈ eventReg D 𝒢 dyadicTau oracle hOracleMeas safetyCheck ξ δConf C₀ →
          (∀ t : ℕ, 1 ≤ t →
            (epochOfRound dyadicTau strictMono_dyadicTau t : WithTop ℕ) ≤
              safeThresholdEpoch ξ δConf dyadicTau C₀ (rLossMisspecification D 𝒢) + 1 →
            isSafeThrough safetyCheck ω (t - 1)) ∧
          (∀ t : ℕ, 1 ≤ t →
            safeThresholdEpoch ξ δConf dyadicTau C₀ (rLossMisspecification D 𝒢) + 1 <
              (epochOfRound dyadicTau strictMono_dyadicTau t : WithTop ℕ) →
            trajCondRoundRegret D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
              safetyCheck ξ δConf ω t ≤
              C_safe * √((Fintype.card A : ℝ) * rLossMisspecification D 𝒢))}ᶜ ≤
        ENNReal.ofReal δSafe)
    (T : ℕ) {δAz : ℝ} (hδAz_pos : 0 < δAz) (hδAz_le : δAz ≤ 2) :
    1 - ENNReal.ofReal (δConf / 2 + δAz / 2 + δSafe) ≤
      hteigwTrajMeasure D dyadicTau dyadicTau_zero strictMono_dyadicTau oracle hOracleMeas
        safetyCheck hSafetyMeas ξ δConf
        {ω | realizedCumRegret D T ω ≤
          Real.sqrt (8 * (T : ℝ) * Real.log (2 / δAz)) +
            1 +
            (2 + 5.15) * ∑ t ∈ Finset.Icc 2 T,
              √(8 * (Fintype.card A : ℝ) *
                ξ (2 ^ (epochOfRound dyadicTau strictMono_dyadicTau t - 2))
                  (δConf / (2 * ((epochOfRound dyadicTau strictMono_dyadicTau t : ℕ) : ℝ) ^ 2))) +
            C_safe * √((Fintype.card A : ℝ) * rLossMisspecification D 𝒢) * (T : ℝ)} := by
  have hξ_pos' : ∀ m, 1 ≤ m →
      0 < ξ (dyadicTau m - dyadicTau (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
    intro m hm
    rw [dyadicTau_batch_size hm]
    exact hξ_pos m hm
  have hmain := hteigw_traj_regret_bound D 𝒢 h𝒢_bm dyadicTau dyadicTau_zero strictMono_dyadicTau
    oracle hOracleMeas safetyCheck hSafetyMeas ξ C₀ hδConf_pos hδConf_le horacle_mem horacle_rate
    hξ_pos' hγ_ratio hC_safe hδSafe hsafety_bound T hδAz_pos hδAz_le
  have hsum_eq :
      ∑ t ∈ Finset.Icc (dyadicTau 1 + 1) T,
        √(8 * (Fintype.card A : ℝ) *
          ξ (dyadicTau (epochOfRound dyadicTau strictMono_dyadicTau t - 1) -
              dyadicTau (epochOfRound dyadicTau strictMono_dyadicTau t - 2))
            (δConf / (2 * ((epochOfRound dyadicTau strictMono_dyadicTau t : ℕ) : ℝ) ^ 2))) =
      ∑ t ∈ Finset.Icc 2 T,
        √(8 * (Fintype.card A : ℝ) *
          ξ (2 ^ (epochOfRound dyadicTau strictMono_dyadicTau t - 2))
            (δConf / (2 * ((epochOfRound dyadicTau strictMono_dyadicTau t : ℕ) : ℝ) ^ 2))) := by
    rw [dyadicTau_one]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    have hm2 : 2 ≤ epochOfRound dyadicTau strictMono_dyadicTau t :=
      two_le_epochOfRound dyadicTau dyadicTau_zero strictMono_dyadicTau
        (by rw [dyadicTau_one]; exact ht.1)
    have hbatch := dyadicTau_batch_size
      (by omega : 1 ≤ epochOfRound dyadicTau strictMono_dyadicTau t - 1)
    rw [show epochOfRound dyadicTau strictMono_dyadicTau t - 1 - 1 =
      epochOfRound dyadicTau strictMono_dyadicTau t - 2 by omega] at hbatch
    rw [hbatch]
  rw [hsum_eq, dyadicTau_one, Nat.cast_one] at hmain
  exact hmain

end DyadicSchedule

/-! ### 4. Union Bounds and Verified Source Index Errata -/

section UnionBoundAndErrata

/-- Finite-horizon union bound: for any $M \ge 1$ and $\delta \ge 0$,
$\sum_{m = 1}^{M} \frac{\delta}{2 m^2} \le \delta\big(1 - \frac{1}{2M}\big) \le \delta$. -/
theorem union_bound_inv_sq_le {δ : ℝ} (hδ : 0 ≤ δ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, δ / (2 * (m : ℝ) ^ 2) ≤ δ := by
  have htel : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (2 * (m : ℝ) ^ 2) ≤ 1 - 1 / (2 * (M : ℝ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
        norm_num
    | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (fun hmem ↦ by rw [Finset.mem_Icc] at hmem; omega)]
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hstep : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / (2 * (k : ℝ)) - 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
  calc
    ∑ m ∈ Finset.Icc 1 M, δ / (2 * (m : ℝ) ^ 2)
      = δ * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (2 * (m : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
    _ ≤ δ * (1 - 1 / (2 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (htel M hM) hδ
    _ ≤ δ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hδ
          have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
          linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < 2 * M)]
    _ = δ := mul_one δ

/-- Verification of the batch-index typo in Appendix B.9 of
`arXiv:2203.16668v2`: under `dyadicTau` ($\tau_m = 2^m - 1$) at round $t = 4$ (epoch $m(4) = 3$),
the display equations evaluate $\tau_{m(t)-1} - \tau_{m(t)-1} = 0$, whereas the true preceding
batch length in Algorithm 1 and `Theorem 1` is $\tau_{m(4)-1} - \tau_{m(4)-2} = 2$. -/
theorem erratum_appendix_b9_batch_index :
    epochOfRound dyadicTau strictMono_dyadicTau 4 = 3 ∧
      dyadicTau (3 - 1) - dyadicTau (3 - 1) = 0 ∧
      dyadicTau (3 - 1) - dyadicTau (3 - 2) = 2 := by
  refine ⟨?_, rfl, rfl⟩
  rw [epochOfRound_eq_iff dyadicTau dyadicTau_zero strictMono_dyadicTau (by decide) (by decide)]
  decide

/-- Verification of the confidence-index mismatch in Appendix B.4 (`Lemma 1`,
) of `arXiv:2203.16668v2`: for $\delta > 0$ with
$\delta' = \delta / 2$, the unshifted Basel series $\sum_{m=1}^{\infty} \frac{\delta'}{m^2} =
\frac{\pi^2}{12}\delta$ strictly exceeds $\delta / 2$ (needed for the $(1-\delta/2) + (1-\delta/2)$
union bound in Appendix B.9), whereas Algorithm 1's shifted index $\frac{\delta'}{(m+1)^2}$ sums to
$(\frac{\pi^2}{6} - 1)\frac{\delta}{2} < \frac{\delta}{2}$. -/
theorem erratum_lemma1_confidence_index {δ : ℝ} (hδ : 0 < δ) :
    δ / 2 < (∑' m : ℕ, if 1 ≤ m then (δ / 2) / (m : ℝ) ^ 2 else 0) ∧
      (∑' m : ℕ, if 1 ≤ m then (δ / 2) / ((m + 1 : ℕ) : ℝ) ^ 2 else 0) < δ / 2 := by
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two
  have hsum1 : HasSum (fun m : ℕ ↦ if 1 ≤ m then (δ / 2) / (m : ℝ) ^ 2 else 0)
      ((δ / 2) * (Real.pi ^ 2 / 6)) := by
    have hmul := hzeta.mul_left (δ / 2)
    refine hmul.congr_fun fun m ↦ ?_
    cases m with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      simp only [hk, ↓reduceIte]
      ring
  have hshift1 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    rw [← hasSum_nat_add_iff' 1] at hzeta
    simpa [Finset.sum_range_one] using hzeta
  have hshift2 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    rw [← hasSum_nat_add_iff' 1] at hshift1
    simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_pow, div_one] at hshift1
    exact hshift1.congr_fun fun k ↦ by push_cast; ring
  have hsum2 : HasSum (fun m : ℕ ↦ if 1 ≤ m then (δ / 2) / ((m + 1 : ℕ) : ℝ) ^ 2 else 0)
      ((δ / 2) * (Real.pi ^ 2 / 6 - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, show ¬(1 ≤ 0) by omega, ↓reduceIte, sub_zero]
    refine (hshift2.mul_left (δ / 2)).congr_fun fun k ↦ ?_
    have hk1 : 1 ≤ k + 1 := by omega
    simp only [hk1, ↓reduceIte]
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by norm_cast
    rw [hcast]
    ring
  rw [hsum1.tsum_eq, hsum2.tsum_eq]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hgt_one : 1 < Real.pi ^ 2 / 6 := by nlinarith
  have hlt_one : Real.pi ^ 2 / 6 - 1 < 1 := by nlinarith
  constructor <;> nlinarith

end UnionBoundAndErrata

end Papers.arxiv_2203_16668
