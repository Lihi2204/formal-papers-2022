module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyang Xiong, Fangshuo Liao, Anastasios
   Kyrillidis, "Strong Lottery Ticket Hypothesis with $\varepsilon$--perturbation",
   arXiv:2210.16589 (v1), https://arxiv.org/abs/2210.16589. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16589.SubsetSumConcentration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.Concentration.SequentialChernoff
import PaperLib.Probability.Martingale.Azuma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# High-Probability Bounds for $\varepsilon$-Perturbed Random Subset Sum (Theorem 1)

Formalizes the Phase 1 sequential Chernoff analysis, Phase 2 potential-function Azuma–Hoeffding
analysis, main exponential tail bounds (Theorem 1), and Appendix A Hoeffding bounds (the
$\varepsilon > 1$ exact-approximation regime and Phase 3 step) from Section 4 and Appendix A of
Xiong, Liao, and Kyrillidis (`arXiv:2210.16589v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_16589.growthRate`, `Papers.arxiv_2210_16589.phase1_bound`,
  `Papers.arxiv_2210_16589.phase1_bound_half`: Phase 1 multiplicative growth rate
  $\beta = 5/4 + \varepsilon/2$ and sequential Chernoff bounds for $\tilde{p}_{K_1} \ge 1/4$.
- `Papers.arxiv_2210_16589.stepRatio`, `Papers.arxiv_2210_16589.stepRatio_bounds`,
  `Papers.arxiv_2210_16589.stepRatio_sub_half_abs_le`: normalized one-step ratio $Z_{k+1}$ and
  its bounded-difference estimates.
- `Papers.arxiv_2210_16589.psiBase`, `Papers.arxiv_2210_16589.psiPotential`,
  `Papers.arxiv_2210_16589.psiBase_step_ge`, `Papers.arxiv_2210_16589.psiPotential_step_ge`:
  piecewise-$C^1$ potential function $\psi$ dominating the normalized step ratio.
- `Papers.arxiv_2210_16589.phase2_bound`, `Papers.arxiv_2210_16589.phase2_bound_half`:
  Phase 2 Azuma–Hoeffding bounds driving $\tilde{p}_{K_1 + K_2}$ from $1/4$ to $1 - \eta$.
- `Papers.arxiv_2210_16589.perturbed_rssp_bound_coveredFraction`,
  `Papers.arxiv_2210_16589.perturbed_rssp_bound`,
  `Papers.arxiv_2210_16589.perturbed_rssp_bound_paper`,
  `Papers.arxiv_2210_16589.perturbed_rssp_bound_coveredFraction_half`,
  `Papers.arxiv_2210_16589.perturbed_rssp_bound_half`: Theorem 1 exponential tail bounds for uniform
  $2\eta$-approximability of $[-1/2, 1/2]$.
- `Papers.arxiv_2210_16589.hoeffding_rsspMeasure_sum`,
  `Papers.arxiv_2210_16589.eps_gt_one_exact_approx`,
  `Papers.arxiv_2210_16589.phase3_deterministic_step`,
  `Papers.arxiv_2210_16589.phase3_hoeffding_failure_prob`,
  `Papers.arxiv_2210_16589.phase3_hoeffding_step`: Hoeffding concentration bounds for
  Appendix A ($\varepsilon > 1$ regime and Phase 3).

## Source correspondence

- `sample_paper.tex`, Section 4 Theorem 1, Appendix A Theorem 3 (restating Theorem 1, L606–613),
  Appendix A $\varepsilon > 1$ exact-approximation regime (L600–604), Appendix A.1 Lemma 5
  (L745–782, `phase1_bound`), Appendix A.2 Lemmas 6–7 and Phase 2 Azuma bound (L784–881,
  `stepRatio_bounds`, `psiBase_step_ge`, `psiPotential_step_ge`, `phase2_bound`), and Appendix A.3
  Phase 3 step (L883–896; `perturbed_rssp_bound` supersedes Appendix A.3 without needing $K_3$
  extra candidates, while `phase3_hoeffding_failure_prob` and `phase3_hoeffding_step` state the
  valid two-sided Hoeffding bound for the standalone $K_3$-sum).

## Formalization Notes

See `README.md#formalization-notes` Item 1 and
`Papers/arxiv_2210_16589/ErrataSubsetSum.lean` (`erratum_eps_gt_one_hoeffding_ineq`,
`erratum_eps_gt_one_hoeffding_claim`) for the Appendix A $\varepsilon > 1$ Hoeffding bound
discrepancy (repaired in `eps_gt_one_exact_approx`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

public section

namespace Papers.arxiv_2210_16589

/-! ### Phase 1: Growth up to `1 / 4` (Appendix A.1) -/

section Phase1

/-- Per-step multiplicative growth factor $\beta(\varepsilon) = 5/4 + \varepsilon/2$ in Phase 1. -/
noncomputable def growthRate (ε : ℝ) : ℝ :=
  5 / 4 + ε / 2

theorem growthRate_def (ε : ℝ) : growthRate ε = 5 / 4 + ε / 2 := by
  rfl

theorem one_lt_growthRate {ε : ℝ} (hε : 0 ≤ ε) : 1 < growthRate ε := by
  rw [growthRate_def]
  linarith

theorem log_growthRate_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < Real.log (growthRate ε) :=
  Real.log_pos (one_lt_growthRate hε)

private noncomputable def phase1StepInd (n : ℕ) (ε η : ℝ) (j : ℕ) (x : Fin n → ℝ) : ℝ :=
  if h : j < n then
    if (5 / 4) * coveredFraction (prefixProj j n (Nat.le_of_lt h) x) ε η + (1 / 8) * ε ≤
        coveredFraction (prefixProj (j + 1) n h x) ε η then 1 else 0
  else 0

private noncomputable def phase1StepNat (n : ℕ) (ε η : ℝ) (j : ℕ) (x : Fin n → ℝ) : ℕ :=
  if h : j < n then
    if (5 / 4) * coveredFraction (prefixProj j n (Nat.le_of_lt h) x) ε η + (1 / 8) * ε ≤
        coveredFraction (prefixProj (j + 1) n h x) ε η then 1 else 0
  else 0

private lemma phase1StepInd_eq_cast (n : ℕ) (ε η : ℝ) (j : ℕ) (x : Fin n → ℝ) :
    phase1StepInd n ε η j x = (phase1StepNat n ε η j x : ℝ) := by
  dsimp only [phase1StepInd, phase1StepNat]
  split_ifs <;> simp

private lemma phase1_growth_pow_le {n K₁ : ℕ} (hK₁ : K₁ ≤ n) {ε η : ℝ}
    (hε : 0 ≤ ε) (hη0 : 0 < η) (hη8 : η < 1 / 8) (x : Fin n → ℝ)
    (hlow : coveredFraction (prefixProj K₁ n hK₁ x) ε η ≤ 1 / 4) :
    ∀ k (hk : k ≤ K₁),
      2 * η * (growthRate ε) ^ (∑ j ∈ Finset.range k, phase1StepNat n ε η j x) ≤
        coveredFraction (prefixProj k n (hk.trans hK₁) x) ε η := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one]
    rw [coveredFraction_prefixProj_zero ε hη0.le x, min_eq_right (by linarith)]
  | succ k ih =>
    intro hk
    have hk_le : k ≤ K₁ := Nat.le_of_succ_le hk
    have hkn : k < n := Nat.lt_of_succ_le (hk.trans hK₁)
    have hpk_le : coveredFraction (prefixProj k n (Nat.le_of_lt hkn) x) ε η ≤ 1 / 4 :=
      (coveredFraction_prefixProj_mono hk_le hK₁ hε η x).trans hlow
    have hih := ih hk_le
    rw [Finset.sum_range_succ]
    by_cases hstep :
        (5 / 4) * coveredFraction (prefixProj k n (Nat.le_of_lt hkn) x) ε η + (1 / 8) * ε ≤
          coveredFraction (prefixProj (k + 1) n hkn x) ε η
    · have hnat : phase1StepNat n ε η k x = 1 := by
        simp only [phase1StepNat, hkn, ↓reduceDIte, hstep, ↓reduceIte]
      rw [hnat, pow_succ]
      have hreassoc : 2 * η * ((growthRate ε) ^ (∑ j ∈ Finset.range k, phase1StepNat n ε η j x) *
          growthRate ε) =
          growthRate ε * (2 * η * (growthRate ε) ^
            (∑ j ∈ Finset.range k, phase1StepNat n ε η j x)) := by ring
      rw [hreassoc]
      have hmul : growthRate ε *
          (2 * η * (growthRate ε) ^ (∑ j ∈ Finset.range k, phase1StepNat n ε η j x)) ≤
          growthRate ε * coveredFraction (prefixProj k n (Nat.le_of_lt hkn) x) ε η :=
        mul_le_mul_of_nonneg_left hih (by linarith [one_lt_growthRate hε])
      have hlin : growthRate ε * coveredFraction (prefixProj k n (Nat.le_of_lt hkn) x) ε η ≤
          (5 / 4) * coveredFraction (prefixProj k n (Nat.le_of_lt hkn) x) ε η + (1 / 8) * ε := by
        rw [growthRate_def]; nlinarith
      exact hmul.trans (hlin.trans hstep)
    · have hnat : phase1StepNat n ε η k x = 0 := by
        simp only [phase1StepNat, hkn, ↓reduceDIte, hstep, ↓reduceIte]
      rw [hnat, add_zero]
      exact hih.trans (coveredFraction_prefixProj_mono (Nat.le_succ k) (hk.trans hK₁) hε η x)

private lemma phase1_sum_stepInd_le {n K₁ : ℕ} (hK₁ : K₁ ≤ n) {ε η : ℝ}
    (hε : 0 ≤ ε) (hη0 : 0 < η) (hη8 : η < 1 / 8) (x : Fin n → ℝ)
    (hlow : coveredFraction (prefixProj K₁ n hK₁ x) ε η < 1 / 4) :
    ∑ j ∈ Finset.range K₁, phase1StepInd n ε η j x ≤
      Real.log (1 / η) / Real.log (growthRate ε) := by
  set m : ℕ := ∑ j ∈ Finset.range K₁, phase1StepNat n ε η j x
  have hsum_eq : ∑ j ∈ Finset.range K₁, phase1StepInd n ε η j x = (m : ℝ) := by
    simp_rw [phase1StepInd_eq_cast, m, Nat.cast_sum]
  rw [hsum_eq, le_div_iff₀ (log_growthRate_pos hε)]
  have hpow := phase1_growth_pow_le hK₁ hε hη0 hη8 x hlow.le K₁ le_rfl
  have hpow_le : (growthRate ε) ^ m ≤ 1 / η := by
    have h1 : 2 * η * (growthRate ε) ^ m ≤ 1 / 4 := hpow.trans hlow.le
    have h2 : (growthRate ε) ^ m ≤ 1 / (8 * η) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact h2.trans (by rw [div_le_div_iff₀ (by positivity) hη0]; linarith)
  have hlog := Real.log_le_log (pow_pos (by linarith [one_lt_growthRate hε]) m) hpow_le
  rwa [Real.log_pow] at hlog

private lemma phase1_chernoff_core {n K₁ : ℕ} (hK₁ : K₁ ≤ n) {ε η δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hδ : 0 ≤ δ)
    (hK₁_ge : Real.log (1 / η) / Real.log (growthRate ε) ≤ (1 / 6 - δ) * (K₁ : ℝ)) :
    (rsspMeasure n).real {x | coveredFraction (prefixProj K₁ n hK₁ x) ε η < 1 / 4} ≤
      Real.exp (-(K₁ : ℝ) * δ ^ 2 / (2 * (1 / 6))) := by
  by_cases hη8 : 1 / 8 ≤ η
  · have hempty : {x : Fin n → ℝ | coveredFraction (prefixProj K₁ n hK₁ x) ε η < 1 / 4} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have h0 := coveredFraction_prefixProj_mono (Nat.zero_le K₁) hK₁ hε0 η x
      rw [coveredFraction_prefixProj_zero ε hη0.le x] at h0
      exact (le_min (by norm_num) (by linarith)).trans h0
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · push Not at hη8
    let A : ℕ → Set (Fin n → ℝ) := fun k => match k with
      | 0 => Set.univ
      | j + 1 => if h : j < n then
          {x | coveredFraction (prefixProj j n (Nat.le_of_lt h) x) ε η ≤ 1 / 4} else ∅
    have hA_anti : ∀ j, A (j + 1) ⊆ A j := by
      rintro (_ | m)
      · exact subset_univ _
      · dsimp only [A]
        by_cases hmn : m + 1 < n
        · have hm : m < n := Nat.lt_of_succ_lt hmn
          simp only [hmn, hm, ↓reduceDIte]
          exact fun x hx =>
            (coveredFraction_prefixProj_mono (Nat.le_succ m) (Nat.le_of_lt hmn) hε0 η x).trans
              (mem_ofPred_eq.mp hx)
        · simp only [hmn, ↓reduceDIte]; exact empty_subset _
    have hA_meas : ∀ j, MeasurableSet[rsspFiltration n j] (A (j + 1)) := by
      intro j; dsimp only [A]
      by_cases h : j < n
      · simp only [h, ↓reduceDIte]
        exact ((measurable_coveredFraction hε0 η).comp
          (measurable_prefixProj_filtration (Nat.le_of_lt h))) measurableSet_Iic
      · simp only [h, ↓reduceDIte]
        exact @MeasurableSet.empty _ (rsspFiltration n j)
    let J : ℕ → (Fin n → ℝ) → ℝ := phase1StepInd n ε η
    have hJ_meas : ∀ j, StronglyMeasurable[rsspFiltration n (j + 1)] (J j) := by
      intro j
      by_cases h : j < n
      · have hJ_eq : J j =
            {x : Fin n → ℝ |
              (5 / 4) * coveredFraction (prefixProj j n (Nat.le_of_lt h) x) ε η + (1 / 8) * ε ≤
                coveredFraction (prefixProj (j + 1) n h x) ε η}.indicator (fun _ => (1 : ℝ)) := by
          ext x; simp [J, phase1StepInd, h, Set.indicator]
        rw [hJ_eq]
        have hpk : Measurable[rsspFiltration n (j + 1)]
            (fun x : Fin n → ℝ => coveredFraction (prefixProj j n (Nat.le_of_lt h) x) ε η) :=
          ((measurable_coveredFraction hε0 η).comp
            (measurable_prefixProj_filtration (Nat.le_of_lt h))).mono
            ((rsspFiltration n).mono (Nat.le_succ j)) le_rfl
        have hpk1 : Measurable[rsspFiltration n (j + 1)]
            (fun x : Fin n → ℝ => coveredFraction (prefixProj (j + 1) n h x) ε η) :=
          (measurable_coveredFraction hε0 η).comp (measurable_prefixProj_filtration h)
        have hset : MeasurableSet[rsspFiltration n (j + 1)]
            {x : Fin n → ℝ |
              (5 / 4) * coveredFraction (prefixProj j n (Nat.le_of_lt h) x) ε η + (1 / 8) * ε ≤
                coveredFraction (prefixProj (j + 1) n h x) ε η} :=
          @measurableSet_le _ _ _ _ _ (rsspFiltration n (j + 1)) _ _ _ _ _
            ((hpk.const_mul (5 / 4)).add_const ((1 / 8) * ε)) hpk1
        exact stronglyMeasurable_const.indicator hset
      · have hJ_eq : J j = fun _ => (0 : ℝ) := by ext x; simp [J, phase1StepInd, h]
        rw [hJ_eq]
        exact stronglyMeasurable_const
    have hJ01 : ∀ j, ∀ᵐ x ∂(rsspMeasure n), J j x ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      refine ae_of_all _ fun x => ?_
      dsimp only [J, phase1StepInd]
      split_ifs <;> norm_num
    have hcond : ∀ j < K₁, ∀ᵐ x ∂(rsspMeasure n),
        x ∈ A (j + 1) → (1 / 6 : ℝ) ≤ (rsspMeasure n)[J j | rsspFiltration n j] x := by
      intro j hj
      have hjn : j < n := Nat.lt_of_lt_of_le hj hK₁
      have hJ_eq : J j = Set.indicator
          {y : Fin n → ℝ |
            (5 / 4) * coveredFraction (prefixProj j n (Nat.le_of_lt hjn) y) ε η + (1 / 8) * ε ≤
              coveredFraction (prefixProj (j + 1) n hjn y) ε η} 1 := by
        ext y
        simp [J, phase1StepInd, hjn, Set.indicator]
      rw [hJ_eq]
      filter_upwards [growth_prob_bound hjn hε0 hε1 hη0.le] with x hx hA
      have hx_le : coveredFraction (prefixProj j n (Nat.le_of_lt hjn) x) ε η ≤ 1 / 4 := by
        simp only [A, hjn, ↓reduceDIte, mem_ofPred_eq] at hA
        exact hA
      exact hx hx_le
    have hsub : {x : Fin n → ℝ | coveredFraction (prefixProj K₁ n hK₁ x) ε η < 1 / 4} ⊆
        A K₁ ∩ {x | ∑ j ∈ Finset.range K₁, J j x ≤ (1 / 6 - δ) * (K₁ : ℝ)} := by
      intro x hx
      have hx' : coveredFraction (prefixProj K₁ n hK₁ x) ε η < 1 / 4 := mem_ofPred_eq.mp hx
      refine ⟨?_, (phase1_sum_stepInd_le hK₁ hε0 hη0 hη8 x hx').trans hK₁_ge⟩
      cases K₁ with
      | zero => exact Set.mem_univ x
      | succ m =>
        have hmn : m < n := Nat.lt_of_succ_le hK₁
        simp only [A, hmn, ↓reduceDIte, mem_ofPred_eq]
        exact (coveredFraction_prefixProj_mono (Nat.le_succ m) hK₁ hε0 η x).trans hx'.le
    exact (measureReal_mono hsub).trans
      (ProbabilityTheory.measureReal_stopped_sum_range_le_le_exp
        (ℋ := fun k => rsspFiltration n k) (fun j => (rsspFiltration n).mono (Nat.le_succ j))
        (fun j => (rsspFiltration n).le j) rfl hA_anti hA_meas hJ_meas hJ01
        (by norm_num) (by norm_num) hδ K₁ hcond)

/-- Phase 1 exponential tail bound: if $K_1 \ge 36 \log(1/\eta) / \log(5/4 + \varepsilon/2)$, then
$\mathbb{P}(\tilde{p}_{K_1} < 1/4) \le \exp(-K_1 / 18)$. -/
theorem phase1_bound {n K₁ : ℕ} (hK₁ : K₁ ≤ n) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η)
    (hK₁_ge : 36 * (Real.log (1 / η) / Real.log (5 / 4 + ε / 2)) ≤ (K₁ : ℝ)) :
    (rsspMeasure n).real {x | coveredFraction (prefixProj K₁ n hK₁ x) ε η < 1 / 4} ≤
      Real.exp (-(K₁ : ℝ) / 18) := by
  have hge : Real.log (1 / η) / Real.log (growthRate ε) ≤ (1 / 6 - 5 / 36) * (K₁ : ℝ) := by
    rw [growthRate_def]
    linarith
  refine (phase1_chernoff_core hK₁ hε0 hε1 hη0 (by norm_num : (0 : ℝ) ≤ 5 / 36) hge).trans ?_
  refine Real.exp_le_exp.mpr ?_
  have hcalc : -(K₁ : ℝ) * (5 / 36) ^ 2 / (2 * (1 / 6)) = -(K₁ : ℝ) * (25 / 432) := by ring
  rw [hcalc]
  have hK1_nn : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg K₁
  linarith

/-- Phase 1 exponential tail bound with explicit prefactor `1 / 2`: if
$K_1 \ge 72 \log(1/\eta) / \log(5/4 + \varepsilon/2)$, then
$\mathbb{P}(\tilde{p}_{K_1} < 1/4) \le \frac{1}{2} \exp(-K_1 / 18)$. -/
theorem phase1_bound_half {n K₁ : ℕ} (hK₁ : K₁ ≤ n) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η)
    (hK₁_ge : 72 * (Real.log (1 / η) / Real.log (5 / 4 + ε / 2)) ≤ (K₁ : ℝ)) :
    (rsspMeasure n).real {x | coveredFraction (prefixProj K₁ n hK₁ x) ε η < 1 / 4} ≤
      (1 / 2) * Real.exp (-(K₁ : ℝ) / 18) := by
  by_cases hη8 : 1 / 8 ≤ η
  · have hempty : {x : Fin n → ℝ | coveredFraction (prefixProj K₁ n hK₁ x) ε η < 1 / 4} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have h0 := coveredFraction_prefixProj_mono (Nat.zero_le K₁) hK₁ hε0 η x
      rw [coveredFraction_prefixProj_zero ε hη0.le x] at h0
      exact (le_min (by norm_num) (by linarith)).trans h0
    rw [hempty, measureReal_empty]
    positivity
  · push Not at hη8
    have hK₁_50' : (50 : ℝ) ≤ (K₁ : ℝ) := by
      have hexp2 : Real.exp 2 < 8 := by
        have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos (1 : ℝ)]
      have h8_lt : (8 : ℝ) < 1 / η := by
        rw [lt_div_iff₀ hη0]; linarith
      have hlog_inv : 2 < Real.log (1 / η) := by
        rw [← Real.log_exp 2]
        exact Real.log_lt_log (Real.exp_pos 2) (hexp2.trans h8_lt)
      have hlog_den_pos : 0 < Real.log (5 / 4 + ε / 2) := log_growthRate_pos hε0
      have hlog_den_lt : Real.log (5 / 4 + ε / 2) < 3 / 4 := by
        rw [← Real.log_exp (3 / 4)]
        refine Real.log_lt_log (by linarith) ?_
        have h := Real.add_one_lt_exp (show (3 / 4 : ℝ) ≠ 0 by norm_num)
        linarith
      have hdiv_gt : (8 / 3 : ℝ) < Real.log (1 / η) / Real.log (5 / 4 + ε / 2) := by
        rw [lt_div_iff₀ hlog_den_pos]
        nlinarith
      linarith
    have hge : Real.log (1 / η) / Real.log (growthRate ε) ≤ (1 / 6 - 11 / 72) * (K₁ : ℝ) := by
      rw [growthRate_def]
      linarith
    refine (phase1_chernoff_core hK₁ hε0 hε1 hη0 (by norm_num : (0 : ℝ) ≤ 11 / 72) hge).trans ?_
    have hhalf : (1 / 2 : ℝ) * Real.exp (-(K₁ : ℝ) / 18) =
        Real.exp (-Real.log 2 + -(K₁ : ℝ) / 18) := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hhalf]
    refine Real.exp_le_exp.mpr ?_
    have hcalc : -(K₁ : ℝ) * (11 / 72) ^ 2 / (2 * (1 / 6)) = -(K₁ : ℝ) * (121 / 1728) := by ring
    rw [hcalc]
    have hlog2 := Real.log_two_lt_d9
    linarith

end Phase1

/-! ### Phase 2: Potential function and Azuma–Hoeffding concentration -/

section Phase2

/-- Normalized one-step increment
$Z_{k+1} = (p_{k+1} - p_k) / ((1 - p_k) \min(1, p_k + \varepsilon))$. -/
noncomputable def stepRatio (p_k p_next ε : ℝ) : ℝ :=
  (p_next - p_k) / ((1 - p_k) * min 1 (p_k + ε))

theorem stepRatio_def (p_k p_next ε : ℝ) :
    stepRatio p_k p_next ε = (p_next - p_k) / ((1 - p_k) * min 1 (p_k + ε)) := by
  rfl

/-- Deterministic bounds $0 \le Z_{k+1} \le 2 / (1 + \varepsilon)$ for the normalized one-step
increment `stepRatio`. -/
theorem stepRatio_bounds {a b ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha1 : a < 1) (haε : 0 < a + ε) (hab : a ≤ b)
    (hb : b ≤ min 1 (2 * a + ε)) :
    0 ≤ stepRatio a b ε ∧ stepRatio a b ε ≤ 2 / (1 + ε) := by
  rw [stepRatio_def]
  have h1ma : 0 < 1 - a := sub_pos.mpr ha1
  have hmin_pos : 0 < min 1 (a + ε) := lt_min zero_lt_one haε
  have hden_pos : 0 < (1 - a) * min 1 (a + ε) := mul_pos h1ma hmin_pos
  refine ⟨div_nonneg (sub_nonneg.mpr hab) hden_pos.le, ?_⟩
  rw [div_le_div_iff₀ hden_pos (by linarith : (0 : ℝ) < 1 + ε)]
  have hb1 : b ≤ 1 := hb.trans (min_le_left _ _)
  have hb2 : b ≤ 2 * a + ε := hb.trans (min_le_right _ _)
  rcases le_total (a + ε) 1 with hle1 | hge1
  · rw [min_eq_right hle1]
    rcases le_total a ((1 - ε) / 2) with hmid | hmid
    · have hnum : b - a ≤ a + ε := by linarith
      have hfac : 1 + ε ≤ 2 * (1 - a) := by linarith
      nlinarith
    · have hnum : b - a ≤ 1 - a := by linarith
      have hfac : 1 + ε ≤ 2 * (a + ε) := by linarith
      nlinarith
  · rw [min_eq_left hge1, mul_one]
    have hnum : b - a ≤ 1 - a := by linarith
    nlinarith

/-- Centered increment bound $|Z_{k+1} - 1/2| \le (3 - \varepsilon) / (2 (1 + \varepsilon))$. -/
theorem stepRatio_sub_half_abs_le {a b ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha1 : a < 1) (haε : 0 < a + ε) (hab : a ≤ b)
    (hb : b ≤ min 1 (2 * a + ε)) :
    |stepRatio a b ε - 1 / 2| ≤ (3 - ε) / (2 * (1 + ε)) := by
  obtain ⟨hz0, hz1⟩ := stepRatio_bounds hε0 hε1 ha1 haε hab hb
  have hpos : 0 < 2 * (1 + ε) := by linarith
  rw [abs_le]
  constructor
  · have h1 : -(3 - ε) / (2 * (1 + ε)) ≤ -(1 / 2 : ℝ) := by
      rw [div_le_iff₀ hpos]
      linarith
    have hneg : -((3 - ε) / (2 * (1 + ε))) = -(3 - ε) / (2 * (1 + ε)) := by ring
    linarith
  · have h2 : 2 / (1 + ε) - 1 / 2 = (3 - ε) / (2 * (1 + ε)) := by
      field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]
      ring
    linarith

/-- Base potential $\psi(p) = \frac{1}{1+\varepsilon}(\log(p+\varepsilon) - \log(1-p)) +
\frac{16}{3} p$ on $[1/4, 1 - \varepsilon]$. -/
noncomputable def psiBase (ε p : ℝ) : ℝ :=
  (1 / (1 + ε)) * (Real.log (p + ε) - Real.log (1 - p)) + (16 / 3) * p

theorem psiBase_def (ε p : ℝ) :
    psiBase ε p = (1 / (1 + ε)) * (Real.log (p + ε) - Real.log (1 - p)) + (16 / 3) * p := by
  rfl

/-- Piecewise-$C^1$ potential function extending $\psi$ across $1 - \varepsilon$ to $[1/4, 1)$. -/
noncomputable def psiPotential (ε p : ℝ) : ℝ :=
  if p ≤ 1 - ε then psiBase ε p
  else -Real.log (1 - p) + (ε / (1 + ε)) * Real.log ε + (16 / 3) * p

theorem psiPotential_def (ε p : ℝ) :
    psiPotential ε p =
      if p ≤ 1 - ε then psiBase ε p
      else -Real.log (1 - p) + (ε / (1 + ε)) * Real.log ε + (16 / 3) * p := by
  rfl

private lemma hasDerivAt_psiBase {ε p : ℝ} (hε : 0 ≤ ε) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (psiBase ε) (1 / ((p + ε) * (1 - p)) + 16 / 3) p := by
  have hpε : p + ε ≠ 0 := by linarith
  have h1mp : 1 - p ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => Real.log (t + ε)) (1 / (p + ε)) p :=
    ((hasDerivAt_id p).add_const ε).log hpε
  have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - p)) p :=
    ((hasDerivAt_id p).const_sub (1 : ℝ)).log h1mp
  have hlin : HasDerivAt (fun t : ℝ => (16 / 3 : ℝ) * t) (16 / 3) p := by
    simpa using (hasDerivAt_id p).const_mul (16 / 3 : ℝ)
  have h3 := ((h1.sub h2).const_mul (1 / (1 + ε))).add hlin
  have hderiv_eq : (1 / (1 + ε)) * (1 / (p + ε) - -1 / (1 - p)) + 16 / 3 =
      1 / ((p + ε) * (1 - p)) + 16 / 3 := by
    field_simp [show (1 + ε : ℝ) ≠ 0 by linarith, hpε, h1mp]
    ring
  rw [hderiv_eq] at h3
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [psiBase_def])

/-- Potential increment lower bound for `psiBase` on $[1/4, 1)$:
$(b - a) / ((1 - a)(a + \varepsilon)) \le \psi(b) - \psi(a)$. -/
theorem psiBase_step_ge {ε a b : ℝ} (hε0 : 0 ≤ ε)
    (ha : 1 / 4 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    (b - a) / ((1 - a) * (a + ε)) ≤ psiBase ε b - psiBase ε a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn (psiBase ε) (Set.Icc a b) := fun x hx =>
      (hasDerivAt_psiBase hε0 (by linarith [hx.1])
        (by linarith [hx.2])).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (psiBase ε) (1 / ((x + ε) * (1 - x)) + 16 / 3) x := fun x hx =>
      hasDerivAt_psiBase hε0 (by linarith [hx.1]) (by linarith [hx.2])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (psiBase ε)
      (fun x => 1 / ((x + ε) * (1 - x)) + 16 / 3) hlt hcont hdiff
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hc_bound : 1 / ((1 - a) * (a + ε)) ≤ 1 / ((c + ε) * (1 - c)) + 16 / 3 := by
      have hc_pos : 0 < (c + ε) * (1 - c) := mul_pos (by linarith [hc.1]) (by linarith [hc.2])
      rcases le_total a ((1 - ε) / 2) with hmid | hmid
      · have hprod : 3 / 16 ≤ (1 - a) * (a + ε) := by
          have hid : (1 - a) * (a + ε) - 3 / 16 = (a - 1 / 4) * (3 / 4 - a) + ε * (1 - a) := by
            ring
          nlinarith
        have hinv : 1 / ((1 - a) * (a + ε)) ≤ 16 / 3 := by
          rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num : (0 : ℝ) < 3)]
          linarith
        have hpos : 0 ≤ 1 / ((c + ε) * (1 - c)) := div_nonneg zero_le_one hc_pos.le
        linarith
      · have hle_prod : (c + ε) * (1 - c) ≤ (1 - a) * (a + ε) := by
          have hid : (1 - a) * (a + ε) - (c + ε) * (1 - c) = (c - a) * (a + c - (1 - ε)) := by
            ring
          nlinarith [hc.1]
        linarith [one_div_le_one_div_of_le hc_pos hle_prod]
    have hdiff_eq : psiBase ε b - psiBase ε a =
        (1 / ((c + ε) * (1 - c)) + 16 / 3) * (b - a) := by
      rw [hslope, div_mul_cancel₀ _ hba_pos.ne']
    rw [hdiff_eq]
    simpa only [one_div_mul_eq_div] using mul_le_mul_of_nonneg_right hc_bound hba_pos.le

private lemma psiPotential_eq_upper {ε p : ℝ} (hε0 : 0 ≤ ε) (hp : 1 - ε ≤ p) :
    psiPotential ε p = -Real.log (1 - p) + (ε / (1 + ε)) * Real.log ε + (16 / 3) * p := by
  rw [psiPotential_def]
  split_ifs with hle
  · have hpeq : p = 1 - ε := le_antisymm hle hp
    subst hpeq
    rw [psiBase_def, show 1 - ε + ε = 1 by ring, show 1 - (1 - ε) = ε by ring, Real.log_one,
      zero_sub]
    field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]
    ring
  · rfl

private lemma psiPotential_step_ge_upper {ε a b : ℝ} (hε0 : 0 ≤ ε) (ha : 1 - ε ≤ a)
    (hab : a ≤ b) (hb1 : b < 1) :
    (b - a) / (1 - a) ≤ psiPotential ε b - psiPotential ε a := by
  rw [psiPotential_eq_upper hε0 ha, psiPotential_eq_upper hε0 (ha.trans hab)]
  have h1ma : 0 < 1 - a := by linarith
  have h1mb : 0 < 1 - b := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos h1mb h1ma)
  rw [Real.log_div h1mb.ne' h1ma.ne',
    show (1 - b) / (1 - a) - 1 = -((b - a) / (1 - a)) by field_simp [h1ma.ne']; ring] at hlog
  linarith

/-- Full piecewise potential step inequality
`stepRatio a b ε ≤ psiPotential ε b - psiPotential ε a` for $1/4 \le a \le b < 1$,
$0 \le \varepsilon$. -/
theorem psiPotential_step_ge {ε a b : ℝ} (hε0 : 0 ≤ ε)
    (ha : 1 / 4 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    stepRatio a b ε ≤ psiPotential ε b - psiPotential ε a := by
  rw [stepRatio_def]
  by_cases hb_le : b ≤ 1 - ε
  · have ha_le : a ≤ 1 - ε := hab.trans hb_le
    simp only [psiPotential_def, hb_le, ha_le, ↓reduceIte, min_eq_right (by linarith : a + ε ≤ 1)]
    exact psiBase_step_ge hε0 ha hab hb1
  · push Not at hb_le
    by_cases ha_ge : 1 - ε ≤ a
    · rw [min_eq_left (by linarith), mul_one]
      exact psiPotential_step_ge_upper hε0 ha_ge hab hb1
    · push Not at ha_ge
      set c : ℝ := 1 - ε
      have hc_le : c ≤ 1 - ε := le_rfl
      have ha_le : a ≤ 1 - ε := ha_ge.le
      have h1 : (c - a) / ((1 - a) * (a + ε)) ≤ psiPotential ε c - psiPotential ε a := by
        rw [psiPotential_def, psiPotential_def]
        simp only [hc_le, ha_le, ↓reduceIte]
        exact psiBase_step_ge hε0 ha ha_ge.le (by linarith)
      have h2 : (b - c) / (1 - c) ≤ psiPotential ε b - psiPotential ε c :=
        psiPotential_step_ge_upper hε0 le_rfl hb_le.le hb1
      have hprod_ge : ε ≤ (1 - a) * (a + ε) := by
        have hid : (1 - a) * (a + ε) - ε = a * (1 - ε - a) := by ring
        nlinarith
      have h2' : (b - c) / ((1 - a) * (a + ε)) ≤ (b - c) / (1 - c) := by
        rw [show 1 - c = ε by dsimp only [c]; ring]
        exact div_le_div_of_nonneg_left (by linarith) (by linarith) hprod_ge
      rw [min_eq_right (by linarith)]
      have hadd : (b - a) / ((1 - a) * (a + ε)) =
          (c - a) / ((1 - a) * (a + ε)) + (b - c) / ((1 - a) * (a + ε)) := by
        rw [← add_div]; congr 1; ring
      linarith

theorem psiPotential_mono {ε a b : ℝ} (hε0 : 0 ≤ ε)
    (ha : 1 / 4 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    psiPotential ε a ≤ psiPotential ε b := by
  have hstep := psiPotential_step_ge hε0 ha hab hb1
  have hnn : 0 ≤ stepRatio a b ε := by
    rw [stepRatio_def]
    exact div_nonneg (sub_nonneg.mpr hab)
      (mul_nonneg (by linarith) (le_min zero_le_one (by linarith)))
  linarith

theorem psiPotential_quarter_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    4 / 3 - Real.log 3 ≤ psiPotential ε (1 / 4) := by
  rw [psiPotential_def]
  split_ifs with hle
  · rw [psiBase_def]
    have hlog_ge : -Real.log 3 ≤ Real.log (1 / 4 + ε) - Real.log (1 - 1 / 4) := by
      have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log (1 / 4 + ε) :=
        Real.log_le_log (by norm_num) (by linarith)
      have h2 : Real.log (1 / 4 : ℝ) - Real.log (1 - 1 / 4 : ℝ) = -Real.log 3 := by
        rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, ← Real.log_div (by norm_num) (by norm_num),
          show (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ by norm_num, Real.log_inv]
      linarith
    have hmul : -Real.log 3 ≤ (1 / (1 + ε)) * (-Real.log 3) := by
      have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hfac : 1 / (1 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    have hmul2 : (1 / (1 + ε)) * (-Real.log 3) ≤
        (1 / (1 + ε)) * (Real.log (1 / 4 + ε) - Real.log (1 - 1 / 4)) :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    linarith
  · push Not at hle
    have hlog_le : Real.log (1 - 1 / 4 : ℝ) ≤ Real.log ε :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog_np : Real.log ε ≤ 0 := Real.log_nonpos hε0 hε1
    have hfac : ε / (1 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hmul : Real.log ε ≤ (ε / (1 + ε)) * Real.log ε := by nlinarith
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith

theorem psiPotential_le {ε p : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hp0 : 1 / 4 ≤ p) (hp1 : p < 1) :
    psiPotential ε p ≤ -Real.log (1 - p) + 16 / 3 := by
  rw [psiPotential_def]
  split_ifs with hle
  · rw [psiBase_def]
    have hlog_pε : Real.log (p + ε) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hlog_1mp : 0 ≤ -Real.log (1 - p) :=
      neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
    have hfac : 1 / (1 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h1 : (1 / (1 + ε)) * (Real.log (p + ε) - Real.log (1 - p)) ≤
        (1 / (1 + ε)) * (-Real.log (1 - p)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (1 / (1 + ε)) * (-Real.log (1 - p)) ≤ -Real.log (1 - p) := by nlinarith
    linarith
  · push Not at hle
    have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε0 hε1
    have hfac : 0 ≤ ε / (1 + ε) := div_nonneg hε0 (by linarith)
    have hmul : (ε / (1 + ε)) * Real.log ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfac hlogε
    linarith

private noncomputable def phase2Step (n K₁ : ℕ) (ε η : ℝ) (j : ℕ) (x : Fin n → ℝ) : ℝ :=
  if h : K₁ + j < n then
    let pk := coveredFraction (prefixProj (K₁ + j) n (Nat.le_of_lt h) x) ε η
    let pk1 := coveredFraction (prefixProj (K₁ + j + 1) n h x) ε η
    if 1 / 4 ≤ pk ∧ pk < 1 - η then stepRatio pk pk1 ε else 1 / 2
  else 1 / 2

private def shiftedRsspFiltration (n K₁ : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin n → ℝ)) where
  seq m := rsspFiltration n (K₁ + m)
  mono' _ _ hij := (rsspFiltration n).mono (Nat.add_le_add_left hij K₁)
  le' m := (rsspFiltration n).le (K₁ + m)

private lemma phase2_azuma_core {n K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ n) {ε η t : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1) (ht : 0 ≤ t)
    (hgap : Real.log (1 / η) + 6 ≤ (K₂ : ℝ) / 2 - t) :
    (rsspMeasure n).real
        {x | 1 / 4 ≤ coveredFraction (prefixProj K₁ n (Nat.le_trans (Nat.le_add_right K₁ K₂) hK) x)
            ε η ∧
          coveredFraction (prefixProj (K₁ + K₂) n hK x) ε η < 1 - η} ≤
      Real.exp (-t ^ 2 / (2 * (K₂ : ℝ) * ((3 - ε) / (2 * (1 + ε))) ^ 2)) := by
  let ℱ := shiftedRsspFiltration n K₁
  let Z : ℕ → (Fin n → ℝ) → ℝ := phase2Step n K₁ ε η
  let c : ℝ := (3 - ε) / (2 * (1 + ε))
  have hc_nn : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have hZ_meas : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Z j) := by
    intro j
    by_cases h : K₁ + j < n
    · let pk : (Fin n → ℝ) → ℝ :=
        fun x => coveredFraction (prefixProj (K₁ + j) n (Nat.le_of_lt h) x) ε η
      let pk1 : (Fin n → ℝ) → ℝ :=
        fun x => coveredFraction (prefixProj (K₁ + j + 1) n h x) ε η
      have hpk : Measurable[ℱ (j + 1)] pk :=
        ((measurable_coveredFraction hε0 η).comp
          (measurable_prefixProj_filtration (Nat.le_of_lt h))).mono
          (ℱ.mono (Nat.le_succ j)) le_rfl
      have hpk1 : Measurable[ℱ (j + 1)] pk1 :=
        (measurable_coveredFraction hε0 η).comp (measurable_prefixProj_filtration h)
      have hG : MeasurableSet[ℱ (j + 1)] {x : Fin n → ℝ | 1 / 4 ≤ pk x ∧ pk x < 1 - η} :=
        (hpk measurableSet_Ici).inter (hpk measurableSet_Iio)
      have hratio : Measurable[ℱ (j + 1)] (fun x => stepRatio (pk x) (pk1 x) ε) := by
        simp_rw [stepRatio_def]
        exact (hpk1.sub hpk).div
          ((measurable_const.sub hpk).mul (measurable_const.min (hpk.add_const ε)))
      have hZ_eq : Z j = fun x =>
          if x ∈ {y : Fin n → ℝ | 1 / 4 ≤ pk y ∧ pk y < 1 - η} then
            stepRatio (pk x) (pk1 x) ε
          else 1 / 2 := by
        ext x
        simp only [Z, phase2Step, h, ↓reduceDIte, pk, pk1, mem_ofPred_eq]
      rw [hZ_eq]
      exact (hratio.ite hG measurable_const).stronglyMeasurable
    · have hZ_eq : Z j = fun _ => (1 / 2 : ℝ) := by
        ext x
        simp only [Z, phase2Step, h, ↓reduceDIte]
      rw [hZ_eq]
      exact stronglyMeasurable_const
  have hZ_bdd : ∀ j x, |Z j x - 1 / 2| ≤ c := by
    intro j x
    dsimp only [Z, phase2Step]
    split_ifs with h hG
    · have hmono := coveredFraction_mono (prefixProj (K₁ + j + 1) n h x) hε0 η
      rw [init_prefixProj_succ h x] at hmono
      have hsucc := coveredFraction_succ_le (prefixProj (K₁ + j + 1) n h x) hε0 hη0.le
      rw [init_prefixProj_succ h x] at hsucc
      exact stepRatio_sub_half_abs_le hε0 hε1 (by linarith [hG.2]) (by linarith [hG.1])
        hmono hsucc
    · simpa using hc_nn
    · simpa using hc_nn
  have hZ_int : ∀ j, Integrable (Z j) (rsspMeasure n) := fun j =>
    Integrable.of_bound ((hZ_meas j).mono (ℱ.le (j + 1))).aestronglyMeasurable (c + 1 / 2)
      (ae_of_all _ fun x => by
        have h1 := abs_le.mp (hZ_bdd j x)
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩)
  have hZ_ge : ∀ j, (fun _ => (1 / 2 : ℝ)) ≤ᵐ[rsspMeasure n] (rsspMeasure n)[Z j | ℱ j] := by
    intro j
    by_cases h : K₁ + j < n
    · let pk : (Fin n → ℝ) → ℝ :=
        fun x => coveredFraction (prefixProj (K₁ + j) n (Nat.le_of_lt h) x) ε η
      let pk1 : (Fin n → ℝ) → ℝ :=
        fun x => coveredFraction (prefixProj (K₁ + j + 1) n h x) ε η
      let G : Set (Fin n → ℝ) := {x | 1 / 4 ≤ pk x ∧ pk x < 1 - η}
      have hpk_meas : Measurable[ℱ j] pk :=
        (measurable_coveredFraction hε0 η).comp
          (measurable_prefixProj_filtration (Nat.le_of_lt h))
      have hpk1_meas : Measurable pk1 :=
        (measurable_coveredFraction hε0 η).comp (measurable_prefixProj (K₁ + j + 1) n h)
      have hG_meas : MeasurableSet[ℱ j] G :=
        (hpk_meas measurableSet_Ici).inter (hpk_meas measurableSet_Iio)
      let w : (Fin n → ℝ) → ℝ :=
        G.indicator (fun x => ((1 - pk x) * min 1 (pk x + ε))⁻¹)
      have hw_meas : StronglyMeasurable[ℱ j] w :=
        (((measurable_const.sub hpk_meas).mul
          (measurable_const.min (hpk_meas.add_const ε))).inv.indicator hG_meas).stronglyMeasurable
      have hZ_decomp : Z j = w * (pk1 - pk) + Gᶜ.indicator (fun _ => (1 / 2 : ℝ)) := by
        ext x
        change (if h' : K₁ + j < n then
            if 1 / 4 ≤ pk x ∧ pk x < 1 - η then stepRatio (pk x) (pk1 x) ε else 1 / 2
          else 1 / 2) = w x * (pk1 x - pk x) + Gᶜ.indicator (fun _ => (1 / 2 : ℝ)) x
        simp only [h, ↓reduceDIte]
        by_cases hx : x ∈ G
        · have hx' : 1 / 4 ≤ pk x ∧ pk x < 1 - η := mem_ofPred_eq.mp hx
          have hnotGc : x ∉ Gᶜ := not_not.mpr hx
          dsimp only [w]
          simp only [hx', and_self, ↓reduceIte]
          rw [indicator_of_mem hx, indicator_of_notMem hnotGc, add_zero,
            stepRatio_def, div_eq_inv_mul]
        · have hx' : ¬(1 / 4 ≤ pk x ∧ pk x < 1 - η) := by simpa only [G, mem_ofPred_eq] using hx
          dsimp only [w]
          simp only [hx', ↓reduceIte]
          rw [indicator_of_notMem hx, zero_mul, zero_add, indicator_of_mem hx]
      have hGc_int : Integrable (Gᶜ.indicator (fun _ => (1 / 2 : ℝ))) (rsspMeasure n) :=
        (integrable_const (1 / 2 : ℝ)).indicator (ℱ.le j _ hG_meas.compl)
      have hw_mul_int : Integrable (w * (pk1 - pk)) (rsspMeasure n) := by
        have heq : w * (pk1 - pk) = Z j - Gᶜ.indicator (fun _ => (1 / 2 : ℝ)) := by
          rw [hZ_decomp]; ext x; simp
        rw [heq]; exact (hZ_int j).sub hGc_int
      have hpk_int : Integrable pk (rsspMeasure n) :=
        Integrable.of_bound (hpk_meas.mono (ℱ.le j) le_rfl).aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (coveredFraction_nonneg _ _ _)]
            exact coveredFraction_le_one _ hε0 _)
      have hpk1_int : Integrable pk1 (rsspMeasure n) :=
        Integrable.of_bound hpk1_meas.aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (coveredFraction_nonneg _ _ _)]
            exact coveredFraction_le_one _ hε0 _)
      have hce_add := condExp_add hw_mul_int hGc_int (ℱ j)
      have hce_mul :=
        condExp_mul_of_stronglyMeasurable_left hw_meas hw_mul_int (hpk1_int.sub hpk_int)
      have hce_sub := condExp_sub hpk1_int hpk_int (ℱ j)
      have hce_pk : (rsspMeasure n)[pk | ℱ j] =ᵐ[rsspMeasure n] pk :=
        Filter.EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (ℱ.le j) hpk_meas.stronglyMeasurable hpk_int)
      have hce_Gc : (rsspMeasure n)[Gᶜ.indicator (fun _ => (1 / 2 : ℝ)) | ℱ j] =ᵐ[rsspMeasure n]
          Gᶜ.indicator (fun _ => (1 / 2 : ℝ)) :=
        Filter.EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (ℱ.le j)
            (stronglyMeasurable_const.indicator hG_meas.compl) hGc_int)
      have hce_succ := condExp_coveredFraction_succ h hε0 hη0.le
      rw [hZ_decomp]
      filter_upwards [hce_add, hce_mul, hce_sub, hce_pk, hce_Gc, hce_succ]
        with x h1 h2 h3 h4 h5 h6
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at h1 h2 h3
      have h6' : (rsspMeasure n)[pk1 | ℱ j] x =
          pk x + (1 / 2) * (1 - pk x) * min 1 (pk x + ε) := h6
      rw [h1, h2, h3, h6', h4, h5]
      by_cases hx : x ∈ G
      · have hx' : 1 / 4 ≤ pk x ∧ pk x < 1 - η := mem_ofPred_eq.mp hx
        set d : ℝ := (1 - pk x) * min 1 (pk x + ε)
        have hden_ne : d ≠ 0 :=
          (mul_pos (by linarith [hx'.2]) (lt_min zero_lt_one (by linarith [hx'.1]))).ne'
        dsimp only [w]
        rw [indicator_of_mem hx, indicator_of_notMem (not_not.mpr hx), add_zero,
          show pk x + (1 / 2) * (1 - pk x) * min 1 (pk x + ε) - pk x = d * (1 / 2) by
            dsimp only [d]; ring, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
      · dsimp only [w]
        rw [indicator_of_notMem hx, zero_mul, zero_add, indicator_of_mem hx]
    · have hZ_eq : Z j = fun _ => (1 / 2 : ℝ) := by
        ext x; simp only [Z, phase2Step, h, ↓reduceDIte]
      rw [hZ_eq, condExp_const (ℱ.le j)]
  have hsubmart : Submartingale
      (fun m x => (∑ j ∈ Finset.range m, Z j x) - (m : ℝ) * (1 / 2)) ℱ (rsspMeasure n) :=
    MeasureTheory.submartingale_sum_sub_mul_of_condExp_ge hZ_meas hZ_int hZ_ge
  have hstep_bdd : ∀ j < K₂, ∀ᵐ x ∂(rsspMeasure n),
      |((∑ i ∈ Finset.range (j + 1), Z i x) - ((j + 1 : ℕ) : ℝ) * (1 / 2)) -
        ((∑ i ∈ Finset.range j, Z i x) - (j : ℝ) * (1 / 2))| ≤ c := fun j _ =>
    ae_of_all _ fun x => by
      rw [show ((∑ i ∈ Finset.range (j + 1), Z i x) - ((j + 1 : ℕ) : ℝ) * (1 / 2)) -
          ((∑ i ∈ Finset.range j, Z i x) - (j : ℝ) * (1 / 2)) = Z j x - 1 / 2 by
        rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; ring]
      exact hZ_bdd j x
  have hsub_ev :
      {x : Fin n → ℝ |
          1 / 4 ≤ coveredFraction (prefixProj K₁ n (Nat.le_trans (Nat.le_add_right K₁ K₂) hK) x)
              ε η ∧
            coveredFraction (prefixProj (K₁ + K₂) n hK x) ε η < 1 - η} ⊆
      {x | ((∑ j ∈ Finset.range K₂, Z j x) - (K₂ : ℝ) * (1 / 2)) -
          ((∑ j ∈ Finset.range 0, Z j x) - ((0 : ℕ) : ℝ) * (1 / 2)) ≤ -t} := by
    intro x hx
    obtain ⟨hx_lo, hx_hi⟩ := mem_ofPred_eq.mp hx
    simp only [mem_ofPred_eq, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul,
      sub_self, sub_zero]
    have htel : ∀ m (hm : m ≤ K₂),
        ∑ j ∈ Finset.range m, Z j x ≤
          psiPotential ε (coveredFraction (prefixProj (K₁ + m) n (Nat.le_trans
            (Nat.add_le_add_left hm K₁) hK) x) ε η) -
            psiPotential ε (coveredFraction (prefixProj K₁ n
              (Nat.le_trans (Nat.le_add_right K₁ K₂) hK) x) ε η) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm_le : m ≤ K₂ := Nat.le_of_succ_le hm
        have hlt_n : K₁ + m < n := Nat.lt_of_succ_le (Nat.le_trans (Nat.add_le_add_left hm K₁) hK)
        have hlo_m : 1 / 4 ≤ coveredFraction (prefixProj (K₁ + m) n (Nat.le_of_lt hlt_n) x) ε η :=
          hx_lo.trans (coveredFraction_prefixProj_mono (Nat.le_add_right K₁ m) (Nat.le_of_lt hlt_n)
            hε0 η x)
        have hhi_m : coveredFraction (prefixProj (K₁ + m) n (Nat.le_of_lt hlt_n) x) ε η < 1 - η :=
          lt_of_le_of_lt
            (coveredFraction_prefixProj_mono (Nat.add_le_add_left hm_le K₁) hK hε0 η x) hx_hi
        have hhi_m1 : coveredFraction (prefixProj (K₁ + m + 1) n hlt_n x) ε η < 1 - η :=
          lt_of_le_of_lt
            (coveredFraction_prefixProj_mono (Nat.add_le_add_left hm K₁) hK hε0 η x) hx_hi
        have hZm : Z m x =
            stepRatio (coveredFraction (prefixProj (K₁ + m) n (Nat.le_of_lt hlt_n) x) ε η)
              (coveredFraction (prefixProj (K₁ + m + 1) n hlt_n x) ε η) ε := by
          simp only [Z, phase2Step, hlt_n, ↓reduceDIte, hlo_m, hhi_m, and_self, ↓reduceIte]
        have hmono_m : coveredFraction (prefixProj (K₁ + m) n (Nat.le_of_lt hlt_n) x) ε η ≤
            coveredFraction (prefixProj (K₁ + m + 1) n hlt_n x) ε η :=
          coveredFraction_prefixProj_mono (Nat.le_succ (K₁ + m)) hlt_n hε0 η x
        have hstep_m := psiPotential_step_ge hε0 hlo_m hmono_m (by linarith)
        rw [Finset.sum_range_succ, hZm]
        change _ ≤ psiPotential ε (coveredFraction (prefixProj (K₁ + m + 1) n hlt_n x) ε η) - _
        linarith [ih hm_le]
    have hsum_le := htel K₂ le_rfl
    have hlo_pK2 : 1 / 4 ≤ coveredFraction (prefixProj (K₁ + K₂) n hK x) ε η :=
      hx_lo.trans (coveredFraction_prefixProj_mono (Nat.le_add_right K₁ K₂) hK hε0 η x)
    have hpsi_hi := psiPotential_le hε0 hε1 hlo_pK2 (by linarith)
    have hpsi_lo := (psiPotential_quarter_ge hε0 hε1).trans
      (psiPotential_mono hε0 le_rfl hx_lo
        (by linarith [coveredFraction_prefixProj_mono (Nat.le_add_right K₁ K₂) hK hε0 η x]))
    have hlog_bound : -Real.log (1 - coveredFraction (prefixProj (K₁ + K₂) n hK x) ε η) ≤
        Real.log (1 / η) := by
      rw [one_div, Real.log_inv]
      exact neg_le_neg (Real.log_le_log hη0 (by linarith))
    have hlog3_le : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  exact (measureReal_mono hsub_ev).trans
    (hsubmart.measureReal_sub_le_neg_le_exp_const hc_nn K₂ hstep_bdd ht)

/-- Phase 2 Azuma–Hoeffding tail bound: if $K_2 \ge 8 \log(1/\eta)/(1 + \varepsilon) + 24$, then
$\mathbb{P}(\tilde{p}_{K_1} \ge 1/4 \wedge \tilde{p}_{K_1 + K_2} < 1 - \eta) \le
\exp(-K_2 (1 + \varepsilon)^2 / (8 (3 - \varepsilon)^2))$. -/
theorem phase2_bound {n K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ n) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hK₂_ge : 8 * Real.log (1 / η) / (1 + ε) + 24 ≤ (K₂ : ℝ)) :
    (rsspMeasure n).real
        {x | 1 / 4 ≤ coveredFraction (prefixProj K₁ n (Nat.le_trans (Nat.le_add_right K₁ K₂) hK) x)
            ε η ∧
          coveredFraction (prefixProj (K₁ + K₂) n hK x) ε η < 1 - η} ≤
      Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) := by
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη0).mpr hη1)
  have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) := by
    have : (0 : ℝ) < 8 * Real.log (1 / η) / (1 + ε) := by positivity
    linarith
  have hratio : Real.log (1 / η) ≤ 2 * Real.log (1 / η) / (1 + ε) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hmul8 : 8 * Real.log (1 / η) / (1 + ε) = 4 * (2 * Real.log (1 / η) / (1 + ε)) := by ring
  have hgap : Real.log (1 / η) + 6 ≤ (K₂ : ℝ) / 2 - (K₂ : ℝ) / 4 := by linarith
  refine (phase2_azuma_core hK hε0 hε1 hη0 hη1 (by positivity) hgap).trans ?_
  refine Real.exp_le_exp.mpr (le_of_eq ?_)
  field_simp [hK₂_pos.ne', show (1 + ε : ℝ) ≠ 0 by linarith, show (3 - ε : ℝ) ≠ 0 by linarith]
  ring

/-- Phase 2 Azuma–Hoeffding tail bound with explicit prefactor `1 / 2`: if
$K_2 \ge 16 \log(1/\eta)/(1 + \varepsilon) + 48$, then
$\mathbb{P}(\tilde{p}_{K_1} \ge 1/4 \wedge \tilde{p}_{K_1 + K_2} < 1 - \eta) \le
\frac{1}{2} \exp(-K_2 (1 + \varepsilon)^2 / (8 (3 - \varepsilon)^2))$. -/
theorem phase2_bound_half {n K₁ K₂ : ℕ} (hK : K₁ + K₂ ≤ n) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hK₂_ge : 16 * Real.log (1 / η) / (1 + ε) + 48 ≤ (K₂ : ℝ)) :
    (rsspMeasure n).real
        {x | 1 / 4 ≤ coveredFraction (prefixProj K₁ n (Nat.le_trans (Nat.le_add_right K₁ K₂) hK) x)
            ε η ∧
          coveredFraction (prefixProj (K₁ + K₂) n hK x) ε η < 1 - η} ≤
      (1 / 2) * Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) := by
  have hlog_pos : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη0).mpr hη1)
  have hK₂_48 : (48 : ℝ) ≤ (K₂ : ℝ) := by
    have : (0 : ℝ) < 16 * Real.log (1 / η) / (1 + ε) := by positivity
    linarith
  have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) := by linarith
  have hratio : Real.log (1 / η) ≤ 2 * Real.log (1 / η) / (1 + ε) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hmul16 : 16 * Real.log (1 / η) / (1 + ε) = 8 * (2 * Real.log (1 / η) / (1 + ε)) := by ring
  have hgap : Real.log (1 / η) + 6 ≤ (K₂ : ℝ) / 2 - (3 / 8) * (K₂ : ℝ) := by linarith
  refine (phase2_azuma_core hK hε0 hε1 hη0 hη1 (by positivity) hgap).trans ?_
  have hhalf : (1 / 2 : ℝ) * Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) =
      Real.exp (-Real.log 2 + -(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
  rw [hhalf]
  refine Real.exp_le_exp.mpr ?_
  have h3m_pos : 0 < 3 - ε := by linarith
  have hexp_eq : -((3 / 8) * (K₂ : ℝ)) ^ 2 / (2 * (K₂ : ℝ) * ((3 - ε) / (2 * (1 + ε))) ^ 2) =
      -(9 / 32) * (K₂ : ℝ) * ((1 + ε) ^ 2 / (3 - ε) ^ 2) := by
    field_simp [hK₂_pos.ne', show (1 + ε : ℝ) ≠ 0 by linarith, h3m_pos.ne']; ring
  rw [hexp_eq]
  have hsq : (1 / 9 : ℝ) ≤ (1 + ε) ^ 2 / (3 - ε) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) (sq_pos_of_pos h3m_pos)]; nlinarith
  have hdiff : (5 / 6 : ℝ) ≤ (5 / 32) * (K₂ : ℝ) * ((1 + ε) ^ 2 / (3 - ε) ^ 2) := by nlinarith
  have hlog2 := Real.log_two_lt_d9
  have hrewrite : -(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2) =
      -(1 / 8) * (K₂ : ℝ) * ((1 + ε) ^ 2 / (3 - ε) ^ 2) := by
    field_simp [h3m_pos.ne']
  rw [hrewrite]
  linarith

end Phase2

/-! ### Perturbed random subset sum probability bounds -/

section Theorem1

private lemma coveredFraction_tail_union_bound {K₁ K₂ : ℕ} {ε η p₁ p₂ : ℝ} (hε0 : 0 ≤ ε)
    (h1 : (rsspMeasure (K₁ + K₂)).real
        {x | coveredFraction (prefixProj K₁ (K₁ + K₂) (Nat.le_add_right K₁ K₂) x) ε η < 1 / 4} ≤
      p₁)
    (h2 : (rsspMeasure (K₁ + K₂)).real
        {x | 1 / 4 ≤ coveredFraction (prefixProj K₁ (K₁ + K₂) (Nat.le_add_right K₁ K₂) x) ε η ∧
          coveredFraction (prefixProj (K₁ + K₂) (K₁ + K₂) le_rfl x) ε η < 1 - η} ≤ p₂) :
    1 - p₂ - p₁ ≤ (rsspMeasure (K₁ + K₂)).real {x | 1 - η ≤ coveredFraction x ε η} := by
  let B : Set (Fin (K₁ + K₂) → ℝ) := {x | coveredFraction x ε η < 1 - η}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt (measurable_coveredFraction hε0 η) measurable_const
  have hcompl : {x : Fin (K₁ + K₂) → ℝ | 1 - η ≤ coveredFraction x ε η} = Bᶜ := by
    ext x; simp [B]
  have hB_sub : B ⊆
      {x | coveredFraction (prefixProj K₁ (K₁ + K₂) (Nat.le_add_right K₁ K₂) x) ε η < 1 / 4} ∪
      {x | 1 / 4 ≤ coveredFraction (prefixProj K₁ (K₁ + K₂) (Nat.le_add_right K₁ K₂) x) ε η ∧
        coveredFraction (prefixProj (K₁ + K₂) (K₁ + K₂) le_rfl x) ε η < 1 - η} := by
    intro x hx
    have hx' : coveredFraction x ε η < 1 - η := mem_ofPred_eq.mp hx
    by_cases hlt :
        coveredFraction (prefixProj K₁ (K₁ + K₂) (Nat.le_add_right K₁ K₂) x) ε η < 1 / 4
    · exact Or.inl hlt
    · refine Or.inr ⟨not_lt.mp hlt, ?_⟩
      simpa only [prefixProj_self] using hx'
  have hB_bound : (rsspMeasure (K₁ + K₂)).real B ≤ p₁ + p₂ :=
    ((measureReal_mono hB_sub).trans (measureReal_union_le _ _)).trans (add_le_add h1 h2)
  rw [hcompl, probReal_compl_eq_one_sub hB_meas]
  linarith

/-- Measurable-event lower bound on the probability that $\tilde{p}_{K_1 + K_2} \ge 1 - \eta$. -/
theorem perturbed_rssp_bound_coveredFraction {K₁ K₂ : ℕ} {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hK₁_ge : 36 * (Real.log (1 / η) / Real.log (5 / 4 + ε / 2)) ≤ (K₁ : ℝ))
    (hK₂_ge : 8 * Real.log (1 / η) / (1 + ε) + 24 ≤ (K₂ : ℝ)) :
    1 - Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) -
        Real.exp (-(K₁ : ℝ) / 18) ≤
      (rsspMeasure (K₁ + K₂)).real {x | 1 - η ≤ coveredFraction x ε η} :=
  coveredFraction_tail_union_bound hε0
    (phase1_bound (Nat.le_add_right K₁ K₂) hε0 hε1 hη0 hK₁_ge)
    (phase2_bound le_rfl hε0 hε1 hη0 hη1 hK₂_ge)

/-- Exponential tail bound for $\varepsilon$-perturbed random subset sum: with $n = K_1 + K_2$
i.i.d. $\mathrm{Unif}[-1, 1]$ candidates, every $z \in [-1/2, 1/2]$ admits a $2\eta$-approximation
with $\varepsilon$-perturbation with probability at least
$1 - \exp(-K_2 (1 + \varepsilon)^2 / (8 (3 - \varepsilon)^2)) - \exp(-K_1 / 18)$. -/
theorem perturbed_rssp_bound {K₁ K₂ : ℕ} {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hK₁_ge : 36 * (Real.log (1 / η) / Real.log (5 / 4 + ε / 2)) ≤ (K₁ : ℝ))
    (hK₂_ge : 8 * Real.log (1 / η) / (1 + ε) + 24 ≤ (K₂ : ℝ)) :
    1 - Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) -
        Real.exp (-(K₁ : ℝ) / 18) ≤
      (rsspMeasure (K₁ + K₂)).real
        {x | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox x ε (2 * η) z} := by
  have hsub : {x : Fin (K₁ + K₂) → ℝ | 1 - η ≤ coveredFraction x ε η} ⊆
      {x | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox x ε (2 * η) z} :=
    fun x hx => forall_hasPerturbedSubsetApprox_two_mul_of_coveredFraction x hε0 hη0.le hη1 hx
  exact (perturbed_rssp_bound_coveredFraction hε0 hε1 hη0 hη1 hK₁_ge hK₂_ge).trans
    (measureReal_mono hsub)

/-- Three-term failure bound corollary of `perturbed_rssp_bound` with lower bound
$1 - \exp(-K_2(1+\varepsilon)^2/(8(3-\varepsilon)^2)) - \exp(-K_1/18) -
\exp(-\max\{\varepsilon,\eta\} K_1)$. -/
theorem perturbed_rssp_bound_paper {K₁ K₂ : ℕ} {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hK₁_ge : 36 * (Real.log (1 / η) / Real.log (5 / 4 + ε / 2)) ≤ (K₁ : ℝ))
    (hK₂_ge : 8 * Real.log (1 / η) / (1 + ε) + 24 ≤ (K₂ : ℝ)) :
    1 - Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) -
        Real.exp (-(K₁ : ℝ) / 18) - Real.exp (-max ε η * (K₁ : ℝ)) ≤
      (rsspMeasure (K₁ + K₂)).real
        {x | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox x ε (2 * η) z} := by
  have h := perturbed_rssp_bound hε0 hε1 hη0 hη1 hK₁_ge hK₂_ge
  have hpos := (Real.exp_pos (-max ε η * (K₁ : ℝ))).le
  linarith

/-- Measurable-event lower bound on $\mathbb{P}(\tilde{p}_{K_1 + K_2} \ge 1 - \eta)$ with
explicit prefactor `1 / 2` on the failure probability. -/
theorem perturbed_rssp_bound_coveredFraction_half {K₁ K₂ : ℕ} {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hK₁_ge : 72 * (Real.log (1 / η) / Real.log (5 / 4 + ε / 2)) ≤ (K₁ : ℝ))
    (hK₂_ge : 16 * Real.log (1 / η) / (1 + ε) + 48 ≤ (K₂ : ℝ)) :
    1 - (1 / 2) * (Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
        Real.exp (-(K₁ : ℝ) / 18)) ≤
      (rsspMeasure (K₁ + K₂)).real {x | 1 - η ≤ coveredFraction x ε η} := by
  have h := coveredFraction_tail_union_bound hε0
    (phase1_bound_half (Nat.le_add_right K₁ K₂) hε0 hε1 hη0 hK₁_ge)
    (phase2_bound_half le_rfl hε0 hε1 hη0 hη1 hK₂_ge)
  linarith

/-- Perturbed random subset sum bound with explicit prefactor `1 / 2` on the failure probability. -/
theorem perturbed_rssp_bound_half {K₁ K₂ : ℕ} {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hK₁_ge : 72 * (Real.log (1 / η) / Real.log (5 / 4 + ε / 2)) ≤ (K₁ : ℝ))
    (hK₂_ge : 16 * Real.log (1 / η) / (1 + ε) + 48 ≤ (K₂ : ℝ)) :
    1 - (1 / 2) * (Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
        Real.exp (-(K₁ : ℝ) / 18)) ≤
      (rsspMeasure (K₁ + K₂)).real
        {x | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox x ε (2 * η) z} := by
  have hsub : {x : Fin (K₁ + K₂) → ℝ | 1 - η ≤ coveredFraction x ε η} ⊆
      {x | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox x ε (2 * η) z} :=
    fun x hx => forall_hasPerturbedSubsetApprox_two_mul_of_coveredFraction x hε0 hη0.le hη1 hx
  exact (perturbed_rssp_bound_coveredFraction_half hε0 hε1 hη0 hη1 hK₁_ge hK₂_ge).trans
    (measureReal_mono hsub)

end Theorem1

/-! ### Hoeffding concentration bounds ($\varepsilon > 1$ and Phase 3) -/

section AppendixAHoeffding

private def coordStep (m : ℕ) (k : ℕ) (x : Fin m → ℝ) : ℝ :=
  if h : k < m then x ⟨k, h⟩ else 0

private lemma sum_coordStep_eq (m : ℕ) (x : Fin m → ℝ) :
    ∑ k ∈ Finset.range m, coordStep m k x = ∑ i : Fin m, x i := by
  have h1 : (∑ i : Fin m, x i) = ∑ i : Fin m, coordStep m i.val x :=
    Finset.sum_congr rfl fun i _ => by simp [coordStep, i.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => coordStep m k x) m]

/-- Two-sided Hoeffding inequality for the sum of `m` i.i.d. $\mathrm{Unif}[-1, 1]$ candidates. -/
theorem hoeffding_rsspMeasure_sum (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (rsspMeasure m).real {x | t ≤ |∑ i : Fin m, x i|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (m : ℝ))) := by
  let I : ℕ → (Fin m → ℝ) → ℝ := coordStep m
  have hI_lt : ∀ {k} (h : k < m), I k = fun x : Fin m → ℝ => x ⟨k, h⟩ := fun h => by
    ext x; simp [I, coordStep, h]
  have hI_ge : ∀ {k}, ¬k < m → I k = fun _ => (0 : ℝ) := fun h => by
    ext x; simp [I, coordStep, h]
  have hI_meas : ∀ k, StronglyMeasurable[rsspFiltration m (k + 1)] (I k) := fun k => by
    by_cases h : k < m
    · rw [hI_lt h]; exact (measurable_coord_rsspFiltration_succ h).stronglyMeasurable
    · rw [hI_ge h]; exact stronglyMeasurable_const
  have hI_int : ∀ k, Integrable (I k) (rsspMeasure m) := fun k => by
    by_cases h : k < m
    · rw [hI_lt h]; exact integrable_coord_rsspMeasure h
    · rw [hI_ge h]; exact integrable_zero _ _ _
  have hI_ce : ∀ k,
      (rsspMeasure m)[I k | rsspFiltration m k] =ᵐ[rsspMeasure m] fun _ => (0 : ℝ) := fun k => by
    by_cases h : k < m
    · rw [hI_lt h]; exact condExp_coord_rsspFiltration h
    · rw [hI_ge h, condExp_const ((rsspFiltration m).le k)]
  have hsubmart : Submartingale (fun k x => (∑ j ∈ Finset.range k, I j x) - (k : ℝ) * 0)
      (rsspFiltration m) (rsspMeasure m) :=
    MeasureTheory.submartingale_sum_sub_mul_of_condExp_ge hI_meas hI_int fun k => (hI_ce k).symm.le
  have hsupmart : Supermartingale (fun k x => (∑ j ∈ Finset.range k, I j x) - (k : ℝ) * 0)
      (rsspFiltration m) (rsspMeasure m) :=
    MeasureTheory.supermartingale_sum_sub_mul_of_condExp_le hI_meas hI_int fun k => (hI_ce k).le
  have hbdd : ∀ k < m, ∀ᵐ x ∂(rsspMeasure m),
      |((∑ j ∈ Finset.range (k + 1), I j x) - ((k + 1 : ℕ) : ℝ) * 0) -
        ((∑ j ∈ Finset.range k, I j x) - (k : ℝ) * 0)| ≤ 1 := fun k hk => by
    filter_upwards [ae_coord_mem_Icc_rsspMeasure hk] with x hx
    rw [show ((∑ j ∈ Finset.range (k + 1), I j x) - ((k + 1 : ℕ) : ℝ) * 0) -
        ((∑ j ∈ Finset.range k, I j x) - (k : ℝ) * 0) = x ⟨k, hk⟩ by
      simp [Finset.sum_range_succ, I, coordStep, hk], abs_le]
    exact hx
  have hlo := hsubmart.measureReal_sub_le_neg_le_exp_const zero_le_one m hbdd ht
  have hhi := hsupmart.measureReal_sub_ge_le_exp_const zero_le_one m hbdd ht
  simp only [mul_zero, sub_zero, Finset.range_zero, Finset.sum_empty, one_pow, mul_one] at hlo hhi
  have hsub : {x : Fin m → ℝ | t ≤ |∑ i : Fin m, x i|} ⊆
      {x | t ≤ ∑ j ∈ Finset.range m, I j x} ∪ {x | ∑ j ∈ Finset.range m, I j x ≤ -t} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    rw [sum_coordStep_eq]
    exact (le_abs.mp hx).imp id (fun h2 => by linarith)
  calc
    (rsspMeasure m).real {x | t ≤ |∑ i : Fin m, x i|}
        ≤ (rsspMeasure m).real ({x | t ≤ ∑ j ∈ Finset.range m, I j x} ∪
            {x | ∑ j ∈ Finset.range m, I j x ≤ -t}) := measureReal_mono hsub
    _ ≤ (rsspMeasure m).real {x | t ≤ ∑ j ∈ Finset.range m, I j x} +
          (rsspMeasure m).real {x | ∑ j ∈ Finset.range m, I j x ≤ -t} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (m : ℝ))) + Real.exp (-t ^ 2 / (2 * (m : ℝ))) :=
      add_le_add hhi hlo
    _ = 2 * Real.exp (-t ^ 2 / (2 * (m : ℝ))) := by ring

/-- Exact-approximation bound in the $\varepsilon > 1$ regime: if $\varepsilon > 1$ and
$m \varepsilon \ge 1$, then with probability at least $1 - 2 \exp(-m \varepsilon^2 / 8)$ every
$z \in [-1/2, 1/2]$ admits an exact ($\eta = 0$) $\varepsilon$-perturbed subset sum. -/
theorem eps_gt_one_exact_approx {ε : ℝ} (hε : 1 < ε) {m : ℕ} (hm : 1 ≤ (m : ℝ) * ε) :
    1 - 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8) ≤
      (rsspMeasure m).real
        {x | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox x ε 0 z} := by
  have hε0 : 0 < ε := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    by_contra hle
    have hm0 : (m : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg m)
    rw [hm0, zero_mul] at hm; linarith
  let B : Set (Fin m → ℝ) := {x | (m : ℝ) * ε / 2 < |∑ i : Fin m, x i|}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const <|
    continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
  have hB_bound : (rsspMeasure m).real B ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
    refine (measureReal_mono fun _ hx => mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hx))).trans
      ((hoeffding_rsspMeasure_sum m (by positivity)).trans_eq ?_)
    congr 2; field_simp [hm_pos.ne']; ring
  have hBc_sub : Bᶜ ⊆
      {x : Fin m → ℝ | ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox x ε 0 z} := by
    intro x hx z hz
    have hsum_le : |∑ i : Fin m, x i| ≤ (m : ℝ) * ε / 2 := not_lt.mp hx
    rw [hasPerturbedSubsetApprox_iff]
    refine ⟨fun _ => true, fun _ => (z - ∑ i : Fin m, x i) / (m : ℝ), ?_, ?_⟩
    · intro _
      dsimp only
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
      have hz_abs : |z| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
      have htri : |z - ∑ i : Fin m, x i| ≤ |z| + |∑ i : Fin m, x i| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le z (-(∑ i : Fin m, x i))
      linarith
    · rw [perturbedSubsetSum_def]
      have hval :
          (∑ i : Fin m, if true then x i + (z - ∑ j : Fin m, x j) / (m : ℝ) else 0) = z := by
        simp only [↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']; ring
      rw [hval, sub_self, abs_zero]
  have hcompl := probReal_compl_eq_one_sub (μ := rsspMeasure m) hB_meas
  exact (show 1 - 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8) ≤ (rsspMeasure m).real Bᶜ by linarith).trans
    (measureReal_mono hBc_sub)

/-- Deterministic perturbation covering step: if $|\sum_{i=1}^{K_3} \hat{x}_i| \le
(K_3 - 1)\varepsilon + \eta$ ($1 \le K_3$, $0 \le \eta \le \varepsilon$), then every
$d \in [-\varepsilon, \varepsilon]$ lies within $\eta$ of $\sum_{i=1}^{K_3} (\hat{x}_i +
\hat{y}_i)$ for some $\hat{y} \in [-\varepsilon, \varepsilon]^{K_3}$. -/
theorem phase3_deterministic_step {K₃ : ℕ} (hK₃ : 1 ≤ K₃) {ε η : ℝ}
    (hη0 : 0 ≤ η) (hηε : η ≤ ε) (x : Fin K₃ → ℝ)
    (hx : |∑ i : Fin K₃, x i| ≤ ((K₃ : ℝ) - 1) * ε + η) :
    ∀ d ∈ Set.Icc (-ε) ε, ∃ y : Fin K₃ → ℝ,
      (∀ i : Fin K₃, y i ∈ Set.Icc (-ε) ε) ∧ |(∑ i : Fin K₃, (x i + y i)) - d| ≤ η := by
  intro d hd
  have hK₃_pos : (0 : ℝ) < (K₃ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK₃
  have hε0 : 0 ≤ ε := hη0.trans hηε
  set S : ℝ := ∑ i : Fin K₃, x i
  set B : ℝ := (K₃ : ℝ) * ε
  have hB_nn : 0 ≤ B := by positivity
  set t : ℝ := max (-B) (min B (d - S))
  refine ⟨fun _ => t / (K₃ : ℝ), ?_, ?_⟩
  · intro _
    dsimp only
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hK₃_pos, div_le_iff₀ hK₃_pos, mul_comm]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB_nn) (min_le_left _ _)⟩
  · have hsum_eq : (∑ i : Fin K₃, (x i + t / (K₃ : ℝ))) - d = t - (d - S) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hK₃_pos.ne']
      ring
    rw [hsum_eq]
    have hd_abs : |d| ≤ ε := abs_le.mpr hd
    have hS_abs : |S| ≤ ((K₃ : ℝ) - 1) * ε + η := hx
    have hdiff_abs : |d - S| ≤ B + η := by
      have htri : |d - S| ≤ |d| + |S| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le d (-S)
      have hB_eq : ε + (((K₃ : ℝ) - 1) * ε + η) = B + η := by dsimp only [B]; ring
      linarith
    have hdiff_lo : -(B + η) ≤ d - S := (abs_le.mp hdiff_abs).1
    have hdiff_hi : d - S ≤ B + η := (abs_le.mp hdiff_abs).2
    rw [abs_le]
    rcases le_total (d - S) B with h1 | h1
    · rcases le_total (-B) (d - S) with h2 | h2
      · have ht_eq : t = d - S := by simp [t, min_eq_right h1, max_eq_right h2]
        rw [ht_eq, sub_self]
        exact ⟨neg_nonpos.mpr hη0, hη0⟩
      · have ht_eq : t = -B := by simp [t, min_eq_right h1, max_eq_left h2]
        rw [ht_eq]
        exact ⟨by linarith, by linarith⟩
    · have ht_eq : t = B := by simp [t, min_eq_left h1, neg_le_self hB_nn]
      rw [ht_eq]
      exact ⟨by linarith, by linarith⟩

/-- Two-sided Hoeffding failure bound for the standalone $K_3$-sum event
$\{|\sum_{i=1}^{K_3} x_i| > (K_3 - 1)\varepsilon + \eta\}$. -/
theorem phase3_hoeffding_failure_prob {K₃ : ℕ} (hK₃ : 1 ≤ K₃) {ε η : ℝ}
    (hη0 : 0 ≤ η) (hηε : η ≤ ε) :
    (rsspMeasure K₃).real {x | ((K₃ : ℝ) - 1) * ε + η < |∑ i : Fin K₃, x i|} ≤
      2 * Real.exp (-((((K₃ : ℝ) - 1) * ε + η) ^ 2) / (2 * (K₃ : ℝ))) := by
  have hK₃_ge1 : (1 : ℝ) ≤ (K₃ : ℝ) := by exact_mod_cast hK₃
  have hε0 : 0 ≤ ε := hη0.trans hηε
  have ht_nn : 0 ≤ ((K₃ : ℝ) - 1) * ε + η := by nlinarith
  have hsub : {x : Fin K₃ → ℝ | ((K₃ : ℝ) - 1) * ε + η < |∑ i : Fin K₃, x i|} ⊆
      {x | ((K₃ : ℝ) - 1) * ε + η ≤ |∑ i : Fin K₃, x i|} :=
    fun _ hx => mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hx))
  exact (measureReal_mono hsub).trans (hoeffding_rsspMeasure_sum K₃ ht_nn)

/-- Probabilistic perturbation covering step: with probability at least
$1 - 2 \exp(-(((K_3 - 1)\varepsilon + \eta)^2) / (2 K_3))$, every
$d \in [-\varepsilon, \varepsilon]$ lies within $\eta$ of $\sum_{i=1}^{K_3} (x_i + y_i)$ for some
$y \in [-\varepsilon, \varepsilon]^{K_3}$. -/
theorem phase3_hoeffding_step {K₃ : ℕ} (hK₃ : 1 ≤ K₃) {ε η : ℝ}
    (hη0 : 0 ≤ η) (hηε : η ≤ ε) :
    1 - 2 * Real.exp (-((((K₃ : ℝ) - 1) * ε + η) ^ 2) / (2 * (K₃ : ℝ))) ≤
      (rsspMeasure K₃).real
        {x | ∀ d ∈ Set.Icc (-ε) ε, ∃ y : Fin K₃ → ℝ,
          (∀ i : Fin K₃, y i ∈ Set.Icc (-ε) ε) ∧ |(∑ i : Fin K₃, (x i + y i)) - d| ≤ η} := by
  let B : Set (Fin K₃ → ℝ) := {x | ((K₃ : ℝ) - 1) * ε + η < |∑ i : Fin K₃, x i|}
  have hsum_meas : Measurable (fun x : Fin K₃ → ℝ => |∑ i : Fin K₃, x i|) :=
    continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hsum_meas
  have hBc_sub : Bᶜ ⊆
      {x : Fin K₃ → ℝ | ∀ d ∈ Set.Icc (-ε) ε, ∃ y : Fin K₃ → ℝ,
        (∀ i : Fin K₃, y i ∈ Set.Icc (-ε) ε) ∧ |(∑ i : Fin K₃, (x i + y i)) - d| ≤ η} :=
    fun x hx => phase3_deterministic_step hK₃ hη0 hηε x (not_lt.mp hx)
  have hB_bound := phase3_hoeffding_failure_prob hK₃ hη0 hηε
  have hcompl := probReal_compl_eq_one_sub (μ := rsspMeasure K₃) hB_meas
  have hle : 1 - 2 * Real.exp (-((((K₃ : ℝ) - 1) * ε + η) ^ 2) / (2 * (K₃ : ℝ))) ≤
      (rsspMeasure K₃).real Bᶜ := by linarith
  exact hle.trans (measureReal_mono hBc_sub)

end AppendixAHoeffding

end Papers.arxiv_2210_16589

end
