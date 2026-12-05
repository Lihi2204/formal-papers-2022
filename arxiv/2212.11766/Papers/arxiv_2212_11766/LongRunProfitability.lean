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

public import Papers.arxiv_2212_11766.BlockSwap
public import Papers.arxiv_2212_11766.StochasticLimit
public import Papers.arxiv_2212_11766.StrictPositivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long-Run Casino Profitability and Parrondo's Paradox

This module combines the stochastic Cesàro limit theorems on `futurityGameMeasure` and
`randomStrategyMeasure`, the canonical alternating-strategy reduction, the closed-form casino
profit formula $R_D = 2 Q S$, and the strict positivity theorems $Q > 0$ and $S > 0 \iff p_A \neq
p_B$ to establish the main long-run profitability and Parrondo's paradox results for the two-armed
Futurity slot machine under both deterministic periodic strategies and i.i.d. random strategies.
It also proves the sample-path cumulative profit identity over $M$ coups, the $(0, 1)$ bound for
positive-entry nested Horner polynomials, and the structural identities for the ten-block
illustrative strategy $\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11766.tendsto_singleArmB_futurityProb`: Cesàro limit of single-arm `armB`
  Futurity refund probabilities to `singleArmFuturityProb pB`.
* `Papers.arxiv_2212_11766.tendsto_alternatingPattern_casinoProfit_eq_two_mul_Q_mul_S`:
  end-to-end stochastic convergence of Cesàro expected casino profit per coup to $2 Q S$ for
  `alternatingPattern h rRun sRun`.
* `Papers.arxiv_2212_11766.alternatingPattern_casinoProfit_nonneg`,
  `Papers.arxiv_2212_11766.alternatingPattern_casinoProfit_pos_iff`,
  `Papers.arxiv_2212_11766.alternatingPattern_casinoProfit_eq_zero_iff`,
  `Papers.arxiv_2212_11766.patternCasinoProfit_nonneg`,
  `Papers.arxiv_2212_11766.patternCasinoProfit_pos_iff`,
  `Papers.arxiv_2212_11766.patternCasinoProfit_eq_zero_iff`: nonnegativity, strict positivity
  ($p_A \neq p_B$), and zero-profit characterization ($p_A = p_B$) for alternating and arbitrary
  mixed periodic strategies.
* `Papers.arxiv_2212_11766.parrondo_paradox_twoArmed_futurity`,
  `Papers.arxiv_2212_11766.parrondo_paradox_randomStrategy`: Parrondo's paradox theorems for the
  $J = 2$ two-armed Futurity slot machine under arbitrary mixed periodic strategies and random
  mixing strategies.
* `Papers.arxiv_2212_11766.tendsto_periodic_playerNetProfit_literalFormula`: Cesàro convergence
  of the player's expected net gain per coup to `literalPeriodicProfitFormula`.
* `Papers.arxiv_2212_11766.sum_coupCasinoProfit_eq`: sample-path cumulative casino profit
  accounting identity over $M$ coups.
* `Papers.arxiv_2212_11766.nestedBlockPoly_mem_Ioo`: strict $(0, 1)$ bound for nested Horner
  polynomials on positive sub-unit weights.
* `Papers.arxiv_2212_11766.tenBlockR`, `Papers.arxiv_2212_11766.tenBlockS`,
  `Papers.arxiv_2212_11766.example_tenBlock_negBlocks`,
  `Papers.arxiv_2212_11766.example_tenBlock_eta_one_three`,
  `Papers.arxiv_2212_11766.example_tenBlock_sum_xi_two`,
  `Papers.arxiv_2212_11766.example_tenBlock_case1_gt`,
  `Papers.arxiv_2212_11766.example_tenBlock_closed_loop_pos`,
  `Papers.arxiv_2212_11766.example_tenBlock_casinoProfit_pos`: formal verification of the
  ten-block illustrative strategy $\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$.

## Source correspondence

* `arXiv:2212.11766v1`, Section "Introduction" (`reconstruction.tex:225-228`), Section "Results"
  (, , `reconstruction.tex:252-293`), Section "Experiment"
  (`reconstruction.tex:468`), and Section "Method" (`reconstruction.tex:680-769`).

## Formalization Notes

* `tendsto_periodic_playerNetProfit_literalFormula` confirms on `futurityGameMeasure` that the
  literal difference in `reconstruction.tex:629` converges to the player's asymptotic net gain
  (`-patternCasinoProfit`), opposite in sign to the casino's profit expectation; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_11766

open MeasureTheory ProbabilityTheory Filter

/-! ### Single-arm `armB` limit and end-to-end alternating-strategy limit -/

/-- Under constant play of `armB` with winning probability $p_B \in (0, 1)$ and any valid
parameter $p_A \in (0, 1)$, the Cesàro average of the Futurity refund probabilities converges to
`singleArmFuturityProb pB`. -/
theorem tendsto_singleArmB_futurityProb {pA pB : ℝ} (hpA0 : 0 < pA) (hpA1 : pA < 1)
    (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            (futurityGameMeasure (fun _ ↦ Arm.armB) pA pB
              ⟨hpA0.le, hpA1.le⟩ ⟨hpB0.le, hpB1.le⟩).real (futurityAwardEvent n))
      Filter.atTop (nhds (singleArmFuturityProb pB)) := by
  have hper_arm : periodicArm [Arm.armB] = fun _ ↦ Arm.armB := by
    ext n
    simp
  have hpat : patternFuturityProb [Arm.armB] pA pB = singleArmFuturityProb pB := by
    rw [patternFuturityProb_def, singleArmFuturityProb_def]
    simp only [List.count_cons_self, List.count_nil,
      show ([Arm.armB] : List Arm).count Arm.armA = 0 by decide, zero_add]
    have hIcc1 : Finset.Icc 1 1 = {1} := rfl
    have hIcc23 : Finset.Icc (1 + 1) (1 + 2 * 1) = {2, 3} := by decide
    rw [hIcc1, Finset.sum_singleton, Finset.sum_singleton, hIcc23,
      Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton]
    simp only [stepFailProb_def, stepWinProb_def, hper_arm, armWinProb_armB, pow_zero, one_mul,
      pow_one]
    ring
  have hlim := tendsto_periodic_futurityProb (W := [Arm.armB]) (by simp) hpA0 hpA1 hpB0 hpB1
  simpa only [hper_arm, hpat] using hlim

/-- End-to-end stochastic profit theorem for alternating strategies $D(\boldsymbol{a}(h, r, s))$:
under fair single-arm win payouts and $p_A, p_B \in (0, 1)$, the Cesàro average of the casino's
expected profit per coup converges to $2 Q S$. -/
theorem tendsto_alternatingPattern_casinoProfit_eq_two_mul_Q_mul_S {h : ℕ} (hh : 0 < h)
    {rRun sRun : Fin h → ℕ} (hr : ∀ k, 0 < rRun k) (hs : ∀ k, 0 < sRun k) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    let W := alternatingPattern h rRun sRun
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, coupCasinoProfit (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω
              ∂futurityGameMeasure (periodicArm W) pA pB ⟨hpA0.le, hpA1.le⟩ ⟨hpB0.le, hpB1.le⟩)
      Filter.atTop
      (nhds (2 * structureFactorQ h rRun sRun pA pB *
        parameterFactorS (∑ k, rRun k) (∑ k, sRun k) pA pB)) := by
  intro W
  rw [← patternCasinoProfit_alternatingPattern hh hr hs hpA0 hpA1 hpB0 hpB1]
  exact tendsto_periodic_casinoProfit (alternatingPattern_ne_nil hh hr) hpA0 hpA1 hpB0 hpB1

/-! ### Nonnegativity and strict positivity for alternating and general mixed patterns -/

private lemma sum_run_add_pos {h : ℕ} (hh : 0 < h) {rRun sRun : Fin h → ℕ}
    (hr : ∀ k, 0 < rRun k) (hs : ∀ k, 0 < sRun k) :
    0 < (∑ k, rRun k) + ∑ k, sRun k :=
  add_pos
    (lt_of_lt_of_le (hr ⟨0, hh⟩)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)))
    (lt_of_lt_of_le (hs ⟨0, hh⟩)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)))

/-- For any alternating strategy $D(\boldsymbol{a}(h, r, s))$ with $h > 0$, positive run lengths,
and $p_A, p_B \in (0, 1)$, the casino's asymptotic profit expectation is nonnegative. -/
theorem alternatingPattern_casinoProfit_nonneg {h : ℕ} (hh : 0 < h) {rRun sRun : Fin h → ℕ}
    (hr : ∀ k, 0 < rRun k) (hs : ∀ k, 0 < sRun k) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    0 ≤ patternCasinoProfit (alternatingPattern h rRun sRun) pA pB := by
  have hQ := structureFactorQ_pos hh hr hs hpA0 hpA1 hpB0 hpB1
  have hS := parameterFactorS_nonneg (sum_run_add_pos hh hr hs) hpA0 hpA1 hpB0 hpB1
  rw [patternCasinoProfit_alternatingPattern hh hr hs hpA0 hpA1 hpB0 hpB1]
  positivity

/-- For any alternating strategy $D(\boldsymbol{a}(h, r, s))$ with $h > 0$, positive run lengths,
and $p_A, p_B \in (0, 1)$, the casino's asymptotic profit expectation is strictly positive if and
only if $p_A \neq p_B$. -/
theorem alternatingPattern_casinoProfit_pos_iff {h : ℕ} (hh : 0 < h) {rRun sRun : Fin h → ℕ}
    (hr : ∀ k, 0 < rRun k) (hs : ∀ k, 0 < sRun k) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    0 < patternCasinoProfit (alternatingPattern h rRun sRun) pA pB ↔ pA ≠ pB := by
  have hQ := structureFactorQ_pos hh hr hs hpA0 hpA1 hpB0 hpB1
  rw [patternCasinoProfit_alternatingPattern hh hr hs hpA0 hpA1 hpB0 hpB1,
    mul_pos_iff_of_pos_left (mul_pos zero_lt_two hQ)]
  exact parameterFactorS_pos_iff (sum_run_add_pos hh hr hs) hpA0 hpA1 hpB0 hpB1

/-- For any alternating strategy $D(\boldsymbol{a}(h, r, s))$ with $h > 0$, positive run lengths,
and $p_A, p_B \in (0, 1)$, the casino's asymptotic profit expectation vanishes if and only if
$p_A = p_B$. -/
theorem alternatingPattern_casinoProfit_eq_zero_iff {h : ℕ} (hh : 0 < h) {rRun sRun : Fin h → ℕ}
    (hr : ∀ k, 0 < rRun k) (hs : ∀ k, 0 < sRun k) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    patternCasinoProfit (alternatingPattern h rRun sRun) pA pB = 0 ↔ pA = pB := by
  have hQ := structureFactorQ_pos hh hr hs hpA0 hpA1 hpB0 hpB1
  rw [patternCasinoProfit_alternatingPattern hh hr hs hpA0 hpA1 hpB0 hpB1, mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero hQ.ne')]
  exact parameterFactorS_eq_zero_iff (sum_run_add_pos hh hr hs) hpA0 hpA1 hpB0 hpB1

/-- For any mixed periodic strategy `W : List Arm` containing at least one `armA` and at least one
`armB`, and any $p_A, p_B \in (0, 1)$, the casino's asymptotic profit expectation is nonnegative. -/
theorem patternCasinoProfit_nonneg {W : List Arm}
    (hA : 0 < W.count Arm.armA) (hB : 0 < W.count Arm.armB) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    0 ≤ patternCasinoProfit W pA pB := by
  obtain ⟨l, h, hh, rRun, sRun, hr, hs, _, _, hrot⟩ := exists_rotate_eq_alternatingPattern hA hB
  rw [← patternCasinoProfit_rotate W l pA pB, hrot]
  exact alternatingPattern_casinoProfit_nonneg hh hr hs hpA0 hpA1 hpB0 hpB1

/-- For any mixed periodic strategy `W : List Arm` containing at least one `armA` and at least one
`armB`, and any $p_A, p_B \in (0, 1)$, the casino's asymptotic profit expectation is strictly
positive if and only if $p_A \neq p_B$. -/
theorem patternCasinoProfit_pos_iff {W : List Arm}
    (hA : 0 < W.count Arm.armA) (hB : 0 < W.count Arm.armB) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    0 < patternCasinoProfit W pA pB ↔ pA ≠ pB := by
  obtain ⟨l, h, hh, rRun, sRun, hr, hs, _, _, hrot⟩ := exists_rotate_eq_alternatingPattern hA hB
  rw [← patternCasinoProfit_rotate W l pA pB, hrot]
  exact alternatingPattern_casinoProfit_pos_iff hh hr hs hpA0 hpA1 hpB0 hpB1

/-- For any mixed periodic strategy `W : List Arm` containing at least one `armA` and at least one
`armB`, and any $p_A, p_B \in (0, 1)$, the casino's asymptotic profit expectation vanishes if and
only if $p_A = p_B$. -/
theorem patternCasinoProfit_eq_zero_iff {W : List Arm}
    (hA : 0 < W.count Arm.armA) (hB : 0 < W.count Arm.armB) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    patternCasinoProfit W pA pB = 0 ↔ pA = pB := by
  obtain ⟨l, h, hh, rRun, sRun, hr, hs, _, _, hrot⟩ := exists_rotate_eq_alternatingPattern hA hB
  rw [← patternCasinoProfit_rotate W l pA pB, hrot]
  exact alternatingPattern_casinoProfit_eq_zero_iff hh hr hs hpA0 hpA1 hpB0 hpB1

/-! ### Parrondo's paradox for deterministic periodic and i.i.d. random strategies -/

/-- Parrondo's paradox for the $J = 2$ two-armed Futurity slot machine under any deterministic
mixed periodic strategy `W` (resolving the Ethier–Lee $J = 2$ non-random mixed-strategy problem):
when $p_A, p_B \in (0, 1)$ with $p_A \neq p_B$ and each arm is individually calibrated to be fair
(`fairWinReward pA`, `fairWinReward pB`), playing `armA` alone yields zero asymptotic expected
casino profit, playing `armB` alone yields zero asymptotic expected casino profit, yet repeating
any finite pattern `W` containing both `armA` and `armB` yields Cesàro expected casino profit
converging to `patternCasinoProfit W pA pB > 0`. -/
theorem parrondo_paradox_twoArmed_futurity {W : List Arm}
    (hA : 0 < W.count Arm.armA) (hB : 0 < W.count Arm.armB) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) (hne : pA ≠ pB) :
    let hpA : pA ∈ Set.Icc (0 : ℝ) 1 := ⟨hpA0.le, hpA1.le⟩
    let hpB : pB ∈ Set.Icc (0 : ℝ) 1 := ⟨hpB0.le, hpB1.le⟩
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, coupCasinoProfit (fun _ ↦ Arm.armA) (fairWinReward pA) (fairWinReward pB) n ω
              ∂futurityGameMeasure (fun _ ↦ Arm.armA) pA pB hpA hpB)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, coupCasinoProfit (fun _ ↦ Arm.armB) (fairWinReward pA) (fairWinReward pB) n ω
              ∂futurityGameMeasure (fun _ ↦ Arm.armB) pA pB hpA hpB)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, coupCasinoProfit (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω
              ∂futurityGameMeasure (periodicArm W) pA pB hpA hpB)
      Filter.atTop (nhds (patternCasinoProfit W pA pB)) ∧
    0 < patternCasinoProfit W pA pB := by
  have hW_ne : W ≠ [] := by
    intro hnil
    subst hnil
    simp at hA
  exact ⟨tendsto_singleArmA_casinoProfit_zero hpA0 hpA1 ⟨hpB0.le, hpB1.le⟩,
    tendsto_singleArmB_casinoProfit_zero ⟨hpA0.le, hpA1.le⟩ hpB0 hpB1,
    tendsto_periodic_casinoProfit hW_ne hpA0 hpA1 hpB0 hpB1,
    (patternCasinoProfit_pos_iff hA hB hpA0 hpA1 hpB0 hpB1).mpr hne⟩

/-- Parrondo's paradox for the $J = 2$ two-armed Futurity slot machine under i.i.d. random arm
mixing: when $p_\gamma \in (0, 1)$ and $p_A, p_B \in (0, 1)$ with $p_A \neq p_B$, both individual
arms are asymptotically fair, whereas random mixing yields Cesàro expected casino profit converging
to `randomStrategyCasinoProfit pGamma pA pB > 0`. -/
theorem parrondo_paradox_randomStrategy {pGamma pA pB : ℝ}
    (hpG0 : 0 < pGamma) (hpG1 : pGamma < 1)
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) (hne : pA ≠ pB) :
    let hpG : pGamma ∈ Set.Icc (0 : ℝ) 1 := ⟨hpG0.le, hpG1.le⟩
    let hpA : pA ∈ Set.Icc (0 : ℝ) 1 := ⟨hpA0.le, hpA1.le⟩
    let hpB : pB ∈ Set.Icc (0 : ℝ) 1 := ⟨hpB0.le, hpB1.le⟩
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, coupCasinoProfit (fun _ ↦ Arm.armA) (fairWinReward pA) (fairWinReward pB) n ω
              ∂futurityGameMeasure (fun _ ↦ Arm.armA) pA pB hpA hpB)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, coupCasinoProfit (fun _ ↦ Arm.armB) (fairWinReward pA) (fairWinReward pB) n ω
              ∂futurityGameMeasure (fun _ ↦ Arm.armB) pA pB hpA hpB)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω, randomCoupCasinoProfit (fairWinReward pA) (fairWinReward pB) n ω
              ∂randomStrategyMeasure pGamma pA pB hpG hpA hpB)
      Filter.atTop (nhds (randomStrategyCasinoProfit pGamma pA pB)) ∧
    0 < randomStrategyCasinoProfit pGamma pA pB :=
  ⟨tendsto_singleArmA_casinoProfit_zero hpA0 hpA1 ⟨hpB0.le, hpB1.le⟩,
    tendsto_singleArmB_casinoProfit_zero ⟨hpA0.le, hpA1.le⟩ hpB0 hpB1,
    tendsto_randomStrategy_casinoProfit ⟨hpG0.le, hpG1.le⟩ hpA0 hpA1 hpB0 hpB1,
    (randomStrategyCasinoProfit_pos_iff hpG0 hpG1 hpA0 hpA1 hpB0 hpB1).mpr hne⟩

/-- Under any non-empty periodic strategy `W`, fair single-arm win payouts, and $p_A, p_B \in
(0, 1)$, the Cesàro average of the player's expected net gain per coup (`coupPlayerPayout - 1`)
converges to `literalPeriodicProfitFormula W pA pB`. -/
theorem tendsto_periodic_playerNetProfit_literalFormula {W : List Arm} (hW : W ≠ []) {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (M : ℝ)⁻¹ *
          ∑ n ∈ Finset.range M,
            ∫ ω,
              (coupPlayerPayout (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω - 1)
              ∂futurityGameMeasure (periodicArm W) pA pB ⟨hpA0.le, hpA1.le⟩ ⟨hpB0.le, hpB1.le⟩)
      Filter.atTop (nhds (literalPeriodicProfitFormula W pA pB)) := by
  let μ := futurityGameMeasure (periodicArm W) pA pB ⟨hpA0.le, hpA1.le⟩ ⟨hpB0.le, hpB1.le⟩
  rw [literalPeriodicProfitFormula_eq_neg]
  have hneg := (tendsto_periodic_casinoProfit hW hpA0 hpA1 hpB0 hpB1).neg
  change Tendsto (fun M : ℕ ↦ -((M : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
    ∫ ω, coupCasinoProfit (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω ∂μ)) _ _ at hneg
  change Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
    ∫ ω, (coupPlayerPayout (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω - 1) ∂μ) _ _
  refine hneg.congr fun M ↦ ?_
  have hint : ∀ n : ℕ,
      -∫ ω, coupCasinoProfit (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω ∂μ =
        ∫ ω,
          (coupPlayerPayout (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω - 1) ∂μ := by
    intro n
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [coupCasinoProfit_def]
    ring
  calc -((M : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
          ∫ ω, coupCasinoProfit (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω ∂μ)
      = (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
          -∫ ω, coupCasinoProfit (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω ∂μ := by
          rw [Finset.sum_neg_distrib]
          ring
    _ = (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
          ∫ ω, (coupPlayerPayout (periodicArm W) (fairWinReward pA) (fairWinReward pB) n ω - 1)
            ∂μ := by
          simp_rw [hint]

/-! ### Sample-path cumulative profit accounting and Horner polynomial $(0, 1)$ bound -/

/-- Over $M$ coups on any sample path `ω : ℕ → Bool`, the cumulative casino profit equals the
$M$ coins paid by the player minus the total single-coup win payouts and minus twice the count of
coups triggering the $J = 2$ Futurity refund. -/
theorem sum_coupCasinoProfit_eq (D : ℕ → Arm) (uA uB : ℝ) (M : ℕ) (ω : ℕ → Bool) :
    ∑ n ∈ Finset.range M, coupCasinoProfit D uA uB n ω =
      (M : ℝ) -
        (∑ n ∈ Finset.range M, if ω n then armReward uA uB (D n) else 0) -
        2 *
          (((Finset.range M).filter
              (fun n ↦ ω n = false ∧ failurePointer ω n + 1 = 2)).card : ℝ) := by
  have hstep : ∀ n : ℕ, coupCasinoProfit D uA uB n ω =
      (1 : ℝ) - (if ω n then armReward uA uB (D n) else 0) -
        2 * if ω n = false ∧ failurePointer ω n + 1 = 2 then (1 : ℝ) else 0 := by
    intro n
    by_cases h : ω n = false ∧ failurePointer ω n + 1 = 2
    · have hmem : ω ∈ futurityAwardEvent n := (mem_futurityAwardEvent_iff n ω).mpr h
      simp only [h, and_self, ↓reduceIte]
      simp [coupCasinoProfit_def, coupPlayerPayout_def, hmem, h.1]
    · have hnmem : ω ∉ futurityAwardEvent n :=
        fun hm ↦ h ((mem_futurityAwardEvent_iff n ω).mp hm)
      simp only [h, ↓reduceIte, mul_zero, sub_zero]
      simp [coupCasinoProfit_def, coupPlayerPayout_def, hnmem]
  simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.sum_boole]

private lemma one_sub_mul_mem_Ioo {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < 1 - x * y ∧ 1 - x * y < 1 :=
  ⟨by linarith [mul_le_of_le_one_right hx0.le hy1], by linarith [mul_pos hx0 hy0]⟩

/-- Every nested Horner polynomial $1 - b_u (1 - b_{u+1} (\cdots (1 - b_v)\cdots))$ with $u \le v$
and positive sub-unit weights $b_k \in (0, 1)$ takes values strictly in $(0, 1)$. -/
theorem nestedBlockPoly_mem_Ioo (b : ℤ → ℝ) {u v : ℤ} (huv : u ≤ v)
    (hb : ∀ k ∈ Finset.Icc u v, 0 < b k ∧ b k < 1) :
    nestedBlockPoly b u v ∈ Set.Ioo (0 : ℝ) 1 := by
  have hgen : ∀ (n : ℕ) (u₀ v₀ : ℤ), v₀ - u₀ = (n : ℤ) →
      (∀ k ∈ Finset.Icc u₀ v₀, 0 < b k ∧ b k < 1) →
      nestedBlockPoly b u₀ v₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero =>
      intro u₀ v₀ hvu hsub
      have hv_eq : v₀ = u₀ := by omega
      subst v₀
      obtain ⟨hb0, hb1⟩ := hsub u₀ (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      rw [nestedBlockPoly_def]
      simp only [le_rfl, ↓reduceIte, sub_self, zero_add, Int.toNat_one, List.range_one,
        List.map_cons, Nat.cast_zero, add_zero, List.map_nil, List.foldr_cons, List.foldr_nil,
        mul_one, Set.mem_Ioo]
      exact ⟨by linarith, by linarith⟩
    | succ m ih =>
      intro u₀ v₀ hvu hsub
      have huv' : u₀ ≤ v₀ := by omega
      have hk_u : 0 < b u₀ ∧ b u₀ < 1 := hsub u₀ (Finset.mem_Icc.mpr ⟨le_rfl, huv'⟩)
      have hacc : nestedBlockPoly b (u₀ + 1) v₀ ∈ Set.Ioo (0 : ℝ) 1 :=
        ih (u₀ + 1) v₀ (by omega) fun k hk ↦
          hsub k (Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hk; omega,
            (Finset.mem_Icc.mp hk).2⟩)
      have hcons : nestedBlockPoly b u₀ v₀ = 1 - b u₀ * nestedBlockPoly b (u₀ + 1) v₀ := by
        set d : ℕ := m + 1
        have hd1 : (v₀ - u₀ + 1).toNat = d + 1 := by omega
        rw [nestedBlockPoly_def]
        simp only [huv', ↓reduceIte, hd1, List.range_succ_eq_map, List.map_cons, List.map_map,
          Nat.cast_zero, add_zero, Function.comp_def, List.foldr_cons]
        have hfn :
            (fun x : ℕ ↦ b (u₀ + ((x + 1 : ℕ) : ℤ))) = fun t : ℕ ↦ b (u₀ + 1 + (t : ℤ)) := by
          ext t; congr 1; push_cast; ring
        rw [hfn, nestedBlockPoly_def]
        have huv1 : u₀ + 1 ≤ v₀ := by omega
        simp only [huv1, ↓reduceIte]
        rw [show (v₀ - (u₀ + 1) + 1).toNat = d by omega]
      rw [hcons, Set.mem_Ioo]
      obtain ⟨ha0, ha1⟩ := Set.mem_Ioo.mp hacc
      exact one_sub_mul_mem_Ioo hk_u.1 hk_u.2 ha0 ha1.le
  exact hgen (v - u).toNat u v (Int.toNat_of_nonneg (by omega)).symm hb

/-! ### Ten-block illustrative strategy $\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$ -/

/-- Run-length vector $(r_1, \dots, r_5) = (2, 2, 1, 1, 2)$ of `armA` blocks in the ten-block
illustrative strategy $\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$. -/
def tenBlockR : Fin 5 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | _ => 2

/-- Run-length vector $(s_1, \dots, s_5) = (1, 2, 2, 2, 1)$ of `armB` blocks in the ten-block
illustrative strategy $\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$. -/
def tenBlockS : Fin 5 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2
  | _ => 1

private def xiLen (b : ℤ → ℝ) (u : ℤ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => -xiLen b u n * b (u + (n : ℤ))

private lemma xiFactor_eq_xiLen (b : ℤ → ℝ) (u : ℤ) :
    ∀ n : ℕ, xiFactor b u (u + (n : ℤ) - 1) = xiLen b u n
  | 0 => by simp [xiLen]
  | n + 1 => by
      have harg : u + ((n + 1 : ℕ) : ℤ) - 1 = u + (n : ℤ) := by push_cast; ring
      rw [harg, xiFactor_factor_right b u (Nat.cast_nonneg n), xiFactor_eq_xiLen b u n]
      rfl

private lemma sum_range_ten (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range 10, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [show (10 : ℕ) = 9 + 1 by rfl, show (9 : ℕ) = 8 + 1 by rfl,
    show (8 : ℕ) = 7 + 1 by rfl, show (7 : ℕ) = 6 + 1 by rfl,
    show (6 : ℕ) = 5 + 1 by rfl, show (5 : ℕ) = 4 + 1 by rfl,
    show (4 : ℕ) = 3 + 1 by rfl, show (3 : ℕ) = 2 + 1 by rfl,
    show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]

private lemma tenBlock_vals (pA pB : ℝ) :
    blockTerm 5 tenBlockR tenBlockS pA pB 1 = (1 - pA) ^ 2 ∧
    blockTerm 5 tenBlockR tenBlockS pA pB 2 = -(1 - pB) ∧
    blockTerm 5 tenBlockR tenBlockS pA pB 3 = (1 - pA) ^ 2 ∧
    blockTerm 5 tenBlockR tenBlockS pA pB 4 = (1 - pB) ^ 2 ∧
    blockTerm 5 tenBlockR tenBlockS pA pB 5 = -(1 - pA) ∧
    blockTerm 5 tenBlockR tenBlockS pA pB 6 = (1 - pB) ^ 2 ∧
    blockTerm 5 tenBlockR tenBlockS pA pB 7 = -(1 - pA) ∧
    blockTerm 5 tenBlockR tenBlockS pA pB 8 = (1 - pB) ^ 2 ∧
    blockTerm 5 tenBlockR tenBlockS pA pB 9 = (1 - pA) ^ 2 ∧
    blockTerm 5 tenBlockR tenBlockS pA pB 10 = -(1 - pB) := by
  have h1 : blockTerm 5 tenBlockR tenBlockS pA pB 1 = (-1 : ℝ) ^ (2 : ℕ) * (1 - pA) ^ (2 : ℕ) :=
    blockTerm_odd 5 tenBlockR tenBlockS pA pB 0
  have h2 : blockTerm 5 tenBlockR tenBlockS pA pB 2 = (-1 : ℝ) ^ (1 : ℕ) * (1 - pB) ^ (1 : ℕ) :=
    blockTerm_even 5 tenBlockR tenBlockS pA pB 0
  have h3 : blockTerm 5 tenBlockR tenBlockS pA pB 3 = (-1 : ℝ) ^ (2 : ℕ) * (1 - pA) ^ (2 : ℕ) :=
    blockTerm_odd 5 tenBlockR tenBlockS pA pB 1
  have h4 : blockTerm 5 tenBlockR tenBlockS pA pB 4 = (-1 : ℝ) ^ (2 : ℕ) * (1 - pB) ^ (2 : ℕ) :=
    blockTerm_even 5 tenBlockR tenBlockS pA pB 1
  have h5 : blockTerm 5 tenBlockR tenBlockS pA pB 5 = (-1 : ℝ) ^ (1 : ℕ) * (1 - pA) ^ (1 : ℕ) :=
    blockTerm_odd 5 tenBlockR tenBlockS pA pB 2
  have h6 : blockTerm 5 tenBlockR tenBlockS pA pB 6 = (-1 : ℝ) ^ (2 : ℕ) * (1 - pB) ^ (2 : ℕ) :=
    blockTerm_even 5 tenBlockR tenBlockS pA pB 2
  have h7 : blockTerm 5 tenBlockR tenBlockS pA pB 7 = (-1 : ℝ) ^ (1 : ℕ) * (1 - pA) ^ (1 : ℕ) :=
    blockTerm_odd 5 tenBlockR tenBlockS pA pB 3
  have h8 : blockTerm 5 tenBlockR tenBlockS pA pB 8 = (-1 : ℝ) ^ (2 : ℕ) * (1 - pB) ^ (2 : ℕ) :=
    blockTerm_even 5 tenBlockR tenBlockS pA pB 3
  have h9 : blockTerm 5 tenBlockR tenBlockS pA pB 9 = (-1 : ℝ) ^ (2 : ℕ) * (1 - pA) ^ (2 : ℕ) :=
    blockTerm_odd 5 tenBlockR tenBlockS pA pB 4
  have h10 : blockTerm 5 tenBlockR tenBlockS pA pB 10 = (-1 : ℝ) ^ (1 : ℕ) * (1 - pB) ^ (1 : ℕ) :=
    blockTerm_even 5 tenBlockR tenBlockS pA pB 4
  refine ⟨by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring, by rw [h4]; ring,
    by rw [h5]; ring, by rw [h6]; ring, by rw [h7]; ring, by rw [h8]; ring,
    by rw [h9]; ring, by rw [h10]; ring⟩

/-- For the ten-block strategy $\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$ and any
$p_A, p_B < 1$, the negative-block list in $\{1, \dots, 10\}$ is `[2, 5, 7, 10]`
($\delta = 4$), so $(c_1, c_2, c_3, c_4) = (2, 5, 7, 10)$. -/
theorem example_tenBlock_negBlocks {pA pB : ℝ} (hpA1 : pA < 1) (hpB1 : pB < 1) :
    let b := blockTerm 5 tenBlockR tenBlockS pA pB
    negBlockList 5 b = [2, 5, 7, 10] ∧
      negBlockCount 5 b = 4 ∧
      negBlockIndex 5 b 1 = 2 ∧
      negBlockIndex 5 b 2 = 5 ∧
      negBlockIndex 5 b 3 = 7 ∧
      negBlockIndex 5 b 4 = 10 := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := tenBlock_vals pA pB
  set b := blockTerm 5 tenBlockR tenBlockS pA pB
  have hqa2 : 0 ≤ (1 - pA) ^ 2 := sq_nonneg _
  have hqb2 : 0 ≤ (1 - pB) ^ 2 := sq_nonneg _
  have hn1 : ¬ b 1 < 0 := by rw [h1]; linarith
  have hn2 : b 2 < 0 := by rw [h2]; linarith
  have hn3 : ¬ b 3 < 0 := by rw [h3]; linarith
  have hn4 : ¬ b 4 < 0 := by rw [h4]; linarith
  have hn5 : b 5 < 0 := by rw [h5]; linarith
  have hn6 : ¬ b 6 < 0 := by rw [h6]; linarith
  have hn7 : b 7 < 0 := by rw [h7]; linarith
  have hn8 : ¬ b 8 < 0 := by rw [h8]; linarith
  have hn9 : ¬ b 9 < 0 := by rw [h9]; linarith
  have hn10 : b 10 < 0 := by rw [h10]; linarith
  have hlist : negBlockList 5 b = [2, 5, 7, 10] := by
    rw [negBlockList_def]
    have hrng : (List.range (2 * 5)).map (fun t : ℕ ↦ (t : ℤ) + 1) =
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
    rw [hrng]
    simp [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10]
  have hcnt : negBlockCount 5 b = 4 := by rw [negBlockCount_def, hlist]; rfl
  refine ⟨hlist, hcnt, ?_, ?_, ?_, ?_⟩ <;>
    { rw [negBlockIndex_def]; simp [hlist] }

/-- Second factorization $\eta(1, 3) = -\xi(2, 4) \lvert\eta(2, 3)\rvert < 0$ ($\xi(2, 4) > 0$,
$\eta(2, 3) < 0$) for $\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$ and any $p_A, p_B < 1$. -/
theorem example_tenBlock_eta_one_three {pA pB : ℝ} (hpA1 : pA < 1) (hpB1 : pB < 1) :
    let b := blockTerm 5 tenBlockR tenBlockS pA pB
    etaFactor 5 b 1 3 = -xiFactor b 2 4 * |etaFactor 5 b 2 3| ∧
      0 < xiFactor b 2 4 ∧
      etaFactor 5 b 2 3 < 0 ∧
      etaFactor 5 b 1 3 < 0 := by
  dsimp only
  obtain ⟨_, _, hc1, hc2, hc3, _⟩ := example_tenBlock_negBlocks hpA1 hpB1
  obtain ⟨_, h2, h3, h4, h5, h6, h7, _, _, _⟩ := tenBlock_vals pA pB
  set b := blockTerm 5 tenBlockR tenBlockS pA pB
  have hqa : 0 < 1 - pA := by linarith
  have hqb : 0 < 1 - pB := by linarith
  rw [etaFactor_def, etaFactor_def, hc1, hc2, hc3]
  have hxi24 : xiFactor b 2 4 = (1 - pB) * (1 - pA) ^ 2 * (1 - pB) ^ 2 := by
    have := xiFactor_eq_xiLen b 2 3
    norm_num [xiLen] at this
    rw [this, h2, h3, h4]
    ring
  have hxi57 : xiFactor b 5 7 = -((1 - pA) * (1 - pB) ^ 2 * (1 - pA)) := by
    have := xiFactor_eq_xiLen b 5 3
    norm_num [xiLen] at this
    rw [this, h5, h6, h7]
    ring
  have hxi27 : xiFactor b 2 7 =
      -((1 - pB) * (1 - pA) ^ 2 * (1 - pB) ^ 2 * ((1 - pA) * (1 - pB) ^ 2 * (1 - pA))) := by
    have := xiFactor_eq_xiLen b 2 6
    norm_num [xiLen] at this
    rw [this, h2, h3, h4, h5, h6, h7]
    ring
  have hpos24 : 0 < xiFactor b 2 4 := by rw [hxi24]; positivity
  have hneg57 : xiFactor b 5 7 < 0 := by
    rw [hxi57]
    have : 0 < (1 - pA) * (1 - pB) ^ 2 * (1 - pA) := by positivity
    linarith
  have hpos27_neg : xiFactor b 2 7 < 0 := by
    rw [hxi27]
    have : 0 < (1 - pB) * (1 - pA) ^ 2 * (1 - pB) ^ 2 *
        ((1 - pA) * (1 - pB) ^ 2 * (1 - pA)) := by positivity
    linarith
  refine ⟨?_, hpos24, hneg57, hpos27_neg⟩
  rw [abs_of_neg hneg57, hxi24, hxi57, hxi27]
  ring

/-- Polynomial reduction of $\sum_{j=0}^9 \xi(2, 2 + j)$ for any $10$-periodic sequence `b`
(in particular `blockTerm 5 tenBlockR tenBlockS pA pB`). -/
theorem example_tenBlock_sum_xi_two {b : ℤ → ℝ} (hper : ∀ i, b (i + 10) = b i) :
    ∑ j ∈ Finset.range 10, xiFactor b 2 (2 + (j : ℤ)) =
      -b 2 * (1 - b 3 * (1 - b 4 * (1 - b 5 * b 6 * b 7 * (1 - b 8 * (1 - b 9))))) +
        xiFactor b 2 5 * (1 - b 6) +
        xiFactor b 2 10 * (1 - b 1) := by
  have hb11 : b 11 = b 1 := by simpa using hper 1
  have hterm : ∀ j : ℕ, xiFactor b 2 (2 + (j : ℤ)) = xiLen b 2 (j + 1) := fun j ↦ by
    rw [← xiFactor_eq_xiLen b 2 (j + 1)]
    congr 1
    push_cast
    ring
  have h25 : xiFactor b 2 5 = xiLen b 2 4 := by
    simpa using xiFactor_eq_xiLen b 2 4
  have h210 : xiFactor b 2 10 = xiLen b 2 9 := by
    simpa using xiFactor_eq_xiLen b 2 9
  simp_rw [hterm]
  rw [sum_range_ten, h25, h210]
  norm_num [xiLen]
  rw [hb11]
  ring

/-- Case 1 strict lower bound for $\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$ and any
$p_A, p_B \in (0, 1)$. -/
theorem example_tenBlock_case1_gt {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    let b := blockTerm 5 tenBlockR tenBlockS pA pB
    1 - b 3 * (1 - b 4 * (1 - b 5 * b 6 * b 7 * (1 - b 8 * (1 - b 9)))) +
        xiFactor b 3 5 * (1 - b 6) +
        xiFactor b 5 10 * (1 - b 1) <
      (∑ j ∈ Finset.range 10, xiFactor b 3 (2 + (j : ℤ))) +
        (1 - b 4) * ∑ j ∈ Finset.range 10, xiFactor b 5 (4 + (j : ℤ)) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := tenBlock_vals pA pB
  have hper_raw := blockTerm_periodic 5 tenBlockR tenBlockS pA pB
  set b := blockTerm 5 tenBlockR tenBlockS pA pB
  have hb11 : b 11 = b 1 := by simpa using hper_raw 1
  have hb12 : b 12 = b 2 := by simpa using hper_raw 2
  have hb13 : b 13 = b 3 := by simpa using hper_raw 3
  have hdiff : ((∑ j ∈ Finset.range 10, xiFactor b 3 (2 + (j : ℤ))) +
        (1 - b 4) * ∑ j ∈ Finset.range 10, xiFactor b 5 (4 + (j : ℤ))) -
      (1 - b 3 * (1 - b 4 * (1 - b 5 * b 6 * b 7 * (1 - b 8 * (1 - b 9)))) +
        xiFactor b 3 5 * (1 - b 6) +
        xiFactor b 5 10 * (1 - b 1)) =
      (-b 4 * b 5 * b 6 * b 7 * b 8 * b 9 * b 10) * (1 - b 1) * (1 - b 3) +
        (1 - b 4) * (-b 5 * (1 - b 6)) +
        (1 - b 4) *
          (1 - b 5 * b 6 * b 7 *
            (1 - b 8 * (1 - b 9 * (1 - b 10 * b 1 * b 2 * (1 - b 3))))) := by
    have ht3 : ∀ j : ℕ, xiFactor b 3 (2 + (j : ℤ)) = xiLen b 3 j := fun j ↦ by
      rw [← xiFactor_eq_xiLen b 3 j]
      congr 1
      ring
    have ht5 : ∀ j : ℕ, xiFactor b 5 (4 + (j : ℤ)) = xiLen b 5 j := fun j ↦ by
      rw [← xiFactor_eq_xiLen b 5 j]
      congr 1
      ring
    have h35 : xiFactor b 3 5 = xiLen b 3 3 := by simpa using xiFactor_eq_xiLen b 3 3
    have h510 : xiFactor b 5 10 = xiLen b 5 6 := by simpa using xiFactor_eq_xiLen b 5 6
    simp_rw [ht3, ht5]
    rw [sum_range_ten, sum_range_ten, h35, h510]
    norm_num [xiLen]
    rw [hb11, hb12, hb13]
    ring
  have hqa0 : 0 < 1 - pA := by linarith
  have hqa1 : 1 - pA < 1 := by linarith
  have hqb0 : 0 < 1 - pB := by linarith
  have hqb1 : 1 - pB < 1 := by linarith
  have ha2_pos : 0 < (1 - pA) ^ 2 := sq_pos_of_pos hqa0
  have ha2_lt : (1 - pA) ^ 2 < 1 := pow_lt_one₀ hqa0.le hqa1 (by norm_num)
  have hb2_pos : 0 < (1 - pB) ^ 2 := sq_pos_of_pos hqb0
  have hb2_lt : (1 - pB) ^ 2 < 1 := pow_lt_one₀ hqb0.le hqb1 (by norm_num)
  have hb1_lt : b 1 < 1 := by rw [h1]; exact ha2_lt
  have hb3_pos : 0 < b 3 := by rw [h3]; exact ha2_pos
  have hb3_lt : b 3 < 1 := by rw [h3]; exact ha2_lt
  have hb4_pos : 0 < b 4 := by rw [h4]; exact hb2_pos
  have hb4_lt : b 4 < 1 := by rw [h4]; exact hb2_lt
  have hb5_neg : b 5 < 0 := by rw [h5]; linarith
  have hb6_lt : b 6 < 1 := by rw [h6]; exact hb2_lt
  have hb8_pos : 0 < b 8 := by rw [h8]; exact hb2_pos
  have hb8_lt : b 8 < 1 := by rw [h8]; exact hb2_lt
  have hb9_pos : 0 < b 9 := by rw [h9]; exact ha2_pos
  have hb9_lt : b 9 < 1 := by rw [h9]; exact ha2_lt
  have hprod_ab_lt : (1 - pA) ^ 2 * (1 - pB) ^ 2 < 1 := by
    have := (one_sub_mul_mem_Ioo ha2_pos ha2_lt hb2_pos hb2_lt.le).1
    linarith
  have hb567_pos : 0 < b 5 * b 6 * b 7 := by
    rw [h5, h6, h7,
      show -(1 - pA) * (1 - pB) ^ 2 * -(1 - pA) = (1 - pA) ^ 2 * (1 - pB) ^ 2 by ring]
    positivity
  have hb567_lt : b 5 * b 6 * b 7 < 1 := by
    rw [h5, h6, h7,
      show -(1 - pA) * (1 - pB) ^ 2 * -(1 - pA) = (1 - pA) ^ 2 * (1 - pB) ^ 2 by ring]
    exact hprod_ab_lt
  have hb1012_pos : 0 < b 10 * b 1 * b 2 := by
    rw [h10, h1, h2,
      show -(1 - pB) * (1 - pA) ^ 2 * -(1 - pB) = (1 - pA) ^ 2 * (1 - pB) ^ 2 by ring]
    positivity
  have hb1012_lt : b 10 * b 1 * b 2 < 1 := by
    rw [h10, h1, h2,
      show -(1 - pB) * (1 - pA) ^ 2 * -(1 - pB) = (1 - pA) ^ 2 * (1 - pB) ^ 2 by ring]
    exact hprod_ab_lt
  have ht1 : 0 < (-b 4 * b 5 * b 6 * b 7 * b 8 * b 9 * b 10) * (1 - b 1) * (1 - b 3) := by
    have hprod : 0 < -b 4 * b 5 * b 6 * b 7 * b 8 * b 9 * b 10 := by
      rw [show -b 4 * b 5 * b 6 * b 7 * b 8 * b 9 * b 10 =
        b 4 * (b 5 * b 6 * b 7) * b 8 * b 9 * (-b 10) by ring]
      have hb10_pos : 0 < -b 10 := by rw [h10]; linarith
      positivity
    have h1b1 : 0 < 1 - b 1 := by linarith
    have h1b3 : 0 < 1 - b 3 := by linarith
    positivity
  have ht2 : 0 < (1 - b 4) * (-b 5 * (1 - b 6)) := by
    have : 0 < 1 - b 4 := by linarith
    have : 0 < -b 5 := by linarith
    have : 0 < 1 - b 6 := by linarith
    positivity
  have ht3 : 0 < (1 - b 4) *
      (1 - b 5 * b 6 * b 7 * (1 - b 8 * (1 - b 9 * (1 - b 10 * b 1 * b 2 * (1 - b 3))))) := by
    have hw3 : 0 < 1 - b 3 ∧ 1 - b 3 < 1 := ⟨by linarith, by linarith⟩
    have hw2 := one_sub_mul_mem_Ioo hb1012_pos hb1012_lt hw3.1 hw3.2.le
    have hw1 := one_sub_mul_mem_Ioo hb9_pos hb9_lt hw2.1 hw2.2.le
    have hw0 := one_sub_mul_mem_Ioo hb8_pos hb8_lt hw1.1 hw1.2.le
    have hmain := (one_sub_mul_mem_Ioo hb567_pos hb567_lt hw0.1 hw0.2.le).1
    exact mul_pos (by linarith) hmain
  linarith

/-- Closed-loop pairing identity and strict positivity between Case 1 and Case 3 for
$\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$:
$\xi(5, 10)(1 - b_1) + \xi(8, 10)(1 - b_1) = \xi(8, 10)(1 - b_1)(1 - b_5 b_6 b_7) > 0$. -/
theorem example_tenBlock_closed_loop_pos {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) :
    let b := blockTerm 5 tenBlockR tenBlockS pA pB
    xiFactor b 5 10 * (1 - b 1) + xiFactor b 8 10 * (1 - b 1) =
        xiFactor b 8 10 * (1 - b 1) * (1 - b 5 * b 6 * b 7) ∧
      0 < xiFactor b 8 10 * (1 - b 1) * (1 - b 5 * b 6 * b 7) := by
  dsimp only
  obtain ⟨h1, _, _, _, h5, h6, h7, h8, h9, h10⟩ := tenBlock_vals pA pB
  set b := blockTerm 5 tenBlockR tenBlockS pA pB
  have hxi5 : xiFactor b 5 10 = b 5 * b 6 * b 7 * b 8 * b 9 * b 10 := by
    have := xiFactor_eq_xiLen b 5 6
    norm_num [xiLen] at this
    exact this
  have hxi8 : xiFactor b 8 10 = -(b 8 * b 9 * b 10) := by
    have := xiFactor_eq_xiLen b 8 3
    norm_num [xiLen] at this
    exact this
  refine ⟨by rw [hxi5, hxi8]; ring, ?_⟩
  have hqa0 : 0 < 1 - pA := by linarith
  have hqa1 : 1 - pA < 1 := by linarith
  have hqb0 : 0 < 1 - pB := by linarith
  have hqb1 : 1 - pB < 1 := by linarith
  have hpos_xi8 : 0 < xiFactor b 8 10 := by
    rw [hxi8, h8, h9, h10,
      show -((1 - pB) ^ 2 * (1 - pA) ^ 2 * -(1 - pB)) = (1 - pB) ^ 3 * (1 - pA) ^ 2 by ring]
    positivity
  have hpos_1b1 : 0 < 1 - b 1 := by
    have : b 1 < 1 := by rw [h1]; exact pow_lt_one₀ hqa0.le hqa1 (by norm_num)
    linarith
  have hpos_1b567 : 0 < 1 - b 5 * b 6 * b 7 := by
    rw [h5, h6, h7,
      show -(1 - pA) * (1 - pB) ^ 2 * -(1 - pA) = (1 - pA) ^ 2 * (1 - pB) ^ 2 by ring]
    have ha2_pos : 0 < (1 - pA) ^ 2 := sq_pos_of_pos hqa0
    have ha2_lt : (1 - pA) ^ 2 < 1 := pow_lt_one₀ hqa0.le hqa1 (by norm_num)
    have hb2_pos : 0 < (1 - pB) ^ 2 := sq_pos_of_pos hqb0
    have hb2_lt : (1 - pB) ^ 2 < 1 := pow_lt_one₀ hqb0.le hqb1 (by norm_num)
    exact (one_sub_mul_mem_Ioo ha2_pos ha2_lt hb2_pos hb2_lt.le).1
  positivity

/-- For the ten-block strategy $\boldsymbol{a} = (2, 1, 2, 2, 1, 2, 1, 2, 2, 1)$ and any distinct
arm winning probabilities $p_A, p_B \in (0, 1)$, both $Q > 0$ and the casino's asymptotic profit
expectation $R_D > 0$. -/
theorem example_tenBlock_casinoProfit_pos {pA pB : ℝ}
    (hpA0 : 0 < pA) (hpA1 : pA < 1) (hpB0 : 0 < pB) (hpB1 : pB < 1) (hne : pA ≠ pB) :
    0 < structureFactorQ 5 tenBlockR tenBlockS pA pB ∧
      0 < patternCasinoProfit (alternatingPattern 5 tenBlockR tenBlockS) pA pB := by
  have hr : ∀ k, 0 < tenBlockR k := by decide
  have hs : ∀ k, 0 < tenBlockS k := by decide
  exact ⟨structureFactorQ_pos (by decide) hr hs hpA0 hpA1 hpB0 hpB1,
    (alternatingPattern_casinoProfit_pos_iff (by decide) hr hs hpA0 hpA1 hpB0 hpB1).mpr hne⟩

end Papers.arxiv_2212_11766
