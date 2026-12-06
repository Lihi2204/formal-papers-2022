module

/- Source paper attribution (adapted work):
   Adapted from: Shaofeng Lu, Minling Feng, and Kunpeng Wu, "On the Exactness of an
   Energy-efficient Train Control model based on Convex Optimization", arXiv:2202.06303 (v1),
   https://arxiv.org/abs/2202.06303. Copyright (c) 2022 Shaofeng Lu, Minling Feng, Kunpeng Wu;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2202_06303.ExactnessPart1

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Full-Horizon Relaxation Exactness

Lean 4 formalization of the local speed-reduction and intermediate-anchor generalizations
(concluding Section 3), single-sided braking-power-slack hyperbolic exactness, terminal and
interior quadratic relaxation exactness (`\beta_i = v_i^2` across all segments), and the repaired
main exactness equivalence between the nonconvex and full-horizon relaxed energy-efficient train
control (EETC) formulations from Shaofeng Lu, Minling Feng, and Kunpeng Wu,
*On the Exactness of an Energy-efficient Train Control model based on Convex Optimization*
(`arXiv:2202.06303v1`). See `Papers.arxiv_2202_06303.Counterexamples` for standing-assumption-
compliant counterexamples illustrating the necessity of the terminal and interior conditions.

## Main declarations

* **Part 1 generalizations**: `Papers.arxiv_2202_06303.exists_anchor_part1_strict_descent`,
  `Papers.arxiv_2202_06303.exists_local_vel_strict_descent`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_of_anchor_slack`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_of_anchor_slack_full`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_of_brakePower_slack_relaxed`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_of_brakePower_slack_full`,
  `Papers.arxiv_2202_06303.alpha_eq_inv_vel_of_brakePower_slack_relaxed`,
  `Papers.arxiv_2202_06303.alpha_eq_inv_vel_of_brakePower_slack_full`.
* **Full-horizon quadratic exactness**: `Papers.arxiv_2202_06303.beta_last_eq_sq_of_lower_slack`,
  `Papers.arxiv_2202_06303.beta_last_eq_sq_of_brakePower_slack`,
  `Papers.arxiv_2202_06303.beta_eq_sq_of_isFullRelaxedOptimal`,
  `Papers.arxiv_2202_06303.beta_eq_sq_all_of_isFullRelaxedOptimal`.
* **Main exactness theorems**: `Papers.arxiv_2202_06303.exactness_of_isFullRelaxedOptimal`,
  `Papers.arxiv_2202_06303.isFullRelaxedOptimal_toRelaxedTraj_of_isNonconvexOptimal`,
  `Papers.arxiv_2202_06303.exactness_of_highRegenEff`,
  `Papers.arxiv_2202_06303.exactness_of_highRegenEff_nonvacuous`.

## Source correspondence

* `arXiv:2202.06303v1`, Section 3 (line 562):
  `Papers.arxiv_2202_06303.exists_local_vel_strict_descent`,
  `Papers.arxiv_2202_06303.exists_anchor_part1_strict_descent`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_of_anchor_slack`,
  `Papers.arxiv_2202_06303.alpha_mul_vel_eq_one_of_brakePower_slack_full`.
* `arXiv:2202.06303v1`, Subsection 3.2 (lines 532–533):
  `Papers.arxiv_2202_06303.beta_last_eq_sq_of_lower_slack`,
  `Papers.arxiv_2202_06303.beta_last_eq_sq_of_brakePower_slack`,
  `Papers.arxiv_2202_06303.beta_eq_sq_of_isFullRelaxedOptimal`,
  `Papers.arxiv_2202_06303.beta_eq_sq_all_of_isFullRelaxedOptimal`.
* `arXiv:2202.06303v1`, Section 3 (Theorem 1, lines 309–320):
  `Papers.arxiv_2202_06303.exactness_of_isFullRelaxedOptimal`,
  `Papers.arxiv_2202_06303.isFullRelaxedOptimal_toRelaxedTraj_of_isNonconvexOptimal`,
  `Papers.arxiv_2202_06303.exactness_of_highRegenEff`.

## Formalization Notes

1. **Literal terminal quadratic constraint omission (Equation (11) vs. Assumption 2
   and lines 532–533)**: Equation (11) imposes `v_i^2 \le \beta_i` only for
   `1 \le i \le N - 1`, leaving `\beta_N \ge 0` unconstrained by `v_N^2`. On the flat physical
   instance `Papers.arxiv_2202_06303.literalTerminalGapParams`, every literal relaxed optimum sets
   `\beta_2 = 0 < v_2^2`, refuting both `\beta_2 = v_2^2` and Assumption 2 (`v_N^2 < \beta_N`)
   with a strict objective gap (`Papers.arxiv_2202_06303.literalTerminalGapCounterexample`).
2. **Interior braking-to-traction transition under lossy regeneration**: In full-horizon Model B
   (`IsFullRelaxedOptimal`, imposing `v_i^2 \le \beta_i` for all
   `1 \le i \le N`), terminal exactness `\beta_N = v_N^2` holds under flat start and terminal
   braking-power slack (`Papers.arxiv_2202_06303.beta_last_eq_sq_of_brakePower_slack`). On
   `Papers.arxiv_2202_06303.part2CounterParams` (flat start, strict force and power slack
   everywhere, downhill regenerative braking `F_2 < 0` with `\eta_b = 1 / 4`, uphill traction
   `F_3 > 0` with `\eta_t = 1`), every full-horizon relaxed optimum attains
   `\beta_2 = V_{2,\lim}^2 > v_2^2` and strictly undercuts every nonconvex feasible trajectory
   (`Papers.arxiv_2202_06303.part2RegenTransitionCounterexample`). Exactness holds under interior
   boundary slack and `0 < F_i \lor F_{i+1} < 0 \lor 0.5 M / \eta_t < \eta_b (0.5 M + C \Delta d)`
   (`Papers.arxiv_2202_06303.exactness_of_isFullRelaxedOptimal`).
-/

public section

namespace Papers.arxiv_2202_06303

/-! ### 1. Local Speed Reduction, Intermediate-Anchor Descent, and Sharp Part 1 Exactness -/

private theorem forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (k : Fin 2) : P k := by
  fin_cases k; · exact h0
  · exact h1

private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (k : Fin 3) :
    P k := by
  fin_cases k; · exact h0
  · exact h1
  · exact h2

private theorem relaxedWork_eq_force_mul {N : ℕ} {P : TrainParams N} {S : RelaxedTraj N}
    (hS : IsRelaxedFeasible P S) (k : Fin N) :
    P.relaxedSegmentWork (S.v k.succ) (S.β k.castSucc) (S.β k.succ) k = S.F k * P.segLen := by
  rw [isRelaxedFeasible_iff] at hS
  rw [TrainParams.relaxedSegmentWork_def, ← hS.2.2.2.2.2.2.2.2.1 k,
    (hS.2.2.2.2.2.2.2.2.2.1 k).symm]

private theorem mul_div_le_of_le_div_two {c m L δ : ℝ} (hc : 0 < c) (hL : 0 < L) (hm : 0 < m)
    (hδ : δ ≤ m * L / (2 * c)) : c * δ / L ≤ m := by
  have h1 := mul_le_mul_of_nonneg_left hδ hc.le
  have heq : c * (m * L / (2 * c)) = m * L / 2 := by field_simp [hc.ne']
  exact (div_le_iff₀ hL).mpr (by linarith [mul_pos hm hL])

private theorem ofVars_objective_lt_of_single_work_lt {N : ℕ} {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S)
    {u α β : Fin N → ℝ} {i : Fin N}
    (hEi : S.E i = P.minSegmentEnergy (S.F i * P.segLen))
    (hWi : P.relaxedSegmentWork (u i) (Fin.cases 0 β i.castSucc) (β i) i < S.F i * P.segLen)
    (hWne : ∀ k : Fin N, k ≠ i →
      P.relaxedSegmentWork (u k) (Fin.cases 0 β k.castSucc) (β k) k = S.F k * P.segLen) :
    (RelaxedTraj.ofVars P u α β).objective < S.objective := by
  have hSE := (isRelaxedFeasible_iff P S |>.mp hS).2.2.2.2.2.2.2.2.2.2.2.2
  rw [RelaxedTraj.objective_def, RelaxedTraj.objective_def]
  have hEi_lt : (RelaxedTraj.ofVars P u α β).E i < S.E i := by
    rw [RelaxedTraj.ofVars_E, hEi]
    exact P.strictMono_minSegmentEnergy hP.tractEff_pos hP.brakeEff_pos hWi
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i, Finset.mem_univ i, hEi_lt⟩
  by_cases hk : k = i
  · exact hk ▸ hEi_lt.le
  · rw [RelaxedTraj.ofVars_E, hWne k hk, TrainParams.minSegmentEnergy_def]
    exact max_le (hSE k).1 (hSE k).2

private theorem sum_lt_sum_of_pair {N : ℕ} {f g : Fin N → ℝ} {i j : Fin N} (hij : i ≠ j)
    (hpair : f i + f j < g i + g j) (hrest : ∀ k : Fin N, k ≠ i → k ≠ j → f k ≤ g k) :
    (∑ k : Fin N, f k) < ∑ k : Fin N, g k := by
  classical
  have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ.erase i : Finset (Fin N)) :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ f hi, ← Finset.add_sum_erase _ f hj,
    ← Finset.add_sum_erase _ g hi, ← Finset.add_sum_erase _ g hj]
  have hsub := Finset.sum_le_sum fun k (hk : k ∈ (Finset.univ.erase i).erase j) ↦
    hrest k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
  linarith

private noncomputable def anchorAlphaSum {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (m i : Fin N) (εiv : ℝ) : ℝ :=
  ∑ n : Fin N, if m.val ≤ n.val then part1AlphaChain P S i εiv n else 0

private theorem continuousOn_anchorAlphaSum {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (m i : Fin N) {U : Set ℝ}
    (hdom : ∀ x ∈ U, ∀ n : Fin N, n.val < i.val → part1VelChain P S i x n < S.v n.succ) :
    ContinuousOn (anchorAlphaSum P S m i) U := by
  classical
  have hsum : ∀ s : Finset (Fin N), ContinuousOn (fun x ↦ ∑ n ∈ s,
      if m.val ≤ n.val then part1AlphaChain P S i x n else 0) U := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) U)
    | @insert a s ha ih =>
      rw [funext fun x ↦ Finset.sum_insert ha]; refine ContinuousOn.add ?_ ih
      by_cases hma : m.val ≤ a.val
      · simp only [hma, ite_true]; exact continuousOn_part1AlphaChain P S i a (hdom · · a)
      · simp only [hma, ite_false]; exact continuousOn_const
  exact hsum Finset.univ

private theorem anchor_sum_alpha_eq {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (m i : Fin N) (hmi : m.val ≤ i.val) (εiv : ℝ) :
    (∑ k : Fin N, P.segLen * (if k = i then S.α i - anchorAlphaSum P S m i εiv
      else if m.val ≤ k.val then S.α k + part1AlphaChain P S i εiv k else S.α k)) =
      ∑ k : Fin N, P.segLen * S.α k := by
  have hpt : ∀ k : Fin N,
      (if k = i then S.α i - anchorAlphaSum P S m i εiv
        else if m.val ≤ k.val then S.α k + part1AlphaChain P S i εiv k else S.α k) =
        S.α k + (if m.val ≤ k.val then part1AlphaChain P S i εiv k else 0) -
          if k = i then anchorAlphaSum P S m i εiv else 0 := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp only [ite_true, hmi, part1AlphaChain_of_ge P S k εiv le_rfl]; ring
    · by_cases hmk : m.val ≤ k.val <;> simp [hk, hmk]
  rw [show (∑ k : Fin N, P.segLen * _) = P.segLen * ∑ k : Fin N,
      (S.α k + (if m.val ≤ k.val then part1AlphaChain P S i εiv k else 0) -
        if k = i then anchorAlphaSum P S m i εiv else 0) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hpt k]]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp [anchorAlphaSum, Finset.mul_sum]

private theorem anchor_prevBeta_of_le {N : ℕ} {P : TrainParams N} {S : RelaxedTraj N}
    (hS : IsRelaxedFeasible P S) (m i : Fin N) (εiv : ℝ) {k : Fin N} (hk : k.val ≤ m.val) :
    Fin.cases (motive := fun _ ↦ ℝ) 0
        (fun r : Fin N ↦ if m.val ≤ r.val then S.β r.succ - part1BetaChain P S i εiv r
          else S.β r.succ) k.castSucc = S.β k.castSucc := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
  · rw [show k.castSucc = 0 from Fin.ext (by rw [Fin.val_castSucc]; exact hk0), Fin.cases_zero,
      (isRelaxedFeasible_iff P S |>.mp hS).2.1]
  · let n : Fin N := ⟨k.val - 1, by omega⟩
    have hnm : ¬ m.val ≤ n.val := by dsimp only [n]; omega
    rw [show k.castSucc = n.succ from Fin.ext (by
      rw [Fin.val_castSucc, Fin.val_succ]; dsimp [n]; omega), Fin.cases_succ]
    simp only [hnm, ite_false]

private theorem anchor_perturbWork_gt {N : ℕ} {P : TrainParams N} (hM : P.mass ≠ 0)
    {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S) (m i : Fin N) (εiv : ℝ)
    {k : Fin N} (hk : m.val < k.val) :
    P.relaxedSegmentWork (S.v k.succ - part1VelChain P S i εiv k)
        (Fin.cases 0 (fun r : Fin N ↦ if m.val ≤ r.val then
          S.β r.succ - part1BetaChain P S i εiv r else S.β r.succ) k.castSucc)
        (S.β k.succ - part1BetaChain P S i εiv k) k = S.F k * P.segLen := by
  let n : Fin N := ⟨k.val - 1, by omega⟩
  have hcast : k.castSucc = n.succ :=
    Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ]; dsimp only [n]; omega)
  have hmn : m.val ≤ n.val := by dsimp only [n]; omega
  rw [hcast, Fin.cases_succ]; simp only [hmn, ite_true]
  have hrec : 0.5 * P.mass * part1BetaChain P S i εiv n =
      (0.5 * P.mass + P.davisC * P.segLen) * part1BetaChain P S i εiv k +
        P.davisB * P.segLen * part1VelChain P S i εiv k := by
    by_cases hki : k.val ≤ i.val
    · rw [part1BetaChain_step P S i εiv (show n.val < i.val by dsimp only [n]; omega),
        show (⟨n.val + 1, by dsimp only [n]; omega⟩ : Fin N) = k from
          Fin.ext (by dsimp only [n]; omega), half_mass_mul_part1BetaStep hM]
    · have hk_gt : i.val < k.val := not_le.mp hki
      rw [part1BetaChain_of_gt P S i εiv hk_gt, part1VelChain_of_gt P S i εiv hk_gt]
      rcases eq_or_lt_of_le (show i.val ≤ n.val by dsimp only [n]; omega) with h_eq | h_gt
      · rw [show n = i from Fin.ext h_eq.symm, part1BetaChain_self]; ring
      · rw [part1BetaChain_of_gt P S i εiv h_gt]; ring
  rw [← relaxedWork_eq_force_mul hS k, hcast, TrainParams.relaxedSegmentWork_def,
    TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def,
    TrainParams.relaxedDavisDrag_def]; linarith

private noncomputable def anchorPerturbTraj {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (m i : Fin N) (ε : ℝ) : RelaxedTraj N :=
  RelaxedTraj.ofVars P
    (fun k ↦ if m.val ≤ k.val then S.v k.succ - part1VelChain P S i ε k else S.v k.succ)
    (fun k ↦ if k = i then S.α i - anchorAlphaSum P S m i ε
      else if m.val ≤ k.val then S.α k + part1AlphaChain P S i ε k else S.α k)
    (fun k ↦ if m.val ≤ k.val then S.β k.succ - part1BetaChain P S i ε k else S.β k.succ)

private theorem anchorPerturb_feasible {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S) {m i : Fin N} (hmi : m.val ≤ i.val)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_vi : ε < S.v i.succ)
    (hdom_β : ∀ r : Fin N, r.val < i.val → part1BetaChain P S i ε r < S.v r.succ ^ 2)
    (hdom_v : ∀ r : Fin N, r.val < i.val → part1VelChain P S i ε r < S.v r.succ)
    (hβ_nn_chain : ∀ k : Fin N, 0 ≤ part1BetaChain P S i ε k)
    (hα_nn_chain : ∀ k : Fin N, 0 ≤ part1AlphaChain P S i ε k)
    (hε_prod : 1 < (S.v i.succ - ε) * (S.α i - anchorAlphaSum P S m i ε))
    (hWm_lt : P.relaxedSegmentWork (S.v m.succ - part1VelChain P S i ε m) (S.β m.castSucc)
      (S.β m.succ - part1BetaChain P S i ε m) m < S.F m * P.segLen)
    (hε_Flo : max (-P.maxForce) (-P.maxBrakePower * S.α m) <
      P.relaxedSegmentWork (S.v m.succ - part1VelChain P S i ε m) (S.β m.castSucc)
        (S.β m.succ - part1BetaChain P S i ε m) m / P.segLen)
    (hε_Pi : m.val = i.val ∨ (-P.maxBrakePower * (S.α i - anchorAlphaSum P S m i ε) < S.F i ∧
      S.F i < P.maxTractPower * (S.α i - anchorAlphaSum P S m i ε))) :
    IsRelaxedFeasible P (anchorPerturbTraj P S m i ε) ∧
      (IsFullRelaxedFeasible P S → IsFullRelaxedFeasible P (anchorPerturbTraj P S m i ε)) ∧
      (∀ k : Fin N, k ≠ m → (anchorPerturbTraj P S m i ε).F k = S.F k) := by
  have hS_copy := hS; rw [isRelaxedFeasible_iff] at hS_copy
  rcases hS_copy with ⟨_, _, hvpos, hβnn, _, hSsq, hSβlim, hStime, _, _, hSF, hSP, _⟩
  let u' : Fin N → ℝ := fun k ↦
    if m.val ≤ k.val then S.v k.succ - part1VelChain P S i ε k else S.v k.succ
  let α' : Fin N → ℝ := fun k ↦ if k = i then S.α i - anchorAlphaSum P S m i ε
    else if m.val ≤ k.val then S.α k + part1AlphaChain P S i ε k else S.α k
  let β' : Fin N → ℝ := fun k ↦
    if m.val ≤ k.val then S.β k.succ - part1BetaChain P S i ε k else S.β k.succ
  have hW_ne : ∀ k : Fin N, k ≠ m →
      P.relaxedSegmentWork (u' k) (Fin.cases 0 β' k.castSucc) (β' k) k = S.F k * P.segLen := by
    intro k hk; rcases lt_trichotomy k.val m.val with hk_lt | hk_eq | hk_gt
    · simp only [u', β', not_le.mpr hk_lt, ite_false, anchor_prevBeta_of_le hS m i ε hk_lt.le]
      exact relaxedWork_eq_force_mul hS k
    · exact absurd (Fin.ext hk_eq) hk
    · simp only [u', β', hk_gt.le, ite_true]
      exact anchor_perturbWork_gt hP.mass_pos.ne' hS m i ε hk_gt
  have hW_m : P.relaxedSegmentWork (u' m) (Fin.cases 0 β' m.castSucc) (β' m) m =
      P.relaxedSegmentWork (S.v m.succ - part1VelChain P S i ε m) (S.β m.castSucc)
        (S.β m.succ - part1BetaChain P S i ε m) m := by
    simp only [u', β', le_rfl, ite_true, anchor_prevBeta_of_le hS m i ε le_rfl]
  have hu'_pos : ∀ k : Fin N, 0 < u' k := fun k ↦ by
    dsimp only [u']; split_ifs
    · rcases lt_trichotomy k.val i.val with hk_lt | hk_eq | hk_gt
      · exact sub_pos.mpr (hdom_v k hk_lt)
      · rw [Fin.ext hk_eq, part1VelChain_self]; exact sub_pos.mpr hε_vi
      · rw [part1VelChain_of_gt P S i ε hk_gt, sub_zero]; exact hvpos k
    · exact hvpos k
  have hsq_u' : ∀ k : Fin N, S.v k.succ ^ 2 ≤ S.β k.succ → u' k ^ 2 ≤ β' k := fun k hsq ↦ by
    dsimp only [u', β']; split_ifs
    · rcases lt_trichotomy k.val i.val with hk_lt | hk_eq | hk_gt
      · rw [part1VelChain_eq_step P S i ε hk_lt, sub_part1VelStep_sq (hdom_β k hk_lt).le]
        exact sub_le_sub_right hsq _
      · rw [Fin.ext hk_eq] at hsq ⊢; rw [part1VelChain_self, part1BetaChain_self, sub_zero]
        exact (show (S.v i.succ - ε) ^ 2 ≤ S.v i.succ ^ 2 by nlinarith).trans hsq
      · rw [part1VelChain_of_gt P S i ε hk_gt, part1BetaChain_of_gt P S i ε hk_gt,
          sub_zero, sub_zero]; exact hsq
    · exact hsq
  have hfeas : IsRelaxedFeasible P (anchorPerturbTraj P S m i ε) := by
    change IsRelaxedFeasible P (RelaxedTraj.ofVars P u' α' β')
    rw [isRelaxedFeasible_ofVars_iff hP.segLen_pos]
    refine ⟨hu'_pos, fun k ↦ ?_, fun k ↦ ?_, fun k hkN ↦ hsq_u' k (hSsq k hkN),
      fun k ↦ by dsimp only [β']; split_ifs <;> linarith [hSβlim k, hβ_nn_chain k],
      by rw [anchor_sum_alpha_eq P S m i hmi ε, hStime], fun k ↦ ?_, fun k ↦ ?_⟩
    · dsimp only [β']; split_ifs
      · rcases lt_trichotomy k.val i.val with hk_lt | hk_eq | hk_gt
        · exact sub_nonneg.mpr ((hdom_β k hk_lt).le.trans (hSsq k (lt_of_le_of_lt hk_lt i.isLt)))
        · rw [Fin.ext hk_eq, part1BetaChain_self, sub_zero]; exact hβnn i
        · rw [part1BetaChain_of_gt P S i ε hk_gt, sub_zero]; exact hβnn k
      · exact hβnn k
    · rw [div_le_iff₀ (hu'_pos k)]
      by_cases hki : k = i
      · subst hki; simp only [α', u', ite_true, hmi, part1VelChain_self]; linarith
      · simp only [α', hki, ite_false]; by_cases hmk : m.val ≤ k.val
        · simp only [u', hmk, ite_true]
          rcases lt_trichotomy k.val i.val with hk_lt | hk_eq | hk_gt
          · rw [part1AlphaChain_def]; simp only [hk_lt, ite_true]
            have hvk_ne : S.v k.succ - part1VelChain P S i ε k ≠ 0 :=
              (sub_pos.mpr (hdom_v k hk_lt)).ne'
            rw [mul_comm, mul_add_part1AlphaStep hvk_ne, mul_comm]
            exact hS.one_le_alpha_mul_vel k
          · exact absurd (Fin.ext hk_eq) hki
          · rw [part1AlphaChain_of_ge P S i ε hk_gt.le, part1VelChain_of_gt P S i ε hk_gt,
              add_zero, sub_zero]; exact hS.one_le_alpha_mul_vel k
        · simp only [u', hmk, ite_false]; exact hS.one_le_alpha_mul_vel k
    · by_cases hkm : k = m
      · subst hkm; rw [hW_m]
        exact ⟨(le_max_left _ _).trans hε_Flo.le,
          ((div_lt_iff₀ hP.segLen_pos).mpr hWm_lt).le.trans (hSF k).2⟩
      · rw [hW_ne k hkm, mul_div_cancel_right₀ _ hP.segLen_pos.ne']; exact hSF k
    · by_cases hkm : k = m
      · subst hkm; rw [hW_m]
        have hdiv_lt := (div_lt_iff₀ hP.segLen_pos).mpr hWm_lt
        have hlo := (le_max_right _ _).trans_lt hε_Flo
        by_cases hmi_eq : k = i
        · subst hmi_eq
          have hsum_ii : anchorAlphaSum P S k k ε = 0 := Finset.sum_eq_zero fun n _ ↦ by
            split_ifs with hkn; · exact part1AlphaChain_of_ge P S k ε hkn
            · rfl
          simp only [α', ite_true, hsum_ii, sub_zero]; exact ⟨hlo.le, hdiv_lt.le.trans (hSP k).2⟩
        · simp only [α', hmi_eq, ite_false, le_rfl, ite_true]
          exact ⟨by nlinarith [hP.maxBrakePower_pos, hα_nn_chain k],
            by nlinarith [(hSP k).2, hP.maxTractPower_pos, hα_nn_chain k]⟩
      · rw [hW_ne k hkm, mul_div_cancel_right₀ _ hP.segLen_pos.ne']
        by_cases hki : k = i
        · subst hki; simp only [α', ite_true]
          rcases hε_Pi with h_eq | ⟨hlo, hhi⟩
          · exact absurd (Fin.ext h_eq.symm) hkm
          · exact ⟨hlo.le, hhi.le⟩
        · simp only [α', hki, ite_false]; split_ifs
          · exact ⟨by nlinarith [(hSP k).1, hP.maxBrakePower_pos, hα_nn_chain k],
              by nlinarith [(hSP k).2, hP.maxTractPower_pos, hα_nn_chain k]⟩
          · exact hSP k
  exact ⟨hfeas,
    fun hfull ↦ isFullRelaxedFeasible_iff P _ |>.mpr
      ⟨hfeas, fun k ↦ by
        change (RelaxedTraj.ofVars P u' α' β').v k.succ ^ 2 ≤
          (RelaxedTraj.ofVars P u' α' β').β k.succ
        rw [RelaxedTraj.ofVars_v_succ, RelaxedTraj.ofVars_beta_succ]
        exact hsq_u' k ((isFullRelaxedFeasible_iff P S |>.mp hfull).2 k)⟩,
    fun k hk ↦ by
      change (RelaxedTraj.ofVars P u' α' β').F k = S.F k
      rw [RelaxedTraj.ofVars_F, hW_ne k hk, mul_div_cancel_right₀ _ hP.segLen_pos.ne']⟩

/-- Intermediate-anchor Part 1 strict-descent lemma: if `S` is relaxed feasible under
`P.IsPhysical`, `1 < S.α i * S.v i.succ`, and there is a segment `m` with `m.val ≤ i.val`, tight
electrical energy `S.E m = P.minSegmentEnergy (S.F m * P.segLen)`, strict lower force and
braking-power slack at `m`, and strict two-sided power slack at `i` whenever `m.val < i.val`, then
backward propagation from `i` truncated at `m` yields a relaxed feasible `S'` (preserving
full-horizon feasibility) leaving `F_k` constant for all `k ≠ m` and strictly reducing the
objective. -/
theorem exists_anchor_part1_strict_descent {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S) {m i : Fin N} (hmi : m.val ≤ i.val)
    (hEm : S.E m = P.minSegmentEnergy (S.F m * P.segLen)) (hstrict : 1 < S.α i * S.v i.succ)
    (hFm : -P.maxForce < S.F m) (hPm : -P.maxBrakePower * S.α m < S.F m)
    (hPi : m.val < i.val → -P.maxBrakePower * S.α i < S.F i ∧ S.F i < P.maxTractPower * S.α i) :
    ∃ S' : RelaxedTraj N, IsRelaxedFeasible P S' ∧
      (IsFullRelaxedFeasible P S → IsFullRelaxedFeasible P S') ∧
      (∀ k : Fin N, k ≠ m → S'.F k = S.F k) ∧ S'.objective < S.objective := by
  have hvpos := (isRelaxedFeasible_iff P S |>.mp hS).2.2.1
  have hv_nn : ∀ r : Fin N, 0 ≤ S.v r.succ := fun r ↦ (hvpos r).le
  let U₁ : Set ℝ := (⋂ r : Fin N, {x : ℝ | r.val < i.val →
      part1BetaChain P S i x r < S.v r.succ ^ 2}) ∩ Set.Iio (S.v i.succ)
  have hU₁_open : IsOpen U₁ := (isOpen_iInter_of_finite fun r ↦ by
    by_cases hr : r.val < i.val
    · simp only [hr, forall_true_left]
      exact isOpen_lt (continuous_part1BetaChain P S i r) continuous_const
    · have heq : {x : ℝ | r.val < i.val → part1BetaChain P S i x r < S.v r.succ ^ 2} =
          Set.univ := Set.ext fun x ↦ by simp [hr]
      rw [heq]; exact isOpen_univ).inter isOpen_Iio
  have h0_U₁ : (0 : ℝ) ∈ U₁ := ⟨Set.mem_iInter.mpr fun r _ ↦ by
    rw [part1BetaChain_zero_eps P hv_nn i r]; exact sq_pos_of_pos (hvpos r), hvpos i⟩
  have hdom_vel : ∀ x ∈ U₁, ∀ r : Fin N, r.val < i.val →
      part1VelChain P S i x r < S.v r.succ := fun x hx r hr ↦ by
    rw [part1VelChain_eq_step P S i x hr, part1VelStep_def]
    exact sub_lt_self _ (Real.sqrt_pos.mpr (sub_pos.mpr ((Set.mem_iInter.mp hx.1 r) hr)))
  have hsum0 : anchorAlphaSum P S m i 0 = 0 := by
    simp [anchorAlphaSum, part1AlphaChain_zero_eps P hv_nn i]
  have hcontAt_sum : ContinuousAt (anchorAlphaSum P S m i) 0 :=
    (continuousOn_anchorAlphaSum P S m i hdom_vel).continuousAt (IsOpen.mem_nhds hU₁_open h0_U₁)
  let Wm : ℝ → ℝ := fun x ↦ P.relaxedSegmentWork (S.v m.succ - part1VelChain P S i x m)
    (S.β m.castSucc) (S.β m.succ - part1BetaChain P S i x m) m
  have hWm_cont : Continuous Wm := by
    rw [show Wm = fun x ↦ 0.5 * P.mass * (S.β m.succ - part1BetaChain P S i x m -
          S.β m.castSucc) + (P.davisA + P.davisB * (S.v m.succ - part1VelChain P S i x m) +
          P.davisC * (S.β m.succ - part1BetaChain P S i x m)) * P.segLen +
        P.mass * P.gravity * P.altDiff m from funext fun _ ↦ by
      simp [Wm, TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def]]
    have hcβ : Continuous (fun x ↦ S.β m.succ - part1BetaChain P S i x m) :=
      continuous_const.sub (continuous_part1BetaChain P S i m)
    have hcv : Continuous (fun x ↦ S.v m.succ - part1VelChain P S i x m) :=
      continuous_const.sub (continuous_part1VelChain P S i m)
    exact ((continuous_const.mul (hcβ.sub continuous_const)).add
      (((continuous_const.add (continuous_const.mul hcv)).add
        (continuous_const.mul hcβ)).mul continuous_const)).add continuous_const
  have hWm_zero : Wm 0 = S.F m * P.segLen := by
    simp only [Wm, part1VelChain_zero_eps P hv_nn i m, part1BetaChain_zero_eps P hv_nn i m,
      sub_zero, relaxedWork_eq_force_mul hS m]
  have hev_prod : ∀ᶠ x in nhds (0 : ℝ),
      1 < (S.v i.succ - x) * (S.α i - anchorAlphaSum P S m i x) :=
    ((continuousAt_const.sub continuousAt_id).mul (continuousAt_const.sub hcontAt_sum)).eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds
        (show 1 < (S.v i.succ - 0) * (S.α i - anchorAlphaSum P S m i 0) by
          rw [sub_zero, hsum0, sub_zero, mul_comm]; exact hstrict))
  have hev_Flo : ∀ᶠ x in nhds (0 : ℝ),
      max (-P.maxForce) (-P.maxBrakePower * S.α m) < Wm x / P.segLen :=
    (hWm_cont.div_const P.segLen).continuousAt.eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds
        (show max (-P.maxForce) (-P.maxBrakePower * S.α m) < Wm 0 / P.segLen by
          rw [hWm_zero, mul_div_cancel_right₀ _ hP.segLen_pos.ne']; exact max_lt hFm hPm))
  have hev_Pi : ∀ᶠ x in nhds (0 : ℝ), m.val = i.val ∨
      (-P.maxBrakePower * (S.α i - anchorAlphaSum P S m i x) < S.F i ∧
        S.F i < P.maxTractPower * (S.α i - anchorAlphaSum P S m i x)) := by
    rcases eq_or_lt_of_le hmi with heq | hlt
    · exact Filter.Eventually.of_forall fun _ ↦ Or.inl heq
    · obtain ⟨hlo, hhi⟩ := hPi hlt
      have h1 := (continuousAt_const.mul (continuousAt_const.sub hcontAt_sum)).eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds
          (show -P.maxBrakePower * (S.α i - anchorAlphaSum P S m i 0) < S.F i by
            rw [hsum0, sub_zero]; exact hlo))
      have h2 := (continuousAt_const.mul (continuousAt_const.sub hcontAt_sum)).eventually
        ((isOpen_lt continuous_const continuous_id).mem_nhds
          (show S.F i < P.maxTractPower * (S.α i - anchorAlphaSum P S m i 0) by
            rw [hsum0, sub_zero]; exact hhi))
      exact (h1.and h2).mono fun _ h ↦ Or.inr h
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.Eventually.and (IsOpen.mem_nhds hU₁_open h0_U₁) (hev_prod.and (hev_Flo.and hev_Pi)))
  let ε : ℝ := δ / 2; have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_Ico : ε ∈ Set.Ico 0 δ := ⟨hε_pos.le, half_lt_self hδ_pos⟩
  have hIco_ball : ∀ z ∈ Set.Ico 0 δ, z ∈ Metric.ball (0 : ℝ) δ := fun z hz ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz.1]; exact hz.2
  have hdom_Ico : ∀ z ∈ Set.Ico 0 δ, ∀ r : Fin N, r.val < i.val →
      part1BetaChain P S i z r < S.v r.succ ^ 2 :=
    fun z hz r hr ↦ Set.mem_iInter.mp (hball (hIco_ball z hz)).1.1 r hr
  obtain ⟨hε_U₁, hε_prod, hε_Flo, hε_Pi⟩ := hball (hIco_ball ε hε_Ico)
  have hβ_nn_chain : ∀ k : Fin N, 0 ≤ part1BetaChain P S i ε k := fun k ↦ by
    rcases lt_trichotomy k.val i.val with hk_lt | hk_eq | hk_gt
    · have h := strictMonoOn_part1BetaChain hP hv_nn hk_lt hdom_Ico ⟨le_rfl, hδ_pos⟩ hε_Ico hε_pos
      dsimp only at h; rw [part1BetaChain_zero_eps P hv_nn i k] at h; exact h.le
    · rw [Fin.ext hk_eq, part1BetaChain_self]
    · rw [part1BetaChain_of_gt P S i ε hk_gt]
  have hα_nn_chain : ∀ k : Fin N, 0 ≤ part1AlphaChain P S i ε k := fun k ↦ by
    by_cases hk_lt : k.val < i.val
    · have h := strictMonoOn_part1AlphaChain hP hvpos hS.alpha_pos hk_lt hdom_Ico
        ⟨le_rfl, hδ_pos⟩ hε_Ico hε_pos
      dsimp only at h; rw [part1AlphaChain_zero_eps P hv_nn i k] at h; exact h.le
    · rw [part1AlphaChain_of_ge P S i ε (not_lt.mp hk_lt)]
  have hvm_pos : 0 < part1VelChain P S i ε m := by
    have h := strictMonoOn_part1VelChain hP hv_nn hmi hdom_Ico ⟨le_rfl, hδ_pos⟩ hε_Ico hε_pos
    dsimp only at h; rwa [part1VelChain_zero_eps P hv_nn i m] at h
  have hWm_lt : Wm ε < S.F m * P.segLen := by
    rw [← hWm_zero]; simp only [Wm, part1VelChain_zero_eps P hv_nn i m,
      part1BetaChain_zero_eps P hv_nn i m, sub_zero, TrainParams.relaxedSegmentWork_def,
      TrainParams.relaxedDavisDrag_def]
    linarith [mul_pos (mul_pos hP.davisB_pos hP.segLen_pos) hvm_pos,
      mul_nonneg (add_nonneg hP.half_mass_pos.le (mul_nonneg hP.davisC_pos.le hP.segLen_pos.le))
        (hβ_nn_chain m)]
  obtain ⟨hfeas, hfull, hFne⟩ := anchorPerturb_feasible hP hS hmi hε_pos hε_U₁.2
    (hdom_Ico ε hε_Ico) (hdom_vel ε hε_U₁) hβ_nn_chain hα_nn_chain hε_prod hWm_lt hε_Flo hε_Pi
  refine ⟨anchorPerturbTraj P S m i ε, hfeas, hfull, hFne,
    ofVars_objective_lt_of_single_work_lt hP hS hEm
      (by simpa only [le_rfl, ite_true, anchor_prevBeta_of_le hS m i ε le_rfl] using hWm_lt)
      fun k hk ↦ (div_eq_iff hP.segLen_pos.ne').mp (by
        have h := hFne k hk; simpa only [anchorPerturbTraj, RelaxedTraj.ofVars_F] using h)⟩

/-- Local single-segment speed-reduction strict-descent lemma: if a relaxed feasible trajectory `S`
has tight electrical energy on segment `i`, `1 < S.α i * S.v i.succ`, `-P.maxForce < S.F i`, and
`-P.maxBrakePower * S.α i < S.F i`, reducing `v_i` yields a feasible `S'` (preserving full-horizon
feasibility) with `S'.F k = S.F k` for `k ≠ i` and `S'.objective < S.objective`, even if upper
traction bounds are active at `i`. -/
theorem exists_local_vel_strict_descent {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hS : IsRelaxedFeasible P S) {i : Fin N}
    (hEi : S.E i = P.minSegmentEnergy (S.F i * P.segLen)) (hstrict : 1 < S.α i * S.v i.succ)
    (hFlo : -P.maxForce < S.F i) (hPlo : -P.maxBrakePower * S.α i < S.F i) :
    ∃ S' : RelaxedTraj N, IsRelaxedFeasible P S' ∧
      (IsFullRelaxedFeasible P S → IsFullRelaxedFeasible P S') ∧
      (∀ k : Fin N, k ≠ i → S'.F k = S.F k) ∧ S'.objective < S.objective :=
  exists_anchor_part1_strict_descent hP hS le_rfl hEi hstrict hFlo hPlo
    fun hlt ↦ absurd hlt (lt_irrefl _)

/-- Intermediate-anchor hyperbolic exactness `S.α i * S.v i.succ = 1` for a literal relaxed
optimum `S` when an anchor `m` (`m.val ≤ i.val`) has strict lower force/braking-power slack and
segment `i` has two-sided power slack whenever `m.val < i.val`. -/
theorem alpha_mul_vel_eq_one_of_anchor_slack {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hopt : IsRelaxedOptimal P S) {m i : Fin N} (hmi : m.val ≤ i.val)
    (hFm : -P.maxForce < S.F m) (hPm : -P.maxBrakePower * S.α m < S.F m)
    (hPi : m.val < i.val → -P.maxBrakePower * S.α i < S.F i ∧ S.F i < P.maxTractPower * S.α i) :
    S.α i * S.v i.succ = 1 := by
  by_contra hne
  obtain ⟨S', hS', _, _, hlt⟩ := exists_anchor_part1_strict_descent hP hopt.1 hmi
    (E_eq_minSegmentEnergy_of_isRelaxedOptimal hP.segLen_pos hopt m)
    (lt_of_le_of_ne (hopt.1.one_le_alpha_mul_vel i) (Ne.symm hne)) hFm hPm hPi
  exact (hlt.trans_le (hopt.2 S' hS')).false

/-- Intermediate-anchor hyperbolic exactness `S.α i * S.v i.succ = 1` for a full-horizon relaxed
optimum `S` when an anchor `m` (`m.val ≤ i.val`) has strict lower force/braking-power slack and
segment `i` has two-sided power slack whenever `m.val < i.val`. -/
theorem alpha_mul_vel_eq_one_of_anchor_slack_full {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S) {m i : Fin N} (hmi : m.val ≤ i.val)
    (hFm : -P.maxForce < S.F m) (hPm : -P.maxBrakePower * S.α m < S.F m)
    (hPi : m.val < i.val → -P.maxBrakePower * S.α i < S.F i ∧ S.F i < P.maxTractPower * S.α i) :
    S.α i * S.v i.succ = 1 := by
  by_contra hne
  obtain ⟨S', _, hS'full, _, hlt⟩ := exists_anchor_part1_strict_descent hP hopt.1.1 hmi
    (E_eq_minSegmentEnergy_of_isFullRelaxedOptimal hP.segLen_pos hopt m)
    (lt_of_le_of_ne (hopt.1.1.one_le_alpha_mul_vel i) (Ne.symm hne)) hFm hPm hPi
  exact (hlt.trans_le (hopt.2 S' (hS'full hopt.1))).false

/-- Sharp single-sided braking-power-slack Part 1 exactness for the literal relaxed problem under
physical parameters and flat start: `S.α i * S.v i.succ = 1` whenever `i.val = 0` or
`-P.maxBrakePower * S.α i < S.F i`, regardless of upper traction saturation. -/
theorem alpha_mul_vel_eq_one_of_brakePower_slack_relaxed {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsRelaxedOptimal P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0) (i : Fin N)
    (hbrake : i.val = 0 ∨ -P.maxBrakePower * S.α i < S.F i) : S.α i * S.v i.succ = 1 := by
  rcases hbrake with hi0 | hPlo
  · exact alpha_mul_vel_eq_one_of_isRelaxedOptimal hN hP hopt hH0 i (Or.inl hi0)
  · by_cases hFlo : -P.maxForce < S.F i
    · exact alpha_mul_vel_eq_one_of_anchor_slack hP hopt le_rfl hFlo hPlo
        fun hlt ↦ absurd hlt (lt_irrefl _)
    · have hSF := ((isRelaxedFeasible_iff P S |>.mp hopt.1).2.2.2.2.2.2.2.2.2.2.1 i).1
      exact alpha_mul_vel_eq_one_of_isRelaxedOptimal hN hP hopt hH0 i (Or.inr ⟨hPlo,
        by linarith [hP.maxForce_pos, mul_pos hP.maxTractPower_pos (hopt.1.alpha_pos i)]⟩)

/-- Sharp single-sided braking-power-slack Part 1 exactness for the full-horizon relaxed problem
under physical parameters and flat start: `S.α i * S.v i.succ = 1` whenever `i.val = 0` or
`-P.maxBrakePower * S.α i < S.F i`, regardless of upper traction saturation. -/
theorem alpha_mul_vel_eq_one_of_brakePower_slack_full {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0) (i : Fin N)
    (hbrake : i.val = 0 ∨ -P.maxBrakePower * S.α i < S.F i) : S.α i * S.v i.succ = 1 := by
  rcases hbrake with hi0 | hPlo
  · exact alpha_mul_vel_eq_one_of_isFullRelaxedOptimal hN hP hopt hH0 i (Or.inl hi0)
  · by_cases hFlo : -P.maxForce < S.F i
    · exact alpha_mul_vel_eq_one_of_anchor_slack_full hP hopt le_rfl hFlo hPlo
        fun hlt ↦ absurd hlt (lt_irrefl _)
    · have hSF := ((isRelaxedFeasible_iff P S |>.mp hopt.1.1).2.2.2.2.2.2.2.2.2.2.1 i).1
      exact alpha_mul_vel_eq_one_of_isFullRelaxedOptimal hN hP hopt hH0 i (Or.inr ⟨hPlo,
        by linarith [hP.maxForce_pos, mul_pos hP.maxTractPower_pos (hopt.1.1.alpha_pos i)]⟩)

/-- Global reciprocal-speed exactness `∀ i, S.α i = 1 / S.v i.succ` for any literal relaxed optimum
under physical parameters, flat start, and non-initial braking-power slack. -/
theorem alpha_eq_inv_vel_of_brakePower_slack_relaxed {N : ℕ} {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsRelaxedOptimal P S)
    (hH0 : ∀ hN : 0 < N, P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hbrake : ∀ i : Fin N, 0 < i.val → -P.maxBrakePower * S.α i < S.F i)
    (i : Fin N) : S.α i = 1 / S.v i.succ :=
  have hN := Nat.zero_lt_of_lt i.isLt
  eq_one_div_of_mul_eq_one_left (alpha_mul_vel_eq_one_of_brakePower_slack_relaxed hN hP hopt
    (hH0 hN) i ((Nat.eq_zero_or_pos i.val).imp id (hbrake i)))

/-- Global reciprocal-speed exactness `∀ i, S.α i = 1 / S.v i.succ` for any full-horizon relaxed
optimum under physical parameters, flat start, and non-initial braking-power slack. -/
theorem alpha_eq_inv_vel_of_brakePower_slack_full {N : ℕ} {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S)
    (hH0 : ∀ hN : 0 < N, P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hbrake : ∀ i : Fin N, 0 < i.val → -P.maxBrakePower * S.α i < S.F i)
    (i : Fin N) : S.α i = 1 / S.v i.succ :=
  have hN := Nat.zero_lt_of_lt i.isLt
  eq_one_div_of_mul_eq_one_left (alpha_mul_vel_eq_one_of_brakePower_slack_full hN hP hopt
    (hH0 hN) i ((Nat.eq_zero_or_pos i.val).imp id (hbrake i)))

/-! ### 2. Full-Horizon Terminal and Interior Quadratic Exactness -/

private noncomputable def singleBetaPerturb {N : ℕ} (P : TrainParams N) (S : RelaxedTraj N)
    (i : Fin N) (δ : ℝ) : RelaxedTraj N :=
  RelaxedTraj.ofVars P (fun k ↦ S.v k.succ) S.α
    (fun k ↦ if k = i then S.β i.succ - δ else S.β k.succ)

private theorem singleBetaPerturb_spec {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hS_full : IsFullRelaxedFeasible P S) {i : Fin N} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_gap : δ ≤ S.β i.succ - S.v i.succ ^ 2)
    (hlo_step : (0.5 * P.mass + P.davisC * P.segLen) * δ / P.segLen ≤
      min (S.F i + P.maxForce) (S.F i + P.maxBrakePower * S.α i))
    (hhi_step : ∀ hi : i.val + 1 < N, 0.5 * P.mass * δ / P.segLen ≤
      min (P.maxForce - S.F ⟨i.val + 1, hi⟩)
        (P.maxTractPower * S.α ⟨i.val + 1, hi⟩ - S.F ⟨i.val + 1, hi⟩)) :
    IsFullRelaxedFeasible P (singleBetaPerturb P S i δ) ∧
      (singleBetaPerturb P S i δ).E i =
        P.minSegmentEnergy (S.F i * P.segLen - (0.5 * P.mass + P.davisC * P.segLen) * δ) ∧
      (∀ hi : i.val + 1 < N, (singleBetaPerturb P S i δ).E ⟨i.val + 1, hi⟩ =
        P.minSegmentEnergy (S.F ⟨i.val + 1, hi⟩ * P.segLen + 0.5 * P.mass * δ)) ∧
      (∀ k : Fin N, k ≠ i → k.val ≠ i.val + 1 →
        (singleBetaPerturb P S i δ).E k ≤ S.E k) := by
  have hS := (isFullRelaxedFeasible_iff P S |>.mp hS_full).1
  have hS_sq := (isFullRelaxedFeasible_iff P S |>.mp hS_full).2
  have hS_copy := hS; rw [isRelaxedFeasible_iff] at hS_copy
  rcases hS_copy with ⟨_, hSβ0, hvpos, _, hSα, _, hSβlim, hStime, _, _, hSF, hSP, hSE⟩
  let β' : Fin N → ℝ := fun k ↦ if k = i then S.β i.succ - δ else S.β k.succ
  have hprev_ne : ∀ k : Fin N, k.val ≠ i.val + 1 →
      Fin.cases (motive := fun _ ↦ ℝ) 0 β' k.castSucc = S.β k.castSucc := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
    · rw [show k.castSucc = 0 from Fin.ext (by rw [Fin.val_castSucc]; exact hk0),
        Fin.cases_zero, hSβ0]
    · let n : Fin N := ⟨k.val - 1, by omega⟩
      have hcast : k.castSucc = n.succ :=
        Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ]; dsimp only [n]; omega)
      have hni : n ≠ i := fun h ↦ hk (by have := congrArg Fin.val h; dsimp only [n] at this; omega)
      rw [hcast, Fin.cases_succ]; simp only [β', hni, ite_false]
  have hW_i : P.relaxedSegmentWork (S.v i.succ) (Fin.cases 0 β' i.castSucc) (β' i) i =
      S.F i * P.segLen - (0.5 * P.mass + P.davisC * P.segLen) * δ := by
    rw [hprev_ne i (by omega)]; simp only [β', ite_true]
    have horig := relaxedWork_eq_force_mul hS i
    rw [TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def] at horig ⊢; linarith
  have hW_next : ∀ hi : i.val + 1 < N,
      P.relaxedSegmentWork (S.v (⟨i.val + 1, hi⟩ : Fin N).succ)
        (Fin.cases 0 β' (⟨i.val + 1, hi⟩ : Fin N).castSucc) (β' ⟨i.val + 1, hi⟩) ⟨i.val + 1, hi⟩ =
        S.F ⟨i.val + 1, hi⟩ * P.segLen + 0.5 * P.mass * δ := fun hi ↦ by
    let inext : Fin N := ⟨i.val + 1, hi⟩
    have hcast : inext.castSucc = i.succ := Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ])
    have hne : inext ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [inext] at this; omega
    change P.relaxedSegmentWork (S.v inext.succ) (Fin.cases 0 β' inext.castSucc)
      (β' inext) inext = S.F inext * P.segLen + 0.5 * P.mass * δ
    rw [hcast, Fin.cases_succ]; simp only [β', ite_true, hne, ite_false]
    have horig := relaxedWork_eq_force_mul hS inext; rw [hcast] at horig
    rw [TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def] at horig ⊢
    linarith
  have hW_other : ∀ k : Fin N, k ≠ i → k.val ≠ i.val + 1 →
      P.relaxedSegmentWork (S.v k.succ) (Fin.cases 0 β' k.castSucc) (β' k) k =
        S.F k * P.segLen := fun k hki hkn ↦ by
    rw [hprev_ne k hkn]; simp only [β', hki, ite_false]; exact relaxedWork_eq_force_mul hS k
  have hc₁_pos : 0 < (0.5 * P.mass + P.davisC * P.segLen) * δ / P.segLen :=
    div_pos (mul_pos (add_pos hP.half_mass_pos (mul_pos hP.davisC_pos hP.segLen_pos)) hδ_pos)
      hP.segLen_pos
  have hc₂_pos : 0 < 0.5 * P.mass * δ / P.segLen :=
    div_pos (mul_pos hP.half_mass_pos hδ_pos) hP.segLen_pos
  refine ⟨?_,
    by rw [singleBetaPerturb, RelaxedTraj.ofVars_E]; exact congrArg P.minSegmentEnergy hW_i,
    fun hi ↦ by
      rw [singleBetaPerturb, RelaxedTraj.ofVars_E]; exact congrArg P.minSegmentEnergy (hW_next hi),
    fun k hki hkn ↦ by
      rw [singleBetaPerturb, RelaxedTraj.ofVars_E, hW_other k hki hkn,
        TrainParams.minSegmentEnergy_def]; exact max_le (hSE k).1 (hSE k).2⟩
  rw [singleBetaPerturb, isFullRelaxedFeasible_ofVars_iff hP.segLen_pos]
  refine ⟨hvpos, hSα,
    fun k ↦ by split_ifs with hk; · subst hk; linarith
               · exact hS_sq k,
    fun k ↦ by split_ifs with hk; · subst hk; linarith [hSβlim k]
               · exact hSβlim k,
    hStime, fun k ↦ ?_, fun k ↦ ?_⟩
  · by_cases hki : k = i
    · subst hki; rw [hW_i, sub_div, mul_div_cancel_right₀ _ hP.segLen_pos.ne']
      exact ⟨by linarith [hlo_step.trans (min_le_left _ _)], by linarith [(hSF k).2]⟩
    · by_cases hkn : k.val = i.val + 1
      · have hi : i.val + 1 < N := hkn ▸ k.isLt
        rw [show k = ⟨i.val + 1, hi⟩ from Fin.ext hkn, hW_next hi, add_div,
          mul_div_cancel_right₀ _ hP.segLen_pos.ne']
        exact ⟨by linarith [(hSF ⟨i.val + 1, hi⟩).1],
          by linarith [(hhi_step hi).trans (min_le_left _ _)]⟩
      · rw [hW_other k hki hkn, mul_div_cancel_right₀ _ hP.segLen_pos.ne']; exact hSF k
  · by_cases hki : k = i
    · subst hki; rw [hW_i, sub_div, mul_div_cancel_right₀ _ hP.segLen_pos.ne']
      exact ⟨by linarith [hlo_step.trans (min_le_right _ _)], by linarith [(hSP k).2]⟩
    · by_cases hkn : k.val = i.val + 1
      · have hi : i.val + 1 < N := hkn ▸ k.isLt
        rw [show k = ⟨i.val + 1, hi⟩ from Fin.ext hkn, hW_next hi, add_div,
          mul_div_cancel_right₀ _ hP.segLen_pos.ne']
        exact ⟨by linarith [(hSP ⟨i.val + 1, hi⟩).1],
          by linarith [(hhi_step hi).trans (min_le_right _ _)]⟩
      · rw [hW_other k hki hkn, mul_div_cancel_right₀ _ hP.segLen_pos.ne']; exact hSP k

/-- Local terminal quadratic exactness `β_N = v_N^2` for any full-horizon relaxed optimum `S` whose
terminal segment has strict lower force and braking-power slack. -/
theorem beta_last_eq_sq_of_lower_slack {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S)
    (hFlo : -P.maxForce < S.F ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
    (hPlo : -P.maxBrakePower * S.α ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ <
      S.F ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) :
    S.β (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ =
      S.v (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ ^ 2 := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩; by_contra hne
  have hgap : 0 < S.β last.succ - S.v last.succ ^ 2 :=
    sub_pos.mpr (lt_of_le_of_ne (hopt.1.2 last) (Ne.symm hne))
  let c : ℝ := 0.5 * P.mass + P.davisC * P.segLen
  have hc_pos : 0 < c := add_pos hP.half_mass_pos (mul_pos hP.davisC_pos hP.segLen_pos)
  let m : ℝ := min (S.F last + P.maxForce) (S.F last + P.maxBrakePower * S.α last)
  have hm_pos : 0 < m := lt_min (by linarith) (by linarith)
  let δ : ℝ := min (S.β last.succ - S.v last.succ ^ 2) (m * P.segLen / (2 * c))
  have hδ_pos : 0 < δ :=
    lt_min hgap (div_pos (mul_pos hm_pos hP.segLen_pos) (mul_pos (by norm_num) hc_pos))
  have hδ_r : δ ≤ m * P.segLen / (2 * c) := min_le_right _ _
  obtain ⟨hfeas, hEi, _, hErest⟩ := singleBetaPerturb_spec hP hopt.1 hδ_pos (min_le_left _ _)
    (mul_div_le_of_le_div_two hc_pos hP.segLen_pos hm_pos hδ_r)
    fun hi ↦ absurd hi (by dsimp only [last]; omega)
  have hElast_lt : (singleBetaPerturb P S last δ).E last < S.E last := by
    rw [hEi, E_eq_minSegmentEnergy_of_isFullRelaxedOptimal hP.segLen_pos hopt last]
    have hcδ_pos : 0 < (0.5 * P.mass + P.davisC * P.segLen) * δ := mul_pos hc_pos hδ_pos
    exact P.strictMono_minSegmentEnergy hP.tractEff_pos hP.brakeEff_pos (by linarith)
  have hlt_obj : (singleBetaPerturb P S last δ).objective < S.objective := by
    rw [RelaxedTraj.objective_def, RelaxedTraj.objective_def]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨last, Finset.mem_univ last, hElast_lt⟩
    by_cases hk : k = last; · exact hk ▸ hElast_lt.le
    · exact hErest k hk (by dsimp only [last]; omega)
  exact (hlt_obj.trans_le (hopt.2 _ hfeas)).false

private theorem beta_last_eq_sq_of_two_sided_power_slack {N : ℕ} (hN1 : 1 < N)
    {P : TrainParams N} (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, Nat.zero_lt_of_lt hN1⟩ = 0)
    (hPlo : -P.maxBrakePower * S.α ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt hN1) Nat.one_pos⟩ <
      S.F ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt hN1) Nat.one_pos⟩)
    (hPhi : S.F ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt hN1) Nat.one_pos⟩ <
      P.maxTractPower * S.α ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt hN1) Nat.one_pos⟩) :
    S.β (⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt hN1) Nat.one_pos⟩ : Fin N).succ =
      S.v (⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt hN1) Nat.one_pos⟩ : Fin N).succ ^ 2 := by
  have hN := Nat.zero_lt_of_lt hN1
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩; let i₀ : Fin N := ⟨0, hN⟩
  have hS := hopt.1.1; have hF0_pos := firstSegForce_pos_of_flatStart hN hP hS hH0
  have hS_copy := hS; rw [isRelaxedFeasible_iff] at hS_copy
  rcases hS_copy with ⟨_, hSβ0, hvpos, _, _, _, hSβlim, hStime, _, _, hSF, hSP, _⟩
  have h0_ne_last : i₀ ≠ last := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [i₀, last] at hv; omega
  by_contra hne
  have hgap : S.v last.succ ^ 2 < S.β last.succ := lt_of_le_of_ne (hopt.1.2 last) (Ne.symm hne)
  let c : ℝ := 0.5 * P.mass + P.davisC * P.segLen
  have hc_pos : 0 < c := add_pos hP.half_mass_pos (mul_pos hP.davisC_pos hP.segLen_pos)
  let εβ : ℝ → ℝ := fun x ↦ P.davisB * P.segLen / c * x
  let εα : ℝ → ℝ := fun x ↦ S.α last * x / (S.v last.succ + x)
  let εv₀ : ℝ → ℝ := fun x ↦ S.v i₀.succ * εα x / (S.α i₀ + εα x)
  have hεα_zero : εα 0 = 0 := by simp [εα]
  have hεv₀_zero : εv₀ 0 = 0 := by simp [εv₀, hεα_zero]
  have hεβ_cont : ContinuousAt εβ 0 := (continuous_const.mul continuous_id).continuousAt
  have hεα_cont : ContinuousAt εα 0 := (continuousAt_const.mul continuousAt_id).div
    (continuousAt_const.add continuousAt_id) (by simp [(hvpos last).ne'])
  have hεv₀_cont : ContinuousAt εv₀ 0 := (continuousAt_const.mul hεα_cont).div
    (continuousAt_const.add hεα_cont) (by rw [hεα_zero, add_zero]; exact (hS.alpha_pos i₀).ne')
  have hev1 : ∀ᶠ x in nhds (0 : ℝ), (S.v last.succ + x) ^ 2 < S.β last.succ - εβ x :=
    ((continuousAt_const.add continuousAt_id).pow 2).eventually_lt (continuousAt_const.sub hεβ_cont)
      (show (S.v last.succ + 0) ^ 2 < S.β last.succ - εβ 0 by
        simp only [εβ, add_zero, mul_zero, sub_zero]; exact hgap)
  have hev2 : ∀ᶠ x in nhds (0 : ℝ), -P.maxBrakePower * (S.α last - εα x) < S.F last :=
    (continuousAt_const.mul (continuousAt_const.sub hεα_cont)).eventually
      ((isOpen_lt continuous_id continuous_const).mem_nhds
        (show -P.maxBrakePower * (S.α last - εα 0) < S.F last by
          rw [hεα_zero, sub_zero]; exact hPlo))
  have hev3 : ∀ᶠ x in nhds (0 : ℝ), S.F last < P.maxTractPower * (S.α last - εα x) :=
    (continuousAt_const.mul (continuousAt_const.sub hεα_cont)).eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds
        (show S.F last < P.maxTractPower * (S.α last - εα 0) by
          rw [hεα_zero, sub_zero]; exact hPhi))
  have hev4 : ∀ᶠ x in nhds (0 : ℝ), 0 < S.F i₀ - P.davisB * εv₀ x :=
    (continuousAt_const.sub (continuousAt_const.mul hεv₀_cont)).eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds
        (show 0 < S.F i₀ - P.davisB * εv₀ 0 by rw [hεv₀_zero, mul_zero, sub_zero]; exact hF0_pos))
  have hev5 := hεv₀_cont.eventually_lt continuousAt_const (by rw [hεv₀_zero]; exact hvpos i₀)
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
  let ε : ℝ := δ / 2; have hε_pos : 0 < ε := half_pos hδ_pos
  obtain ⟨hsq_last, hP_last_lo, hP_last_hi, hF0_pert_pos, hεv₀_lt⟩ := hball
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
  have hεβ_pos : 0 < εβ ε := mul_pos (div_pos (mul_pos hP.davisB_pos hP.segLen_pos) hc_pos) hε_pos
  have hvlast_pos : 0 < S.v last.succ + ε := add_pos (hvpos last) hε_pos
  have hεα_pos : 0 < εα ε := div_pos (mul_pos (hS.alpha_pos last) hε_pos) hvlast_pos
  have hα0_pos : 0 < S.α i₀ + εα ε := add_pos (hS.alpha_pos i₀) hεα_pos
  have hεv₀_pos : 0 < εv₀ ε := div_pos (mul_pos (hvpos i₀) hεα_pos) hα0_pos
  let u' : Fin N → ℝ := fun k ↦ if k = last then S.v last.succ + ε
    else if k = i₀ then S.v i₀.succ - εv₀ ε else S.v k.succ
  let α' : Fin N → ℝ := fun k ↦ if k = last then S.α last - εα ε
    else if k = i₀ then S.α i₀ + εα ε else S.α k
  let β' : Fin N → ℝ := fun k ↦ if k = last then S.β last.succ - εβ ε else S.β k.succ
  have hprev : ∀ k : Fin N, Fin.cases (motive := fun _ ↦ ℝ) 0 β' k.castSucc = S.β k.castSucc :=
    fun k ↦ by
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
      · rw [show k.castSucc = 0 from Fin.ext (by rw [Fin.val_castSucc]; exact hk0),
          Fin.cases_zero, hSβ0]
      · let n : Fin N := ⟨k.val - 1, by omega⟩
        have hcast : k.castSucc = n.succ :=
          Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ]; dsimp only [n]; omega)
        have hnl : n ≠ last := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [n, last] at hv; omega
        rw [hcast, Fin.cases_succ]; simp only [β', hnl, ite_false]
  have hW_0 : P.relaxedSegmentWork (u' i₀) (Fin.cases 0 β' i₀.castSucc) (β' i₀) i₀ =
      (S.F i₀ - P.davisB * εv₀ ε) * P.segLen := by
    simp only [u', β', h0_ne_last, ite_false, ite_true, hprev i₀]
    have horig := relaxedWork_eq_force_mul hS i₀
    rw [TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def] at horig ⊢; linarith
  have hW_ne0 : ∀ k : Fin N, k ≠ i₀ →
      P.relaxedSegmentWork (u' k) (Fin.cases 0 β' k.castSucc) (β' k) k = S.F k * P.segLen := by
    intro k hk0; rw [hprev k]; by_cases hkl : k = last
    · subst hkl; simp only [u', β', ite_true]; have horig := relaxedWork_eq_force_mul hS last
      have hcε : c * εβ ε = P.davisB * P.segLen * ε := by
        dsimp only [εβ]; rw [← mul_assoc, mul_div_cancel₀ _ hc_pos.ne']
      rw [TrainParams.relaxedSegmentWork_def, TrainParams.relaxedDavisDrag_def] at horig ⊢
      dsimp only [c] at hcε; linarith
    · simp only [u', β', hkl, hk0, ite_false]; exact relaxedWork_eq_force_mul hS k
  have hu'_pos : ∀ k : Fin N, 0 < u' k := fun k ↦ by
    dsimp only [u']; split_ifs <;> [exact hvlast_pos; exact sub_pos.mpr hεv₀_lt; exact hvpos k]
  have hS'_full : IsFullRelaxedFeasible P (RelaxedTraj.ofVars P u' α' β') := by
    rw [isFullRelaxedFeasible_ofVars_iff hP.segLen_pos]
    refine ⟨hu'_pos, fun k ↦ ?_, fun k ↦ ?_,
      fun k ↦ by dsimp only [β']; split_ifs with hkl; · subst hkl; linarith [hSβlim last]
                 · exact hSβlim k,
      ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [div_le_iff₀ (hu'_pos k)]; by_cases hkl : k = last
      · subst hkl; simp only [α', u', ite_true]
        rw [show (S.α last - εα ε) * (S.v last.succ + ε) = S.α last * S.v last.succ by
          dsimp only [εα]; field_simp [hvlast_pos.ne']; ring]; exact hS.one_le_alpha_mul_vel last
      · by_cases hk0 : k = i₀
        · subst hk0; simp only [α', u', h0_ne_last, ite_false, ite_true]
          rw [show (S.α i₀ + εα ε) * (S.v i₀.succ - εv₀ ε) = S.α i₀ * S.v i₀.succ by
            dsimp only [εv₀]; field_simp [hα0_pos.ne']; ring]; exact hS.one_le_alpha_mul_vel i₀
        · simp only [α', u', hkl, hk0, ite_false]; exact hS.one_le_alpha_mul_vel k
    · by_cases hkl : k = last
      · subst hkl; simp only [u', β', ite_true]; exact hsq_last.le
      · by_cases hk0 : k = i₀
        · subst hk0; simp only [u', β', h0_ne_last, ite_false, ite_true]
          exact (show (S.v i₀.succ - εv₀ ε) ^ 2 ≤ S.v i₀.succ ^ 2 by
            nlinarith [sub_pos.mpr hεv₀_lt, hεv₀_pos]).trans (hopt.1.2 i₀)
        · simp only [u', β', hkl, hk0, ite_false]; exact hopt.1.2 k
    · have hpt : ∀ k : Fin N, α' k = S.α k - (if k = last then εα ε else 0) +
          (if k = i₀ then εα ε else 0) := fun k ↦ by
        by_cases hkl : k = last; · subst hkl; simp [α', h0_ne_last.symm]
        · by_cases hk0 : k = i₀; · subst hk0; simp [α', h0_ne_last]
          · simp [α', hkl, hk0]
      rw [show (∑ k : Fin N, P.segLen * α' k) = P.segLen * ∑ k : Fin N,
          (S.α k - (if k = last then εα ε else 0) + (if k = i₀ then εα ε else 0)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hpt k]]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; simp [Finset.mul_sum, ← hStime]
    · by_cases hk0 : k = i₀
      · subst hk0; rw [hW_0, mul_div_cancel_right₀ _ hP.segLen_pos.ne']
        exact ⟨by linarith [hP.maxForce_pos],
          by linarith [(hSF i₀).2, mul_pos hP.davisB_pos hεv₀_pos]⟩
      · rw [hW_ne0 k hk0, mul_div_cancel_right₀ _ hP.segLen_pos.ne']; exact hSF k
    · by_cases hk0 : k = i₀
      · subst hk0; rw [hW_0, mul_div_cancel_right₀ _ hP.segLen_pos.ne']
        simp only [α', h0_ne_last, ite_false, ite_true]
        exact ⟨by nlinarith [hP.maxBrakePower_pos, hα0_pos],
          by nlinarith [(hSP i₀).2, hP.maxTractPower_pos, mul_pos hP.davisB_pos hεv₀_pos]⟩
      · rw [hW_ne0 k hk0, mul_div_cancel_right₀ _ hP.segLen_pos.ne']; by_cases hkl : k = last
        · subst hkl; simp only [α', ite_true]; exact ⟨hP_last_lo.le, hP_last_hi.le⟩
        · simp only [α', hkl, hk0, ite_false]; exact hSP k
  have hW0_lt : P.relaxedSegmentWork (u' i₀) (Fin.cases 0 β' i₀.castSucc) (β' i₀) i₀ <
      S.F i₀ * P.segLen := by
    rw [hW_0]; exact mul_lt_mul_of_pos_right (by linarith [mul_pos hP.davisB_pos hεv₀_pos])
      hP.segLen_pos
  exact ((ofVars_objective_lt_of_single_work_lt hP hS
    (E_eq_minSegmentEnergy_of_isFullRelaxedOptimal hP.segLen_pos hopt i₀) hW0_lt hW_ne0).trans_le
    (hopt.2 _ hS'_full)).false

/-- Sharp terminal quadratic exactness `β_N = v_N^2` for any full-horizon relaxed optimum `S` under
physical parameters, flat start on segment `0`, and (when `1 < N`) terminal braking-power slack
`-P.maxBrakePower * S.α last < S.F last`, even if maximum braking force `S.F last = -P.maxForce`
is saturated on the terminal segment. -/
theorem beta_last_eq_sq_of_brakePower_slack {N : ℕ} (hN : 0 < N) {P : TrainParams N}
    (hP : P.IsPhysical) {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S)
    (hH0 : P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hPlo : 1 < N → -P.maxBrakePower * S.α ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ <
      S.F ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) :
    S.β (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ =
      S.v (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ ^ 2 := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hS := hopt.1.1
  by_cases hN1 : 1 < N
  · by_cases hFlo : -P.maxForce < S.F last
    · exact beta_last_eq_sq_of_lower_slack hN hP hopt hFlo (hPlo hN1)
    · have hSF := ((isRelaxedFeasible_iff P S |>.mp hS).2.2.2.2.2.2.2.2.2.2.1 last).1
      exact beta_last_eq_sq_of_two_sided_power_slack hN1 hP hopt hH0 (hPlo hN1)
        (by linarith [hP.maxForce_pos, mul_pos hP.maxTractPower_pos (hS.alpha_pos last)])
  · have hlast_eq : last = ⟨0, hN⟩ := Fin.ext (by dsimp only [last]; omega)
    have hFlast_pos : 0 < S.F last :=
      hlast_eq ▸ firstSegForce_pos_of_flatStart hN hP hS hH0
    have hαlast_pos : 0 < P.maxBrakePower * S.α last :=
      mul_pos hP.maxBrakePower_pos (hS.alpha_pos last)
    dsimp only [last] at hFlast_pos hαlast_pos
    exact beta_last_eq_sq_of_lower_slack hN hP hopt (by linarith [hP.maxForce_pos]) (by linarith)

/-- Local interior quadratic exactness `S.β i.succ = S.v i.succ ^ 2` for an interior node
(`i.val + 1 < N`) at any full-horizon relaxed optimum `S` under lower force/braking-power slack at
segment `i`, upper force/traction-power slack at segment `i + 1`, and one of the three transition
conditions `0 < S.F i`, `S.F (i + 1) < 0`, or
`0.5 * P.mass / P.tractEff < P.brakeEff * (0.5 * P.mass + P.davisC * P.segLen)`. -/
theorem beta_eq_sq_of_isFullRelaxedOptimal {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S) {i : Fin N} (hi : i.val + 1 < N)
    (hlo : -P.maxForce < S.F i ∧ -P.maxBrakePower * S.α i < S.F i)
    (hhi : S.F ⟨i.val + 1, hi⟩ < P.maxForce ∧
      S.F ⟨i.val + 1, hi⟩ < P.maxTractPower * S.α ⟨i.val + 1, hi⟩)
    (hreg : 0 < S.F i ∨ S.F ⟨i.val + 1, hi⟩ < 0 ∨
      0.5 * P.mass / P.tractEff < P.brakeEff * (0.5 * P.mass + P.davisC * P.segLen)) :
    S.β i.succ = S.v i.succ ^ 2 := by
  let inext : Fin N := ⟨i.val + 1, hi⟩
  have hij : i ≠ inext := fun h ↦ by have hv := congrArg Fin.val h; dsimp [inext] at hv; omega
  by_contra hne
  have hgap : 0 < S.β i.succ - S.v i.succ ^ 2 :=
    sub_pos.mpr (lt_of_le_of_ne (hopt.1.2 i) (Ne.symm hne))
  let c₁ : ℝ := 0.5 * P.mass + P.davisC * P.segLen
  let c₂ : ℝ := 0.5 * P.mass
  have hc₁_pos : 0 < c₁ := add_pos hP.half_mass_pos (mul_pos hP.davisC_pos hP.segLen_pos)
  have hc₂_pos : 0 < c₂ := hP.half_mass_pos
  let m₁ : ℝ := min (S.F i + P.maxForce) (S.F i + P.maxBrakePower * S.α i)
  let m₂ : ℝ := min (P.maxForce - S.F inext) (P.maxTractPower * S.α inext - S.F inext)
  have hm₁_pos : 0 < m₁ := lt_min (by linarith [hlo.1]) (by linarith [hlo.2])
  have hm₂_pos : 0 < m₂ := lt_min (by linarith [hhi.1]) (by linarith [hhi.2])
  let δ_sign : ℝ := if 0 < S.F i then S.F i * P.segLen / c₁
    else if S.F inext < 0 then (-S.F inext * P.segLen) / c₂ else 1
  have hδ_sign_pos : 0 < δ_sign := by
    dsimp only [δ_sign]; split_ifs with h1 h2
    · exact div_pos (mul_pos h1 hP.segLen_pos) hc₁_pos
    · exact div_pos (mul_pos (by linarith) hP.segLen_pos) hc₂_pos
    · norm_num
  let δ : ℝ := min (min (S.β i.succ - S.v i.succ ^ 2) δ_sign)
    (min (m₁ * P.segLen / (2 * c₁)) (m₂ * P.segLen / (2 * c₂)))
  have hδ_pos : 0 < δ := lt_min (lt_min hgap hδ_sign_pos)
    (lt_min (div_pos (mul_pos hm₁_pos hP.segLen_pos) (mul_pos (by norm_num) hc₁_pos))
      (div_pos (mul_pos hm₂_pos hP.segLen_pos) (mul_pos (by norm_num) hc₂_pos)))
  have hδ_le_sign : δ ≤ δ_sign := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_1 : δ ≤ m₁ * P.segLen / (2 * c₁) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_2 : δ ≤ m₂ * P.segLen / (2 * c₂) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hfeas, hEi', hEnext', hErest⟩ := singleBetaPerturb_spec hP hopt.1 hδ_pos
    ((min_le_left _ _).trans (min_le_left _ _))
    (mul_div_le_of_le_div_two hc₁_pos hP.segLen_pos hm₁_pos hδ_1)
    (fun _ ↦ mul_div_le_of_le_div_two hc₂_pos hP.segLen_pos hm₂_pos hδ_2)
  have hpair_lt : (singleBetaPerturb P S i δ).E i + (singleBetaPerturb P S i δ).E inext <
      S.E i + S.E inext := by
    rw [hEi', hEnext' hi, E_eq_minSegmentEnergy_of_isFullRelaxedOptimal hP.segLen_pos hopt i,
      E_eq_minSegmentEnergy_of_isFullRelaxedOptimal hP.segLen_pos hopt inext]
    change P.minSegmentEnergy (S.F i * P.segLen - c₁ * δ) +
        P.minSegmentEnergy (S.F inext * P.segLen + c₂ * δ) <
      P.minSegmentEnergy (S.F i * P.segLen) + P.minSegmentEnergy (S.F inext * P.segLen)
    have hc₁δ_nn : 0 ≤ c₁ * δ := mul_nonneg hc₁_pos.le hδ_pos.le
    have hc₂δ_nn : 0 ≤ c₂ * δ := mul_nonneg hc₂_pos.le hδ_pos.le
    have hCδ_pos : 0 < P.davisC * P.segLen * δ :=
      mul_pos (mul_pos hP.davisC_pos hP.segLen_pos) hδ_pos
    by_cases hFi_pos : 0 < S.F i
    · have hδ_bd : δ ≤ S.F i * P.segLen / c₁ := by simpa [δ_sign, hFi_pos] using hδ_le_sign
      have h1 := mul_le_mul_of_nonneg_left hδ_bd hc₁_pos.le
      rw [mul_div_cancel₀ _ hc₁_pos.ne'] at h1
      rw [P.minSegmentEnergy_eq_div_of_nonneg hP.tractEff_pos hP.tractEff_le_one
            hP.brakeEff_le_one (by linarith),
          P.minSegmentEnergy_eq_div_of_nonneg hP.tractEff_pos hP.tractEff_le_one
            hP.brakeEff_le_one (mul_nonneg hFi_pos.le hP.segLen_pos.le)]
      have hadd := P.minSegmentEnergy_add_le hP.tractEff_pos hP.tractEff_le_one
        hP.brakeEff_le_one (S.F inext * P.segLen) hc₂δ_nn
      have hdiff : (S.F i * P.segLen - c₁ * δ) / P.tractEff - S.F i * P.segLen / P.tractEff +
          c₂ * δ / P.tractEff = -(P.davisC * P.segLen * δ) / P.tractEff := by dsimp [c₁, c₂]; ring
      linarith [div_neg_of_neg_of_pos (neg_neg_of_pos hCδ_pos) hP.tractEff_pos]
    · by_cases hFnext_neg : S.F inext < 0
      · have hδ_bd : δ ≤ (-S.F inext * P.segLen) / c₂ := by
          simpa [δ_sign, hFi_pos, hFnext_neg] using hδ_le_sign
        have h1 := mul_le_mul_of_nonneg_left hδ_bd hc₂_pos.le
        rw [mul_div_cancel₀ _ hc₂_pos.ne'] at h1
        have hWn_np : S.F inext * P.segLen ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hFnext_neg.le hP.segLen_pos.le
        have hWn_add_np : S.F inext * P.segLen + c₂ * δ ≤ 0 := by linarith
        rw [P.minSegmentEnergy_eq_mul_of_nonpos hP.tractEff_pos hP.tractEff_le_one
              hP.brakeEff_le_one hWn_add_np,
            P.minSegmentEnergy_eq_mul_of_nonpos hP.tractEff_pos hP.tractEff_le_one
              hP.brakeEff_le_one hWn_np]
        have hsub := P.minSegmentEnergy_sub_le hP.tractEff_pos hP.tractEff_le_one
          hP.brakeEff_le_one (S.F i * P.segLen) hc₁δ_nn
        have hdiff : -P.brakeEff * (c₁ * δ) + ((S.F inext * P.segLen + c₂ * δ) * P.brakeEff -
            S.F inext * P.segLen * P.brakeEff) = -(P.brakeEff * (P.davisC * P.segLen * δ)) := by
          dsimp [c₁, c₂]; ring
        linarith [mul_pos hP.brakeEff_pos hCδ_pos]
      · have hEff : c₂ / P.tractEff < P.brakeEff * c₁ :=
          hreg.resolve_left hFi_pos |>.resolve_left hFnext_neg
        have hsub := P.minSegmentEnergy_sub_le hP.tractEff_pos hP.tractEff_le_one
          hP.brakeEff_le_one (S.F i * P.segLen) hc₁δ_nn
        have hadd := P.minSegmentEnergy_add_le hP.tractEff_pos hP.tractEff_le_one
          hP.brakeEff_le_one (S.F inext * P.segLen) hc₂δ_nn
        have hcomb : -P.brakeEff * (c₁ * δ) + c₂ * δ / P.tractEff =
            (c₂ / P.tractEff - P.brakeEff * c₁) * δ := by ring
        linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hEff) hδ_pos]
  have hlt_obj : (singleBetaPerturb P S i δ).objective < S.objective := by
    rw [RelaxedTraj.objective_def, RelaxedTraj.objective_def]
    exact sum_lt_sum_of_pair hij hpair_lt fun k hki hkn ↦
      hErest k hki fun hv ↦ hkn (Fin.ext hv)
  exact (hlt_obj.trans_le (hopt.2 _ hfeas)).false

/-- Global full-horizon quadratic exactness `∀ i, S.β i.succ = S.v i.succ ^ 2` combining interior
transition exactness with sharp terminal exactness under flat start and braking-power slack. -/
theorem beta_eq_sq_all_of_isFullRelaxedOptimal {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S)
    (hH0 : ∀ hN : 0 < N, P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hbrake : ∀ i : Fin N, 0 < i.val → -P.maxBrakePower * S.α i < S.F i)
    (hint : ∀ (i : Fin N) (hi : i.val + 1 < N),
      (-P.maxForce < S.F i ∧ -P.maxBrakePower * S.α i < S.F i) ∧
        (S.F ⟨i.val + 1, hi⟩ < P.maxForce ∧
          S.F ⟨i.val + 1, hi⟩ < P.maxTractPower * S.α ⟨i.val + 1, hi⟩) ∧
        (0 < S.F i ∨ S.F ⟨i.val + 1, hi⟩ < 0 ∨
          0.5 * P.mass / P.tractEff < P.brakeEff * (0.5 * P.mass + P.davisC * P.segLen)))
    (i : Fin N) : S.β i.succ = S.v i.succ ^ 2 := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  by_cases hi : i.val + 1 < N
  · exact beta_eq_sq_of_isFullRelaxedOptimal hP hopt hi
      (hint i hi).1 (hint i hi).2.1 (hint i hi).2.2
  · rw [show i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ from Fin.ext (by dsimp only; omega)]
    exact beta_last_eq_sq_of_brakePower_slack hN hP hopt (hH0 hN)
      fun hN1 ↦ hbrake _ (by dsimp only; omega)

/-! ### 3. Main Full-Horizon Exactness Theorem, Converse Lifting, and High-Regeneration Case -/

/-- Repaired full-horizon relaxation exactness theorem: for any global optimum `S₂` of the
full-horizon relaxed EETC problem under physical parameters, flat start, non-initial braking-power
slack, and interior transition slack/efficiency conditions, `S₂.α i = 1 / S₂.v i.succ` and
`S₂.β i.succ = S₂.v i.succ ^ 2` for all `i`, `S₂.toNonconvexTraj` is globally optimal for the
nonconvex EETC problem, and `S₂` attains the exact nonconvex optimal objective value. -/
theorem exactness_of_isFullRelaxedOptimal {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    {S₂ : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S₂)
    (hH0 : ∀ hN : 0 < N, P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hbrake : ∀ i : Fin N, 0 < i.val → -P.maxBrakePower * S₂.α i < S₂.F i)
    (hint : ∀ (i : Fin N) (hi : i.val + 1 < N),
      (-P.maxForce < S₂.F i ∧ -P.maxBrakePower * S₂.α i < S₂.F i) ∧
        (S₂.F ⟨i.val + 1, hi⟩ < P.maxForce ∧
          S₂.F ⟨i.val + 1, hi⟩ < P.maxTractPower * S₂.α ⟨i.val + 1, hi⟩) ∧
        (0 < S₂.F i ∨ S₂.F ⟨i.val + 1, hi⟩ < 0 ∨
          0.5 * P.mass / P.tractEff < P.brakeEff * (0.5 * P.mass + P.davisC * P.segLen))) :
    (∀ i : Fin N, S₂.α i = 1 / S₂.v i.succ) ∧
      (∀ i : Fin N, S₂.β i.succ = S₂.v i.succ ^ 2) ∧
      IsNonconvexOptimal P S₂.toNonconvexTraj ∧
      (∀ S₁ : NonconvexTraj N, IsNonconvexOptimal P S₁ → S₂.objective = S₁.objective) := by
  have hαmul : ∀ i : Fin N, S₂.α i * S₂.v i.succ = 1 := fun i ↦
    have hN := Nat.zero_lt_of_lt i.isLt
    alpha_mul_vel_eq_one_of_brakePower_slack_full hN hP hopt (hH0 hN) i
      ((Nat.eq_zero_or_pos i.val).imp id (hbrake i))
  have hβeq := beta_eq_sq_all_of_isFullRelaxedOptimal hP hopt hH0 hbrake hint
  obtain ⟨hopt₁, heq_obj⟩ := isNonconvexOptimal_toNonconvexTraj_of_fullRelaxedOptimal
    (fun i ↦ (hP.speedLimit_pos i).le) hopt hαmul hβeq
  exact ⟨alpha_eq_inv_vel_of_brakePower_slack_full hP hopt hH0 hbrake, hβeq, hopt₁, heq_obj⟩

/-- Converse exactness lifting: whenever `S₁` is a global optimum of the nonconvex EETC problem
and there exists a full-horizon relaxed optimum `S₂` satisfying the exactness hypotheses under
`P.IsPhysical`, `S₁.toRelaxedTraj` is globally optimal for the full-horizon relaxed problem and
attains equality in both relaxation constraints. -/
theorem isFullRelaxedOptimal_toRelaxedTraj_of_isNonconvexOptimal {N : ℕ} {P : TrainParams N}
    (hP : P.IsPhysical) {S₁ : NonconvexTraj N} (hopt₁ : IsNonconvexOptimal P S₁)
    {S₂ : RelaxedTraj N} (hopt₂ : IsFullRelaxedOptimal P S₂)
    (hH0 : ∀ hN : 0 < N, P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hbrake : ∀ i : Fin N, 0 < i.val → -P.maxBrakePower * S₂.α i < S₂.F i)
    (hint : ∀ (i : Fin N) (hi : i.val + 1 < N),
      (-P.maxForce < S₂.F i ∧ -P.maxBrakePower * S₂.α i < S₂.F i) ∧
        (S₂.F ⟨i.val + 1, hi⟩ < P.maxForce ∧
          S₂.F ⟨i.val + 1, hi⟩ < P.maxTractPower * S₂.α ⟨i.val + 1, hi⟩) ∧
        (0 < S₂.F i ∨ S₂.F ⟨i.val + 1, hi⟩ < 0 ∨
          0.5 * P.mass / P.tractEff < P.brakeEff * (0.5 * P.mass + P.davisC * P.segLen))) :
    IsFullRelaxedOptimal P S₁.toRelaxedTraj ∧
      (∀ i : Fin N, S₁.toRelaxedTraj.α i = 1 / S₁.v i.succ) ∧
      (∀ i : Fin N, S₁.toRelaxedTraj.β i.succ = S₁.v i.succ ^ 2) := by
  obtain ⟨_, _, _, heq⟩ := exactness_of_isFullRelaxedOptimal hP hopt₂ hH0 hbrake hint
  exact ⟨isFullRelaxedOptimal_iff P _ |>.mpr ⟨hopt₁.1.isFullRelaxedFeasible_toRelaxedTraj,
      fun T hT ↦ by rw [NonconvexTraj.toRelaxedTraj_objective, ← heq S₁ hopt₁]; exact hopt₂.2 T hT⟩,
    fun i ↦ NonconvexTraj.toRelaxedTraj_alpha S₁ i,
    fun i ↦ NonconvexTraj.toRelaxedTraj_beta S₁ i.succ⟩

/-- High-regeneration-efficiency specialization of full-horizon exactness: when
`0.5 * P.mass / P.tractEff < P.brakeEff * (0.5 * P.mass + P.davisC * P.segLen)`, full-horizon
exactness holds under flat start, braking-power slack, and interior boundary slack. -/
theorem exactness_of_highRegenEff {N : ℕ} {P : TrainParams N} (hP : P.IsPhysical)
    (hEff : 0.5 * P.mass / P.tractEff < P.brakeEff * (0.5 * P.mass + P.davisC * P.segLen))
    {S₂ : RelaxedTraj N} (hopt : IsFullRelaxedOptimal P S₂)
    (hH0 : ∀ hN : 0 < N, P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0)
    (hbrake : ∀ i : Fin N, 0 < i.val → -P.maxBrakePower * S₂.α i < S₂.F i)
    (hslack : ∀ (i : Fin N) (hi : i.val + 1 < N),
      -P.maxForce < S₂.F i ∧ S₂.F ⟨i.val + 1, hi⟩ < P.maxForce ∧
        S₂.F ⟨i.val + 1, hi⟩ < P.maxTractPower * S₂.α ⟨i.val + 1, hi⟩) :
    (∀ i : Fin N, S₂.α i = 1 / S₂.v i.succ) ∧
      (∀ i : Fin N, S₂.β i.succ = S₂.v i.succ ^ 2) ∧
      IsNonconvexOptimal P S₂.toNonconvexTraj ∧
      (∀ S₁ : NonconvexTraj N, IsNonconvexOptimal P S₁ → S₂.objective = S₁.objective) := by
  refine exactness_of_isFullRelaxedOptimal hP hopt hH0 hbrake fun i hi ↦ ?_
  have hPlo : -P.maxBrakePower * S₂.α i < S₂.F i := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hN := Nat.zero_lt_of_lt i.isLt
      rw [show i = ⟨0, hN⟩ from Fin.ext hi0]
      linarith [firstSegForce_pos_of_flatStart hN hP hopt.1.1 (hH0 hN),
        mul_pos hP.maxBrakePower_pos (hopt.1.1.alpha_pos ⟨0, hN⟩)]
    · exact hbrake i hipos
  exact ⟨⟨(hslack i hi).1, hPlo⟩, ⟨(hslack i hi).2.1, (hslack i hi).2.2⟩, Or.inr (Or.inr hEff)⟩

/-- Unconditional non-vacuity witness showing that all hypotheses of
`Papers.arxiv_2202_06303.exactness_of_highRegenEff` hold jointly on a concrete non-degenerate
2-segment physical instance. -/
theorem exactness_of_highRegenEff_nonvacuous :
    ∃ (P : TrainParams 2) (S₂ : RelaxedTraj 2),
      P.IsPhysical ∧
        0.5 * P.mass / P.tractEff < P.brakeEff * (0.5 * P.mass + P.davisC * P.segLen) ∧
        IsFullRelaxedOptimal P S₂ ∧
        (∀ hN : 0 < 2, P.mass * P.gravity * P.altDiff ⟨0, hN⟩ = 0) ∧
        (∀ i : Fin 2, 0 < i.val → -P.maxBrakePower * S₂.α i < S₂.F i) ∧
        (∀ (i : Fin 2) (hi : i.val + 1 < 2),
          -P.maxForce < S₂.F i ∧ S₂.F ⟨i.val + 1, hi⟩ < P.maxForce ∧
            S₂.F ⟨i.val + 1, hi⟩ < P.maxTractPower * S₂.α ⟨i.val + 1, hi⟩) := by
  let P : TrainParams 2 := ⟨1, 2, 2, 10, ![0, 0], 1, 1, 1, 100, 100, 100, 1, 1, ![2, 2]⟩
  have hP : P.IsPhysical := by
    rw [TrainParams.isPhysical_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      forall_fin2 (by norm_num [P]) (by norm_num [P])⟩ <;> norm_num [P]
  have hEff : 0.5 * P.mass / P.tractEff < P.brakeEff * (0.5 * P.mass + P.davisC * P.segLen) := by
    norm_num [P]
  have hfeas₁ : IsNonconvexFeasible P (NonconvexTraj.ofSpeeds P ![1, 1]) := by
    rw [isNonconvexFeasible_ofSpeeds_iff hP.segLen_pos]
    have hc1 : Fin.cases (motive := fun _ ↦ ℝ) 0 (![1, 1] : Fin 2 → ℝ) (1 : Fin 2).castSucc = 1 :=
      rfl
    refine ⟨forall_fin2 (by norm_num [P]) (by norm_num [P]),
      by simp only [Fin.sum_univ_two, P, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
         norm_num,
      forall_fin2 (by norm_num [P, TrainParams.segmentWork_def, TrainParams.davisDrag_def])
        (by rw [hc1]; norm_num [P, TrainParams.segmentWork_def, TrainParams.davisDrag_def]),
      forall_fin2 (by norm_num [P, TrainParams.segmentWork_def, TrainParams.davisDrag_def])
        (by rw [hc1]; norm_num [P, TrainParams.segmentWork_def, TrainParams.davisDrag_def])⟩
  obtain ⟨S₂, hopt⟩ := exists_isFullRelaxedOptimal_of_feasible hP
    ⟨_, hfeas₁.isFullRelaxedFeasible_toRelaxedTraj⟩
  have hS := hopt.1.1
  have hcopy := hS; rw [isRelaxedFeasible_iff] at hcopy
  rcases hcopy with ⟨_, hβ0, hvpos, hβnn, hSα, _, hβlim, htime, hfd, hwork, _, _, _⟩
  have hα_ge : ∀ k : Fin 2, 1 / 2 ≤ S₂.α k := fun k ↦ by
    have hv_le : S₂.v k.succ ≤ 2 := by
      have h := hopt.1.vel_le_speedLimit (fun j ↦ (hP.speedLimit_pos j).le) k
      fin_cases k <;> simpa [P] using h
    nlinarith [hS.one_le_alpha_mul_vel k, hS.alpha_pos k]
  have hβ_le : ∀ k : Fin 2, S₂.β k.succ ≤ 4 := fun k ↦ by
    have h := hβlim k
    fin_cases k <;> (simp only [P] at h; norm_num at h; exact h)
  have hF0 : S₂.F 0 = 2 * S₂.β 1 + S₂.v 1 + 1 := by
    have hw := hwork 0; have hd := hfd 0
    simp only [P, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      TrainParams.relaxedDavisDrag_def] at hw hd
    linarith [hβ0]
  have hF1 : S₂.F 1 = 2 * S₂.β 2 - S₂.β 1 + S₂.v 2 + 1 := by
    have hw := hwork 1; have hd := hfd 1
    rw [show (1 : Fin 2).castSucc = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl] at hw
    rw [show (1 : Fin 2).succ = 2 from rfl] at hd
    simp only [P, Matrix.cons_val_one, Matrix.cons_val_zero, TrainParams.relaxedDavisDrag_def]
      at hw hd
    linarith
  have hv1_pos : 0 < S₂.v 1 := hvpos 0
  have hv2_pos : 0 < S₂.v 2 := hvpos 1
  have hv2_le : S₂.v 2 ≤ 2 := by
    have h := hopt.1.vel_le_speedLimit (fun j ↦ (hP.speedLimit_pos j).le) 1
    simpa [P] using h
  have hβ1_nn : 0 ≤ S₂.β 1 := hβnn 0
  have hβ2_nn : 0 ≤ S₂.β 2 := hβnn 1
  have hβ1_le : S₂.β 1 ≤ 4 := hβ_le 0
  have hβ2_le : S₂.β 2 ≤ 4 := hβ_le 1
  have hα1 := hα_ge 1
  refine ⟨P, S₂, hP, hEff, hopt, fun _ ↦ by norm_num [P], fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i
    · contradiction
    · change -(100 : ℝ) * S₂.α 1 < S₂.F 1
      linarith
  · fin_cases i
    · change -(100 : ℝ) < S₂.F 0 ∧ S₂.F 1 < 100 ∧ S₂.F 1 < 100 * S₂.α 1
      exact ⟨by linarith, by linarith, by linarith⟩
    · contradiction

end Papers.arxiv_2202_06303
