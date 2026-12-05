module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oguzhan Alagoz, Sebastian A. Alvarez
   Avendaño, John Oruongo, Gabriel Zayas-Cabán, "Optimizing Patient Transitions to Skilled
   Nursing Facilities", arXiv:2203.04335, https://arxiv.org/abs/2203.04335. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04335.Heuristics

/-!
# Counterexamples and Exact Rational Analysis of Examples 1 and 2

Formalizes the counterexamples and exact rational policy evaluations of Alagoz, Alvarez Avendaño,
Oruongo, and Zayas-Cabán, *Optimizing Patient Transitions to Skilled Nursing Facilities*
(`arXiv:2203.04335`):

1. **Counterexample to ACOE necessity on transient states (`prop_acoe_only_if_counterexample`):**
   A strictly positive `k = 1, ℓ = 2` MDP satisfying all hypotheses of Proposition 3.2
   (`prop:acoe`) together with a feasible stationary rule `propAcoeCounterRule` achieving the
   optimal long-run average cost `17 / 8` from every initial state while strictly violating the
   ACOE minimum equation at the unreachable transient state `(1, ![0, 1, 1])` (`s₀ = 0`).
2. **Example 1 (`ex1`, Section 3.3 and Appendix Table `tab:ex1`):** Exact rational ACOE solution
   `(6061119 / 6614978, ex1OptBias)` and Poisson evaluation `(30163103 / 24148410, ex1MyopicBias)`,
   proving global average-cost optimality of `ex1OptimalRule`, exact suboptimality of every myopic
   rule (`ex1_myopic_suboptimal`), exact agreement of heuristic `r + pr` (`ex1_rPlusPr_agrees`), and
   comparison with the printed approximations (`ex1_printed_discrepancy`).
3. **Example 2 (`ex2`, Section 3.3 and Appendix Table `tab:ex2`):** Exact rational ACOE solution
   `(1376961 / 1830152, ex2OptBias)` and Poisson evaluation `(150902781 / 76370522, ex2MyopicBias)`,
   proving SNF-independence (`ex2_snf_independent`), suboptimality of every myopic rule
   (`ex2_myopic_suboptimal`), exact agreement of heuristic `r + pr` (`ex2_rPlusPr_agrees`), and the
   cost-bound comparison against the printed value `14.7 > 10` (`ex2_printed_discrepancy`).

## Main declarations

* `Papers.arxiv_2203_04335.prop_acoe_only_if_counterexample`.
* `Papers.arxiv_2203_04335.ex1_optimal_avgCost`,
  `Papers.arxiv_2203_04335.ex1_myopic_avgCost`,
  `Papers.arxiv_2203_04335.ex1_myopic_suboptimal`,
  `Papers.arxiv_2203_04335.ex1_rPlusPr_agrees`,
  `Papers.arxiv_2203_04335.ex1_printed_discrepancy`.
* `Papers.arxiv_2203_04335.ex2_snf_independent`,
  `Papers.arxiv_2203_04335.ex2_optimal_avgCost`,
  `Papers.arxiv_2203_04335.ex2_myopic_avgCost`,
  `Papers.arxiv_2203_04335.ex2_myopic_suboptimal`,
  `Papers.arxiv_2203_04335.ex2_rPlusPr_agrees`,
  `Papers.arxiv_2203_04335.ex2_printed_discrepancy`.

## Source correspondence

* `main.tex` (`arXiv:2203.04335`), Proposition 3.2 (`prop:acoe`),
  Section 3.3 Examples 1 and 2 (`ex1`, `ex2`), and Appendix A.2 (`tab:ex1`, `tab:ex2`).
-/

@[expose] public section

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

namespace Papers.arxiv_2203_04335

open SnfTransferModel

/-! ### 1. Transient `s₀ = 0` Counterexample to Proposition 3.2(2) ("Only If") -/

/-- Allowed SNFs for the two-SNF ACOE necessity counterexample (`k = 1, ℓ = 2`). -/
def propAcoeAllowed : Fin 2 → Finset (Fin 3)
  | 0 => {0}
  | _ => {1, 2}

/-- Immediate readmission rates for the two-SNF ACOE necessity counterexample. -/
noncomputable def propAcoeRate : Fin 2 → Fin 3 → ℝ
  | 0, _ => 0
  | _, 0 => 10
  | _, 1 => 1
  | _, _ => 5

/-- Strictly positive single-SNF transitions for the two-SNF ACOE necessity counterexample. -/
noncomputable def propAcoeSnfTrans : Fin 3 → Fin 3 → Fin 2 → Fin 2 → ℝ
  | _, 0, _, s' => if s' = 1 then 1 else 0
  | _, _, _, _ => 1 / 2

/-- Strictly positive `k = 1, ℓ = 2` MDP instance satisfying all strict-positivity and
bounded-cost assumptions of the average-cost optimality formulation. -/
noncomputable def propAcoeCounterModel : SnfTransferModel 1 2 where
  dischargeProb := fun _ ↦ 1 / 2
  allowedSnfs := propAcoeAllowed
  readmissionRate := propAcoeRate
  snfTransition := propAcoeSnfTrans
  dischargeProb_nonneg := fun _ ↦ by norm_num
  dischargeProb_pos_of_ne_zero := fun _ _ ↦ by norm_num
  dischargeProb_lt_one_of_ne_zero := fun _ _ ↦ by norm_num
  sum_dischargeProb := by norm_num [Fin.sum_univ_two]
  zero_mem_allowedSnfs_zero := by simp [propAcoeAllowed]
  readmissionRate_zero_zero := by simp [propAcoeRate]
  snfTransition_nonneg := fun a j s s' ↦ by
    fin_cases a <;> fin_cases j <;> fin_cases s <;> fin_cases s' <;>
      norm_num [propAcoeSnfTrans]
  snfTransition_sum_eq_one := fun a j s ↦ by
    fin_cases a <;> fin_cases j <;> fin_cases s <;>
      norm_num [Fin.sum_univ_two, propAcoeSnfTrans]
  snfTransition_zero_one := fun a s ↦ by
    fin_cases a <;> fin_cases s <;> norm_num [propAcoeSnfTrans]

/-- Statewise minimum immediate cost `min_{a ∈ A(x)} r^a_i` for `propAcoeCounterModel`. -/
noncomputable def propAcoeMinCost (x : SnfState 1 2) : ℝ :=
  if x.1 = 0 then 0
  else if x.2 1 = 1 then 1
  else if x.2 2 = 1 then 5
  else 10

/-- Exact relative value function solving the ACOE of `propAcoeCounterModel` with gain `17 / 8`. -/
noncomputable def propAcoeBias (x : SnfState 1 2) : ℝ :=
  propAcoeMinCost x - 17 / 8

/-- Feasible stationary rule matching optimal actions on `CoreState` while taking suboptimal action
`2` at the single transient state `(1, ![0, 1, 1])`. -/
def propAcoeCounterRule (x : SnfState 1 2) : Fin 3 :=
  if x.1 = 0 then 0
  else if x.2 0 = 0 ∧ x.2 1 = 1 ∧ x.2 2 = 1 then 2
  else if x.2 1 = 1 then 1
  else if x.2 2 = 1 then 2
  else 0

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma propAcoe_kernel_sum (x : SnfState 1 2) (a : Fin 3) (v : SnfState 1 2 → ℝ) :
    ∑ z : SnfState 1 2, propAcoeCounterModel.transitionKernel x a z * v z =
      ∑ i2 : Fin 2, (1 / 2 : ℝ) * ∑ s1 : Fin 2, (1 / 2 : ℝ) *
        ∑ s2 : Fin 2, (1 / 2 : ℝ) *
          v (i2, Fin.cons (1 : Fin 2) (![s1, s2] : Fin 2 → Fin 2)) := by
  have hsplit : ∑ z : SnfState 1 2, propAcoeCounterModel.transitionKernel x a z * v z =
      ∑ z ∈ Finset.univ.filter (fun y : SnfState 1 2 ↦ y.2 0 = 1),
        propAcoeCounterModel.transitionKernel x a z * v z := by
    symm
    refine Finset.sum_filter_of_ne fun z _ hz ↦ ?_
    by_contra hz1
    have hz0 : z.2 0 = 0 := by
      have hlt := (z.2 0).isLt
      have hne : (z.2 0).val ≠ 1 := fun h ↦ hz1 (Fin.ext h)
      exact Fin.ext (by change (z.2 0).val = 0; omega)
    exact hz (by rw [propAcoeCounterModel.transitionKernel_of_snd_zero hz0, zero_mul])
  rw [hsplit]
  have hbij : ∑ z ∈ Finset.univ.filter (fun y : SnfState 1 2 ↦ y.2 0 = 1),
        propAcoeCounterModel.transitionKernel x a z * v z =
      ∑ t : Fin 2 × Fin 2 × Fin 2,
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) *
          v (t.1, Fin.cons (1 : Fin 2) (![t.2.1, t.2.2] : Fin 2 → Fin 2)) := by
    refine Finset.sum_bij
      (fun z _ ↦ (z.1, z.2 1, z.2 2))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ h
      have hz₁' : z₁.2 0 = 1 := (Finset.mem_filter.mp hz₁).2
      have hz₂' : z₂.2 0 = 1 := (Finset.mem_filter.mp hz₂).2
      refine Prod.ext (congrArg (fun p : Fin 2 × Fin 2 × Fin 2 ↦ p.1) h) (funext fun j ↦ ?_)
      fin_cases j
      · exact hz₁'.trans hz₂'.symm
      · exact congrArg (fun p : Fin 2 × Fin 2 × Fin 2 ↦ p.2.1) h
      · exact congrArg (fun p : Fin 2 × Fin 2 × Fin 2 ↦ p.2.2) h
    · intro t _
      refine ⟨(t.1, Fin.cons 1 (![t.2.1, t.2.2] : Fin 2 → Fin 2)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro z hz
      have hz1 : z.2 0 = 1 := (Finset.mem_filter.mp hz).2
      have hk := propAcoeCounterModel.transitionKernel_of_snd_one (x := x) (a := a) (x' := z) hz1
      have hp : (∏ j : Fin 2, propAcoeCounterModel.snfTransition a j.succ (x.2 j.succ)
          (z.2 j.succ)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
        rw [Fin.prod_univ_two]
        dsimp only [propAcoeCounterModel, propAcoeSnfTrans]
        norm_num
      have hz_eq : z = (z.1, Fin.cons (1 : Fin 2) (![z.2 1, z.2 2] : Fin 2 → Fin 2)) := by
        refine Prod.ext rfl (funext fun j ↦ ?_)
        fin_cases j
        · exact hz1
        · rfl
        · rfl
      rw [hk, hp]
      dsimp only [propAcoeCounterModel]
      rw [← hz_eq]
  rw [hbij]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i2 _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s1 _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s2 _ ↦ by ring

private lemma propAcoe_bias_exp (x : SnfState 1 2) (a : Fin 3) :
    ∑ z : SnfState 1 2, propAcoeCounterModel.transitionKernel x a z * propAcoeBias z = 0 := by
  rw [propAcoe_kernel_sum]
  norm_num [Fin.sum_univ_two, propAcoeBias, propAcoeMinCost]

private lemma propAcoe_mem_feasible (i : Fin 2) (s : Fin 3 → Fin 2) (a : Fin 3) :
    a ∈ propAcoeCounterModel.feasibleActions (i, s) ↔
      if i = 0 then a = 0
      else if s 1 = 1 ∨ s 2 = 1 then (a ≠ 0 ∧ s a = 1) else a = 0 := by
  rcases fin2_cases i with rfl | rfl
  · have hraw : ∀ b : Fin 3, b ∈ propAcoeCounterModel.rawFeasible (0, s) ↔ (b = 0 ∧ s 0 = 1) := by
      intro b
      rw [mem_rawFeasible]
      dsimp only [propAcoeCounterModel]
      constructor
      · rintro ⟨hb, hs⟩
        have hb0 : b = 0 := by simpa [propAcoeAllowed] using hb
        subst hb0; exact ⟨rfl, hs⟩
      · rintro ⟨rfl, hs⟩
        exact ⟨by simp [propAcoeAllowed], hs⟩
    by_cases hs0 : s 0 = 1
    · have hne : (propAcoeCounterModel.rawFeasible (0, s)).Nonempty :=
        ⟨0, (hraw 0).mpr ⟨rfl, hs0⟩⟩
      rw [propAcoeCounterModel.feasibleActions_eq_rawFeasible hne, hraw a]
      simp [hs0]
    · have hne : ¬ (propAcoeCounterModel.rawFeasible (0, s)).Nonempty := by
        rintro ⟨b, hb⟩
        exact hs0 ((hraw b).mp hb).2
      rw [propAcoeCounterModel.feasibleActions_eq_singleton_zero hne, Finset.mem_singleton]
      simp
  · have hraw : ∀ b : Fin 3,
        b ∈ propAcoeCounterModel.rawFeasible (1, s) ↔ (b ≠ 0 ∧ s b = 1) := by
      intro b
      rw [mem_rawFeasible]
      dsimp only [propAcoeCounterModel]
      rcases fin3_cases b with rfl | rfl | rfl <;> simp [propAcoeAllowed]
    have hne : (propAcoeCounterModel.rawFeasible (1, s)).Nonempty ↔ (s 1 = 1 ∨ s 2 = 1) := by
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨hb0, hbs⟩ := (hraw b).mp hb
        rcases fin3_cases b with rfl | rfl | rfl
        · exact (hb0 rfl).elim
        · exact Or.inl hbs
        · exact Or.inr hbs
      · rintro (h1 | h2)
        · exact ⟨1, (hraw 1).mpr ⟨by decide, h1⟩⟩
        · exact ⟨2, (hraw 2).mpr ⟨by decide, h2⟩⟩
    by_cases hcond : s 1 = 1 ∨ s 2 = 1
    · rw [propAcoeCounterModel.feasibleActions_eq_rawFeasible (hne.mpr hcond), hraw a]
      simp [hcond]
    · rw [propAcoeCounterModel.feasibleActions_eq_singleton_zero (fun h ↦ hcond (hne.mp h)),
        Finset.mem_singleton]
      simp [hcond]

/-- Counterexample to global ACOE necessity on transient states: `propAcoeCounterModel`
satisfies `0 < p^{a,j}_{s,s'} < 1` for all `j ≥ 1` and `(17 / 8, propAcoeBias)` solves the ACOE
globally. The feasible stationary rule `propAcoeCounterRule` achieves the optimal average cost
`17 / 8` from every initial state, yet strictly fails to attain the ACOE minimum at the
unreachable transient state `(1, ![0, 1, 1])`. -/
theorem prop_acoe_only_if_counterexample :
    (∀ (a : Fin 3) (j : Fin 2) (s s' : Fin 2),
      0 < propAcoeCounterModel.snfTransition a j.succ s s' ∧
        propAcoeCounterModel.snfTransition a j.succ s s' < 1) ∧
    IsFeasibleAvgBellmanSol propAcoeCounterModel.transitionKernel propAcoeCounterModel.cost
      propAcoeCounterModel.feasibleActions propAcoeCounterModel.feasibleActions_nonempty
      (17 / 8) propAcoeBias ∧
    IsFeasibleRule propAcoeCounterModel.feasibleActions propAcoeCounterRule ∧
    (∀ x : SnfState 1 2,
      historyAvgCostInf propAcoeCounterModel.transitionKernel propAcoeCounterModel.cost
        (MdpHistoryPolicy.ofRule propAcoeCounterRule) x = 17 / 8 ∧
      historyAvgCostSup propAcoeCounterModel.transitionKernel propAcoeCounterModel.cost
        (MdpHistoryPolicy.ofRule propAcoeCounterRule) x = 17 / 8) ∧
    let xBad : SnfState 1 2 := (1, ![0, 1, 1])
    (17 / 8 : ℝ) + propAcoeBias xBad <
      propAcoeCounterModel.cost xBad (propAcoeCounterRule xBad) +
        ∑ z : SnfState 1 2,
          propAcoeCounterModel.transitionKernel xBad (propAcoeCounterRule xBad) z *
            propAcoeBias z := by
  have hpos : ∀ (a : Fin 3) (j : Fin 2) (s s' : Fin 2),
      0 < propAcoeCounterModel.snfTransition a j.succ s s' ∧
        propAcoeCounterModel.snfTransition a j.succ s s' < 1 := fun a j s s' ↦ by
    fin_cases a <;> fin_cases j <;> fin_cases s <;> fin_cases s' <;>
      norm_num [propAcoeCounterModel, propAcoeSnfTrans]
  have hsol : IsFeasibleAvgBellmanSol propAcoeCounterModel.transitionKernel
      propAcoeCounterModel.cost propAcoeCounterModel.feasibleActions
      propAcoeCounterModel.feasibleActions_nonempty (17 / 8) propAcoeBias := by
    intro ⟨i, s⟩
    simp_rw [propAcoe_bias_exp, add_zero]
    rcases fin2_cases i with rfl | rfl
    · have ha0 : (0 : Fin 3) ∈ propAcoeCounterModel.feasibleActions (0, s) :=
        (propAcoe_mem_feasible 0 s 0).mpr (by simp)
      refine le_antisymm (Finset.le_inf' _ _ fun a ha ↦ ?_) ?_
      · rw [propAcoe_mem_feasible] at ha
        have ha' : a = 0 := by simpa using ha
        subst ha'
        norm_num [propAcoeCounterModel, propAcoeRate, propAcoeBias, propAcoeMinCost]
      · exact (Finset.inf'_le _ ha0).trans_eq
          (by norm_num [propAcoeCounterModel, propAcoeRate, propAcoeBias, propAcoeMinCost])
    · rcases fin2_cases (s 1) with hs1 | hs1
      · rcases fin2_cases (s 2) with hs2 | hs2
        · have h0 : (0 : Fin 3) ∈ propAcoeCounterModel.feasibleActions (1, s) :=
            (propAcoe_mem_feasible 1 s 0).mpr (by simp [hs1, hs2])
          refine le_antisymm (Finset.le_inf' _ _ fun a ha ↦ ?_) ?_
          · rw [propAcoe_mem_feasible] at ha
            rw [hs1, hs2] at ha
            have ha0 : a = 0 := by simpa using ha
            subst ha0
            simp [propAcoeCounterModel, propAcoeRate, propAcoeBias, propAcoeMinCost, hs1, hs2]
          · exact (Finset.inf'_le _ h0).trans_eq
              (by simp [propAcoeCounterModel, propAcoeRate, propAcoeBias, propAcoeMinCost,
                hs1, hs2])
        · have h2 : (2 : Fin 3) ∈ propAcoeCounterModel.feasibleActions (1, s) :=
            (propAcoe_mem_feasible 1 s 2).mpr (by simp [hs2])
          refine le_antisymm (Finset.le_inf' _ _ fun a ha ↦ ?_) ?_
          · rw [propAcoe_mem_feasible] at ha
            rcases fin3_cases a with rfl | rfl | rfl <;>
              simp_all [propAcoeCounterModel, propAcoeRate, propAcoeBias, propAcoeMinCost]
          · exact (Finset.inf'_le _ h2).trans_eq
              (by simp [propAcoeCounterModel, propAcoeRate, propAcoeBias, propAcoeMinCost,
                hs1, hs2])
      · have h1 : (1 : Fin 3) ∈ propAcoeCounterModel.feasibleActions (1, s) :=
          (propAcoe_mem_feasible 1 s 1).mpr (by simp [hs1])
        refine le_antisymm (Finset.le_inf' _ _ fun a ha ↦ ?_) ?_
        · rw [propAcoe_mem_feasible] at ha
          rcases fin3_cases a with rfl | rfl | rfl
          · simp [hs1] at ha
          · simp [propAcoeCounterModel, propAcoeRate, propAcoeBias, propAcoeMinCost, hs1]
          · norm_num [propAcoeCounterModel, propAcoeRate, propAcoeBias, propAcoeMinCost, hs1]
        · exact (Finset.inf'_le _ h1).trans_eq
            (by simp [propAcoeCounterModel, propAcoeRate, propAcoeBias, propAcoeMinCost, hs1])
  have hf : IsFeasibleRule propAcoeCounterModel.feasibleActions propAcoeCounterRule := by
    intro ⟨i, s⟩
    rw [propAcoe_mem_feasible]
    rcases fin2_cases i with rfl | rfl
    · simp [propAcoeCounterRule]
    · rcases fin2_cases (s 0) with hs0 | hs0 <;>
        rcases fin2_cases (s 1) with hs1 | hs1 <;>
        rcases fin2_cases (s 2) with hs2 | hs2 <;>
        simp [propAcoeCounterRule, hs0, hs1, hs2]
  have havg : ∀ x : SnfState 1 2,
      historyAvgCostInf propAcoeCounterModel.transitionKernel propAcoeCounterModel.cost
        (MdpHistoryPolicy.ofRule propAcoeCounterRule) x = 17 / 8 ∧
      historyAvgCostSup propAcoeCounterModel.transitionKernel propAcoeCounterModel.cost
        (MdpHistoryPolicy.ofRule propAcoeCounterRule) x = 17 / 8 := by
    rw [propAcoeCounterModel.prop_acoe_stationary_iff_on_core
      (fun a j s s' ↦ (hpos a j s s').1) hsol hf]
    intro y
    rw [propAcoe_bias_exp, add_zero]
    rcases y with ⟨⟨i, _⟩, sy⟩
    have hsy : sy = ![sy 0, sy 1] := by funext j; fin_cases j <;> rfl
    rcases fin2_cases i with rfl | rfl
    · simp [coreToSnf, propAcoeCounterRule, propAcoeCounterModel, propAcoeRate,
        propAcoeBias, propAcoeMinCost]
    · rcases fin2_cases (sy 0) with hs1 | hs1 <;> rcases fin2_cases (sy 1) with hs2 | hs2
      all_goals
        rw [hsy, hs1, hs2]
        norm_num [coreToSnf, propAcoeCounterRule, propAcoeCounterModel, propAcoeRate,
          propAcoeBias, propAcoeMinCost]
  refine ⟨hpos, hsol, hf, havg, ?_⟩
  dsimp only
  rw [propAcoe_bias_exp, add_zero]
  norm_num [propAcoeCounterRule, propAcoeCounterModel, propAcoeRate, propAcoeBias, propAcoeMinCost]

/-! ### 2. Shared Structure and Exact Formulas for Examples 1 and 2 (`k = 2, ℓ = 2`) -/

private lemma sum_reach_two (M : SnfTransferModel 2 2) (x : SnfState 2 2) (a : Fin 3)
    (v : SnfState 2 2 → ℝ) :
    ∑ z : SnfState 2 2, M.transitionKernel x a z * v z =
      ∑ i2 : Fin 3, M.dischargeProb i2 *
        ∑ s1 : Fin 2, M.snfTransition a 1 (x.2 1) s1 *
        ∑ s2 : Fin 2, M.snfTransition a 2 (x.2 2) s2 *
          v (i2, Fin.cons (1 : Fin 2) (![s1, s2] : Fin 2 → Fin 2)) := by
  have hsplit : ∑ z : SnfState 2 2, M.transitionKernel x a z * v z =
      ∑ z ∈ Finset.univ.filter (fun y : SnfState 2 2 ↦ y.2 0 = 1),
        M.transitionKernel x a z * v z := by
    symm
    refine Finset.sum_filter_of_ne fun z _ hz ↦ ?_
    by_contra hz1
    have hz0 : z.2 0 = 0 := by
      have hlt := (z.2 0).isLt
      have hne : (z.2 0).val ≠ 1 := fun h ↦ hz1 (Fin.ext h)
      exact Fin.ext (by change (z.2 0).val = 0; omega)
    exact hz (by rw [M.transitionKernel_of_snd_zero hz0, zero_mul])
  rw [hsplit]
  have hbij : ∑ z ∈ Finset.univ.filter (fun y : SnfState 2 2 ↦ y.2 0 = 1),
        M.transitionKernel x a z * v z =
      ∑ t : Fin 3 × Fin 2 × Fin 2,
        M.dischargeProb t.1 *
          (M.snfTransition a 1 (x.2 1) t.2.1 * M.snfTransition a 2 (x.2 2) t.2.2) *
          v (t.1, Fin.cons (1 : Fin 2) (![t.2.1, t.2.2] : Fin 2 → Fin 2)) := by
    refine Finset.sum_bij (fun z _ ↦ (z.1, z.2 1, z.2 2))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ h
      have hz₁' : z₁.2 0 = 1 := (Finset.mem_filter.mp hz₁).2
      have hz₂' : z₂.2 0 = 1 := (Finset.mem_filter.mp hz₂).2
      refine Prod.ext (congrArg (fun p : Fin 3 × Fin 2 × Fin 2 ↦ p.1) h) (funext fun j ↦ ?_)
      fin_cases j
      · exact hz₁'.trans hz₂'.symm
      · exact congrArg (fun p : Fin 3 × Fin 2 × Fin 2 ↦ p.2.1) h
      · exact congrArg (fun p : Fin 3 × Fin 2 × Fin 2 ↦ p.2.2) h
    · intro t _
      refine ⟨(t.1, Fin.cons 1 (![t.2.1, t.2.2] : Fin 2 → Fin 2)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro z hz
      have hz1 : z.2 0 = 1 := (Finset.mem_filter.mp hz).2
      have hk := M.transitionKernel_of_snd_one (x := x) (a := a) (x' := z) hz1
      rw [Fin.prod_univ_two] at hk
      have hz_eq : z = (z.1, Fin.cons (1 : Fin 2) (![z.2 1, z.2 2] : Fin 2 → Fin 2)) := by
        refine Prod.ext rfl (funext fun j ↦ ?_)
        fin_cases j
        · exact hz1
        · rfl
        · rfl
      rw [hk]
      conv_rhs => rw [← hz_eq]
      rfl
  rw [hbij]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i2 _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s1 _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s2 _ ↦ by ring

/-- Shared allowed SNF sets `A(i)` for Examples 1 and 2 (`k = 2, ℓ = 2`). -/
def exAllowedSnfs : Fin 3 → Finset (Fin 3)
  | 0 => {0}
  | _ => {1, 2}

/-- Shared patient discharge probabilities `λ = (0.2, 0.4, 0.4)` for Examples 1 and 2. -/
noncomputable def exDischargeProb : Fin 3 → ℝ
  | 0 => 1 / 5
  | _ => 2 / 5

/-- Shared readmission rates `r^a_i` for Examples 1 and 2. -/
noncomputable def exReadmissionRate : Fin 3 → Fin 3 → ℝ
  | 0, _ => 0
  | _, 0 => 10
  | 1, 1 => 1 / 2
  | 1, _ => 11 / 20
  | _, 1 => 13 / 10
  | _, _ => 6 / 5

private lemma ex_mem_feasibleActions {M : SnfTransferModel 2 2}
    (h0 : M.allowedSnfs 0 = {0}) (h1 : M.allowedSnfs 1 = {1, 2}) (h2 : M.allowedSnfs 2 = {1, 2})
    (i : Fin 3) (s : Fin 3 → Fin 2) (a : Fin 3) :
    a ∈ M.feasibleActions (i, s) ↔
      if i = 0 then a = 0
      else if s 1 = 1 ∨ s 2 = 1 then (a ≠ 0 ∧ s a = 1) else a = 0 := by
  by_cases hi0 : i = 0
  · subst hi0
    have hraw : ∀ b : Fin 3, b ∈ M.rawFeasible (0, s) ↔ (b = 0 ∧ s 0 = 1) := fun b ↦ by
      rw [mem_rawFeasible, h0, Finset.mem_singleton]
      exact ⟨fun ⟨hb, hs⟩ ↦ ⟨hb, hb ▸ hs⟩, fun ⟨hb, hs⟩ ↦ ⟨hb, hb ▸ hs⟩⟩
    by_cases hs0 : s 0 = 1
    · have hne : (M.rawFeasible (0, s)).Nonempty := ⟨0, (hraw 0).mpr ⟨rfl, hs0⟩⟩
      rw [M.feasibleActions_eq_rawFeasible hne, hraw a]
      simp [hs0]
    · have hne : ¬ (M.rawFeasible (0, s)).Nonempty := by
        rintro ⟨b, hb⟩; exact hs0 ((hraw b).mp hb).2
      rw [M.feasibleActions_eq_singleton_zero hne, Finset.mem_singleton]
      simp
  · have hpos : M.allowedSnfs i = {1, 2} := by
      rcases fin3_cases i with rfl | rfl | rfl
      · exact (hi0 rfl).elim
      · exact h1
      · exact h2
    have hraw : ∀ b : Fin 3, b ∈ M.rawFeasible (i, s) ↔ (b ≠ 0 ∧ s b = 1) := fun b ↦ by
      rw [mem_rawFeasible, hpos]
      rcases fin3_cases b with rfl | rfl | rfl <;> simp
    have hne : (M.rawFeasible (i, s)).Nonempty ↔ (s 1 = 1 ∨ s 2 = 1) := by
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨hb0, hbs⟩ := (hraw b).mp hb
        rcases fin3_cases b with rfl | rfl | rfl
        · exact (hb0 rfl).elim
        · exact Or.inl hbs
        · exact Or.inr hbs
      · rintro (hs1 | hs2)
        · exact ⟨1, (hraw 1).mpr ⟨by decide, hs1⟩⟩
        · exact ⟨2, (hraw 2).mpr ⟨by decide, hs2⟩⟩
    by_cases hcond : s 1 = 1 ∨ s 2 = 1
    · rw [M.feasibleActions_eq_rawFeasible (hne.mpr hcond), hraw a]
      simp [hi0, hcond]
    · rw [M.feasibleActions_eq_singleton_zero (fun h ↦ hcond (hne.mp h)), Finset.mem_singleton]
      simp [hi0, hcond]

private lemma ex_myopicMinCost_eq (M : SnfTransferModel 2 2)
    (hall : M.allowedSnfs = exAllowedSnfs) (hrr : M.readmissionRate = exReadmissionRate)
    (x : SnfState 2 2) :
    M.myopicMinCost x =
      if x.1 = 0 then 0
      else if x.1 = 1 then
        if x.2 1 = 1 then 1 / 2 else if x.2 2 = 1 then 11 / 20 else 10
      else
        if x.2 2 = 1 then 6 / 5 else if x.2 1 = 1 then 13 / 10 else 10 := by
  have hmem (i : Fin 3) (s : Fin 3 → Fin 2) (a : Fin 3) :
      a ∈ M.feasibleActions (i, s) ↔
        if i = 0 then a = 0
        else if s 1 = 1 ∨ s 2 = 1 then (a ≠ 0 ∧ s a = 1) else a = 0 :=
    ex_mem_feasibleActions (by simp [hall, exAllowedSnfs])
      (by simp [hall, exAllowedSnfs]) (by simp [hall, exAllowedSnfs]) i s a
  rcases x with ⟨i, s⟩
  rw [myopicMinCost_def]
  dsimp only
  rcases fin3_cases i with rfl | rfl | rfl
  · refine le_antisymm
      ((Finset.inf'_le _ ((hmem 0 s 0).mpr (by simp))).trans_eq
        (by simp [cost_apply, hrr, exReadmissionRate]))
      (Finset.le_inf' _ _ fun a ha ↦ ?_)
    rw [hmem] at ha
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    simp [cost_apply, hrr, exReadmissionRate]
  · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _ ((hmem 1 s 0).mpr (by simp [hs1, hs2]))).trans_eq
          (by simp only [hs1, hs2]; norm_num [cost_apply, hrr, exReadmissionRate])
      · rw [hmem] at ha
        simp only [hs1, hs2] at ha ⊢
        rcases fin3_cases a with rfl | rfl | rfl
        · norm_num [cost_apply, hrr, exReadmissionRate]
        · simp at ha
        · simp at ha
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _ ((hmem 1 s 2).mpr (by simp [hs2]))).trans_eq
          (by simp only [hs1, hs2]; norm_num [cost_apply, hrr, exReadmissionRate])
      · rw [hmem] at ha
        simp only [hs1, hs2] at ha ⊢
        rcases fin3_cases a with rfl | rfl | rfl
        · simp at ha
        · simp [hs1] at ha
        · norm_num [cost_apply, hrr, exReadmissionRate]
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _ ((hmem 1 s 1).mpr (by simp [hs1]))).trans_eq
          (by simp only [hs1]; norm_num [cost_apply, hrr, exReadmissionRate])
      · rw [hmem] at ha
        simp only [hs1, hs2] at ha ⊢
        rcases fin3_cases a with rfl | rfl | rfl
        · simp at ha
        · norm_num [cost_apply, hrr, exReadmissionRate]
        · simp [hs2] at ha
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _ ((hmem 1 s 1).mpr (by simp [hs1]))).trans_eq
          (by simp only [hs1]; norm_num [cost_apply, hrr, exReadmissionRate])
      · rw [hmem] at ha
        simp only [hs1, hs2] at ha ⊢
        rcases fin3_cases a with rfl | rfl | rfl
        · simp at ha
        · norm_num [cost_apply, hrr, exReadmissionRate]
        · norm_num [cost_apply, hrr, exReadmissionRate]
  · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _ ((hmem 2 s 0).mpr (by simp [hs1, hs2]))).trans_eq
          (by simp only [hs1, hs2]; norm_num [cost_apply, hrr, exReadmissionRate])
      · rw [hmem] at ha
        simp only [hs1, hs2] at ha ⊢
        rcases fin3_cases a with rfl | rfl | rfl
        · norm_num [cost_apply, hrr, exReadmissionRate]
        · simp at ha
        · simp at ha
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _ ((hmem 2 s 2).mpr (by simp [hs2]))).trans_eq
          (by simp only [hs2]; norm_num [cost_apply, hrr, exReadmissionRate])
      · rw [hmem] at ha
        simp only [hs1, hs2] at ha ⊢
        rcases fin3_cases a with rfl | rfl | rfl
        · simp at ha
        · simp [hs1] at ha
        · norm_num [cost_apply, hrr, exReadmissionRate]
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _ ((hmem 2 s 1).mpr (by simp [hs1]))).trans_eq
          (by simp only [hs1, hs2]; norm_num [cost_apply, hrr, exReadmissionRate])
      · rw [hmem] at ha
        simp only [hs1, hs2] at ha ⊢
        rcases fin3_cases a with rfl | rfl | rfl
        · simp at ha
        · norm_num [cost_apply, hrr, exReadmissionRate]
        · simp [hs2] at ha
    · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
      · exact (Finset.inf'_le _ ((hmem 2 s 2).mpr (by simp [hs2]))).trans_eq
          (by simp only [hs2]; norm_num [cost_apply, hrr, exReadmissionRate])
      · rw [hmem] at ha
        simp only [hs1, hs2] at ha ⊢
        rcases fin3_cases a with rfl | rfl | rfl
        · simp at ha
        · norm_num [cost_apply, hrr, exReadmissionRate]
        · norm_num [cost_apply, hrr, exReadmissionRate]

/-! ### 3. Example 1 (`ex1`, Section 3.3 and Table `tab:ex1`) -/

/-- Action-dependent single-SNF transition matrices `P^{a,j}` for the two-SNF action-dependent
counterexample `ex1Model` (`k = 2, ℓ = 2`). -/
noncomputable def ex1SnfTrans : Fin 3 → Fin 3 → Fin 2 → Fin 2 → ℝ
  | _, 0, _, s' => if s' = 1 then 1 else 0
  | 0, _, _, s' => if s' = 1 then 1 else 0
  | 1, 1, 0, s' => if s' = 0 then 49 / 100 else 51 / 100
  | 1, 1, _, s' => if s' = 0 then 99 / 100 else 1 / 100
  | _, 1, 0, s' => if s' = 0 then 1 / 20 else 19 / 20
  | _, 1, _, s' => if s' = 0 then 51 / 100 else 49 / 100
  | 1, _, 0, s' => if s' = 0 then 1 / 100 else 99 / 100
  | 1, _, _, s' => if s' = 0 then 1 / 20 else 19 / 20
  | _, _, 0, _ => 1 / 2
  | _, _, _, s' => if s' = 0 then 19 / 20 else 1 / 20

/-- Explicit `k = 2, ℓ = 2` MDP instance with action-dependent SNF transitions separating the
myopic rule from the optimal stationary policy. -/
noncomputable def ex1Model : SnfTransferModel 2 2 where
  dischargeProb := exDischargeProb
  allowedSnfs := exAllowedSnfs
  readmissionRate := exReadmissionRate
  snfTransition := ex1SnfTrans
  dischargeProb_nonneg := fun i ↦ by fin_cases i <;> norm_num [exDischargeProb]
  dischargeProb_pos_of_ne_zero := fun i hi ↦ by
    fin_cases i <;> simp at hi <;> norm_num [exDischargeProb]
  dischargeProb_lt_one_of_ne_zero := fun i hi ↦ by
    fin_cases i <;> simp at hi <;> norm_num [exDischargeProb]
  sum_dischargeProb := by rw [Fin.sum_univ_three]; norm_num [exDischargeProb]
  zero_mem_allowedSnfs_zero := by simp [exAllowedSnfs]
  readmissionRate_zero_zero := by simp [exReadmissionRate]
  snfTransition_nonneg := fun a j s s' ↦ by
    fin_cases a <;> fin_cases j <;> fin_cases s <;> fin_cases s' <;> norm_num [ex1SnfTrans]
  snfTransition_sum_eq_one := fun a j s ↦ by
    fin_cases a <;> fin_cases j <;> fin_cases s <;>
      norm_num [Fin.sum_univ_two, ex1SnfTrans]
  snfTransition_zero_one := fun a s ↦ by
    fin_cases a <;> fin_cases s <;> norm_num [ex1SnfTrans]

/-- Optimal stationary deterministic rule for `ex1Model`. -/
def ex1OptimalRule (x : SnfState 2 2) : Fin 3 :=
  if x.1 = 0 then 0
  else if x.2 1 = 1 then 1
  else if x.2 2 = 1 then 2
  else 0

/-- Myopic stationary deterministic rule for `ex1Model` (and `ex2Model`). -/
def ex1MyopicRule (x : SnfState 2 2) : Fin 3 :=
  if x.1 = 0 then 0
  else if x.1 = 1 then
    if x.2 1 = 1 then 1 else if x.2 2 = 1 then 2 else 0
  else
    if x.2 2 = 1 then 2 else if x.2 1 = 1 then 1 else 0

/-- Every myopic rule of `ex1Model` coincides identically with `ex1MyopicRule` because immediate
readmission rates are strictly distinct on `{0, 1, 2}` for each `i ≥ 1`. -/
lemma ex1_isMyopicRule_eq {f : SnfState 2 2 → Fin 3} (hf : ex1Model.IsMyopicRule f) :
    f = ex1MyopicRule := by
  funext ⟨i, s⟩
  have hmem := hf.feasible (i, s)
  rw [ex_mem_feasibleActions rfl rfl rfl] at hmem
  rcases fin3_cases i with rfl | rfl | rfl
  · simpa [ex1MyopicRule] using hmem
  · rcases fin2_cases (s 1) with hs1 | hs1
    · rcases fin2_cases (s 2) with hs2 | hs2
      · rw [hs1, hs2] at hmem
        simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs1, hs2, zero_ne_one]
        simpa using hmem
      · rw [hs1, hs2] at hmem
        simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs1, hs2, zero_ne_one]
        rcases fin3_cases (f (1, s)) with ha | ha | ha <;> simp_all
    · have h1 : (1 : Fin 3) ∈ ex1Model.feasibleActions (1, s) :=
        (ex_mem_feasibleActions rfl rfl rfl 1 s 1).mpr (by simp [hs1])
      have hle := hf.cost_le h1
      rw [hs1] at hmem
      simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs1]
      generalize f (1, s) = a at hmem hle
      rcases fin3_cases a with rfl | rfl | rfl
      · simp at hmem
      · rfl
      · norm_num [ex1Model, exReadmissionRate] at hle
  · rcases fin2_cases (s 2) with hs2 | hs2
    · rcases fin2_cases (s 1) with hs1 | hs1
      · rw [hs1, hs2] at hmem
        simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs1, hs2, zero_ne_one]
        simpa using hmem
      · rw [hs1, hs2] at hmem
        simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs1, hs2, zero_ne_one]
        rcases fin3_cases (f (2, s)) with ha | ha | ha <;> simp_all
    · have h2 : (2 : Fin 3) ∈ ex1Model.feasibleActions (2, s) :=
        (ex_mem_feasibleActions rfl rfl rfl 2 s 2).mpr (by simp [hs2])
      have hle := hf.cost_le h2
      rw [hs2] at hmem
      simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs2]
      generalize f (2, s) = a at hmem hle
      rcases fin3_cases a with rfl | rfl | rfl
      · simp at hmem
      · norm_num [ex1Model, exReadmissionRate] at hle
      · rfl

/-- Exact optimal long-run average cost `6061119 / 6614978 ≈ 0.916272` of Example 1. -/
noncomputable def ex1OptGain : ℝ :=
  6061119 / 6614978

/-- Exact relative value function solving the ACOE of Example 1 with gain `ex1OptGain`. -/
noncomputable def ex1OptBias (x : SnfState 2 2) : ℝ :=
  if x.1 = 0 then 0
  else if x.1 = 1 then
    if x.2 1 = 1 then
      if x.2 2 = 1 then 98608151 / 132299560 else 60922151 / 132299560
    else
      if x.2 2 = 1 then 90034243 / 132299560 else 10
  else
    if x.2 1 = 1 then
      if x.2 2 = 1 then 204447799 / 132299560 else 166761799 / 132299560
    else
      if x.2 2 = 1 then 176028957 / 132299560 else 10

/-- Exact long-run average cost `30163103 / 24148410 ≈ 1.249072` of the myopic rule in Example 1.
-/
noncomputable def ex1MyopicGain : ℝ :=
  30163103 / 24148410

/-- Exact Poisson relative value function for `ex1MyopicRule`. -/
noncomputable def ex1MyopicBias (x : SnfState 2 2) : ℝ :=
  if x.1 = 0 then 0
  else if x.1 = 1 then
    if x.2 1 = 1 then
      if x.2 2 = 1 then -1332138311 / 2414841000 else -84678511 / 96593640
    else
      if x.2 2 = 1 then -4491151 / 7430280 else 10
  else
    if x.2 1 = 1 then
      if x.2 2 = 1 then 806628551 / 219531000 else -7403599 / 96593640
    else
      if x.2 2 = 1 then 338531 / 7430280 else 10

private lemma ex1_kernel_eval (i : Fin 3) (s : Fin 3 → Fin 2) (a : Fin 3) (v : SnfState 2 2 → ℝ) :
    ex1Model.cost (i, s) a + ∑ z : SnfState 2 2, ex1Model.transitionKernel (i, s) a z * v z =
      exReadmissionRate i a + ∑ i2 : Fin 3, exDischargeProb i2 *
        ∑ s1 : Fin 2, ex1SnfTrans a 1 (s 1) s1 *
        ∑ s2 : Fin 2, ex1SnfTrans a 2 (s 2) s2 *
          v (i2, Fin.cons (1 : Fin 2) (![s1, s2] : Fin 2 → Fin 2)) := by
  rw [ex1Model.cost_apply, sum_reach_two]
  rfl

private lemma ex1_opt_acoe_and_rule :
    IsFeasibleAvgBellmanSol ex1Model.transitionKernel ex1Model.cost
      ex1Model.feasibleActions ex1Model.feasibleActions_nonempty ex1OptGain ex1OptBias ∧
    IsFeasibleRule ex1Model.feasibleActions ex1OptimalRule ∧
    (∀ x : SnfState 2 2,
      ex1OptGain + ex1OptBias x = ex1Model.cost x (ex1OptimalRule x) +
        ∑ z : SnfState 2 2, ex1Model.transitionKernel x (ex1OptimalRule x) z * ex1OptBias z) := by
  have hf : IsFeasibleRule ex1Model.feasibleActions ex1OptimalRule := fun ⟨i, s⟩ ↦ by
    rw [ex_mem_feasibleActions rfl rfl rfl]
    dsimp only [ex1OptimalRule]
    rcases fin3_cases i with rfl | rfl | rfl
    · simp
    · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2 <;>
        simp [hs1, hs2]
    · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2 <;>
        simp [hs1, hs2]
  have hmin : ∀ x : SnfState 2 2,
      ex1OptGain + ex1OptBias x = ex1Model.cost x (ex1OptimalRule x) +
        ∑ z : SnfState 2 2, ex1Model.transitionKernel x (ex1OptimalRule x) z * ex1OptBias z := by
    intro ⟨i, s⟩
    rw [ex1_kernel_eval]
    dsimp only [ex1OptimalRule, ex1OptBias]
    rcases fin3_cases i with rfl | rfl | rfl
    · norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex1OptGain, ex1OptBias,
        exReadmissionRate, exDischargeProb, ex1SnfTrans]
    · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2
      all_goals
        simp only [hs1, hs2]
        norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex1OptGain, ex1OptBias,
          exReadmissionRate, exDischargeProb, ex1SnfTrans]
    · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2
      all_goals
        simp only [hs1, hs2]
        norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex1OptGain, ex1OptBias,
          exReadmissionRate, exDischargeProb, ex1SnfTrans]
  have hsol : IsFeasibleAvgBellmanSol ex1Model.transitionKernel ex1Model.cost
      ex1Model.feasibleActions ex1Model.feasibleActions_nonempty ex1OptGain ex1OptBias := by
    intro ⟨i, s⟩
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun a ha ↦ ?_
      rw [ex_mem_feasibleActions rfl rfl rfl] at ha
      rw [ex1_kernel_eval]
      dsimp only [ex1OptBias]
      rcases fin3_cases i with rfl | rfl | rfl
      · have ha0 : a = 0 := by simpa using ha
        subst ha0
        norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex1OptGain, ex1OptBias,
          exReadmissionRate, exDischargeProb, ex1SnfTrans]
      · rcases fin2_cases (s 1) with hs1 | hs1 <;>
          rcases fin2_cases (s 2) with hs2 | hs2 <;>
          rcases fin3_cases a with rfl | rfl | rfl
        all_goals
          simp only [hs1, hs2] at ha ⊢
          first
          | (simp at ha; done)
          | norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex1OptGain, ex1OptBias,
              exReadmissionRate, exDischargeProb, ex1SnfTrans]
      · rcases fin2_cases (s 1) with hs1 | hs1 <;>
          rcases fin2_cases (s 2) with hs2 | hs2 <;>
          rcases fin3_cases a with rfl | rfl | rfl
        all_goals
          simp only [hs1, hs2] at ha ⊢
          first
          | (simp at ha; done)
          | norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex1OptGain, ex1OptBias,
              exReadmissionRate, exDischargeProb, ex1SnfTrans]
    · rw [hmin (i, s)]
      exact Finset.inf'_le _ (hf (i, s))
  exact ⟨hsol, hf, hmin⟩

/-- Optimal long-run average cost for `ex1Model`: `ex1OptimalRule` attains the exact average
cost `ex1OptGain = 6061119 / 6614978` from every initial state and minimizes both `liminf` and
`limsup` average cost over all feasible non-anticipating history-dependent policies. -/
theorem ex1_optimal_avgCost :
    (∀ x : SnfState 2 2,
      historyAvgCostInf ex1Model.transitionKernel ex1Model.cost
        (MdpHistoryPolicy.ofRule ex1OptimalRule) x = ex1OptGain ∧
      historyAvgCostSup ex1Model.transitionKernel ex1Model.cost
        (MdpHistoryPolicy.ofRule ex1OptimalRule) x = ex1OptGain) ∧
    (∀ (π : MdpHistoryPolicy (SnfState 2 2) (Fin 3)),
      IsFeasibleHistoryPolicy ex1Model.feasibleActions π → ∀ x : SnfState 2 2,
        ex1OptGain ≤ historyAvgCostInf ex1Model.transitionKernel ex1Model.cost π x ∧
        ex1OptGain ≤ historyAvgCostSup ex1Model.transitionKernel ex1Model.cost π x) :=
  let ⟨hsol, hf, hmin⟩ := ex1_opt_acoe_and_rule
  ⟨ex1Model.prop_acoe_stationary_suff hsol hf hmin,
   fun _ hπ x ↦ ex1Model.prop_acoe_avgGain_le_historyAvgCost hsol hπ x⟩

/-- Myopic long-run average cost for `ex1Model`: every myopic rule `f` achieves the exact
long-run average cost `ex1MyopicGain = 30163103 / 24148410` from every initial state. -/
theorem ex1_myopic_avgCost {f : SnfState 2 2 → Fin 3} (hf : ex1Model.IsMyopicRule f)
    (x : SnfState 2 2) :
    historyAvgCostInf ex1Model.transitionKernel ex1Model.cost (MdpHistoryPolicy.ofRule f) x =
        ex1MyopicGain ∧
      historyAvgCostSup ex1Model.transitionKernel ex1Model.cost (MdpHistoryPolicy.ofRule f) x =
        ex1MyopicGain := by
  rw [ex1_isMyopicRule_eq hf]
  refine ex1Model.stationaryAvgCost_eq_of_poisson (h := ex1MyopicBias) (fun ⟨i, s⟩ ↦ ?_) x
  rw [ex1_kernel_eval]
  dsimp only [ex1MyopicRule, ex1MyopicBias]
  rcases fin3_cases i with rfl | rfl | rfl
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex1MyopicGain, ex1MyopicBias,
      exReadmissionRate, exDischargeProb, ex1SnfTrans]
  · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2
    all_goals
      simp only [hs1, hs2]
      norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex1MyopicGain, ex1MyopicBias,
        exReadmissionRate, exDischargeProb, ex1SnfTrans]
  · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2
    all_goals
      simp only [hs1, hs2]
      norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex1MyopicGain, ex1MyopicBias,
        exReadmissionRate, exDischargeProb, ex1SnfTrans]

/-- Strict suboptimality of the myopic policy in `ex1Model`: every myopic rule has strictly
higher long-run average cost than `ex1OptimalRule`, differing at `(2, ![1, 1, 1])` where
`ex1OptimalRule` selects `1` and `ex1MyopicRule` selects `2`. -/
theorem ex1_myopic_suboptimal :
    ex1OptGain < ex1MyopicGain ∧
      ex1OptimalRule (2, ![1, 1, 1]) = 1 ∧ ex1MyopicRule (2, ![1, 1, 1]) = 2 :=
  ⟨by norm_num [ex1OptGain, ex1MyopicGain], by decide, by decide⟩

/-- Exact rational comparison for `ex1Model`: the exact average costs under `ex1Model` are
`6061119 / 6614978 < 29 / 10` (`≈ 0.9163`) and `30163103 / 24148410 < 634 / 100` (`≈ 1.2491`). -/
theorem ex1_printed_discrepancy :
    ex1OptGain < 29 / 10 ∧ ex1MyopicGain < 634 / 100 := by
  norm_num [ex1OptGain, ex1MyopicGain]

/-- Heuristic `r + pr` agrees with `ex1OptimalRule` across all states in `ex1Model`. -/
theorem ex1_rPlusPr_agrees : ex1Model.IsRPlusPrRule ex1OptimalRule := by
  refine ⟨ex1_opt_acoe_and_rule.2.1, fun ⟨i, s⟩ a ha ↦ ?_⟩
  rw [ex_mem_feasibleActions rfl rfl rfl] at ha
  rw [rPlusPrScore_def, rPlusPrScore_def, ex1_kernel_eval, ex1_kernel_eval]
  simp_rw [ex_myopicMinCost_eq ex1Model rfl rfl]
  dsimp only [ex1OptimalRule]
  rcases fin3_cases i with rfl | rfl | rfl
  · have ha0 : a = 0 := by simpa using ha
    subst ha0; exact le_rfl
  · rcases fin2_cases (s 1) with hs1 | hs1 <;>
      rcases fin2_cases (s 2) with hs2 | hs2 <;>
      rcases fin3_cases a with rfl | rfl | rfl
    all_goals
      simp only [hs1, hs2] at ha ⊢
      first
      | (simp at ha; done)
      | norm_num [Fin.sum_univ_three, Fin.sum_univ_two,
          exReadmissionRate, exDischargeProb, ex1SnfTrans]
  · rcases fin2_cases (s 1) with hs1 | hs1 <;>
      rcases fin2_cases (s 2) with hs2 | hs2 <;>
      rcases fin3_cases a with rfl | rfl | rfl
    all_goals
      simp only [hs1, hs2] at ha ⊢
      first
      | (simp at ha; done)
      | norm_num [Fin.sum_univ_three, Fin.sum_univ_two,
          exReadmissionRate, exDischargeProb, ex1SnfTrans]

/-! ### 4. Example 2 (`ex2`, Section 3.3 and Table `tab:ex2`) -/

/-- Action-dependent single-SNF transition matrices `P^{a,j}` for the SNF-independent
counterexample `ex2Model` (`k = 2, ℓ = 2`). -/
noncomputable def ex2SnfTrans : Fin 3 → Fin 3 → Fin 2 → Fin 2 → ℝ
  | _, 0, _, s' => if s' = 1 then 1 else 0
  | 0, _, _, s' => if s' = 1 then 1 else 0
  | 1, _, 0, s' => if s' = 0 then 1 / 50 else 49 / 50
  | 1, _, _, s' => if s' = 0 then 41 / 50 else 9 / 50
  | _, _, 0, s' => if s' = 0 then 3 / 10 else 7 / 10
  | _, _, _, s' => if s' = 0 then 2 / 25 else 23 / 25

/-- Explicit `k = 2, ℓ = 2` MDP instance with SNF-independent transitions `p^{a,j} = p^a` (`j ≥ 1`)
separating the myopic rule from the optimal stationary policy. -/
noncomputable def ex2Model : SnfTransferModel 2 2 where
  dischargeProb := exDischargeProb
  allowedSnfs := exAllowedSnfs
  readmissionRate := exReadmissionRate
  snfTransition := ex2SnfTrans
  dischargeProb_nonneg := fun i ↦ by fin_cases i <;> norm_num [exDischargeProb]
  dischargeProb_pos_of_ne_zero := fun i hi ↦ by
    fin_cases i <;> simp at hi <;> norm_num [exDischargeProb]
  dischargeProb_lt_one_of_ne_zero := fun i hi ↦ by
    fin_cases i <;> simp at hi <;> norm_num [exDischargeProb]
  sum_dischargeProb := by rw [Fin.sum_univ_three]; norm_num [exDischargeProb]
  zero_mem_allowedSnfs_zero := by simp [exAllowedSnfs]
  readmissionRate_zero_zero := by simp [exReadmissionRate]
  snfTransition_nonneg := fun a j s s' ↦ by
    fin_cases a <;> fin_cases j <;> fin_cases s <;> fin_cases s' <;> norm_num [ex2SnfTrans]
  snfTransition_sum_eq_one := fun a j s ↦ by
    fin_cases a <;> fin_cases j <;> fin_cases s <;>
      norm_num [Fin.sum_univ_two, ex2SnfTrans]
  snfTransition_zero_one := fun a s ↦ by
    fin_cases a <;> fin_cases s <;> norm_num [ex2SnfTrans]

/-- Real SNFs in `ex2Model` share identical action-dependent transition matrices `p^{a,j} = p^a`
(`j ∈ {1, 2}`), refuting the conjecture that SNF-independence suffices for myopic optimality. -/
theorem ex2_snf_independent (a : Fin 3) (j₁ j₂ : Fin 2) (s s' : Fin 2) :
    ex2Model.snfTransition a j₁.succ s s' = ex2Model.snfTransition a j₂.succ s s' := by
  fin_cases a <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases s <;> fin_cases s' <;>
    norm_num [ex2Model, ex2SnfTrans]

/-- Optimal stationary deterministic rule for `ex2Model`. -/
def ex2OptimalRule (x : SnfState 2 2) : Fin 3 :=
  if x.1 = 0 then 0
  else if x.2 2 = 1 then 2
  else if x.2 1 = 1 then 1
  else 0

/-- Every myopic rule of `ex2Model` coincides identically with `ex1MyopicRule` (since `ex1Model`
and `ex2Model` share the same readmission rates and allowed SNF sets). -/
lemma ex2_isMyopicRule_eq {f : SnfState 2 2 → Fin 3} (hf : ex2Model.IsMyopicRule f) :
    f = ex1MyopicRule := by
  funext ⟨i, s⟩
  have hmem := hf.feasible (i, s)
  rw [ex_mem_feasibleActions rfl rfl rfl] at hmem
  rcases fin3_cases i with rfl | rfl | rfl
  · simpa [ex1MyopicRule] using hmem
  · rcases fin2_cases (s 1) with hs1 | hs1
    · rcases fin2_cases (s 2) with hs2 | hs2
      · simp only [hs1, hs2] at hmem
        simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs1, hs2, zero_ne_one]
        simpa using hmem
      · simp only [hs1, hs2] at hmem
        simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs1, hs2, zero_ne_one]
        rcases fin3_cases (f (1, s)) with ha | ha | ha <;> simp_all
    · have h1 : (1 : Fin 3) ∈ ex2Model.feasibleActions (1, s) :=
        (ex_mem_feasibleActions rfl rfl rfl 1 s 1).mpr (by simp [hs1])
      have hle := hf.cost_le h1
      rw [hs1] at hmem
      simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs1]
      generalize f (1, s) = a at hmem hle
      rcases fin3_cases a with rfl | rfl | rfl
      · simp at hmem
      · rfl
      · norm_num [ex2Model, exReadmissionRate] at hle
  · rcases fin2_cases (s 2) with hs2 | hs2
    · rcases fin2_cases (s 1) with hs1 | hs1
      · simp only [hs1, hs2] at hmem
        simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs1, hs2, zero_ne_one]
        simpa using hmem
      · simp only [hs1, hs2] at hmem
        simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs1, hs2, zero_ne_one]
        rcases fin3_cases (f (2, s)) with ha | ha | ha <;> simp_all
    · have h2 : (2 : Fin 3) ∈ ex2Model.feasibleActions (2, s) :=
        (ex_mem_feasibleActions rfl rfl rfl 2 s 2).mpr (by simp [hs2])
      have hle := hf.cost_le h2
      rw [hs2] at hmem
      simp only [ex1MyopicRule, Fin.reduceEq, ↓reduceIte, hs2]
      generalize f (2, s) = a at hmem hle
      rcases fin3_cases a with rfl | rfl | rfl
      · simp at hmem
      · norm_num [ex2Model, exReadmissionRate] at hle
      · rfl

/-- Exact optimal long-run average cost `1376961 / 1830152 ≈ 0.752375` of Example 2. -/
noncomputable def ex2OptGain : ℝ :=
  1376961 / 1830152

/-- Exact relative value function solving the ACOE of Example 2 with gain `ex2OptGain`. -/
noncomputable def ex2OptBias (x : SnfState 2 2) : ℝ :=
  if x.1 = 0 then 0
  else if x.1 = 1 then
    if x.2 1 = 1 then
      if x.2 2 = 1 then 22528037 / 36603040 else 209464347 / 292824320
    else
      if x.2 2 = 1 then 55983199 / 73206080 else 10
  else
    if x.2 1 = 1 then
      if x.2 2 = 1 then 46320013 / 36603040 else 443723803 / 292824320
    else
      if x.2 2 = 1 then 103567151 / 73206080 else 10

/-- Exact long-run average cost `150902781 / 76370522 ≈ 1.975930` of the myopic rule in Example 2.
-/
noncomputable def ex2MyopicGain : ℝ :=
  150902781 / 76370522

/-- Exact Poisson relative value function for `ex1MyopicRule` in `ex2Model`. -/
noncomputable def ex2MyopicBias (x : SnfState 2 2) : ℝ :=
  if x.1 = 0 then 0
  else if x.1 = 1 then
    if x.2 1 = 1 then
      if x.2 2 = 1 then 3042497057 / 763705220 else -541088263 / 763705220
    else
      if x.2 2 = 1 then 94588941 / 763705220 else 10
  else
    if x.2 1 = 1 then
      if x.2 2 = 1 then 182518117 / 190926305 else 69875913 / 763705220
    else
      if x.2 2 = 1 then 295498667 / 381852610 else 10

private lemma ex2_kernel_eval (i : Fin 3) (s : Fin 3 → Fin 2) (a : Fin 3) (v : SnfState 2 2 → ℝ) :
    ex2Model.cost (i, s) a + ∑ z : SnfState 2 2, ex2Model.transitionKernel (i, s) a z * v z =
      exReadmissionRate i a + ∑ i2 : Fin 3, exDischargeProb i2 *
        ∑ s1 : Fin 2, ex2SnfTrans a 1 (s 1) s1 *
        ∑ s2 : Fin 2, ex2SnfTrans a 2 (s 2) s2 *
          v (i2, Fin.cons (1 : Fin 2) (![s1, s2] : Fin 2 → Fin 2)) := by
  rw [ex2Model.cost_apply, sum_reach_two]
  rfl

private lemma ex2_opt_acoe_and_rule :
    IsFeasibleAvgBellmanSol ex2Model.transitionKernel ex2Model.cost
      ex2Model.feasibleActions ex2Model.feasibleActions_nonempty ex2OptGain ex2OptBias ∧
    IsFeasibleRule ex2Model.feasibleActions ex2OptimalRule ∧
    (∀ x : SnfState 2 2,
      ex2OptGain + ex2OptBias x = ex2Model.cost x (ex2OptimalRule x) +
        ∑ z : SnfState 2 2, ex2Model.transitionKernel x (ex2OptimalRule x) z * ex2OptBias z) := by
  have hf : IsFeasibleRule ex2Model.feasibleActions ex2OptimalRule := fun ⟨i, s⟩ ↦ by
    rw [ex_mem_feasibleActions rfl rfl rfl]
    dsimp only [ex2OptimalRule]
    rcases fin3_cases i with rfl | rfl | rfl
    · simp
    · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2 <;>
        simp [hs1, hs2]
    · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2 <;>
        simp [hs1, hs2]
  have hmin : ∀ x : SnfState 2 2,
      ex2OptGain + ex2OptBias x = ex2Model.cost x (ex2OptimalRule x) +
        ∑ z : SnfState 2 2, ex2Model.transitionKernel x (ex2OptimalRule x) z * ex2OptBias z := by
    intro ⟨i, s⟩
    rw [ex2_kernel_eval]
    dsimp only [ex2OptimalRule, ex2OptBias]
    rcases fin3_cases i with rfl | rfl | rfl
    · norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex2OptGain, ex2OptBias,
        exReadmissionRate, exDischargeProb, ex2SnfTrans]
    · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2
      all_goals
        simp only [hs1, hs2]
        norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex2OptGain, ex2OptBias,
          exReadmissionRate, exDischargeProb, ex2SnfTrans]
    · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2
      all_goals
        simp only [hs1, hs2]
        norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex2OptGain, ex2OptBias,
          exReadmissionRate, exDischargeProb, ex2SnfTrans]
  have hsol : IsFeasibleAvgBellmanSol ex2Model.transitionKernel ex2Model.cost
      ex2Model.feasibleActions ex2Model.feasibleActions_nonempty ex2OptGain ex2OptBias := by
    intro ⟨i, s⟩
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun a ha ↦ ?_
      rw [ex_mem_feasibleActions rfl rfl rfl] at ha
      rw [ex2_kernel_eval]
      dsimp only [ex2OptBias]
      rcases fin3_cases i with rfl | rfl | rfl
      · have ha0 : a = 0 := by simpa using ha
        subst ha0
        norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex2OptGain, ex2OptBias,
          exReadmissionRate, exDischargeProb, ex2SnfTrans]
      · rcases fin2_cases (s 1) with hs1 | hs1 <;>
          rcases fin2_cases (s 2) with hs2 | hs2 <;>
          rcases fin3_cases a with rfl | rfl | rfl
        all_goals
          simp only [hs1, hs2] at ha ⊢
          first
          | (simp at ha; done)
          | norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex2OptGain, ex2OptBias,
              exReadmissionRate, exDischargeProb, ex2SnfTrans]
      · rcases fin2_cases (s 1) with hs1 | hs1 <;>
          rcases fin2_cases (s 2) with hs2 | hs2 <;>
          rcases fin3_cases a with rfl | rfl | rfl
        all_goals
          simp only [hs1, hs2] at ha ⊢
          first
          | (simp at ha; done)
          | norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex2OptGain, ex2OptBias,
              exReadmissionRate, exDischargeProb, ex2SnfTrans]
    · rw [hmin (i, s)]
      exact Finset.inf'_le _ (hf (i, s))
  exact ⟨hsol, hf, hmin⟩

/-- Optimal long-run average cost for `ex2Model`: `ex2OptimalRule` attains the exact average
cost `ex2OptGain = 1376961 / 1830152` from every initial state and minimizes both `liminf` and
`limsup` average cost over all feasible non-anticipating history-dependent policies. -/
theorem ex2_optimal_avgCost :
    (∀ x : SnfState 2 2,
      historyAvgCostInf ex2Model.transitionKernel ex2Model.cost
        (MdpHistoryPolicy.ofRule ex2OptimalRule) x = ex2OptGain ∧
      historyAvgCostSup ex2Model.transitionKernel ex2Model.cost
        (MdpHistoryPolicy.ofRule ex2OptimalRule) x = ex2OptGain) ∧
    (∀ (π : MdpHistoryPolicy (SnfState 2 2) (Fin 3)),
      IsFeasibleHistoryPolicy ex2Model.feasibleActions π → ∀ x : SnfState 2 2,
        ex2OptGain ≤ historyAvgCostInf ex2Model.transitionKernel ex2Model.cost π x ∧
        ex2OptGain ≤ historyAvgCostSup ex2Model.transitionKernel ex2Model.cost π x) :=
  let ⟨hsol, hf, hmin⟩ := ex2_opt_acoe_and_rule
  ⟨ex2Model.prop_acoe_stationary_suff hsol hf hmin,
   fun _ hπ x ↦ ex2Model.prop_acoe_avgGain_le_historyAvgCost hsol hπ x⟩

/-- Myopic long-run average cost for `ex2Model`: every myopic rule `f` achieves the exact
long-run average cost `ex2MyopicGain = 150902781 / 76370522` from every initial state. -/
theorem ex2_myopic_avgCost {f : SnfState 2 2 → Fin 3} (hf : ex2Model.IsMyopicRule f)
    (x : SnfState 2 2) :
    historyAvgCostInf ex2Model.transitionKernel ex2Model.cost (MdpHistoryPolicy.ofRule f) x =
        ex2MyopicGain ∧
      historyAvgCostSup ex2Model.transitionKernel ex2Model.cost (MdpHistoryPolicy.ofRule f) x =
        ex2MyopicGain := by
  rw [ex2_isMyopicRule_eq hf]
  refine ex2Model.stationaryAvgCost_eq_of_poisson (h := ex2MyopicBias) (fun ⟨i, s⟩ ↦ ?_) x
  rw [ex2_kernel_eval]
  dsimp only [ex1MyopicRule, ex2MyopicBias]
  rcases fin3_cases i with rfl | rfl | rfl
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex2MyopicGain, ex2MyopicBias,
      exReadmissionRate, exDischargeProb, ex2SnfTrans]
  · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2
    all_goals
      simp only [hs1, hs2]
      norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex2MyopicGain, ex2MyopicBias,
        exReadmissionRate, exDischargeProb, ex2SnfTrans]
  · rcases fin2_cases (s 1) with hs1 | hs1 <;> rcases fin2_cases (s 2) with hs2 | hs2
    all_goals
      simp only [hs1, hs2]
      norm_num [Fin.sum_univ_three, Fin.sum_univ_two, ex2MyopicGain, ex2MyopicBias,
        exReadmissionRate, exDischargeProb, ex2SnfTrans]

/-- Strict suboptimality of the myopic policy under SNF-independent transitions in `ex2Model`:
every myopic rule has strictly higher long-run average cost than `ex2OptimalRule`, differing at
`(1, ![1, 1, 1])` where `ex2OptimalRule` selects `2` and `ex1MyopicRule` selects `1`. -/
theorem ex2_myopic_suboptimal :
    ex2OptGain < ex2MyopicGain ∧
      ex2OptimalRule (1, ![1, 1, 1]) = 2 ∧ ex1MyopicRule (1, ![1, 1, 1]) = 1 :=
  ⟨by norm_num [ex2OptGain, ex2MyopicGain], by decide, by decide⟩

/-- Universal stage-cost bound and exact rational comparison for `ex2Model`: every immediate
cost in `ex2Model` satisfies `r^a_i ≤ 10`, and the exact average costs satisfy
`1376961 / 1830152 < 13 / 10` (`≈ 0.7524`) and `150902781 / 76370522 < 10 < 147 / 10`. -/
theorem ex2_printed_discrepancy :
    (∀ x : SnfState 2 2, ∀ a : Fin 3, ex2Model.cost x a ≤ 10) ∧
      ex2OptGain < 13 / 10 ∧ ex2MyopicGain < 10 ∧ (10 : ℝ) < 147 / 10 := by
  refine ⟨fun ⟨i, _⟩ a ↦ ?_, by norm_num [ex2OptGain], by norm_num [ex2MyopicGain], by norm_num⟩
  fin_cases i <;> fin_cases a <;> norm_num [ex2Model, exReadmissionRate]

/-- Heuristic `r + pr` agrees with `ex2OptimalRule` across all states in `ex2Model`. -/
theorem ex2_rPlusPr_agrees : ex2Model.IsRPlusPrRule ex2OptimalRule := by
  refine ⟨ex2_opt_acoe_and_rule.2.1, fun ⟨i, s⟩ a ha ↦ ?_⟩
  rw [ex_mem_feasibleActions rfl rfl rfl] at ha
  rw [rPlusPrScore_def, rPlusPrScore_def, ex2_kernel_eval, ex2_kernel_eval]
  simp_rw [ex_myopicMinCost_eq ex2Model rfl rfl]
  dsimp only [ex2OptimalRule]
  rcases fin3_cases i with rfl | rfl | rfl
  · have ha0 : a = 0 := by simpa using ha
    subst ha0; exact le_rfl
  · rcases fin2_cases (s 1) with hs1 | hs1 <;>
      rcases fin2_cases (s 2) with hs2 | hs2 <;>
      rcases fin3_cases a with rfl | rfl | rfl
    all_goals
      simp only [hs1, hs2] at ha ⊢
      first
      | (simp at ha; done)
      | norm_num [Fin.sum_univ_three, Fin.sum_univ_two,
          exReadmissionRate, exDischargeProb, ex2SnfTrans]
  · rcases fin2_cases (s 1) with hs1 | hs1 <;>
      rcases fin2_cases (s 2) with hs2 | hs2 <;>
      rcases fin3_cases a with rfl | rfl | rfl
    all_goals
      simp only [hs1, hs2] at ha ⊢
      first
      | (simp at ha; done)
      | norm_num [Fin.sum_univ_three, Fin.sum_univ_two,
          exReadmissionRate, exDischargeProb, ex2SnfTrans]

end Papers.arxiv_2203_04335
