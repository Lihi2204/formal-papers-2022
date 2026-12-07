module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Bold, Marc Goerigk, "A faster exact
   method for solving the robust multi-mode resource-constrained project scheduling problem",
   arXiv:2203.06983, https://arxiv.org/abs/2203.06983. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06983.BendersCore
public import Mathlib.Data.EReal.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Benders' Decomposition for the Robust MRCPSP (Algorithm & Exactness)

Formalizes the master-lifting, master-attainment, nominal-equivalence, and Benders' decomposition
algorithm finite-convergence and exactness proofs in Section 4
(`\section{A Benders' decomposition approach}`) of Matthew Bold and Marc Goerigk,
*A faster exact method for solving the robust multi-mode resource-constrained project scheduling
problem* (`arXiv:2203.06983`), under standard Lean axioms, building on
`Papers.arxiv_2203_06983.BendersCore`.

## Main declarations

- `Papers.arxiv_2203_06983.exists_masterSol_of_isSufficientSelection`
- `Papers.arxiv_2203_06983.bendersMasterOpt_le_robustMRCPSPOpt`
- `Papers.arxiv_2203_06983.bendersMasterOpt_nil_eq_nominalOpt`
- `Papers.arxiv_2203_06983.exists_optimal_bendersMaster`
- `Papers.arxiv_2203_06983.BendersState`, `Papers.arxiv_2203_06983.bendersInit`,
  `Papers.arxiv_2203_06983.IsBendersStep`, `Papers.arxiv_2203_06983.IsBendersTrace`
- `Papers.arxiv_2203_06983.bendersTrace_invariant`,
  `Papers.arxiv_2203_06983.bendersTrace_eq_of_terminated`,
  `Papers.arxiv_2203_06983.bendersTrace_terminates`,
  `Papers.arxiv_2203_06983.exists_bendersTrace`,
  `Papers.arxiv_2203_06983.bendersSolve`,
  `Papers.arxiv_2203_06983.bendersSolve_eq_robustMRCPSPOpt`

## Source correspondence

- `paper.tex`, Section 4:
  - Master problem nominal equivalence (Eqs. (21)–(27), `paper.tex:170-181`):
    `bendersMasterOpt_nil_eq_nominalOpt`, `bendersMasterOpt_le_robustMRCPSPOpt`,
    `exists_optimal_bendersMaster`.
  - Benders' decomposition loop (Algorithm 1, `paper.tex:252-269`): `BendersState`,
    `bendersInit`, `IsBendersStep`, `IsBendersTrace`, `bendersTrace_invariant`,
    `bendersTrace_terminates`, `exists_bendersTrace`, `bendersSolve`,
    `bendersSolve_eq_robustMRCPSPOpt`.

## Formalization Notes

- Incorporates both Section 3 adjustments referenced in the Section 4.1 master problem
  (`paper.tex:176`): `=` in Eq. (11) (`paper.tex:142`, repaired as `≥` in
  `IsBendersMasterBase.y_trans`) and the omitted outer summation `\sum_{i \in V}` in Eq. (16)
  (`paper.tex:147`, repaired in `IsBendersMasterBase.nonrenewable`).
  See `README.md#formalization-notes`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2203_06983

section OptimalityCuts

private lemma isBendersMasterBase_of_earliestStart (inst : MRCPSPInstance)
    (m : ModeSelection inst) (hm : IsNonRenewableFeasible inst m)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hacyc : G.IsAcyclic)
    {y : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ}
    {f : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → Fin inst.numRenewable → ℝ}
    {x : ∀ i, Fin (inst.numModes i) → ℝ} {eta : ℝ}
    (hy_bin : ∀ i j, y i j = 0 ∨ y i j = 1) (hy_E : ∀ i j, inst.E.Adj i j → y i j = 1)
    (hy_sink : y inst.sink inst.sink = 1) (hy_anti : ∀ i j, i < j → y i j + y j i ≤ 1)
    (hy_trans : ∀ i j p, i ≠ j → j ≠ p → i ≠ p → y i p + y p j - 1 ≤ y i j)
    (hy_cases : ∀ {i j}, y i j = 1 →
      Relation.TransGen G.Adj i j ∨ (i = inst.source ∧ j = inst.source) ∨
        (i = inst.sink ∧ j = inst.sink))
    (hf_cap : ∀ i j k, i ≠ inst.sink → j ≠ inst.source → f i j k ≤ flowCapP inst i j k * y i j)
    (hf_in : ∀ j k, j ≠ inst.source →
      ∑ i ∈ Finset.univ.erase inst.sink, f i j k = ∑ m', inst.r j m' k * x j m')
    (hf_out : ∀ i k, i ≠ inst.sink →
      ∑ j ∈ Finset.univ.erase inst.source, f i j k = ∑ m', inst.r i m' k * x i m')
    (hf_nonneg : ∀ i j k, 0 ≤ f i j k)
    (hx_bin : ∀ i m', x i m' = 0 ∨ x i m' = 1) (hx_sum : ∀ i, ∑ m', x i m' = 1)
    (hx_eq : ∀ i m', x i m' = 1 ↔ m' = m i)
    (heta : earliestStart inst G hacyc (fun v ↦ inst.dBar v (m v)) inst.sink ≤ eta) :
    IsBendersMasterBase inst
      ⟨eta, earliestStart inst G hacyc (fun v ↦ inst.dBar v (m v)), y, f, x⟩ := by
  let dBar : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dBar v (m v)
  let S := earliestStart inst G hacyc dBar
  have hSi_le_N : ∀ i, S i + dBar i ≤ bigN inst := fun i ↦ by
    obtain ⟨P, hP⟩ := (earliestStart_eq_isGreatest_path_sum inst hEG hacyc
      (fun v ↦ inst.dBar_nonneg v (m v)) i).1
    have hsum_le : ∑ v ∈ insert i P.tailVertices, dBar v ≤
        ∑ v : Fin (inst.numActivities + 2), dBar v := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun v _ _ ↦ inst.dBar_nonneg v (m v)
    rw [Finset.sum_insert P.target_notMem_tailVertices] at hsum_le
    have hle_wc : ∑ v : Fin (inst.numActivities + 2), dBar v ≤
        ∑ v : Fin (inst.numActivities + 2), (inst.dBar v (m v) + inst.dHat v (m v)) :=
      Finset.sum_le_sum fun v _ ↦ by linarith [inst.dHat_nonneg v (m v)]
    change S i = ∑ v ∈ P.tailVertices, dBar v at hP; linarith [sum_worstCase_le_bigN inst m]
  have hS_trans : ∀ {i j}, Relation.TransGen G.Adj i j → S i + dBar i ≤ S j := by
    intro i j hij; induction hij with
    | single h => exact earliestStart_adj_le inst hEG hacyc dBar h
    | @tail w _ _ hwz ih =>
      linarith [earliestStart_adj_le inst hEG hacyc dBar hwz, inst.dBar_nonneg w (m w)]
  refine ⟨heta, earliestStart_source inst G hacyc dBar, ?_, hy_E, hy_sink, hy_anti, hy_trans,
    hf_cap, hf_in, hf_out, hx_sum, ?_, fun i ↦ earliestStart_nonneg inst hacyc dBar i, hy_bin,
    hf_nonneg, hx_bin⟩
  · intro i j m'
    have hx_val : ∀ m'', m'' ≠ m i → x i m'' = 0 := fun m'' hm'' ↦
      (hx_bin i m'').resolve_right fun h1 ↦ hm'' ((hx_eq i m'').mp h1)
    dsimp only; rcases hy_bin i j with hy0 | hy1
    · rw [hy0, sub_zero, mul_one]; have hSi := hSi_le_N i
      have hSj : 0 ≤ S j := earliestStart_nonneg inst hacyc dBar j
      by_cases hm' : m' = m i
      · subst hm'; rw [(hx_eq i (m i)).mpr rfl, mul_one]
        change inst.dBar i (m i) - bigN inst ≤ S j - S i; linarith
      · rw [hx_val m' hm', mul_zero, zero_sub]
        linarith [earliestStart_nonneg inst hacyc dBar i, inst.dBar_nonneg i (m i)]
    · rw [hy1, sub_self, mul_zero, sub_zero]
      have hle_S : dBar i ≤ S j - S i := by
        rcases hy_cases hy1 with htr | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linarith [hS_trans htr]
        · simp [dBar, inst.dBar_source_eq]
        · simp [dBar, inst.dBar_sink_eq]
      by_cases hm' : m' = m i
      · subst hm'; rw [(hx_eq i (m i)).mpr rfl, mul_one]; exact hle_S
      · rw [hx_val m' hm', mul_zero]; linarith [inst.dBar_nonneg i (m i)]
  · intro k
    have hsum_x : ∀ i, ∑ m', inst.r' i m' k * x i m' = inst.r' i (m i) k := fun i ↦ by
      have hs : ∀ m' ∈ Finset.univ, m' ≠ m i → inst.r' i m' k * x i m' = 0 := fun m' _ hm' ↦ by
        rw [(hx_bin i m').resolve_right fun h1 ↦ hm' ((hx_eq i m').mp h1), mul_zero]
      rw [Finset.sum_eq_single (m i) hs (fun h ↦ (h (Finset.mem_univ _)).elim),
        (hx_eq i (m i)).mpr rfl, mul_one]
    calc ∑ i, ∑ m', inst.r' i m' k * x i m' = ∑ i, inst.r' i (m i) k :=
          Finset.sum_congr rfl fun i _ ↦ hsum_x i
      _ ≤ inst.R' k := (isNonRenewableFeasible_iff inst m).mp hm k

private lemma exists_masterSol_of_eta (inst : MRCPSPInstance)
    (m : ModeSelection inst) (hm : IsNonRenewableFeasible inst m)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hX : IsSufficientSelection inst m X) (eta : ℝ)
    (heta : makespan inst X (fun v ↦ inst.dBar v (m v)) ≤ eta) :
    ∃ sol : BendersMasterSolution inst, IsBendersMasterBase inst sol ∧ sol.eta = eta ∧
      (∀ i j, sol.y i j = 1 ↔
        Relation.TransGen (extNetwork inst X).Adj i j ∨ (i = inst.sink ∧ j = inst.sink)) ∧
      (∀ i m', sol.x i m' = 1 ↔ m' = m i) := by
  classical
  let G := extNetwork inst X; have hEG : inst.E ≤ G := le_extNetwork inst X
  have hacyc : G.IsAcyclic := hX.isAcyclic
  let dBar : Fin (inst.numActivities + 2) → ℝ := fun v ↦ inst.dBar v (m v)
  let y : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ :=
    fun i j ↦ if Relation.TransGen G.Adj i j ∨ (i = inst.sink ∧ j = inst.sink) then 1 else 0
  let x : ∀ i, Fin (inst.numModes i) → ℝ := fun i m' ↦ if m' = m i then 1 else 0
  have hy_nonneg : ∀ i j, 0 ≤ y i j := fun i j ↦ by dsimp only [y]; split_ifs <;> norm_num
  have hy_imp : ∀ i j, Relation.TransGen G.Adj i j → y i j = 1 := fun i j hij ↦ by
    dsimp only [y]; split_ifs with h; · rfl
    · exact (h (Or.inl hij)).elim
  have hf_ex : ∀ k : Fin inst.numRenewable,
      ∃ f : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → ℝ,
        IsSingleResourceFlow y inst.source inst.sink (fun i ↦ inst.r i (m i) k) f ∧
        ∀ i j, f i j ≤ min (inst.r i (m i) k) (inst.r j (m j) k) * y i j := fun k ↦ by
    refine exists_isSingleResourceFlow_of_no_forbidden_antichain_of_imp hacyc inst.source_ne_sink
      (fun i hi ↦ Relation.TransGen.mono hEG _ _ (inst.source_reach hi))
      (fun i hi ↦ Relation.TransGen.mono hEG _ _ (inst.reach_sink hi))
      (fun i ↦ inst.r_nonneg i (m i) k) (inst.r_source_eq _ k) (inst.r_sink_eq _ k)
      (fun F _ _ hanti ↦ ?_) hy_nonneg hy_imp
    have hnotF := hX.not_isForbiddenSet F; rw [isForbiddenSet_iff] at hnotF
    by_contra hlt; push Not at hlt; exact hnotF ⟨hanti, k, hlt⟩
  let f : Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → Fin inst.numRenewable → ℝ :=
    fun i j k ↦ (hf_ex k).choose i j
  have hsum_mul_x : ∀ i (g : Fin (inst.numModes i) → ℝ), ∑ m', g m' * x i m' = g (m i) :=
    fun i g ↦ by simp [x]
  have hy_bin : ∀ i j, y i j = 0 ∨ y i j = 1 := fun i j ↦ by dsimp only [y]; split_ifs <;> simp
  have hy_iff : ∀ i j, y i j = 1 ↔
      Relation.TransGen G.Adj i j ∨ (i = inst.sink ∧ j = inst.sink) := fun i j ↦ by
    dsimp only [y]; split_ifs with h <;> simp [h]
  have hy_tr : ∀ {i j}, i ≠ j → y i j = 1 → Relation.TransGen G.Adj i j :=
    fun hne hy1 ↦ ((hy_iff _ _).mp hy1).resolve_right fun ⟨hi, hj⟩ ↦ hne (hi.trans hj.symm)
  have hbase : IsBendersMasterBase inst ⟨eta, earliestStart inst G hacyc dBar, y, f, x⟩ := by
    refine isBendersMasterBase_of_earliestStart inst m hm hEG hacyc hy_bin
      (fun i j hij ↦ hy_imp i j (.single (hEG hij))) (by dsimp only [y]; simp)
      (fun i j hij ↦ ?_) (fun i j p hij hjp hip ↦ ?_)
      (fun hy1 ↦ ((hy_iff _ _).mp hy1).imp_right fun ⟨hi, hj⟩ ↦ Or.inr ⟨hi, hj⟩)
      (fun i j k _ _ ↦ ((hf_ex k).choose_spec.2 i j).trans
        (mul_le_mul_of_nonneg_right (min_r_le_flowCapP inst m i j k) (hy_nonneg i j)))
      (fun j k hj ↦ by rw [(hf_ex k).choose_spec.1.inflow_eq j hj, hsum_mul_x])
      (fun i k hi ↦ by rw [(hf_ex k).choose_spec.1.outflow_eq i hi, hsum_mul_x])
      (fun i j k ↦ (hf_ex k).choose_spec.1.nonneg i j)
      (fun i m' ↦ by dsimp only [x]; split_ifs <;> simp) (fun i ↦ by simp [x])
      (fun i m' ↦ by dsimp only [x]; split_ifs with h <;> simp [h])
      (by rwa [← makespan_eq_earliestStart inst hacyc dBar])
    · rcases hy_bin i j with hy0 | hy1
      · rcases hy_bin j i with h0 | h1 <;> linarith
      · have htr := hy_tr hij.ne hy1
        have hyji0 : y j i = 0 := by
          dsimp only [y]; split_ifs with h
          · exfalso; rcases h with htr2 | ⟨hj, hi⟩
            · exact hacyc.not_transGen_symm htr htr2
            · exact hij.ne (hi.trans hj.symm)
          · rfl
        linarith
    · rcases hy_bin i p with hyp0 | hyp1 <;> rcases hy_bin p j with hpj0 | hpj1
      · linarith [hy_nonneg i j]
      · linarith [hy_nonneg i j]
      · linarith [hy_nonneg i j]
      · have hij1 : y i j = 1 := hy_imp i j ((hy_tr hip hyp1).trans (hy_tr hjp.symm hpj1))
        linarith
  exact ⟨_, hbase, rfl, hy_iff, fun i m' ↦ by dsimp only [x]; split_ifs with h <;> simp [h]⟩

/-- Lift any feasible `(m, X)` to a `BendersMasterSolution` satisfying `cuts`. -/
theorem exists_masterSol_of_isSufficientSelection (inst : MRCPSPInstance)
    (m : ModeSelection inst) (hm : IsNonRenewableFeasible inst m)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hX : IsSufficientSelection inst m X)
    {cuts : List (BendersCut inst)} (hcuts : ∀ c ∈ cuts, IsCriticalPathCut inst c) :
    ∃ sol : BendersMasterSolution inst,
      IsBendersMasterFeasible inst cuts sol ∧ sol.eta = worstCaseMakespan inst m X := by
  have heta := makespan_le_worstCaseMakespan inst m hX.isAcyclic (dBar_mem_uncertaintySet inst m)
  obtain ⟨sol, hbase, heta_eq, hy_iff, hx_iff⟩ :=
    exists_masterSol_of_eta inst m hm hX (worstCaseMakespan inst m X) heta
  refine ⟨sol, ⟨hbase, fun c hc ↦ ?_⟩, heta_eq⟩; rw [heta_eq]
  refine bendersCut_valid (hcuts c hc) hm hX (fun p _ ↦ hbase.y_binary p.1 p.2)
    hbase.x_binary hx_iff (fun p hp hpy ↦ ?_)
  have hc_cut := hcuts c hc
  rw [isCriticalPathCut_def] at hc_cut
  obtain ⟨-, -, X_star, hX_star, P, -, -, -, hpi, -⟩ := hc_cut
  have hne : p.1 ≠ p.2 := ((isAcyclic_transClosureDigraph_iff _).mpr hX_star).isLoopless.ne_of_adj
    (adj_of_mem_pathArcFinset P (hpi ▸ hp))
  exact ((hy_iff p.1 p.2).mp hpy).resolve_right fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)

/-- **Valid lower bound property**: `bendersMasterOpt inst cuts ≤ robustMRCPSPOpt inst`. -/
theorem bendersMasterOpt_le_robustMRCPSPOpt (inst : MRCPSPInstance)
    (hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X)
    {cuts : List (BendersCut inst)} (hcuts : ∀ c ∈ cuts, IsCriticalPathCut inst c) :
    bendersMasterOpt inst cuts ≤ robustMRCPSPOpt inst := by
  obtain ⟨m, X, hm, hX, hmk, -⟩ := exists_optimal_robustMRCPSP inst hfeas
  obtain ⟨sol, hsol, heta⟩ := exists_masterSol_of_isSufficientSelection inst m hm hX hcuts
  rw [← hmk, ← heta, bendersMasterOpt_def]
  exact csInf_le ⟨0, fun _ ⟨sol', hsol', h⟩ ↦
    h ▸ (hsol'.1.S_nonneg inst.sink).trans hsol'.1.eta_ge_S_sink⟩ ⟨sol, hsol, rfl⟩

/-- At iteration 1 (`cuts = []`), `bendersMasterOpt inst []` equals the nominal MRCPSP optimum. -/
theorem bendersMasterOpt_nil_eq_nominalOpt (inst : MRCPSPInstance) :
    bendersMasterOpt inst [] =
      sInf {t : ℝ | ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X ∧
        makespan inst X (fun i ↦ inst.dBar i (m i)) = t} := by
  let S_nom : Set ℝ := {t : ℝ | ∃ m X, IsNonRenewableFeasible inst m ∧
    IsSufficientSelection inst m X ∧ makespan inst X (fun i ↦ inst.dBar i (m i)) = t}
  by_cases hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X
  · have hM_ne : {t : ℝ | ∃ sol, IsBendersMasterFeasible inst [] sol ∧ sol.eta = t}.Nonempty := by
      obtain ⟨m, X, hm, hX⟩ := hfeas
      obtain ⟨sol, hsol, -⟩ := exists_masterSol_of_isSufficientSelection inst m hm hX (cuts := [])
        (fun _ h ↦ by simp at h)
      exact ⟨sol.eta, sol, hsol, rfl⟩
    have hS_ne : S_nom.Nonempty := by obtain ⟨m, X, hm, hX⟩ := hfeas; exact ⟨_, m, X, hm, hX, rfl⟩
    rw [bendersMasterOpt_def]; apply le_antisymm
    · refine le_csInf hS_ne ?_; rintro _ ⟨m, X, hm, hX, rfl⟩
      obtain ⟨sol, hbase, heta, -, -⟩ :=
        exists_masterSol_of_eta inst m hm hX (makespan inst X (fun i ↦ inst.dBar i (m i))) le_rfl
      rw [← heta]; exact csInf_le ⟨0, fun _ ⟨sol', hsol', h⟩ ↦
        h ▸ (hsol'.1.S_nonneg inst.sink).trans hsol'.1.eta_ge_S_sink⟩
        ⟨sol, ⟨hbase, fun _ h ↦ by simp at h⟩, rfl⟩
    · refine le_csInf hM_ne ?_; rintro _ ⟨sol, hsol, rfl⟩
      have h1 : sInf S_nom ≤ makespan inst (selectionOfMaster inst sol)
          (fun i ↦ inst.dBar i (modeOfMaster hsol.1 i)) := by
        refine csInf_le ⟨0, ?_⟩ ⟨modeOfMaster hsol.1, selectionOfMaster inst sol,
          isNonRenewableFeasible_modeOfMaster hsol.1,
          isSufficientSelection_of_isBendersMasterBase hsol.1, rfl⟩
        rintro _ ⟨_, X', _, _, rfl⟩; exact makespan_nonneg inst X' _
      exact h1.trans
        ((makespan_nominal_le_of_isBendersMasterBase hsol.1).trans hsol.1.eta_ge_S_sink)
  · have hM0 : {t : ℝ | ∃ sol, IsBendersMasterFeasible inst [] sol ∧ sol.eta = t} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨sol, hsol, -⟩
      exact hfeas ⟨modeOfMaster hsol.1, selectionOfMaster inst sol,
        isNonRenewableFeasible_modeOfMaster hsol.1,
        isSufficientSelection_of_isBendersMasterBase hsol.1⟩
    have hS0 : S_nom = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨m, X, hm, hX, -⟩; exact hfeas ⟨m, X, hm, hX⟩
    dsimp only [S_nom] at hS0; rw [bendersMasterOpt_def, hM0, hS0]

private lemma le_foldl_max_list {α : Type*} (l : List α) (g : α → ℝ) (a : ℝ) :
    a ≤ l.foldl (fun acc c ↦ max acc (g c)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => simp only [List.foldl_cons]; exact (le_max_left a (g x)).trans (ih _)

private lemma mem_le_foldl_max_list {α : Type*} (l : List α) (g : α → ℝ) (a : ℝ) :
    ∀ c ∈ l, g c ≤ l.foldl (fun acc c ↦ max acc (g c)) a := by
  induction l generalizing a with
  | nil => intro _ hc; simp at hc
  | cons x xs ih =>
    intro c hc; simp only [List.foldl_cons, List.mem_cons] at hc ⊢
    rcases hc with rfl | hxs
    · exact (le_max_right a (g c)).trans (le_foldl_max_list xs g _)
    · exact ih _ c hxs

private lemma foldl_max_list_le {α : Type*} (l : List α) (g : α → ℝ) {a B : ℝ}
    (ha : a ≤ B) (hl : ∀ c ∈ l, g c ≤ B) : l.foldl (fun acc c ↦ max acc (g c)) a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max_le ha (hl x List.mem_cons_self)) fun c hc ↦ hl c (List.mem_cons_of_mem x hc)

private lemma foldl_max_list_congr {α : Type*} (l : List α) {g₁ g₂ : α → ℝ}
    (hg : ∀ c, g₁ c = g₂ c) (a : ℝ) :
    l.foldl (fun acc c ↦ max acc (g₁ c)) a = l.foldl (fun acc c ↦ max acc (g₂ c)) a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, hg x]; exact ih _

private lemma y_eq_one_cases_of_isBendersMasterBase {inst : MRCPSPInstance}
    {sol : BendersMasterSolution inst} (hsol : IsBendersMasterBase inst sol)
    {i j : Fin (inst.numActivities + 2)} (hy : sol.y i j = 1) :
    Relation.TransGen (digraphOfMaster inst sol).Adj i j ∨
      (i = inst.source ∧ j = inst.source) ∨ (i = inst.sink ∧ j = inst.sink) := by
  have hE_tr : ∀ {u v : Fin (inst.numActivities + 2)},
      Relation.TransGen inst.E.Adj u v → sol.y u v = 1 := fun {u v} huv ↦ by
    induction huv with
    | single h => exact hsol.y_E u _ h
    | @tail w z h₁ h₂ ih =>
      have htr := hsol.y_trans u z w (inst.E_acyclic.ne_of_transGen (h₁.tail h₂))
        (inst.E_acyclic.isLoopless.ne_of_adj h₂).symm (inst.E_acyclic.ne_of_transGen h₁)
      rw [ih, hsol.y_E w z h₂] at htr; rcases hsol.y_binary u z with h0 | h1; · linarith
      · exact h1
  by_cases hij : i = j
  · subst hij; by_cases hisrc : i = inst.source; · exact Or.inr (Or.inl ⟨hisrc, hisrc⟩)
    · by_cases hisnk : i = inst.sink; · exact Or.inr (Or.inr ⟨hisnk, hisnk⟩)
      · exfalso; have hbm := hsol.bigM_nom i i (modeOfMaster hsol i)
        rw [hy, x_modeOfMaster_eq_one hsol i] at hbm
        linarith [inst.dBar_pos_nonDummy i hisrc hisnk (modeOfMaster hsol i)]
  · by_cases hisnk : i = inst.sink
    · exfalso; subst hisnk
      have hj_snk : sol.y j inst.sink = 1 := hE_tr (inst.reach_sink (Ne.symm hij))
      linarith [hsol.y_antisym j inst.sink (Fin.lt_last_iff_ne_last.mpr (Ne.symm hij))]
    · by_cases hjsrc : j = inst.source
      · exfalso; subst hjsrc; have hsrc_i : sol.y inst.source i = 1 := hE_tr (inst.source_reach hij)
        linarith [hsol.y_antisym inst.source i (Fin.pos_iff_ne_zero.mpr hij)]
      · exact Or.inl (.single ⟨hisnk, hjsrc, hij, hy⟩)

private noncomputable def masterMinLift {inst : MRCPSPInstance}
    {cuts : List (BendersCut inst)} {sol : BendersMasterSolution inst}
    (hsol : IsBendersMasterFeasible inst cuts sol) : BendersMasterSolution inst :=
  let hbase := hsol.1; let m := modeOfMaster hbase; let G := digraphOfMaster inst sol
  let S_dp := earliestStart inst G (isAcyclic_digraphOfMaster hbase) (fun v ↦ inst.dBar v (m v))
  ⟨cuts.foldl (fun acc c ↦ max acc (bendersCutRHS inst c sol)) (S_dp inst.sink),
    S_dp, sol.y, sol.f, sol.x⟩

private lemma masterMinLift_feasible {inst : MRCPSPInstance}
    {cuts : List (BendersCut inst)} {sol : BendersMasterSolution inst}
    (hsol : IsBendersMasterFeasible inst cuts sol) :
    IsBendersMasterFeasible inst cuts (masterMinLift hsol) := by
  let hbase := hsol.1
  have hbase_min : IsBendersMasterBase inst (masterMinLift hsol) :=
    isBendersMasterBase_of_earliestStart inst (modeOfMaster hbase)
      (isNonRenewableFeasible_modeOfMaster hbase) (le_digraphOfMaster hbase)
      (isAcyclic_digraphOfMaster hbase) hbase.y_binary hbase.y_E hbase.y_sink_sink hbase.y_antisym
      hbase.y_trans (y_eq_one_cases_of_isBendersMasterBase hbase) hbase.f_cap hbase.f_in
      hbase.f_out hbase.f_nonneg hbase.x_binary hbase.x_sum
      (fun i m' ↦ ⟨fun h1 ↦ by
        by_contra hne; linarith [x_eq_zero_of_ne_modeOfMaster hbase hne],
        fun h ↦ h ▸ x_modeOfMaster_eq_one hbase i⟩)
      (le_foldl_max_list cuts (fun c ↦ bendersCutRHS inst c sol) _)
  refine ⟨hbase_min, fun c hc ↦ ?_⟩
  have h_eq : bendersCutRHS inst c (masterMinLift hsol) = bendersCutRHS inst c sol := by
    simp only [bendersCutRHS_def, masterMinLift]
  rw [h_eq]
  exact mem_le_foldl_max_list cuts (fun c ↦ bendersCutRHS inst c sol) _ c hc

private lemma masterMinLift_eta_le {inst : MRCPSPInstance}
    {cuts : List (BendersCut inst)} {sol : BendersMasterSolution inst}
    (hsol : IsBendersMasterFeasible inst cuts sol) : (masterMinLift hsol).eta ≤ sol.eta := by
  let hbase := hsol.1; let m := modeOfMaster hbase
  have hS : IsScheduleFeasible inst (selectionOfMaster inst sol)
      (fun v ↦ inst.dBar v (m v)) sol.S := by
    refine ⟨hbase.S_source, fun p hp ↦ ?_, hbase.S_nonneg⟩
    rw [extNetwork_selectionOfMaster hbase] at hp
    have hbm := hbase.bigM_nom p.1 p.2 (m p.1)
    rw [hp.2.2.2, x_modeOfMaster_eq_one hbase p.1] at hbm; linarith
  have hS_dp_le : earliestStart inst (digraphOfMaster inst sol) (isAcyclic_digraphOfMaster hbase)
      (fun v ↦ inst.dBar v (m v)) inst.sink ≤ sol.S inst.sink := by
    have hdp := earliestStart_le_of_isScheduleFeasible
      ((extNetwork_selectionOfMaster hbase).symm ▸ isAcyclic_digraphOfMaster hbase) hS inst.sink
    simpa only [extNetwork_selectionOfMaster hbase] using hdp
  exact foldl_max_list_le cuts (fun c ↦ bendersCutRHS inst c sol)
    (hS_dp_le.trans hbase.eta_ge_S_sink) hsol.2

private lemma masterMinLift_eta_eq_of_xy_eq {inst : MRCPSPInstance}
    {cuts : List (BendersCut inst)} {sol₁ sol₂ : BendersMasterSolution inst}
    (h₁ : IsBendersMasterFeasible inst cuts sol₁) (h₂ : IsBendersMasterFeasible inst cuts sol₂)
    (hy : sol₁.y = sol₂.y) (hx : sol₁.x = sol₂.x) :
    (masterMinLift h₁).eta = (masterMinLift h₂).eta := by
  have hm_eq : modeOfMaster h₁.1 = modeOfMaster h₂.1 := by
    funext i; by_contra hne
    have h1 := x_modeOfMaster_eq_one h₁.1 i
    rw [hx] at h1; linarith [x_eq_zero_of_ne_modeOfMaster h₂.1 hne]
  have hX_eq : selectionOfMaster inst sol₁ = selectionOfMaster inst sol₂ := by
    simp only [selectionOfMaster_def, digraphOfMaster_def, hy]
  have hS_eq : earliestStart inst (digraphOfMaster inst sol₁) (isAcyclic_digraphOfMaster h₁.1)
      (fun v ↦ inst.dBar v (modeOfMaster h₁.1 v)) inst.sink =
      earliestStart inst (digraphOfMaster inst sol₂) (isAcyclic_digraphOfMaster h₂.1)
        (fun v ↦ inst.dBar v (modeOfMaster h₂.1 v)) inst.sink := by
    have hmk₁ := makespan_eq_earliestStart inst
      ((extNetwork_selectionOfMaster h₁.1).symm ▸ isAcyclic_digraphOfMaster h₁.1)
      (fun v ↦ inst.dBar v (modeOfMaster h₁.1 v))
    have hmk₂ := makespan_eq_earliestStart inst
      ((extNetwork_selectionOfMaster h₂.1).symm ▸ isAcyclic_digraphOfMaster h₂.1)
      (fun v ↦ inst.dBar v (modeOfMaster h₂.1 v))
    simp only [extNetwork_selectionOfMaster h₁.1] at hmk₁
    simp only [extNetwork_selectionOfMaster h₂.1] at hmk₂
    rw [← hmk₁, ← hmk₂, hX_eq, hm_eq]
  dsimp only [masterMinLift]; rw [hS_eq]
  exact foldl_max_list_congr cuts (fun c ↦ by simp only [bendersCutRHS_def, hy, hx]) _

/-- **Existence of an optimal master solution** whenever `inst` is feasible and every cut in
`cuts` satisfies `IsCriticalPathCut`. -/
theorem exists_optimal_bendersMaster (inst : MRCPSPInstance)
    (hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X)
    {cuts : List (BendersCut inst)} (hcuts : ∀ c ∈ cuts, IsCriticalPathCut inst c) :
    ∃ sol : BendersMasterSolution inst,
      IsBendersMasterOptimal inst cuts sol ∧ sol.eta = bendersMasterOpt inst cuts := by
  classical
  let FP := (Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → Bool) ×
    (∀ i, Fin (inst.numModes i) → Bool)
  let fpOf : BendersMasterSolution inst → FP := fun sol ↦
    (fun i j ↦ decide (sol.y i j = 1), fun i m' ↦ decide (sol.x i m' = 1))
  let F : Finset FP := Finset.univ.filter fun fp ↦
    ∃ sol, IsBendersMasterFeasible inst cuts sol ∧ fpOf sol = fp
  have hF_ne : F.Nonempty := by
    obtain ⟨m, X, hm, hX⟩ := hfeas
    obtain ⟨sol, hsol, -⟩ := exists_masterSol_of_isSufficientSelection inst m hm hX hcuts
    exact ⟨fpOf sol, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sol, hsol, rfl⟩⟩
  have hpick : ∀ fp ∈ F,
      ∃ sol : BendersMasterSolution inst, IsBendersMasterFeasible inst cuts sol ∧ fpOf sol = fp :=
    fun _ hfp ↦ (Finset.mem_filter.mp hfp).2
  let val : FP → ℝ := fun fp ↦
    if hfp : fp ∈ F then (masterMinLift (hpick fp hfp).choose_spec.1).eta else 0
  obtain ⟨fp₀, hfp₀, hfp₀_min⟩ := Finset.exists_min_image F val hF_ne
  let sol₀ := masterMinLift (hpick fp₀ hfp₀).choose_spec.1
  have hsol₀_eta : sol₀.eta = val fp₀ := by dsimp only [val]; split_ifs; · rfl
  have hopt : IsBendersMasterOptimal inst cuts sol₀ := by
    refine ⟨masterMinLift_feasible (hpick fp₀ hfp₀).choose_spec.1, fun sol' hsol' ↦ ?_⟩
    let fp' := fpOf sol'
    have hfp' : fp' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, sol', hsol', rfl⟩
    let w' := (hpick fp' hfp').choose; have hw'_spec := (hpick fp' hfp').choose_spec
    have hy_eq : w'.y = sol'.y := funext fun i ↦ funext fun j ↦ by
      have hdec : decide (w'.y i j = 1) = decide (sol'.y i j = 1) :=
        congrFun (congrFun (Prod.ext_iff.mp hw'_spec.2).1 i) j
      have hb1 := hw'_spec.1.1.y_binary i j; change w'.y i j = 0 ∨ w'.y i j = 1 at hb1
      rcases hb1 with h0 | h1 <;> rcases hsol'.1.y_binary i j with h0' | h1'
      · rw [h0, h0']
      · rw [h0, h1'] at hdec; simp at hdec
      · rw [h1, h0'] at hdec; simp at hdec
      · rw [h1, h1']
    have hx_eq : w'.x = sol'.x := funext fun i ↦ funext fun m' ↦ by
      have hdec : decide (w'.x i m' = 1) = decide (sol'.x i m' = 1) :=
        congrFun (congrFun (Prod.ext_iff.mp hw'_spec.2).2 i) m'
      have hb1 := hw'_spec.1.1.x_binary i m'; change w'.x i m' = 0 ∨ w'.x i m' = 1 at hb1
      rcases hb1 with h0 | h1 <;> rcases hsol'.1.x_binary i m' with h0' | h1'
      · rw [h0, h0']
      · rw [h0, h1'] at hdec; simp at hdec
      · rw [h1, h0'] at hdec; simp at hdec
      · rw [h1, h1']
    have heta_eq := masterMinLift_eta_eq_of_xy_eq hw'_spec.1 hsol' hy_eq hx_eq
    have hval'_eq : val fp' = (masterMinLift hw'_spec.1).eta := by
      dsimp only [val]; split_ifs; · rfl
    rw [hsol₀_eta]
    exact (hfp₀_min fp' hfp').trans (hval'_eq ▸ heta_eq ▸ masterMinLift_eta_le hsol')
  exact ⟨sol₀, hopt, hopt.eta_eq⟩

end OptimalityCuts

section Algorithm

/-- State of the Benders' decomposition loop: lower bound `lb`, upper bound `ub`, iteration
`iter`, and `cuts`. -/
structure BendersState (inst : MRCPSPInstance) where
  /-- Current best lower bound `LB ∈ [-∞, +∞]`. -/
  lb : EReal
  /-- Current best upper bound `UB ∈ [-∞, +∞]`. -/
  ub : EReal
  /-- 1-based iteration counter `t`. -/
  iter : ℕ
  /-- Optimality cuts accumulated from previous iterations. -/
  cuts : List (BendersCut inst)

/-- Initial state `LB = -∞`, `UB = +∞`, `t = 1`, `cuts = []` of the Benders' decomposition
loop. -/
noncomputable def bendersInit (inst : MRCPSPInstance) : BendersState inst := ⟨⊥, ⊤, 1, []⟩

lemma bendersInit_def (inst : MRCPSPInstance) : bendersInit inst = ⟨⊥, ⊤, 1, []⟩ := by rfl

/-- One iteration of the Benders' decomposition loop when `st.lb < st.ub`: solve master and
subproblem, update `lb` and `ub`, prepend the new optimality cut, and increment `iter`. -/
def IsBendersStep (inst : MRCPSPInstance) (st st' : BendersState inst) : Prop :=
  st.lb < st.ub ∧
  ∃ (masterSol : BendersMasterSolution inst)
    (hmaster : IsBendersMasterOptimal inst st.cuts masterSol)
    (subSol : BendersSubproblemSolution inst)
    (_ : IsBendersSubproblemOptimal inst (modeOfMaster hmaster.1.1)
      (selectionOfMaster inst masterSol) subSol)
    (P : DirectedPath (transClosureDigraph (digraphOfMaster inst masterSol))
      inst.source inst.sink),
      subproblemPathArcs inst (transClosureDigraph (digraphOfMaster inst masterSol)) subSol =
        pathArcFinset P ∧
      let lb' := max st.lb (masterSol.eta : EReal)
      let V_star := bendersSubproblemObj inst (modeOfMaster hmaster.1.1)
        (transClosureDigraph (digraphOfMaster inst masterSol)) subSol
      let cut : BendersCut inst := ⟨V_star, lb'.toReal, modeOfMaster hmaster.1.1, pathArcFinset P⟩
      st' = ⟨lb', min st.ub (V_star : EReal), st.iter + 1, cut :: st.cuts⟩

/-- A full execution trace of the Benders' decomposition loop starting from `bendersInit inst`. -/
def IsBendersTrace (inst : MRCPSPInstance) (st : ℕ → BendersState inst) : Prop :=
  st 0 = bendersInit inst ∧
  ∀ t : ℕ, ((st t).ub ≤ (st t).lb ∧ st (t + 1) = st t) ∨ IsBendersStep inst (st t) (st (t + 1))

lemma isBendersTrace_def (inst : MRCPSPInstance) (st : ℕ → BendersState inst) :
    IsBendersTrace inst st = (st 0 = bendersInit inst ∧
      ∀ t : ℕ, ((st t).ub ≤ (st t).lb ∧ st (t + 1) = st t) ∨
        IsBendersStep inst (st t) (st (t + 1))) := by rfl

private lemma isBendersStep_preserves {inst : MRCPSPInstance}
    {st st' : BendersState inst} (hstep : IsBendersStep inst st st')
    (hlb : st.lb ≤ (robustMRCPSPOpt inst : EReal))
    (hub : (robustMRCPSPOpt inst : EReal) ≤ st.ub)
    (hcuts : ∀ c ∈ st.cuts, IsCriticalPathCut inst c) :
    st'.lb ≤ (robustMRCPSPOpt inst : EReal) ∧ (robustMRCPSPOpt inst : EReal) ≤ st'.ub ∧
    (∀ c ∈ st'.cuts, IsCriticalPathCut inst c) ∧ st.lb ≤ st'.lb ∧ st'.ub ≤ st.ub := by
  obtain ⟨_, masterSol, hmaster, subSol, hsub, P, hsub_eq, hst'⟩ := hstep
  subst hst'
  let hbase := hmaster.1.1; let m_star := modeOfMaster hbase
  let X_star := selectionOfMaster inst masterSol
  let hm_star := isNonRenewableFeasible_modeOfMaster hbase
  let hX_star := isSufficientSelection_of_isBendersMasterBase hbase
  have heta_le : masterSol.eta ≤ robustMRCPSPOpt inst := by
    rw [hmaster.eta_eq]
    exact bendersMasterOpt_le_robustMRCPSPOpt inst ⟨m_star, X_star, hm_star, hX_star⟩ hcuts
  let lb' := max st.lb (masterSol.eta : EReal)
  have hlb'_le : lb' ≤ (robustMRCPSPOpt inst : EReal) :=
    max_le hlb (EReal.coe_le_coe_iff.mpr heta_le)
  have hlb'_real_le : lb'.toReal ≤ robustMRCPSPOpt inst := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top _) hlb'_le)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot masterSol.eta) (le_max_right _ _))]
    exact hlb'_le
  have hT_eq : transClosureDigraph (extNetwork inst X_star) =
      transClosureDigraph (digraphOfMaster inst masterSol) := by
    dsimp only [X_star]; rw [extNetwork_selectionOfMaster hbase]
  let V_star := bendersSubproblemObj inst m_star
    (transClosureDigraph (digraphOfMaster inst masterSol)) subSol
  have hV_eq_wc : V_star = worstCaseMakespan inst m_star X_star := by
    rw [← bendersSubproblemOpt_eq_worstCaseMakespan inst m_star hX_star.isAcyclic,
      bendersSubproblemOpt_def]
    change bendersSubproblemObj inst m_star
      (transClosureDigraph (digraphOfMaster inst masterSol)) subSol = _
    rw [← hT_eq]
    obtain ⟨hsub_feas, hsub_opt⟩ := (isBendersSubproblemOptimal_def _ _ _ _).mp hsub
    exact le_antisymm
      (le_csSup (isGreatest_bendersSubproblemObj inst m_star hX_star.isAcyclic).bddAbove
        ⟨subSol, hsub_feas, rfl⟩)
      (csSup_le ⟨_, subSol, hsub_feas, rfl⟩ fun _ ⟨s', hs', h⟩ ↦ h ▸ hsub_opt s' hs')
  have hrob_le_V : robustMRCPSPOpt inst ≤ V_star := by
    rw [hV_eq_wc, robustMRCPSPOpt_def]
    refine csInf_le ⟨0, ?_⟩ ⟨m_star, X_star, hm_star, hX_star, rfl⟩
    rintro _ ⟨m', X', _, hX', rfl⟩; exact worstCaseMakespan_nonneg inst m' hX'.isAcyclic
  have hcut_new : IsCriticalPathCut inst ⟨V_star, lb'.toReal, m_star, pathArcFinset P⟩ := by
    have hcut_raw := isCriticalPathCut_of_subproblemOptimal hm_star hX_star hlb'_real_le hsub
    dsimp only [V_star]; rw [← hsub_eq, ← hT_eq]; exact hcut_raw
  refine ⟨hlb'_le, le_min hub (EReal.coe_le_coe_iff.mpr hrob_le_V), fun c hc ↦ ?_,
    le_max_left _ _, min_le_left _ _⟩
  rw [List.mem_cons] at hc; rcases hc with rfl | hmem; · exact hcut_new
  · exact hcuts c hmem

/-- **Loop invariant of Benders' decomposition**: `(st t).lb ≤ robustMRCPSPOpt inst ≤ (st t).ub`,
every accumulated cut satisfies `IsCriticalPathCut`, `lb` is monotone, and `ub` is antitone. -/
theorem bendersTrace_invariant {inst : MRCPSPInstance} {st : ℕ → BendersState inst}
    (htrace : IsBendersTrace inst st) :
    (∀ t, (st t).lb ≤ (robustMRCPSPOpt inst : EReal) ∧
      (robustMRCPSPOpt inst : EReal) ≤ (st t).ub ∧
      ∀ c ∈ (st t).cuts, IsCriticalPathCut inst c) ∧
    Monotone (fun t ↦ (st t).lb) ∧ Antitone (fun t ↦ (st t).ub) := by
  have hinv : ∀ t, (st t).lb ≤ (robustMRCPSPOpt inst : EReal) ∧
      (robustMRCPSPOpt inst : EReal) ≤ (st t).ub ∧
      ∀ c ∈ (st t).cuts, IsCriticalPathCut inst c := fun t ↦ by
    induction t with
    | zero => rw [htrace.1, bendersInit_def]; exact ⟨bot_le, le_top, fun _ h ↦ by simp at h⟩
    | succ t ih =>
      rcases htrace.2 t with ⟨-, heq⟩ | hstep; · rw [heq]; exact ih
      · obtain ⟨h1, h2, h3, -, -⟩ := isBendersStep_preserves hstep ih.1 ih.2.1 ih.2.2
        exact ⟨h1, h2, h3⟩
  have hstep_mono : ∀ t, (st t).lb ≤ (st (t + 1)).lb ∧ (st (t + 1)).ub ≤ (st t).ub := fun t ↦ by
    rcases htrace.2 t with ⟨-, heq⟩ | hstep; · rw [heq]; exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨-, -, -, h1, h2⟩ := isBendersStep_preserves hstep (hinv t).1 (hinv t).2.1 (hinv t).2.2
      exact ⟨h1, h2⟩
  refine ⟨hinv, monotone_nat_of_le_succ fun t ↦ (hstep_mono t).1,
    antitone_nat_of_succ_le fun t ↦ (hstep_mono t).2⟩

/-- **Correctness upon termination**: whenever `ub ≤ lb` holds, both bounds equal
`robustMRCPSPOpt inst`. -/
theorem bendersTrace_eq_of_terminated {inst : MRCPSPInstance} {st : ℕ → BendersState inst}
    (htrace : IsBendersTrace inst st) {t : ℕ} (hterm : (st t).ub ≤ (st t).lb) :
    (st t).lb = (robustMRCPSPOpt inst : EReal) ∧
    (st t).ub = (robustMRCPSPOpt inst : EReal) ∧
    (st t).ub.toReal = robustMRCPSPOpt inst := by
  obtain ⟨hinv, -, -⟩ := bendersTrace_invariant htrace; obtain ⟨hlb, hub, -⟩ := hinv t
  have hlb_eq : (st t).lb = (robustMRCPSPOpt inst : EReal) := le_antisymm hlb (hub.trans hterm)
  have hub_eq : (st t).ub = (robustMRCPSPOpt inst : EReal) := le_antisymm (hterm.trans hlb) hub
  exact ⟨hlb_eq, hub_eq, by rw [hub_eq, EReal.toReal_coe]⟩

private noncomputable def stepChosenMaster {inst : MRCPSPInstance} {st st' : BendersState inst}
    (hstep : IsBendersStep inst st st') : BendersMasterSolution inst := hstep.2.choose

private lemma stepChosenMaster_spec {inst : MRCPSPInstance} {st st' : BendersState inst}
    (hstep : IsBendersStep inst st st') :
    IsBendersMasterOptimal inst st.cuts (stepChosenMaster hstep) ∧
    ∃ (subSol : BendersSubproblemSolution inst)
      (_ : IsBendersSubproblemOptimal inst (modeOfMaster hstep.2.choose_spec.choose.1.1)
        (selectionOfMaster inst (stepChosenMaster hstep)) subSol)
      (P : DirectedPath (transClosureDigraph (digraphOfMaster inst (stepChosenMaster hstep)))
        inst.source inst.sink),
        subproblemPathArcs inst
          (transClosureDigraph (digraphOfMaster inst (stepChosenMaster hstep))) subSol =
          pathArcFinset P ∧
        let lb' := max st.lb ((stepChosenMaster hstep).eta : EReal)
        let V_star := bendersSubproblemObj inst (modeOfMaster hstep.2.choose_spec.choose.1.1)
          (transClosureDigraph (digraphOfMaster inst (stepChosenMaster hstep))) subSol
        let cut : BendersCut inst :=
          ⟨V_star, lb'.toReal, modeOfMaster hstep.2.choose_spec.choose.1.1, pathArcFinset P⟩
        st' = ⟨lb', min st.ub (V_star : EReal), st.iter + 1, cut :: st.cuts⟩ :=
  ⟨hstep.2.choose_spec.choose, hstep.2.choose_spec.choose_spec⟩

/-- **Finite termination and exactness of Benders' decomposition**: any valid execution trace
terminates within at most `Fintype.card (ModeSelection inst × (V → V → Bool)) + 1` iterations. -/
theorem bendersTrace_terminates {inst : MRCPSPInstance} {st : ℕ → BendersState inst}
    (htrace : IsBendersTrace inst st) :
    ∃ T ≤ Fintype.card (ModeSelection inst ×
        (Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → Bool)) + 1,
      1 ≤ T ∧ (st T).ub ≤ (st T).lb ∧
      (st T).lb = (robustMRCPSPOpt inst : EReal) ∧
      (st T).ub = (robustMRCPSPOpt inst : EReal) ∧
      (st T).ub.toReal = robustMRCPSPOpt inst := by
  classical
  let Pat :=
    ModeSelection inst × (Fin (inst.numActivities + 2) → Fin (inst.numActivities + 2) → Bool)
  let N_max := Fintype.card Pat
  by_cases hT : ∃ T ≤ N_max + 1, (st T).ub ≤ (st T).lb
  · obtain ⟨T, hT_le, hterm⟩ := hT
    have hT_pos : 1 ≤ T := by
      rcases Nat.eq_zero_or_pos T with rfl | hpos
      · exfalso; rw [htrace.1, bendersInit_def] at hterm
        exact not_le_of_gt (bot_lt_top : (⊥ : EReal) < ⊤) hterm
      · exact hpos
    obtain ⟨h1, h2, h3⟩ := bendersTrace_eq_of_terminated htrace hterm
    exact ⟨T, hT_le, hT_pos, hterm, h1, h2, h3⟩
  · exfalso; push Not at hT
    have hsteps : ∀ t ≤ N_max, IsBendersStep inst (st t) (st (t + 1)) := fun t ht ↦ by
      have hlt : (st t).lb < (st t).ub := hT t (by omega)
      rcases htrace.2 t with ⟨hle, -⟩ | hstep; · exact (not_lt_of_ge hle hlt).elim
      · exact hstep
    let pat : ℕ → Pat := fun t ↦ if ht : t ≤ N_max then
        let hstep := hsteps t ht
        (modeOfMaster (stepChosenMaster_spec hstep).1.1.1,
          fun i j ↦ decide ((stepChosenMaster hstep).y i j = 1))
      else (fun i ↦ ⟨0, inst.numModes_pos i⟩, fun _ _ ↦ false)
    have hcard : (Finset.univ : Finset Pat).card < (Finset.range (N_max + 1)).card := by
      rw [Finset.card_univ, Finset.card_range]; exact Nat.lt_succ_self N_max
    obtain ⟨t₁, ht₁, t₂, ht₂, hne, hpat⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (f := pat) hcard (fun _ _ ↦ Finset.mem_univ _)
    wlog hlt12 : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ ht₂ t₁ ht₁ hne.symm hpat.symm (lt_of_le_of_ne (not_lt.mp hlt12) hne.symm)
    have ht₁_le : t₁ ≤ N_max := Nat.le_of_lt_succ (Finset.mem_range.mp ht₁)
    have ht₂_le : t₂ ≤ N_max := Nat.le_of_lt_succ (Finset.mem_range.mp ht₂)
    let hstep₁ := hsteps t₁ ht₁_le; let hstep₂ := hsteps t₂ ht₂_le
    let ms₁ := stepChosenMaster hstep₁; let hm₁ := (stepChosenMaster_spec hstep₁).1
    obtain ⟨sub₁, -, P₁, -, hst₁⟩ := (stepChosenMaster_spec hstep₁).2
    let ms₂ := stepChosenMaster hstep₂; let hm₂ := (stepChosenMaster_spec hstep₂).1
    obtain ⟨sub₂, -, P₂, -, hst₂⟩ := (stepChosenMaster_spec hstep₂).2
    have hpat_eq : modeOfMaster hm₁.1.1 = modeOfMaster hm₂.1.1 ∧
        ∀ i j, decide (ms₁.y i j = 1) = decide (ms₂.y i j = 1) := by
      dsimp only [pat] at hpat; split_ifs at hpat
      exact ⟨(Prod.ext_iff.mp hpat).1, fun i j ↦ congrFun (congrFun (Prod.ext_iff.mp hpat).2 i) j⟩
    let lb₁' := max (st t₁).lb (ms₁.eta : EReal)
    let V₁ := bendersSubproblemObj inst (modeOfMaster hm₁.1.1)
      (transClosureDigraph (digraphOfMaster inst ms₁)) sub₁
    let cut₁ : BendersCut inst := ⟨V₁, lb₁'.toReal, modeOfMaster hm₁.1.1, pathArcFinset P₁⟩
    have hcut₁_mem : cut₁ ∈ (st (t₁ + 1)).cuts := by rw [hst₁]; exact List.mem_cons_self
    have hcuts_sub : ∀ a b : ℕ, a ≤ b → ∀ c ∈ (st a).cuts, c ∈ (st b).cuts := by
      intro a b hab; induction hab with
      | refl => exact fun _ hc ↦ hc
      | @step k _ ih =>
        intro c hc; have hc' := ih c hc
        rcases htrace.2 k with ⟨-, heq⟩ | ⟨-, ms, hm, sb, hs, Q, -, hst⟩
        · rwa [heq]
        · rw [hst]; exact List.mem_cons_of_mem _ hc'
    have hagree : ∀ p ∈ cut₁.piArcs,
        ms₂.y p.1 p.2 = 1 ∧ ms₂.x p.1 (cut₁.mStar p.1) = 1 ∧
          ms₂.x p.2 (cut₁.mStar p.2) = 1 := fun p hp ↦ by
      have hy₁ : ms₁.y p.1 p.2 = 1 :=
        transGen_digraphOfMaster_imp_y_eq_one hm₁.1.1 (adj_of_mem_pathArcFinset P₁ hp)
      have hy₂ : ms₂.y p.1 p.2 = 1 := by
        have hdec := hpat_eq.2 p.1 p.2
        have hb2 := hm₂.1.1.y_binary p.1 p.2; change ms₂.y p.1 p.2 = 0 ∨ ms₂.y p.1 p.2 = 1 at hb2
        rcases hb2 with h0 | h1
        · rw [hy₁, h0] at hdec; simp at hdec
        · exact h1
      have hx₁ : ms₂.x p.1 (cut₁.mStar p.1) = 1 := by
        change ms₂.x p.1 (modeOfMaster hm₁.1.1 p.1) = 1
        rw [hpat_eq.1]; exact x_modeOfMaster_eq_one hm₂.1.1 p.1
      have hx₂ : ms₂.x p.2 (cut₁.mStar p.2) = 1 := by
        change ms₂.x p.2 (modeOfMaster hm₁.1.1 p.2) = 1
        rw [hpat_eq.1]; exact x_modeOfMaster_eq_one hm₂.1.1 p.2
      exact ⟨hy₂, hx₁, hx₂⟩
    have hV₁_le_eta₂ : V₁ ≤ ms₂.eta := by
      have hle := hm₂.1.2 cut₁ (hcuts_sub (t₁ + 1) t₂ hlt12 cut₁ hcut₁_mem)
      linarith [bendersCutRHS_eq_of_agree hagree]
    obtain ⟨-, -, hub_anti⟩ := bendersTrace_invariant htrace
    have hub_t₁_succ : (st (t₁ + 1)).ub ≤ (V₁ : EReal) := by rw [hst₁]; exact min_le_right _ _
    have hlb_t₂_succ : (ms₂.eta : EReal) ≤ (st (t₂ + 1)).lb := by rw [hst₂]; exact le_max_right _ _
    have hterm : (st (t₂ + 1)).ub ≤ (st (t₂ + 1)).lb :=
      (hub_anti (by omega : t₁ + 1 ≤ t₂ + 1)).trans
        (hub_t₁_succ.trans ((EReal.coe_le_coe_iff.mpr hV₁_le_eta₂).trans hlb_t₂_succ))
    exact absurd hterm (not_le_of_gt (hT (t₂ + 1) (by omega)))

private lemma exists_bendersStep {inst : MRCPSPInstance}
    (hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X)
    (st : BendersState inst) (hlt : st.lb < st.ub)
    (hcuts : ∀ c ∈ st.cuts, IsCriticalPathCut inst c) : ∃ st', IsBendersStep inst st st' := by
  obtain ⟨ms, hms, -⟩ := exists_optimal_bendersMaster inst hfeas hcuts
  obtain ⟨sub, hsub, -⟩ := exists_optimal_bendersSubproblem inst (modeOfMaster hms.1.1)
    (isSufficientSelection_of_isBendersMasterBase hms.1.1).isAcyclic
  have hT_eq : transClosureDigraph (extNetwork inst (selectionOfMaster inst ms)) =
      transClosureDigraph (digraphOfMaster inst ms) := by rw [extNetwork_selectionOfMaster hms.1.1]
  have hEG : inst.E ≤ transClosureDigraph (digraphOfMaster inst ms) :=
    (le_digraphOfMaster hms.1.1).trans (le_transClosureDigraph _)
  have hT_acyc : (transClosureDigraph (digraphOfMaster inst ms)).IsAcyclic :=
    (isAcyclic_transClosureDigraph_iff _).mpr (isAcyclic_digraphOfMaster hms.1.1)
  have hsub_feas := ((isBendersSubproblemOptimal_def _ _ _ _).mp hsub).1
  obtain ⟨P, -, hsub_eq, -⟩ := exists_directedPath_of_isBendersSubproblemFeasible inst
    (modeOfMaster hms.1.1) hEG hT_acyc (hT_eq ▸ hsub_feas)
  exact ⟨_, hlt, ms, hms, sub, hsub, P, hsub_eq, rfl⟩

/-- **Existence of an execution trace of Benders' decomposition** for every feasible instance
`inst`. -/
theorem exists_bendersTrace (inst : MRCPSPInstance)
    (hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X) :
    ∃ st : ℕ → BendersState inst, IsBendersTrace inst st := by
  classical
  let stepFn : BendersState inst → BendersState inst := fun st ↦
    if h : st.lb < st.ub ∧ ∀ c ∈ st.cuts, IsCriticalPathCut inst c then
      (exists_bendersStep hfeas st h.1 h.2).choose
    else st
  let st : ℕ → BendersState inst := Nat.rec (bendersInit inst) (fun _ prev ↦ stepFn prev)
  have hinv : ∀ t, (st t).lb ≤ (robustMRCPSPOpt inst : EReal) ∧
      (robustMRCPSPOpt inst : EReal) ≤ (st t).ub ∧
      ∀ c ∈ (st t).cuts, IsCriticalPathCut inst c := fun t ↦ by
    induction t with
    | zero =>
      change (bendersInit inst).lb ≤ _ ∧ _ ≤ (bendersInit inst).ub ∧
        ∀ c ∈ (bendersInit inst).cuts, IsCriticalPathCut inst c
      exact ⟨bot_le, le_top, fun _ h ↦ by cases h⟩
    | succ t ih =>
      have hsucc : st (t + 1) = stepFn (st t) := rfl
      by_cases hlt : (st t).lb < (st t).ub
      · have hstep : IsBendersStep inst (st t) (st (t + 1)) := by
          rw [hsucc]; dsimp only [stepFn]; split_ifs with h
          · exact (exists_bendersStep hfeas (st t) h.1 h.2).choose_spec
          · exact (h ⟨hlt, ih.2.2⟩).elim
        obtain ⟨h1, h2, h3, -, -⟩ := isBendersStep_preserves hstep ih.1 ih.2.1 ih.2.2
        exact ⟨h1, h2, h3⟩
      · have heq : stepFn (st t) = st t := by
          dsimp only [stepFn]; split_ifs with h; · exact (hlt h.1).elim
          · rfl
        rw [hsucc, heq]; exact ih
  refine ⟨st, rfl, fun t ↦ ?_⟩
  by_cases hlt : (st t).lb < (st t).ub
  · right; change IsBendersStep inst (st t) (stepFn (st t))
    dsimp only [stepFn]; split_ifs with h
    · exact (exists_bendersStep hfeas (st t) h.1 h.2).choose_spec
    · exact (h ⟨hlt, (hinv t).2.2⟩).elim
  · refine Or.inl ⟨not_lt.mp hlt, ?_⟩
    change stepFn (st t) = st t; dsimp only [stepFn]
    split_ifs with h; · exact (hlt h.1).elim
    · rfl

/-- Value returned by Benders' decomposition upon termination on a feasible instance `inst`. -/
noncomputable def bendersSolve (inst : MRCPSPInstance)
    (hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X) : ℝ := by
  classical
  let st := (exists_bendersTrace inst hfeas).choose
  let hterm : ∃ T, (st T).ub ≤ (st T).lb :=
    let ⟨T, _, _, ht, _⟩ := bendersTrace_terminates (exists_bendersTrace inst hfeas).choose_spec
    ⟨T, ht⟩
  exact (st (Nat.find hterm)).ub.toReal

/-- **Exactness of Benders' decomposition**: the terminated solver returns `robustMRCPSPOpt inst`.
-/
theorem bendersSolve_eq_robustMRCPSPOpt (inst : MRCPSPInstance)
    (hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X) :
    bendersSolve inst hfeas = robustMRCPSPOpt inst := by
  classical
  let st := (exists_bendersTrace inst hfeas).choose
  have htrace := (exists_bendersTrace inst hfeas).choose_spec
  let hterm : ∃ T, (st T).ub ≤ (st T).lb :=
    let ⟨T, _, _, ht, _⟩ := bendersTrace_terminates htrace; ⟨T, ht⟩
  exact (bendersTrace_eq_of_terminated htrace (Nat.find_spec hterm)).2.2

end Algorithm

end Papers.arxiv_2203_06983
