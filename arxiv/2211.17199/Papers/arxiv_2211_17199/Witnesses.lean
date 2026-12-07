module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus,
   S. S. Ravi, Daniel J. Rosenkrantz, "Resource Sharing Through Multi-Round Matchings",
   arXiv:2211.17199v1, https://arxiv.org/abs/2211.17199v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_17199.Defs
public import «Papers».arxiv_2211_17199.MaxTotalBenefit
public import «Papers».arxiv_2211_17199.Rawlsian
public import «Papers».arxiv_2211_17199.HungarianBridge
public import «Papers».arxiv_2211_17199.MRMPolyTime
public import «Papers».arxiv_2211_17199.CubicVertexCover
public import «Papers».arxiv_2211_17199.MaxSAMRMNP
public import «Papers».arxiv_2211_17199.ILP
public import «Papers».arxiv_2211_17199.AdviceNP

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Provides concrete, unconditional, non-degenerate (`n ≥ 2`, `m ≥ 2`, `k ≥ 2`, `|V| = 4` cubic `K₄`,
non-empty restriction labels and budgets) witnesses confirming joint satisfiability of every main
structure, predicate, and language defined across `Papers.«arxiv-2211.17199»`.

## Main results

- `witness_mrm_joint`: non-degenerate `2 × 2`, `2`-round `MRMInstance` with `req = (2, 1)` jointly
  inhabiting `KRoundMatching`, `IsBounded`, `IsSatisfyingAll`, `IsValidBenefit` (utilitarian and
  Rawlsian), `IsOptimalMaxTB`, and `IsIntegerScaled`.
- `witness_ag_ilp_joint`: non-degenerate `2 × 2`, `2`-round `AGInstance` with non-empty restriction
  labels jointly inhabiting `IsValidAdvice`, `IsAGMRMSolvable`, `HasAGMaxSASolution`, and
  `ILPFeasible`.
- `witness_languages_joint`: concrete non-degenerate membership witnesses for `MRMLang`,
  `MVCCubic` (`K₄`, `k = 3`), `MaxSAMRM3Lang`, `AGMRMOneGtOneLang`, and `AGMaxSAMRMLang`.
-/

public section

namespace Papers.arxiv_2211_17199

open Finset Cslib.Complexity

/-- Concrete non-degenerate `2`-agent, `2`-resource, `2`-round `MRMInstance` with
`ρ₀ = 2`, `ρ₁ = 1`, `K₀ = {0, 1}`, `K₁ = {0, 1}`, and compatibility edges `(0, 0)`, `(0, 1)`,
`(1, 1)`. -/
def witnessMRM : MRMInstance where
  n := 2
  m := 2
  k := 2
  compat := fun e => decide (e.1.val = 0 ∨ e.2.val = 1)
  permRounds := fun _ => univ
  req := fun i => if i.val = 0 then 2 else 1
  req_le_card := fun i => by fin_cases i <;> decide

/-- Concrete non-degenerate `2`-agent, `2`-resource, `2`-round `AGInstance` where agent `0` has
two restriction labels with non-integer real costs `(3 / 2, 5 / 2)` and budget `3 / 2`,
edge `(0, 0)` carries label `0`, and edges `(0, 1)` and `(1, 1)` are unlabeled. -/
noncomputable def witnessAG : AGInstance where
  n := 2
  m := 2
  k := 2
  permRounds := fun _ => univ
  req := fun i => if i.val = 0 then 2 else 1
  req_le_card := fun i => by fin_cases i <;> decide
  numLabels := fun i => if i.val = 0 then 2 else 0
  cost := fun i t => if i.val = 0 then (if t.val = 0 then 3 / 2 else 5 / 2) else 1
  cost_pos := fun i t => by
    by_cases hi : i.val = 0 <;> by_cases ht : t.val = 0 <;> simp [hi, ht]
  budget := fun i => if i.val = 0 then 3 / 2 else 0
  edgeInGR := fun e => decide (e.1.val = 0 ∨ e.2.val = 1)
  edgeLabels := fun i j =>
    if h : i.val = 0 ∧ j.val = 0 then
      {⟨0, by simp [h.1]⟩}
    else ∅

/-- Joint non-degenerate witness for `MRMInstance`, `KRoundMatching`, `IsValidBenefit`
(utilitarian & Rawlsian), `IsOptimalMaxTB`, and `IsIntegerScaled`. -/
theorem witness_mrm_joint :
    2 ≤ witnessMRM.n ∧ 2 ≤ witnessMRM.m ∧ 2 ≤ witnessMRM.k ∧
    (∀ i : Fin witnessMRM.n, IsValidBenefit (witnessMRM.req i) (utilitarianBenefit witnessMRM i)) ∧
    (∀ i : Fin witnessMRM.n, IsValidBenefit (witnessMRM.req i) (rawlsianBenefit witnessMRM i)) ∧
    IsIntegerScaled witnessMRM (utilitarianBenefit witnessMRM) 1 (fun _ _ => 1) ∧
    ∃ M : KRoundMatching witnessMRM,
      M.IsBounded ∧ M.IsSatisfyingAll ∧ IsOptimalMaxTB (utilitarianBenefit witnessMRM) M := by
  let i0 : Fin witnessMRM.n := ⟨0, by decide⟩
  let i1 : Fin witnessMRM.n := ⟨1, by decide⟩
  let j0 : Fin witnessMRM.m := ⟨0, by decide⟩
  let j1 : Fin witnessMRM.m := ⟨1, by decide⟩
  let M : KRoundMatching witnessMRM :=
    { round := fun r => if r.val = 0 then {(i0, j0), (i1, j1)} else {(i0, j1)}
      isMatching := fun r => by fin_cases r <;> refine ⟨?_, ?_, ?_⟩ <;> decide
      mem_permRounds := fun r _ _ => Finset.mem_univ r }
  have hcnt0 : M.assignedCount i0 = 2 := by
    rw [KRoundMatching.assignedCount_eq_card]
    have hmr : M.matchedRounds i0 = univ := by
      ext r; simp only [Finset.mem_univ, iff_true, KRoundMatching.mem_matchedRounds_iff]
      fin_cases r
      · exact ⟨j0, by decide⟩
      · exact ⟨j1, by decide⟩
    rw [hmr]; decide
  have hcnt1 : M.assignedCount i1 = 1 := by
    rw [KRoundMatching.assignedCount_eq_card]
    have hmr : M.matchedRounds i1 = {⟨0, by decide⟩} := by
      ext r
      simp only [KRoundMatching.mem_matchedRounds_iff, Finset.mem_singleton]
      fin_cases r
      · exact ⟨fun _ => rfl, fun _ => ⟨j1, by decide⟩⟩
      · constructor
        · rintro ⟨j, hj⟩; fin_cases j <;> simp [M, i0, i1, j1] at hj
        · intro h; exact absurd h (by decide)
    rw [hmr]; decide
  have hB : M.IsBounded := by
    rw [KRoundMatching.isBounded_iff]
    intro i; fin_cases i
    · rw [hcnt0]; decide
    · rw [hcnt1]; decide
  have hSat : M.IsSatisfyingAll := by
    rw [KRoundMatching.isSatisfyingAll_iff]
    intro i; rw [KRoundMatching.isSatisfied_iff]; fin_cases i
    · rw [hcnt0]; decide
    · rw [hcnt1]; decide
  have hScaled : IsIntegerScaled witnessMRM (utilitarianBenefit witnessMRM) 1 (fun _ _ => 1) :=
    ⟨Nat.one_pos, fun _ _ _ _ => le_rfl, fun i ℓ h1 _ => by
      rw [incrementalBenefit_eq, utilitarianBenefit_apply, utilitarianBenefit_apply]
      have hsub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub h1]; simp
      simp only [Nat.cast_one, div_one]
      linarith⟩
  refine ⟨by decide, by decide, by decide,
    fun i => isValidBenefit_utilitarian witnessMRM i,
    fun i => isValidBenefit_rawlsian witnessMRM (by decide) (by decide)
      (fun j => by fin_cases j <;> decide) i,
    hScaled, M, hB, hSat, hB, fun M' hB' => ?_⟩
  rw [utilitarian_totalBenefit_eq M', utilitarian_totalBenefit_eq M]
  have hle : M'.totalAssigned ≤ M.totalAssigned := by
    rw [KRoundMatching.totalAssigned_eq_sum, KRoundMatching.totalAssigned_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := (KRoundMatching.isBounded_iff M').1 hB' i
    have h2 : M.assignedCount i = witnessMRM.req i := by
      fin_cases i
      · exact hcnt0
      · exact hcnt1
    omega
  exact_mod_cast hle

/-- Joint non-degenerate witness for `AGInstance`, `IsValidAdvice`, `IsAGMRMSolvable`,
`HasAGMaxSASolution`, and `ILPFeasible` (`ilp_agMRM_iff`). -/
theorem witness_ag_ilp_joint :
    2 ≤ witnessAG.n ∧ 2 ≤ witnessAG.m ∧ 2 ≤ witnessAG.k ∧
    witnessAG.IsAGMRMSolvable ∧ witnessAG.HasAGMaxSASolution 2 ∧
    ∃ sol : ILPAssignment witnessAG, ILPFeasible witnessAG sol ∧ 2 ≤ ilpObjective sol := by
  have hreq : ∀ i : Fin witnessAG.n, 1 ≤ witnessAG.req i := fun i => by fin_cases i <;> decide
  let C : ∀ i : Fin witnessAG.n, Finset (Fin (witnessAG.numLabels i)) := fun i =>
    if h : i.val = 0 then {⟨0, by simp [witnessAG, h]⟩} else ∅
  have hC : witnessAG.IsValidAdvice C := by
    rw [AGInstance.isValidAdvice_iff]
    intro i
    rw [AGInstance.removalCost_eq_sum]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
      subst hi0
      simp only [C, ↓reduceDIte, Finset.sum_singleton]
      dsimp only [witnessAG]
      norm_num
    · simp only [C, hi, ↓reduceDIte, Finset.sum_empty]
      dsimp only [witnessAG]
      simp only [hi, ↓reduceIte]
      norm_num
  let a0 : Fin (witnessAG.inducedMRM C).n := ⟨0, by decide⟩
  let a1 : Fin (witnessAG.inducedMRM C).n := ⟨1, by decide⟩
  let b0 : Fin (witnessAG.inducedMRM C).m := ⟨0, by decide⟩
  let b1 : Fin (witnessAG.inducedMRM C).m := ⟨1, by decide⟩
  have hcomp00 : (witnessAG.inducedMRM C).compat (a0, b0) = true :=
    (AGInstance.inducedMRM_compat_eq_true_iff witnessAG C a0 b0).2
      ⟨by decide, fun t ht => by
        have ht0 : t = ⟨0, by decide⟩ := by
          fin_cases t
          · rfl
          · exfalso; exact absurd ht (by decide)
        subst ht0; simp [C, a0]⟩
  have hcomp01 : (witnessAG.inducedMRM C).compat (a0, b1) = true :=
    (AGInstance.inducedMRM_compat_eq_true_iff witnessAG C a0 b1).2
      ⟨by decide, fun t ht => by
        have hne : ¬ (a0.val = 0 ∧ b1.val = 0) := by decide
        simp only [witnessAG, hne, ↓reduceDIte] at ht
        exact absurd ht (notMem_empty _)⟩
  have hcomp11 : (witnessAG.inducedMRM C).compat (a1, b1) = true :=
    (AGInstance.inducedMRM_compat_eq_true_iff witnessAG C a1 b1).2
      ⟨by decide, fun t ht => by
        have hne : ¬ (a1.val = 0 ∧ b1.val = 0) := by decide
        simp only [witnessAG, hne, ↓reduceDIte] at ht
        exact absurd ht (notMem_empty _)⟩
  let Mag : KRoundMatching (witnessAG.inducedMRM C) :=
    { round := fun r => if r.val = 0 then {(a0, b0), (a1, b1)} else {(a0, b1)}
      isMatching := fun r => by
        fin_cases r
        · refine ⟨fun e he => ?_, ?_, ?_⟩
          · rcases Finset.mem_insert.1 he with rfl | he'
            · exact hcomp00
            · rw [Finset.mem_singleton.1 he']; exact hcomp11
          · decide
          · decide
        · refine ⟨fun e he => ?_, ?_, ?_⟩
          · rw [Finset.mem_singleton.1 he]; exact hcomp01
          · decide
          · decide
      mem_permRounds := fun r _ _ => Finset.mem_univ r }
  have hMag_sat : Mag.IsSatisfyingAll := by
    rw [KRoundMatching.isSatisfyingAll_iff]
    intro i
    rw [KRoundMatching.isSatisfied_iff, KRoundMatching.assignedCount_eq_card]
    fin_cases i
    · have hmr : Mag.matchedRounds a0 = univ := by
        ext r; simp only [Finset.mem_univ, iff_true, KRoundMatching.mem_matchedRounds_iff]
        fin_cases r
        · exact ⟨b0, by simp [Mag]⟩
        · exact ⟨b1, by simp [Mag]⟩
      rw [hmr]; decide
    · have hmr : Mag.matchedRounds a1 = {⟨0, by decide⟩} := by
        ext r; simp only [KRoundMatching.mem_matchedRounds_iff, Finset.mem_singleton]
        fin_cases r
        · exact ⟨fun _ => rfl, fun _ => ⟨b1, by simp [Mag]⟩⟩
        · constructor
          · rintro ⟨j, hj⟩; fin_cases j <;> simp [Mag, a0, a1, b1] at hj
          · intro h; exact absurd h (by decide)
      rw [hmr]; decide
  have hSolv : witnessAG.IsAGMRMSolvable :=
    (AGInstance.isAGMRMSolvable_iff witnessAG).2 ⟨C, hC, Mag, hMag_sat⟩
  have hMax : witnessAG.HasAGMaxSASolution 2 :=
    (AGInstance.isAGMRMSolvable_iff_hasAGMaxSASolution witnessAG).1 hSolv
  have hILP : ∃ sol : ILPAssignment witnessAG, ILPFeasible witnessAG sol ∧ 2 ≤ ilpObjective sol :=
    (ilp_agMRM_iff witnessAG hreq).1 hSolv
  exact ⟨by decide, by decide, by decide, hSolv, hMax, hILP⟩

/-- Concrete non-degenerate membership witnesses for the decision languages `MRMLang`, `MVCCubic`
(`K₄`, `4` vertices, cover size `3`), `MaxSAMRM3Lang` (`k = 3`, `n = 2`, `m = 2`),
`AGMRMOneGtOneLang` (`n = 2`, `m = 2`, `k = 2`), and `AGMaxSAMRMLang`. -/
theorem witness_languages_joint :
    (∃ x : RawMRMInstance, 2 ≤ x.agents.length ∧ 2 ≤ x.numResources ∧ 2 ≤ x.numRounds ∧
      x ∈ MRMLang) ∧
    (∃ x : VertexCoverInstance, 4 ≤ x.graph.distinctVertices.length ∧ x ∈ MVCCubic) ∧
    (∃ p : RawMRMInstance × ℕ, 2 ≤ p.1.agents.length ∧ 2 ≤ p.1.numResources ∧ 2 ≤ p.2 ∧
      p ∈ MaxSAMRM3Lang) ∧
    (∃ x : RawAGInstance, 2 ≤ x.agents.length ∧ 2 ≤ x.numResources ∧ 2 ≤ x.numRounds ∧
      x ∈ AGMRMOneGtOneLang ∧ (x, 2) ∈ AGMaxSAMRMLang) := by
  let rMRM : RawMRMInstance :=
    ⟨2, 3, [(0, 0), (0, 1), (1, 1)], [([0, 1, 2], 2), ([0, 1, 2], 1)]⟩
  have hrMRM_wf : rMRM.IsWellFormed := by
    rw [← RawMRMInstance.isWellFormedBool_eq_true_iff]; decide
  let i0 : Fin rMRM.toMRMInstance.n := ⟨0, by decide⟩
  let i1 : Fin rMRM.toMRMInstance.n := ⟨1, by decide⟩
  let j0 : Fin rMRM.toMRMInstance.m := ⟨0, by decide⟩
  let j1 : Fin rMRM.toMRMInstance.m := ⟨1, by decide⟩
  let Mr : KRoundMatching rMRM.toMRMInstance :=
    { round := fun r =>
        if r.val = 0 then {(i0, j0), (i1, j1)}
        else if r.val = 1 then {(i0, j1)}
        else ∅
      isMatching := fun r => by fin_cases r <;> refine ⟨?_, ?_, ?_⟩ <;> decide
      mem_permRounds := fun r e _ => by
        rcases e with ⟨i, _⟩
        dsimp only
        fin_cases r <;> fin_cases i <;> decide }
  have hMr_sat : Mr.IsSatisfyingAll := by
    rw [KRoundMatching.isSatisfyingAll_iff]
    intro i
    rw [KRoundMatching.isSatisfied_iff, KRoundMatching.assignedCount_eq_card]
    fin_cases i
    · have hmr : Mr.matchedRounds i0 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
        ext r; simp only [KRoundMatching.mem_matchedRounds_iff, Finset.mem_insert,
          Finset.mem_singleton]
        fin_cases r
        · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨j0, by decide⟩⟩
        · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨j1, by decide⟩⟩
        · constructor
          · rintro ⟨j, hj⟩; simp [Mr] at hj
          · intro h; rcases h with h | h <;> exact absurd h (by decide)
      rw [hmr]; decide
    · have hmr : Mr.matchedRounds i1 = {⟨0, by decide⟩} := by
        ext r; simp only [KRoundMatching.mem_matchedRounds_iff, Finset.mem_singleton]
        fin_cases r
        · exact ⟨fun _ => rfl, fun _ => ⟨j1, by decide⟩⟩
        · constructor
          · rintro ⟨j, hj⟩; fin_cases j <;> simp [Mr, i0, i1, j1] at hj
          · intro h; exact absurd h (by decide)
        · constructor
          · rintro ⟨j, hj⟩; simp [Mr] at hj
          · intro h; exact absurd h (by decide)
      rw [hmr]; decide
  have hMr_cnt : 2 ≤ Mr.satCount :=
    (KRoundMatching.isSatisfyingAll_iff_n_le_satCount Mr).1 hMr_sat
  let rAG : RawAGInstance :=
    ⟨2, 2, [((([0, 1], 2), [2, 3]), 2), ((([0, 1], 1), []), 0)],
      [((0, 0), [0]), ((0, 1), []), ((1, 1), [])]⟩
  have hrAG_wf : rAG.IsWellFormed := by
    rw [← RawAGInstance.isWellFormedBool_eq_true_iff]; decide
  have hrAG_one : rAG.HasOneGtOne := by
    rw [← RawAGInstance.hasOneGtOneBool_eq_true_iff hrAG_wf]; decide
  let C' : ∀ i : Fin rAG.toAGInstance.n, Finset (Fin (rAG.toAGInstance.numLabels i)) := fun i =>
    if h : i.val = 0 then {⟨0, by simp [RawAGInstance.toAGInstance, rAG, h]⟩} else ∅
  have hC' : rAG.toAGInstance.IsValidAdvice C' := by
    rw [AGInstance.isValidAdvice_iff]
    intro i
    rw [AGInstance.removalCost_eq_sum]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
      subst hi0
      simp only [C', ↓reduceDIte, Finset.sum_singleton]
      simp [RawAGInstance.toAGInstance, rAG]
    · simp only [C', hi, ↓reduceDIte, RawAGInstance.toAGInstance]
      exact Nat.cast_nonneg _
  let u0 : Fin (rAG.toAGInstance.inducedMRM C').n := ⟨0, by decide⟩
  let u1 : Fin (rAG.toAGInstance.inducedMRM C').n := ⟨1, by decide⟩
  let v0 : Fin (rAG.toAGInstance.inducedMRM C').m := ⟨0, by decide⟩
  let v1 : Fin (rAG.toAGInstance.inducedMRM C').m := ⟨1, by decide⟩
  have hc00 : (rAG.toAGInstance.inducedMRM C').compat (u0, v0) = true :=
    (AGInstance.inducedMRM_compat_eq_true_iff rAG.toAGInstance C' u0 v0).2
      ⟨by decide, fun t ht => by
        have ht0 : t = ⟨0, by decide⟩ := by
          fin_cases t
          · rfl
          · exfalso; exact absurd ht (by decide)
        subst ht0; simp [C', u0]⟩
  have hc01 : (rAG.toAGInstance.inducedMRM C').compat (u0, v1) = true :=
    (AGInstance.inducedMRM_compat_eq_true_iff rAG.toAGInstance C' u0 v1).2
      ⟨by decide, fun t ht => by fin_cases t <;> exact absurd ht (by decide)⟩
  have hc11 : (rAG.toAGInstance.inducedMRM C').compat (u1, v1) = true :=
    (AGInstance.inducedMRM_compat_eq_true_iff rAG.toAGInstance C' u1 v1).2
      ⟨by decide, fun t _ => Fin.elim0 t⟩
  let Mag' : KRoundMatching (rAG.toAGInstance.inducedMRM C') :=
    { round := fun r => if r.val = 0 then {(u0, v0), (u1, v1)} else {(u0, v1)}
      isMatching := fun r => by
        fin_cases r
        · refine ⟨fun e he => ?_, ?_, ?_⟩
          · rcases Finset.mem_insert.1 he with rfl | he'
            · exact hc00
            · rw [Finset.mem_singleton.1 he']; exact hc11
          · decide
          · decide
        · refine ⟨fun e he => ?_, ?_, ?_⟩
          · rw [Finset.mem_singleton.1 he]; exact hc01
          · decide
          · decide
      mem_permRounds := fun r e _ => by
        rcases e with ⟨i, _⟩
        dsimp only
        fin_cases r <;> fin_cases i <;> decide }
  have hMag'_sat : Mag'.IsSatisfyingAll := by
    rw [KRoundMatching.isSatisfyingAll_iff]
    intro i
    rw [KRoundMatching.isSatisfied_iff, KRoundMatching.assignedCount_eq_card]
    fin_cases i
    · have hmr : Mag'.matchedRounds u0 = univ := by
        ext r; simp only [Finset.mem_univ, iff_true, KRoundMatching.mem_matchedRounds_iff]
        fin_cases r
        · exact ⟨v0, by simp [Mag']⟩
        · exact ⟨v1, by simp [Mag']⟩
      rw [hmr]; decide
    · have hmr : Mag'.matchedRounds u1 = {⟨0, by decide⟩} := by
        ext r; simp only [KRoundMatching.mem_matchedRounds_iff, Finset.mem_singleton]
        fin_cases r
        · exact ⟨fun _ => rfl, fun _ => ⟨v1, by simp [Mag']⟩⟩
        · constructor
          · rintro ⟨j, hj⟩; fin_cases j <;> simp [Mag', u0, u1, v1] at hj
          · intro h; exact absurd h (by decide)
      rw [hmr]; decide
  have hrAG_solv : rAG.toAGInstance.IsAGMRMSolvable :=
    (AGInstance.isAGMRMSolvable_iff rAG.toAGInstance).2 ⟨C', hC', Mag', hMag'_sat⟩
  have hrAG_max : rAG.toAGInstance.HasAGMaxSASolution 2 :=
    (AGInstance.isAGMRMSolvable_iff_hasAGMaxSASolution rAG.toAGInstance).1 hrAG_solv
  let gK4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩
  have hk4_cub : IsCubicGraph gK4 := by
    classical
    rw [isCubicGraph_iff]
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : gK4.induced.neighborFinset v = univ.erase v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
        Graph.induced_adj]
      have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by
        have := v.2; simp [gK4] at this; omega
      have hw : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 := by
        have := w.2; simp [gK4] at this; omega
      constructor
      · intro hadj hEq; subst hEq; exact hadj.ne rfl
      · intro hne
        have hval : w.1 ≠ v.1 := fun h => hne (Subtype.ext h)
        rcases hv with hv | hv | hv | hv <;> rcases hw with hw | hw | hw | hw <;>
          first
          | exact absurd (hw.trans hv.symm) hval
          | (rw [← Graph.adjBool_eq_true_iff, hv, hw]; decide)
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hcard : Fintype.card {u // u ∈ gK4.vertices} = 4 := by
      have hnd : gK4.vertices.Nodup := by decide
      have heq : (univ : Finset {u // u ∈ gK4.vertices}).card = gK4.vertices.toFinset.card := by
        refine Finset.card_bij (fun x _ => x.1) (fun x _ => List.mem_toFinset.2 x.2)
          (fun _ _ _ _ h => Subtype.ext h) fun y hy =>
            ⟨⟨y, List.mem_toFinset.1 hy⟩, Finset.mem_univ _, rfl⟩
      rw [← Finset.card_univ, heq, List.toFinset_card_of_nodup hnd]; decide
    omega
  have hk4_vc : (⟨gK4, 3⟩ : VertexCoverInstance) ∈ VertexCover := by
    rw [mem_VertexCover_iff]
    refine ⟨{0, 1, 2}, fun v hv => ?_, fun u hu v hv hadj => ?_, by decide⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> decide
    · have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
        simp [gK4] at hu; omega
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
        simp [gK4] at hv; omega
      have hne : u ≠ v := hadj.ne
      rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact Or.inl (by decide) | exact Or.inr (by decide)
  exact ⟨⟨rMRM, by decide, by decide, by decide, mem_MRMLang_iff.2 ⟨hrMRM_wf, Mr, hMr_sat⟩⟩,
    ⟨⟨gK4, 3⟩, by decide, mem_MVCCubic_iff.2 ⟨hk4_vc, hk4_cub⟩⟩,
    ⟨(rMRM, 2), by decide, by decide, by decide,
      mem_MaxSAMRM3Lang_iff.2 ⟨mem_MaxSAMRMLang_iff.2 ⟨hrMRM_wf, Mr, hMr_cnt⟩, rfl⟩⟩,
    ⟨rAG, by decide, by decide, by decide,
      mem_AGMRMOneGtOneLang_iff.2 ⟨mem_AGMRMLang_iff.2 ⟨hrAG_wf, hrAG_solv⟩, hrAG_one⟩,
      mem_AGMaxSAMRMLang_iff.2 ⟨hrAG_wf, hrAG_max⟩⟩⟩

end Papers.arxiv_2211_17199
