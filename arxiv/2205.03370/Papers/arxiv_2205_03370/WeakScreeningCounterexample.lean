module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03370.TighteningScreening

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexample to Weak `M^κ ≤ 0` Constraint Screening at `κ = 2`

This module constructs the concrete 2D joint chance-constrained SAA instance
`weakScreeningCounterexample` showing that deleting constraints with `M^κ_{js} ≤ 0` (`TS(κ)` in
Subsection 2.1 of `arXiv:2205.03370`, `arXiv.tex`, lines 228–229) at `κ = 2` removes active
constraints (`M^2_{1,1} = M^2_{1,2} = 0`), strictly enlarges the MIP feasible region from
`[0, 1/2] × [0, 1]` to `[0, 1]^2`, and strictly lowers the optimal objective value from `-1/2` to
`-1`, whereas the repaired strict rule `M^κ_{js} < 0` (`active = {p | 0 ≤ M^κ_{p.1, p.2}}`)
preserves the exact feasible region and optimal value.

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

/-! ### Counterexample to Weak `M^κ ≤ 0` Screening at `κ = 2` (`arXiv.tex`, lines 228–229) -/

/-- Non-degenerate 2D joint chance-constrained SAA instance on `X = [0, 1]^2` with convex linear
objective `f x = - x 0`, `|J| = 2` rows, `|S| = 3` scenarios, and violation budget `p = 1`
(`ε = 1 / 3`) witnessing that deleting `M^2_{js} ≤ 0` constraints at `κ = 2` removes active
constraints (`M^2_{1,1} = M^2_{1,2} = 0`) and strictly enlarges the feasible region. -/
noncomputable def weakScreeningCounterexample : SAAMIPProblem (Fin 2) (Fin 2) (Fin 3) where
  f := fun x ↦ - x 0
  X := Set.Icc (0 : Fin 2 → ℝ) 1
  a := fun j s i ↦ if j = 1 ∧ s ≠ 0 ∧ i = 0 then (1 : ℝ) else 0
  b := fun j s ↦ if j = 0 then (if s = 0 then -10 else 1) else (if s = 0 then 1 else 1 / 2)
  p := 1

theorem weakScreeningCounterexample_p_eq_violationBudget :
    weakScreeningCounterexample.p = violationBudget (1 / 3 : ℝ) (Fintype.card (Fin 3)) := by
  rw [violationBudget_apply]
  norm_num [weakScreeningCounterexample]

theorem weakScreeningCounterexample_X_nonempty : weakScreeningCounterexample.X.Nonempty :=
  ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩⟩

theorem weakScreeningCounterexample_X_isCompact : IsCompact weakScreeningCounterexample.X := by
  have hEq : weakScreeningCounterexample.X =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp [weakScreeningCounterexample, Set.mem_Icc, Pi.le_def]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem weakScreeningCounterexample_X_convex : Convex ℝ weakScreeningCounterexample.X := by
  have hEq : weakScreeningCounterexample.X =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp [weakScreeningCounterexample, Set.mem_Icc, Pi.le_def]
  rw [hEq]
  exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1

theorem weakScreeningCounterexample_convexOn_f :
    ConvexOn ℝ weakScreeningCounterexample.X weakScreeningCounterexample.f := by
  refine ⟨weakScreeningCounterexample_X_convex, fun x _ y _ u v _ _ _ ↦ ?_⟩
  simp only [weakScreeningCounterexample, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

private lemma weakScreeningCounterexample_dotProduct (j : Fin 2) (s : Fin 3) (x : Fin 2 → ℝ) :
    weakScreeningCounterexample.a j s ⬝ᵥ x = if j = 1 ∧ s ≠ 0 then x 0 else 0 := by
  simp only [weakScreeningCounterexample, dotProduct, Fin.sum_univ_two]
  split_ifs <;> simp_all

private lemma weakScreeningCounterexample_rowDiff (j : Fin 2) (s : Fin 3) (x : Fin 2 → ℝ) :
    weakScreeningCounterexample.a j s ⬝ᵥ x - weakScreeningCounterexample.b j s =
      if j = 0 then (if s = 0 then 10 else -1) else (if s = 0 then -1 else x 0 - 1 / 2) := by
  rw [weakScreeningCounterexample_dotProduct]
  fin_cases j <;> fin_cases s <;> norm_num [weakScreeningCounterexample]

private lemma weakScreeningCounterexample_not_mem_scenarioSet_zero (x : Fin 2 → ℝ) :
    x ∉ weakScreeningCounterexample.scenarioSet 0 := by
  rw [SAAMIPProblem.mem_scenarioSet_iff]
  intro h
  have h0 : weakScreeningCounterexample.a 0 0 ⬝ᵥ x - weakScreeningCounterexample.b 0 0 ≤ 0 :=
    sub_nonpos.mpr (h 0)
  rw [weakScreeningCounterexample_rowDiff] at h0
  norm_num at h0

private lemma weakScreeningCounterexample_mem_scenarioSet_of_ne_zero {s : Fin 3} (hs : s ≠ 0)
    (x : Fin 2 → ℝ) :
    x ∈ weakScreeningCounterexample.scenarioSet s ↔ x 0 ≤ 1 / 2 := by
  rw [SAAMIPProblem.mem_scenarioSet_iff]
  constructor
  · intro h
    have h1 : weakScreeningCounterexample.a 1 s ⬝ᵥ x - weakScreeningCounterexample.b 1 s ≤ 0 :=
      sub_nonpos.mpr (h 1)
    rw [weakScreeningCounterexample_rowDiff] at h1
    fin_cases s
    · exact absurd rfl hs
    · norm_num at h1; linarith
    · norm_num at h1; linarith
  · intro hx j
    rw [← sub_nonpos, weakScreeningCounterexample_rowDiff]
    fin_cases j <;> fin_cases s
    · exact absurd rfl hs
    · norm_num
    · norm_num
    · exact absurd rfl hs
    · norm_num; linarith
    · norm_num; linarith

/-- Exact deterministic feasible region `{x ∈ [0, 1]^2 | x 0 ≤ 1 / 2}` of
`weakScreeningCounterexample`. -/
theorem weakScreeningCounterexample_feasibleRegion :
    weakScreeningCounterexample.feasibleRegion =
      {x : Fin 2 → ℝ | x ∈ Set.Icc (0 : Fin 2 → ℝ) 1 ∧ x 0 ≤ 1 / 2} := by
  ext x
  rw [SAAMIPProblem.mem_feasibleRegion_iff, Set.mem_ofPred]
  refine and_congr_right fun _ ↦ ?_
  have h0 := weakScreeningCounterexample_not_mem_scenarioSet_zero x
  have h1 :=
    weakScreeningCounterexample_mem_scenarioSet_of_ne_zero (by decide : (1 : Fin 3) ≠ 0) x
  have h2 :=
    weakScreeningCounterexample_mem_scenarioSet_of_ne_zero (by decide : (2 : Fin 3) ≠ 0) x
  rcases le_or_gt (x 0) (1 / 2) with hx | hx
  · have hset : {s : Fin 3 | x ∉ weakScreeningCounterexample.scenarioSet s} = {0} := by
      ext s
      simp only [Set.mem_ofPred, Set.mem_singleton_iff]
      fin_cases s
      · exact ⟨fun _ ↦ rfl, fun _ ↦ h0⟩
      · exact ⟨fun hn ↦ absurd (h1.mpr hx) hn, fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun hn ↦ absurd (h2.mpr hx) hn, fun h ↦ absurd h (by decide)⟩
    rw [hset, Set.ncard_singleton]
    exact ⟨fun _ ↦ hx, fun _ ↦ le_rfl⟩
  · have hset : {s : Fin 3 | x ∉ weakScreeningCounterexample.scenarioSet s} = Set.univ := by
      ext s
      simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
      fin_cases s
      · exact h0
      · exact mt h1.mp (not_le.mpr hx)
      · exact mt h2.mp (not_le.mpr hx)
    have hcard : Set.ncard (Set.univ : Set (Fin 3)) = 3 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hset, hcard]
    change (3 ≤ 1) ↔ x 0 ≤ 1 / 2
    exact ⟨fun hc ↦ absurd hc (by decide), fun hle ↦ absurd hle (not_le.mpr hx)⟩

/-- Minimum objective value `- 1 / 2` over `weakScreeningCounterexample.feasibleRegion`. -/
theorem weakScreeningCounterexample_sInf_feasibleRegion :
    sInf (weakScreeningCounterexample.f '' weakScreeningCounterexample.feasibleRegion) =
      - (1 / 2 : ℝ) := by
  rw [weakScreeningCounterexample_feasibleRegion]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0, ⟨⟨?_, ?_⟩, by norm_num⟩,
      by simp [weakScreeningCounterexample]⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
  · rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    simp only [weakScreeningCounterexample]; linarith

private lemma weakScreeningCounterexample_tunedBigM_one :
    weakScreeningCounterexample.tunedBigM 1 0 0 = 10 ∧
      weakScreeningCounterexample.tunedBigM 1 1 0 = -1 ∧
      weakScreeningCounterexample.tunedBigM 1 0 1 = -1 ∧
      weakScreeningCounterexample.tunedBigM 1 1 1 = 1 / 2 ∧
      weakScreeningCounterexample.tunedBigM 1 0 2 = -1 ∧
      weakScreeningCounterexample.tunedBigM 1 1 2 = 1 / 2 := by
  let xy1 : (Fin 2 → ℝ) × (Fin 3 → ℝ) := (fun _ ↦ 1, fun _ ↦ 0)
  have hxy1 : xy1 ∈ weakScreeningCounterexample.relMIPSet (fun _ _ ↦ ⊤) := by
    rw [SAAMIPProblem.mem_relMIPSet_iff, SAAMIPProblem.isRelMIPFeasible_iff]
    refine ⟨⟨fun _ ↦ zero_le_one, le_rfl⟩, fun _ _ _ hm ↦ by simp at hm,
      by norm_num [xy1, weakScreeningCounterexample], fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hcalc : ∀ j s (c : ℝ),
      weakScreeningCounterexample.a j s ⬝ᵥ xy1.1 - weakScreeningCounterexample.b j s = c →
      (∀ xy ∈ weakScreeningCounterexample.relMIPSet (fun _ _ ↦ ⊤),
        weakScreeningCounterexample.a j s ⬝ᵥ xy.1 - weakScreeningCounterexample.b j s ≤ c) →
      weakScreeningCounterexample.tunedBigM 1 j s = c := by
    intro j s c hval hub
    rw [SAAMIPProblem.tunedBigM_one, SAAMIPProblem.tightenStep_apply]
    exact IsGreatest.csSup_eq ⟨⟨xy1, hxy1, hval⟩, by rintro _ ⟨xy, hxy, rfl⟩; exact hub xy hxy⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcalc 0 0 10 (by rw [weakScreeningCounterexample_rowDiff]; norm_num)
      fun xy _ ↦ by rw [weakScreeningCounterexample_rowDiff]; norm_num
  · exact hcalc 1 0 (-1) (by rw [weakScreeningCounterexample_rowDiff]; norm_num)
      fun xy _ ↦ by rw [weakScreeningCounterexample_rowDiff]; norm_num
  · exact hcalc 0 1 (-1) (by rw [weakScreeningCounterexample_rowDiff]; norm_num)
      fun xy _ ↦ by rw [weakScreeningCounterexample_rowDiff]; norm_num
  · refine hcalc 1 1 (1 / 2) (by rw [weakScreeningCounterexample_rowDiff]; norm_num [xy1])
      fun xy hxy ↦ ?_
    have hx1 : xy.1 0 ≤ 1 :=
      ((SAAMIPProblem.isRelMIPFeasible_iff _ _ xy.1 xy.2).mp
        ((SAAMIPProblem.mem_relMIPSet_iff _ _ xy).mp hxy)).1.2 0
    rw [weakScreeningCounterexample_rowDiff]; norm_num; linarith
  · exact hcalc 0 2 (-1) (by rw [weakScreeningCounterexample_rowDiff]; norm_num)
      fun xy _ ↦ by rw [weakScreeningCounterexample_rowDiff]; norm_num
  · refine hcalc 1 2 (1 / 2) (by rw [weakScreeningCounterexample_rowDiff]; norm_num [xy1])
      fun xy hxy ↦ ?_
    have hx1 : xy.1 0 ≤ 1 :=
      ((SAAMIPProblem.isRelMIPFeasible_iff _ _ xy.1 xy.2).mp
        ((SAAMIPProblem.mem_relMIPSet_iff _ _ xy).mp hxy)).1.2 0
    rw [weakScreeningCounterexample_rowDiff]; norm_num; linarith

private lemma weakScreeningCounterexample_xyHalf_mem_relMIP_one :
    ((fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0),
      (fun s : Fin 3 ↦ if s = 0 then (1 : ℝ) else 0)) ∈
      weakScreeningCounterexample.relMIPSet (weakScreeningCounterexample.iteratedBigM 1) := by
  obtain ⟨h00, h10, h01, h11, h02, h12⟩ := weakScreeningCounterexample_tunedBigM_one
  rw [SAAMIPProblem.mem_relMIPSet_iff, SAAMIPProblem.isRelMIPFeasible_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
    ?_, by simp [weakScreeningCounterexample], fun s ↦ by fin_cases s <;> norm_num⟩
  intro j s m hm
  rw [← SAAMIPProblem.coe_tunedBigM _ le_rfl j s, WithTop.coe_inj] at hm
  subst hm
  rw [weakScreeningCounterexample_rowDiff]
  fin_cases j <;> fin_cases s <;> norm_num [h00, h10, h01, h11, h02, h12]

private lemma weakScreeningCounterexample_x0_le_half_of_mem_relMIP_one
    {xy : (Fin 2 → ℝ) × (Fin 3 → ℝ)}
    (hxy : xy ∈ weakScreeningCounterexample.relMIPSet
      (weakScreeningCounterexample.iteratedBigM 1)) :
    xy.1 0 ≤ 1 / 2 := by
  obtain ⟨h00, _, _, h11, _, _⟩ := weakScreeningCounterexample_tunedBigM_one
  rcases (SAAMIPProblem.isRelMIPFeasible_iff _ _ xy.1 xy.2).mp
    ((SAAMIPProblem.mem_relMIPSet_iff _ _ xy).mp hxy) with ⟨_, hM, hsum, hy⟩
  have hc00 := hM 0 0 10 (by rw [← SAAMIPProblem.coe_tunedBigM _ le_rfl 0 0, h00])
  rw [weakScreeningCounterexample_rowDiff] at hc00; norm_num at hc00
  rw [Fin.sum_univ_three] at hsum
  simp only [weakScreeningCounterexample, Nat.cast_one] at hsum
  have hy1_zero : xy.2 1 = 0 := by linarith [(hy 0).2, (hy 1).1, (hy 2).1]
  have hc11 := hM 1 1 (1 / 2) (by rw [← SAAMIPProblem.coe_tunedBigM _ le_rfl 1 1, h11])
  rw [weakScreeningCounterexample_rowDiff, hy1_zero] at hc11; norm_num at hc11; linarith

/-- At `κ = 2`, Algorithm 1 delivers `M^2_{1,1} = 0` and `M^2_{1,2} = 0` on
`weakScreeningCounterexample` (with `M^2_{0,0} = 10` and all remaining entries `-1`). -/
theorem weakScreeningCounterexample_tunedBigM_two :
    weakScreeningCounterexample.tunedBigM 2 1 1 = 0 ∧
      weakScreeningCounterexample.tunedBigM 2 1 2 = 0 ∧
      weakScreeningCounterexample.tunedBigM 2 0 0 = 10 ∧
      weakScreeningCounterexample.tunedBigM 2 1 0 = -1 ∧
      weakScreeningCounterexample.tunedBigM 2 0 1 = -1 ∧
      weakScreeningCounterexample.tunedBigM 2 0 2 = -1 := by
  obtain ⟨h00, h10, h01, h11, h02, h12⟩ := weakScreeningCounterexample_tunedBigM_one
  let xyH : (Fin 2 → ℝ) × (Fin 3 → ℝ) :=
    ((fun i ↦ if i = 0 then (1 / 2 : ℝ) else 0), (fun s ↦ if s = 0 then (1 : ℝ) else 0))
  have hxyH : xyH ∈ weakScreeningCounterexample.relMIPSet
      (weakScreeningCounterexample.iteratedBigM 1) :=
    weakScreeningCounterexample_xyHalf_mem_relMIP_one
  have hcalc2 : ∀ j s (c : ℝ), 0 ≤ weakScreeningCounterexample.tunedBigM 1 j s →
      weakScreeningCounterexample.a j s ⬝ᵥ xyH.1 - weakScreeningCounterexample.b j s = c →
      (∀ xy ∈ weakScreeningCounterexample.relMIPSet (weakScreeningCounterexample.iteratedBigM 1),
        weakScreeningCounterexample.a j s ⬝ᵥ xy.1 - weakScreeningCounterexample.b j s ≤ c) →
      weakScreeningCounterexample.tunedBigM 2 j s = c := by
    intro j s c hnn hval hub
    rw [SAAMIPProblem.tunedBigM_succ _ le_rfl,
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hnn),
      SAAMIPProblem.tightenStep_apply]
    exact IsGreatest.csSup_eq ⟨⟨xyH, hxyH, hval⟩, by rintro _ ⟨xy, hxy, rfl⟩; exact hub xy hxy⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hcalc2 1 1 0 (by linarith)
      (by rw [weakScreeningCounterexample_rowDiff]; norm_num [xyH]) fun xy hxy ↦ ?_
    have hx := weakScreeningCounterexample_x0_le_half_of_mem_relMIP_one hxy
    rw [weakScreeningCounterexample_rowDiff]; norm_num; linarith
  · refine hcalc2 1 2 0 (by linarith)
      (by rw [weakScreeningCounterexample_rowDiff]; norm_num [xyH]) fun xy hxy ↦ ?_
    have hx := weakScreeningCounterexample_x0_le_half_of_mem_relMIP_one hxy
    rw [weakScreeningCounterexample_rowDiff]; norm_num; linarith
  · exact hcalc2 0 0 10 (by linarith) (by rw [weakScreeningCounterexample_rowDiff]; norm_num)
      fun xy _ ↦ by rw [weakScreeningCounterexample_rowDiff]; norm_num
  · rw [SAAMIPProblem.tunedBigM_succ _ le_rfl, h10]; norm_num
  · rw [SAAMIPProblem.tunedBigM_succ _ le_rfl, h01]; norm_num
  · rw [SAAMIPProblem.tunedBigM_succ _ le_rfl, h02]; norm_num

/-- Under the weak screening rule `active = {p | 0 < M^2_{p.1, p.2}}` (`arXiv.tex`, lines
228–229), both zero-valued Big-$M$ rows `(1, 1)` and `(1, 2)` are deleted at `κ = 2`, enlarging
the projected MIP feasible set to all of `X = [0, 1]^2`. -/
theorem weakScreeningCounterexample_screenedMIPProjX_weak_two :
    weakScreeningCounterexample.screenedMIPProjX
        (weakScreeningCounterexample.tunedBigM 2)
        {p : Fin 2 × Fin 3 | 0 < weakScreeningCounterexample.tunedBigM 2 p.1 p.2} =
      Set.Icc (0 : Fin 2 → ℝ) 1 := by
  obtain ⟨h11, h12, h00, h10, h01, h02⟩ := weakScreeningCounterexample_tunedBigM_two
  apply Set.Subset.antisymm
  · intro x hx
    rcases (SAAMIPProblem.mem_screenedMIPProjX_iff _ _ _ x).mp hx with ⟨y, hy⟩
    exact ((SAAMIPProblem.isScreenedMIPFeasible_iff _ _ _ x y).mp hy).1
  · intro x hx
    rw [SAAMIPProblem.mem_screenedMIPProjX_iff]
    refine ⟨fun s : Fin 3 ↦ if s = 0 then 1 else 0,
      (SAAMIPProblem.isScreenedMIPFeasible_iff _ _ _ x _).mpr ⟨hx, ?_,
        by simp [weakScreeningCounterexample], fun s ↦ Optimization.isBinary_ite (s = 0)⟩⟩
    intro j s hpos
    change 0 < weakScreeningCounterexample.tunedBigM 2 j s at hpos
    suffices weakScreeningCounterexample.a j s ⬝ᵥ x - weakScreeningCounterexample.b j s ≤
        weakScreeningCounterexample.tunedBigM 2 j s * (if s = 0 then 1 else 0) by linarith
    rw [weakScreeningCounterexample_rowDiff]
    (fin_cases j <;> fin_cases s <;> norm_num [h11, h12, h00, h10, h01, h02] at hpos)
    norm_num [h00]

/-- Discrepancy witness for `TS(2)` under weak `M^2_{js} ≤ 0` screening:
1. `(fun _ ↦ 1)` is feasible in the weak-screened `TS(2)` MIP but infeasible in the true JCCP;
2. `P.feasibleRegion` is a strict subset of the weak-screened `TS(2)` feasible region;
3. The weak-screened `TS(2)` minimum objective drops strictly from `- 1 / 2` to `-1`, whereas the
   repaired strict rule `0 ≤ M^2_{js}` preserves `P.feasibleRegion` and minimum `- 1 / 2`. -/
theorem weakScreeningCounterexample_discrepancy :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈
        weakScreeningCounterexample.screenedMIPProjX
          (weakScreeningCounterexample.tunedBigM 2)
          {p : Fin 2 × Fin 3 | 0 < weakScreeningCounterexample.tunedBigM 2 p.1 p.2} ∧
      (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ weakScreeningCounterexample.feasibleRegion ∧
      weakScreeningCounterexample.feasibleRegion ⊂
        weakScreeningCounterexample.screenedMIPProjX
          (weakScreeningCounterexample.tunedBigM 2)
          {p : Fin 2 × Fin 3 | 0 < weakScreeningCounterexample.tunedBigM 2 p.1 p.2} ∧
      sInf (weakScreeningCounterexample.f ''
          weakScreeningCounterexample.screenedMIPProjX
            (weakScreeningCounterexample.tunedBigM 2)
            {p : Fin 2 × Fin 3 | 0 < weakScreeningCounterexample.tunedBigM 2 p.1 p.2}) = -1 ∧
      weakScreeningCounterexample.screenedMIPProjX
          (weakScreeningCounterexample.tunedBigM 2)
          {p : Fin 2 × Fin 3 | 0 ≤ weakScreeningCounterexample.tunedBigM 2 p.1 p.2} =
        weakScreeningCounterexample.feasibleRegion := by
  have hweak := weakScreeningCounterexample_screenedMIPProjX_weak_two
  have hfeas := weakScreeningCounterexample_feasibleRegion
  have h1_mem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
    ⟨fun _ ↦ zero_le_one, le_rfl⟩
  have h1_not_feas : (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ weakScreeningCounterexample.feasibleRegion := by
    rw [hfeas]; norm_num
  refine ⟨hweak ▸ h1_mem, h1_not_feas, ?_, ?_, ?_⟩
  · refine ⟨?_, fun hsub ↦ h1_not_feas (hsub (hweak ▸ h1_mem))⟩
    rw [hfeas, hweak]; exact fun _ hx ↦ hx.1
  · rw [hweak]
    refine IsLeast.csInf_eq ⟨⟨fun _ ↦ 1, h1_mem, by simp [weakScreeningCounterexample]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : x 0 ≤ 1 := hx.2 0
    simp only [weakScreeningCounterexample]; linarith
  · exact weakScreeningCounterexample.screenedMIPProjX_strict_eq_feasibleRegion
      weakScreeningCounterexample_X_isCompact weakScreeningCounterexample_X_convex
      (by decide : 1 ≤ 2) ⟨_, weakScreeningCounterexample_xyHalf_mem_relMIP_one⟩

end Papers.arxiv_2205_03370
