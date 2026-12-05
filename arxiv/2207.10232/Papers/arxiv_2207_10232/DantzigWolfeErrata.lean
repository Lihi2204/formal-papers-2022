module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Nazir, Shushman Choudhury, Stephen
   Zoepf, Ke Ma, and Chase Dowling, "Optimal, centralized dynamic curbside parking space zoning",
   arXiv:2207.10232 (2022-07-20), https://arxiv.org/abs/2207.10232. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10232.DantzigWolfeCurb

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section V Statement Discrepancies and Joint Intended-Domain Benchmark

Compiling Lean 4 identities, counterexamples on feasible multi-period 3-curb instances
`CurbZoningInstance 2 (Fin 3) ZoneType`, and a joint intended-domain benchmark for Section V
(`sec:DW`, lines 235, 258, 269–271, 274) of Nawaf Nazir, Shushman Choudhury, Stephen Zoepf, Ke Ma,
and Chase Dowling, *Optimal, centralized dynamic curbside parking space zoning*
(`arXiv:2207.10232`, `2022-07-20`, compiled source `main.tex`), proved under standard Lean axioms
inside `namespace Papers.arxiv_2207_10232`.

## Main declarations

- `paperSwitchingDualTerm_eq_const`: proves `∑ k, ∑ i, ν_k u_{k+1, j}^{(i)} = ∑ k, ν_k` for any
  one-hot allocation `u` (`eq:MIP_local`, lines 258 & 270).
- `sum_perCurbReducedCost_sub_curbDWReducedCost`: exact discrepancy `-((card N - 1) * μ)` when
  subtracting `μ` inside each per-curb reduced-cost expression (`main.tex` lines 269–271).
- `counterexample_switching_dual_const`, `counterexample_reducedCost_sign_convention`,
  `counterexample_nonlinear_change_convex_gap`, `counterexample_reducedCost_missing_curb_sum`,
  `counterexample_lowerDual_sign_discrepancy`: concrete witnesses on feasible
  `CurbZoningInstance 2 (Fin 3) ZoneType` instances.
- `exists_intendedDomain_curbZoning_benchmark`: joint non-degenerate benchmark attaining both a
  regularized global MIP optimum and a zero-gap Dantzig–Wolfe primal-dual optimum.
-/

public section

namespace Papers.arxiv_2207_10232

open LinearProgramming

/-! ### 1. Exact algebraic identities for Section V discrepancy analysis -/

section DiscrepancyIdentities

/-- **Discrepancy 1 identity (`eq:MIP_local`, lines 258 & 270)**: for any one-hot allocation `u`,
the paper's displayed switching dual term `∑_{k : Fin (T - 1)} ∑_{i : M} ν_k u_{k+1, c_j}^{(i)}`
simplifies identically to `∑_{k : Fin (T - 1)} ν_k`, independent of the curb schedule `u`. -/
theorem paperSwitchingDualTerm_eq_const {T : ℕ} {N M : Type*} [Fintype M]
    {u : Fin T → N → M → ℝ} (hu : IsOneHot u) (nu : Fin (T - 1) → ℝ) (j : N) :
    (∑ k : Fin (T - 1), ∑ i : M, nu k * u ⟨k.1 + 1, by omega⟩ j i) =
      ∑ k : Fin (T - 1), nu k := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, (isOneHot_iff.mp hu) ⟨k.1 + 1, by omega⟩ j, mul_one]

/-- **Discrepancy 4 identity (`main.tex`, lines 269–271)**: subtracting the scalar convexity
multiplier `μ` inside each per-curb pricing subproblem before summing over `j : N` differs from
the true global reduced cost `curbDWReducedCost P d u` by `-((Fintype.card N : ℝ) - 1) * d.mu`. -/
theorem sum_perCurbReducedCost_sub_curbDWReducedCost {T : ℕ} {N M : Type*}
    [Fintype N] [Fintype M] (P : CurbZoningInstance T N M)
    (d : CurbDualMultipliers T M) (u : Fin T → N → M → ℝ) :
    (∑ j : N, (curbLocalSubproblemObj P d j (fun k i ↦ u k j i) - d.mu)) -
        curbDWReducedCost P d u =
      -((Fintype.card N : ℝ) - 1) * d.mu := by
  rw [curbDWReducedCost_separable_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

end DiscrepancyIdentities

/-! ### 2. Compiling counterexamples on feasible multi-period 3-curb instances -/

section SectionVDiscrepancies

private lemma sum_fin_two_sub_one (f : Fin (2 - 1) → ℝ) :
    (∑ k : Fin (2 - 1), f k) = f 0 :=
  Fin.sum_univ_one f

private def assignPerm0 (j : Fin 3) : ZoneType :=
  if j = 0 then .pp else if j = 1 then .cv else .bus

private def assignPerm1 (j : Fin 3) : ZoneType :=
  if j = 0 then .cv else if j = 1 then .pp else .bus

private def assignPerm2 (j : Fin 3) : ZoneType :=
  if j = 0 then .bus else if j = 1 then .pp else .cv

private def assignSwap01 (k : Fin 2) : Fin 3 → ZoneType :=
  if k = 0 then assignPerm0 else assignPerm1

private def assignSwap10 (k : Fin 2) : Fin 3 → ZoneType :=
  if k = 0 then assignPerm1 else assignPerm0

private lemma typeCount_of_eq_perm {T : ℕ} {a : Fin T → Fin 3 → ZoneType} {k : Fin T}
    (hk : a k = assignPerm0 ∨ a k = assignPerm1 ∨ a k = assignPerm2) (i : ZoneType) :
    typeCount (oneHotOfAssign a) k i = 1 := by
  rw [typeCount_def, Fin.sum_univ_three]
  rcases hk with h0 | h1 | h2
  · cases i <;> simp [h0, assignPerm0]
  · cases i <;> simp [h1, assignPerm1]
  · cases i <;> simp [h2, assignPerm2]

private lemma stepChangeCount_assignSwap01 :
    stepChangeCount (oneHotOfAssign assignSwap01) ⟨0, by omega⟩ = 2 := by
  rw [stepChangeCount_oneHotOfAssign_eq]
  have hcard : switchCard assignSwap01 ⟨0, by omega⟩ = 2 := by rw [switchCard_def]; decide
  rw [hcard]; norm_num

private lemma stepChangeCount_assignSwap10 :
    stepChangeCount (oneHotOfAssign assignSwap10) ⟨0, by omega⟩ = 2 := by
  rw [stepChangeCount_oneHotOfAssign_eq]
  have hcard : switchCard assignSwap10 ⟨0, by omega⟩ = 2 := by rw [switchCard_def]; decide
  rw [hcard]; norm_num

private lemma isPureBinaryFeasible_const_perm {P : CurbZoningInstance 2 (Fin 3) ZoneType}
    {p : Fin 3 → ZoneType} (hp : p = assignPerm0 ∨ p = assignPerm1 ∨ p = assignPerm2)
    (hb : 0 ≤ P.changeBound) (hl : ∀ i, P.lower i ≤ 1) (hu : ∀ i, 1 ≤ P.upper i) :
    P.IsPureBinaryFeasible (oneHotOfAssign (fun _ ↦ p)) := by
  rw [P.isPureBinaryFeasible_iff, P.satisfiesChangeBound_iff, P.satisfiesTypeCountBounds_iff]
  refine ⟨isBinaryOneHot_oneHotOfAssign _, fun k ↦ ?_, fun k i ↦ ?_⟩
  · rw [stepChangeCount_const]; exact hb
  · rw [typeCount_of_eq_perm (a := fun _ ↦ p) hp i]; exact ⟨hl i, hu i⟩

private lemma isPureBinaryFeasible_swap {P : CurbZoningInstance 2 (Fin 3) ZoneType}
    {a : Fin 2 → Fin 3 → ZoneType} (ha : a = assignSwap01 ∨ a = assignSwap10)
    (hb : 2 ≤ P.changeBound) (hl : ∀ i, P.lower i ≤ 1) (hu : ∀ i, 1 ≤ P.upper i) :
    P.IsPureBinaryFeasible (oneHotOfAssign a) := by
  rw [P.isPureBinaryFeasible_iff, P.satisfiesChangeBound_iff, P.satisfiesTypeCountBounds_iff]
  refine ⟨isBinaryOneHot_oneHotOfAssign _, fun k ↦ ?_, fun k i ↦ ?_⟩
  · fin_cases k
    rcases ha with rfl | rfl
    · rw [stepChangeCount_assignSwap01]; exact hb
    · rw [stepChangeCount_assignSwap10]; exact hb
  · have hk : a k = assignPerm0 ∨ a k = assignPerm1 ∨ a k = assignPerm2 := by
      rcases ha with rfl | rfl <;> fin_cases k
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inl rfl)
      · exact .inl rfl
    rw [typeCount_of_eq_perm hk i]; exact ⟨hl i, hu i⟩

/-- **Lower-bound dual sign note (`eq:MIP_local`, lines 258 & 270)**:
on a feasible multi-period 3-curb instance `CurbZoningInstance 2 (Fin 3) ZoneType` satisfying
`0 ≤ P.changeBound`, `0 ≤ P.regWeight`, and active positive lower bounds `P.lower = fun _ ↦ 1`,
with nonnegative duals `d` achieving zero duality gap `dwDualObj = P.totalUtility u` at a feasible
optimal schedule `u`, flipping `+ d.lamLower` to `- d.lamLower` makes the reduced cost strictly
negative instead of `0`. -/
theorem counterexample_lowerDual_sign_discrepancy :
    ∃ (P : CurbZoningInstance 2 (Fin 3) ZoneType)
      (d : CurbDualMultipliers 2 ZoneType) (u : Fin 2 → Fin 3 → ZoneType → ℝ),
      0 ≤ P.changeBound ∧ 0 ≤ P.regWeight ∧ P.lower = (fun _ ↦ 1) ∧
      P.IsPureBinaryFeasible u ∧ (∀ idx, 0 ≤ d.toLinkingVec idx) ∧
      dwDualObj P.curbLinkingRhs d.toLinkingVec d.mu = P.totalUtility u ∧
      curbDWReducedCost P d u = 0 ∧
      (P.totalUtility u -
        (∑ k : Fin 2, ∑ i : ZoneType, d.lamUpper k i * typeCount u k i) -
        (∑ k : Fin 2, ∑ i : ZoneType, d.lamLower k i * typeCount u k i) -
        (∑ k : Fin (2 - 1), d.nu k * stepChangeCount u k) - d.mu) < 0 := by
  let P : CurbZoningInstance 2 (Fin 3) ZoneType :=
    { val := fun _ _ i ↦ match i with | .pp => 0 | .cv => 5 | .bus => 5
      changeBound := 2, lower := fun _ ↦ 1, upper := fun _ ↦ 3, distMat := 0, regWeight := 1 }
  let d : CurbDualMultipliers 2 ZoneType :=
    { nu := fun _ ↦ 0, lamUpper := fun _ _ ↦ 0
      lamLower := fun _ i ↦ match i with | .pp => 5 | .cv => 0 | .bus => 0, mu := 30 }
  let u : Fin 2 → Fin 3 → ZoneType → ℝ := oneHotOfAssign (fun _ ↦ assignPerm0)
  have htype : ∀ k i, typeCount u k i = 1 := fun _ i ↦ typeCount_of_eq_perm (.inl rfl) i
  have hch : ∀ k, stepChangeCount u k = 0 := fun k ↦ stepChangeCount_const assignPerm0 k
  have hfeas : P.IsPureBinaryFeasible u :=
    isPureBinaryFeasible_const_perm (.inl rfl) (by norm_num [P])
      (fun _ ↦ by norm_num [P]) (fun _ ↦ by norm_num [P])
  have hval : P.totalUtility u = 20 := by
    simp only [u, CurbZoningInstance.totalUtility_def, P.curbUtility_oneHotOfAssign,
      Fin.sum_univ_two, Fin.sum_univ_three, P, assignPerm0]
    norm_num
  refine ⟨P, d, u, by norm_num [P], by norm_num [P], rfl, hfeas, ?_, ?_, ?_, ?_⟩
  · rw [toLinkingVec_nonneg_iff]
    exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ i ↦ by cases i <;> norm_num [d]⟩
  · rw [hval, dwDualObj_def, sum_curbLinkingIdx]
    simp only [sum_fin_two_sub_one, Fin.sum_univ_two, sum_zoneType,
      CurbDualMultipliers.toLinkingVec_change, CurbDualMultipliers.toLinkingVec_upper,
      CurbDualMultipliers.toLinkingVec_lower, P.curbLinkingRhs_change, P.curbLinkingRhs_upper,
      P.curbLinkingRhs_lower, P, d]
    norm_num
  · rw [curbDWReducedCost_eq, hval]
    simp only [htype, hch, sum_fin_two_sub_one, Fin.sum_univ_two, sum_zoneType, d]; norm_num
  · rw [hval]
    simp only [htype, hch, sum_fin_two_sub_one, Fin.sum_univ_two, sum_zoneType, d]; norm_num

/-- **Discrepancy 1 counterexample (`eq:MIP_local`, lines 258 & 270)**:
on a feasible multi-period 3-curb instance `CurbZoningInstance 2 (Fin 3) ZoneType` with
`0 ≤ P.changeBound`, `0 ≤ P.regWeight`, `∀ i, 1 ≤ P.lower i`, and positive switching multiplier
`0 < d.nu 0`, the exact local pricing objective `curbLocalSubproblemObj` at curb `0` strictly
prefers a feasible schedule `uStay` over a binary one-hot switching schedule `uSwitch` violating
`SatisfiesChangeBound`, whereas the paper's displayed local subproblem expression (with
`- ∑_k ∑_i ν_k u_{k+1, 0}^{(i)}`) strictly prefers `uSwitch` over `uStay`. -/
theorem counterexample_switching_dual_const :
    ∃ (P : CurbZoningInstance 2 (Fin 3) ZoneType) (d : CurbDualMultipliers 2 ZoneType)
      (uStay uSwitch : Fin 2 → Fin 3 → ZoneType → ℝ),
      0 ≤ P.changeBound ∧ 0 ≤ P.regWeight ∧ (∀ i : ZoneType, 1 ≤ P.lower i) ∧
      P.IsPureBinaryFeasible uStay ∧ IsBinaryOneHot uSwitch ∧ ¬ P.SatisfiesChangeBound uSwitch ∧
      (∀ idx, 0 ≤ d.toLinkingVec idx) ∧ 0 < d.nu 0 ∧
      curbLocalSubproblemObj P d 0 (fun k i ↦ uSwitch k 0 i) <
        curbLocalSubproblemObj P d 0 (fun k i ↦ uStay k 0 i) ∧
      ((∑ k : Fin 2, P.curbUtility uStay k 0) -
        (∑ k : Fin 2, ∑ i : ZoneType, d.lamUpper k i * uStay k 0 i) -
        (∑ k : Fin 2, ∑ i : ZoneType, d.lamLower k i * uStay k 0 i) -
        (∑ k : Fin (2 - 1), ∑ i : ZoneType, d.nu k * uStay ⟨k.1 + 1, by omega⟩ 0 i)) <
      ((∑ k : Fin 2, P.curbUtility uSwitch k 0) -
        (∑ k : Fin 2, ∑ i : ZoneType, d.lamUpper k i * uSwitch k 0 i) -
        (∑ k : Fin 2, ∑ i : ZoneType, d.lamLower k i * uSwitch k 0 i) -
        (∑ k : Fin (2 - 1), ∑ i : ZoneType, d.nu k * uSwitch ⟨k.1 + 1, by omega⟩ 0 i)) := by
  let P : CurbZoningInstance 2 (Fin 3) ZoneType :=
    { val := fun k _ i ↦
        if k = 0 then (match i with | .pp => 5 | .cv => 5 | .bus => 5)
        else (match i with | .pp => 0 | .cv => 5 | .bus => 0)
      changeBound := 1, lower := fun _ ↦ 1, upper := fun _ ↦ 3, distMat := 0, regWeight := 1 }
  let d : CurbDualMultipliers 2 ZoneType :=
    { nu := fun _ ↦ 10, lamUpper := fun _ _ ↦ 0, lamLower := fun _ _ ↦ 0, mu := 5 }
  let uStay : Fin 2 → Fin 3 → ZoneType → ℝ := oneHotOfAssign (fun _ ↦ assignPerm0)
  let uSwitch : Fin 2 → Fin 3 → ZoneType → ℝ := oneHotOfAssign assignSwap01
  have hStayFeas : P.IsPureBinaryFeasible uStay :=
    isPureBinaryFeasible_const_perm (.inl rfl) (by norm_num [P])
      (fun _ ↦ by norm_num [P]) (fun _ ↦ by norm_num [P])
  have hSwitchNotCh : ¬ P.SatisfiesChangeBound uSwitch := by
    intro h
    have h0 : stepChangeCount (oneHotOfAssign assignSwap01) ⟨0, by omega⟩ ≤ P.changeBound :=
      (P.satisfiesChangeBound_iff.mp h) ⟨0, by omega⟩
    rw [stepChangeCount_assignSwap01] at h0; norm_num [P] at h0
  have hp0 : assignPerm0 0 = .pp := rfl
  have hp1 : assignPerm1 0 = .cv := rfl
  have hs0 : assignSwap01 0 = assignPerm0 := rfl
  have hs1 : assignSwap01 1 = assignPerm1 := rfl
  refine ⟨P, d, uStay, uSwitch, by norm_num [P], by norm_num [P], fun _ ↦ by norm_num [P],
    hStayFeas, isBinaryOneHot_oneHotOfAssign _, hSwitchNotCh, ?_, by norm_num [d], ?_, ?_⟩
  · rw [toLinkingVec_nonneg_iff]
    exact ⟨fun _ ↦ by norm_num [d], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  · simp only [curbLocalSubproblemObj_def, sum_fin_two_sub_one, Fin.sum_univ_two, sum_zoneType,
      P, d, uStay, uSwitch, hs0, hs1, hp0, hp1, oneHotOfAssign_apply]
    norm_num [hs0, hs1, hp0, hp1]
  · rw [paperSwitchingDualTerm_eq_const (isBinaryOneHot_iff.mp (isBinaryOneHot_oneHotOfAssign _)).2,
      paperSwitchingDualTerm_eq_const (isBinaryOneHot_iff.mp (isBinaryOneHot_oneHotOfAssign _)).2]
    simp only [uStay, uSwitch, P.curbUtility_oneHotOfAssign, sum_fin_two_sub_one, Fin.sum_univ_two,
      P, d, hs0, hs1, hp0, hp1, zero_mul, Finset.sum_const_zero]
    norm_num

/-- **Discrepancy 2 counterexample (reduced-cost sign convention, line 274)**:
for a maximization curb-zoning master LP on a feasible multi-period 3-curb instance
`CurbZoningInstance 2 (Fin 3) ZoneType` with three feasible schedules `U : Fin 3 → ...`, restricted
optimal weight `Pi.single 0 1` on `{0}`, and nonnegative dual `d` achieving `dwDualObj = masterObj`,
the strictly improving column `U 1` has strictly positive reduced cost `> 0` (not `< 0`), whereas
the strictly worse column `U 2` has strictly negative reduced cost `< 0`. -/
theorem counterexample_reducedCost_sign_convention :
    ∃ (P : CurbZoningInstance 2 (Fin 3) ZoneType)
      (U : Fin 3 → Fin 2 → Fin 3 → ZoneType → ℝ) (d : CurbDualMultipliers 2 ZoneType),
      0 ≤ P.changeBound ∧ 0 ≤ P.regWeight ∧ (∀ i : ZoneType, 1 ≤ P.lower i) ∧
      (∀ q, P.IsPureBinaryFeasible (U q)) ∧ (∀ idx, 0 ≤ d.toLinkingVec idx) ∧
      IsDWRestrictedOptimal (fun q ↦ P.totalUtility (U q))
        (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs {0} (Pi.single 0 1) ∧
      dwDualObj P.curbLinkingRhs d.toLinkingVec d.mu =
        masterObj (fun q ↦ P.totalUtility (U q)) (Pi.single 0 1) ∧
      0 < curbDWReducedCost P d (U 1) ∧ curbDWReducedCost P d (U 2) < 0 ∧
      P.totalUtility (U 0) < P.totalUtility (U 1) ∧
      P.totalUtility (U 2) < P.totalUtility (U 0) := by
  let P : CurbZoningInstance 2 (Fin 3) ZoneType :=
    { val := fun _ j i ↦
        if j = 0 then (match i with | .pp => 0 | .cv => 5 | .bus => -3) else 0
      changeBound := 2, lower := fun _ ↦ 1, upper := fun _ ↦ 1, distMat := 0, regWeight := 1 }
  let U : Fin 3 → Fin 2 → Fin 3 → ZoneType → ℝ := fun q ↦
    if q = 0 then oneHotOfAssign (fun _ ↦ assignPerm0)
    else if q = 1 then oneHotOfAssign (fun _ ↦ assignPerm1)
    else oneHotOfAssign (fun _ ↦ assignPerm2)
  let d : CurbDualMultipliers 2 ZoneType :=
    { nu := fun _ ↦ 0, lamUpper := fun _ _ ↦ 0, lamLower := fun _ _ ↦ 0, mu := 0 }
  have hfeasAll : ∀ q : Fin 3, P.IsPureBinaryFeasible (U q) := fun q ↦ by
    fin_cases q
    · exact isPureBinaryFeasible_const_perm (.inl rfl)
        (by norm_num [P]) (fun _ ↦ by norm_num [P]) (fun _ ↦ by norm_num [P])
    · exact isPureBinaryFeasible_const_perm (.inr (.inl rfl))
        (by norm_num [P]) (fun _ ↦ by norm_num [P]) (fun _ ↦ by norm_num [P])
    · exact isPureBinaryFeasible_const_perm (.inr (.inr rfl))
        (by norm_num [P]) (fun _ ↦ by norm_num [P]) (fun _ ↦ by norm_num [P])
  have hval0 : P.totalUtility (U 0) = 0 := by
    change P.totalUtility (oneHotOfAssign (fun _ ↦ assignPerm0)) = 0
    simp only [CurbZoningInstance.totalUtility_def, P.curbUtility_oneHotOfAssign,
      Fin.sum_univ_two, Fin.sum_univ_three, P, assignPerm0]; norm_num
  have hval1 : P.totalUtility (U 1) = 10 := by
    change P.totalUtility (oneHotOfAssign (fun _ ↦ assignPerm1)) = 10
    simp only [CurbZoningInstance.totalUtility_def, P.curbUtility_oneHotOfAssign,
      Fin.sum_univ_two, Fin.sum_univ_three, P, assignPerm1]; norm_num
  have hval2 : P.totalUtility (U 2) = -6 := by
    change P.totalUtility (oneHotOfAssign (fun _ ↦ assignPerm2)) = -6
    simp only [CurbZoningInstance.totalUtility_def, P.curbUtility_oneHotOfAssign,
      Fin.sum_univ_two, Fin.sum_univ_three, P, assignPerm2]; norm_num
  have hRmpFeas : IsDWRestrictedFeasible (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs
      {0} (Pi.single 0 1) := by
    refine ⟨(isDWMasterFeasible_single_iff _ _ 0).mpr ?_, fun q hq ↦ ?_⟩
    · have h0 := P.isPureBinaryFeasible_iff.mp (hfeasAll 0)
      exact (curbLinkingRes_le_rhs_iff P (U 0)).mpr ⟨h0.2.1, h0.2.2⟩
    · exact Pi.single_eq_of_ne (by simpa using hq) _
  have hRmpOpt : IsDWRestrictedOptimal (fun q ↦ P.totalUtility (U q))
      (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs {0} (Pi.single 0 1) := by
    refine ⟨hRmpFeas, fun z' hz' ↦ ?_⟩
    have hz1 : z' 1 = 0 := hz'.eq_zero_of_notMem (by decide)
    have hz2 : z' 2 = 0 := hz'.eq_zero_of_notMem (by decide)
    rw [masterObj_single, masterObj_def, Fin.sum_univ_three, hz1, hz2, hval0]; norm_num
  have hDualZero : dwDualObj P.curbLinkingRhs d.toLinkingVec d.mu = 0 := by
    simp [sum_curbLinkingIdx, d]
  refine ⟨P, U, d, by norm_num [P], by norm_num [P], fun _ ↦ by norm_num [P], hfeasAll, ?_,
    hRmpOpt, ?_, ?_, ?_, by linarith, by linarith⟩
  · rw [toLinkingVec_nonneg_iff]; exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  · rw [hDualZero, masterObj_single, hval0]
  · rw [curbDWReducedCost_eq, hval1]; simp [d]
  · rw [curbDWReducedCost_eq, hval2]; simp [d]

/-- **Discrepancy 3 counterexample (`eq:diff_constraint` vs. linearized master)**:
on a feasible 3-curb instance `CurbZoningInstance 2 (Fin 3) ZoneType` (`P.lower = fun _ ↦ 1`,
`P.upper = fun _ ↦ 1`, `P.changeBound = 2`), taking `z = (1/2, 1/2)` over two opposite feasible
switching schedules `U 0` (`(pp, cv, bus) → (cv, pp, bus)`) and `U 1`
(`(cv, pp, bus) → (pp, cv, bus)`) yields a time-constant convex combination `curbDWCombined U z`
with `stepChangeCount = 0`, whereas the linearized Dantzig–Wolfe master usage equals `2`. -/
theorem counterexample_nonlinear_change_convex_gap :
    ∃ (P : CurbZoningInstance 2 (Fin 3) ZoneType)
      (U : Fin 2 → Fin 2 → Fin 3 → ZoneType → ℝ) (z : Fin 2 → ℝ),
      0 ≤ P.regWeight ∧ P.lower = (fun _ ↦ 1) ∧ P.upper = (fun _ ↦ 1) ∧ P.changeBound = 2 ∧
      (∀ q, P.IsPureBinaryFeasible (U q)) ∧ IsSimplexWeight z ∧
      stepChangeCount (curbDWCombined U z) ⟨0, by omega⟩ = 0 ∧
      masterUsage (fun q ↦ curbLinkingRes (U q)) z (.change ⟨0, by omega⟩) = 2 := by
  let P : CurbZoningInstance 2 (Fin 3) ZoneType :=
    { val := fun _ _ _ ↦ 1
      changeBound := 2, lower := fun _ ↦ 1, upper := fun _ ↦ 1, distMat := 0, regWeight := 1 }
  let U : Fin 2 → Fin 2 → Fin 3 → ZoneType → ℝ := fun q ↦
    if q = 0 then oneHotOfAssign assignSwap01 else oneHotOfAssign assignSwap10
  let z : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  have hfeas : ∀ q : Fin 2, P.IsPureBinaryFeasible (U q) := fun q ↦ by
    fin_cases q
    · exact isPureBinaryFeasible_swap (.inl rfl)
        (by norm_num [P]) (fun _ ↦ by norm_num [P]) (fun _ ↦ by norm_num [P])
    · exact isPureBinaryFeasible_swap (.inr rfl)
        (by norm_num [P]) (fun _ ↦ by norm_num [P]) (fun _ ↦ by norm_num [P])
  have hU0 : U 0 = oneHotOfAssign assignSwap01 := rfl
  have hU1 : U 1 = oneHotOfAssign assignSwap10 := rfl
  have hconst : ∀ j i, curbDWCombined U z 1 j i = curbDWCombined U z 0 j i := fun j i ↦ by
    rw [curbDWCombined_def, Fin.sum_univ_two, curbDWCombined_def, Fin.sum_univ_two, hU0, hU1]
    have ha01_0 : assignSwap01 0 = assignPerm0 := rfl
    have ha01_1 : assignSwap01 1 = assignPerm1 := rfl
    have ha10_0 : assignSwap10 0 = assignPerm1 := rfl
    have ha10_1 : assignSwap10 1 = assignPerm0 := rfl
    simp only [oneHotOfAssign_apply, ha01_0, ha01_1, ha10_0, ha10_1, z]; ring
  refine ⟨P, U, z, by norm_num [P], rfl, rfl, rfl, hfeas, ?_, ?_, ?_⟩
  · exact ⟨fun _ ↦ by norm_num [z], by simp only [Fin.sum_univ_two, z]; norm_num⟩
  · rw [stepChangeCount_def]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    change ((1 : ℝ) / 2) * |curbDWCombined U z 1 j i - curbDWCombined U z 0 j i| = 0
    rw [hconst j i, sub_self, abs_zero, mul_zero]
  · rw [masterUsage_def, Fin.sum_univ_two, curbLinkingRes_change, curbLinkingRes_change,
      hU0, hU1, stepChangeCount_assignSwap01, stepChangeCount_assignSwap10]
    norm_num [z]

/-- **Discrepancy 4 counterexample (missing outer sum over curbs in reduced cost, lines 269–271)**:
on a feasible multi-period 3-curb instance `CurbZoningInstance 2 (Fin 3) ZoneType` with nonzero
convexity multiplier `d.mu ≠ 0`, subtracting `d.mu` inside each per-curb pricing subproblem before
summing over `j : Fin 3` differs strictly from the true global reduced cost `curbDWReducedCost`. -/
theorem counterexample_reducedCost_missing_curb_sum :
    ∃ (P : CurbZoningInstance 2 (Fin 3) ZoneType)
      (d : CurbDualMultipliers 2 ZoneType) (u : Fin 2 → Fin 3 → ZoneType → ℝ),
      0 ≤ P.changeBound ∧ 0 ≤ P.regWeight ∧ (∀ i : ZoneType, 1 ≤ P.lower i) ∧
      P.IsPureBinaryFeasible u ∧ (∀ idx, 0 ≤ d.toLinkingVec idx) ∧ d.mu ≠ 0 ∧
      (∑ j : Fin 3, (curbLocalSubproblemObj P d j (fun k i ↦ u k j i) - d.mu)) ≠
        curbDWReducedCost P d u := by
  let P : CurbZoningInstance 2 (Fin 3) ZoneType :=
    { val := fun _ _ _ ↦ 0
      changeBound := 2, lower := fun _ ↦ 1, upper := fun _ ↦ 3, distMat := 0, regWeight := 1 }
  let d : CurbDualMultipliers 2 ZoneType :=
    { nu := fun _ ↦ 0, lamUpper := fun _ _ ↦ 0, lamLower := fun _ _ ↦ 0, mu := 6 }
  let u : Fin 2 → Fin 3 → ZoneType → ℝ := oneHotOfAssign (fun _ ↦ assignPerm0)
  have hfeas : P.IsPureBinaryFeasible u :=
    isPureBinaryFeasible_const_perm (.inl rfl) (by norm_num [P])
      (fun _ ↦ by norm_num [P]) (fun _ ↦ by norm_num [P])
  refine ⟨P, d, u, by norm_num [P], by norm_num [P], fun _ ↦ by norm_num [P], hfeas, ?_,
    by norm_num [d], ?_⟩
  · rw [toLinkingVec_nonneg_iff]; exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  · intro heq
    have hdiff := sum_perCurbReducedCost_sub_curbDWReducedCost P d u
    rw [heq, sub_self, Fintype.card_fin] at hdiff
    norm_num [d] at hdiff

end SectionVDiscrepancies

/-! ### 3. Joint non-degenerate intended-domain benchmark -/

section IntendedDomainBenchmark

/-- **Joint intended-domain curb-zoning benchmark**: explicit multi-period, 3-curb, 3-zone-type
instance `P : CurbZoningInstance 2 (Fin 3) ZoneType` with strictly positive spatial regularization
weight `0 < P.regWeight`, nonzero pairwise curb distance matrix `P.distMat ≠ 0`, strictly positive
switching budget `0 < P.changeBound`, and simultaneous positive lower bounds `∀ i, 1 ≤ P.lower i`
across all three zone types (`pp`, `cv`, `bus`), together with pure-binary feasible schedules `U`
including an actively switching schedule `0 < stepChangeCount (U 1) 0`, simultaneously attaining a
global regularized MIP optimum and a zero-gap Dantzig–Wolfe primal-dual optimum pair. -/
theorem exists_intendedDomain_curbZoning_benchmark :
    ∃ (P : CurbZoningInstance 2 (Fin 3) ZoneType)
      (U : Fin 2 → Fin 2 → Fin 3 → ZoneType → ℝ),
      0 < P.regWeight ∧ P.distMat ≠ 0 ∧ 0 < P.changeBound ∧ (∀ i : ZoneType, 1 ≤ P.lower i) ∧
      (∀ q : Fin 2, P.IsPureBinaryFeasible (U q)) ∧ 0 < stepChangeCount (U 1) ⟨0, by omega⟩ ∧
      (∃ uStar, P.IsMIPOptimal uStar (P.distQuadForm uStar)) ∧
      (∃ (z : Fin 2 → ℝ) (d : CurbDualMultipliers 2 ZoneType),
        IsDWMasterOptimal (fun q ↦ P.totalUtility (U q))
          (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs z ∧
        IsDWDualOptimal (fun q ↦ P.totalUtility (U q))
          (fun q ↦ curbLinkingRes (U q)) P.curbLinkingRhs d.toLinkingVec d.mu ∧
        masterObj (fun q ↦ P.totalUtility (U q)) z =
          dwDualObj P.curbLinkingRhs d.toLinkingVec d.mu) := by
  let P : CurbZoningInstance 2 (Fin 3) ZoneType :=
    { val := fun k j i ↦
        if k = 0 then (match i with | .pp => 3 | .cv => 2 | .bus => 1)
        else (if j = 0 then 4 else 2)
      changeBound := 2, lower := fun _ ↦ 1, upper := fun _ ↦ 2
      distMat := Matrix.of fun j₁ j₂ ↦ if j₁ = j₂ then 0 else 1, regWeight := (1 : ℝ) / 2 }
  let U : Fin 2 → Fin 2 → Fin 3 → ZoneType → ℝ := fun q ↦
    if q = 0 then oneHotOfAssign (fun _ ↦ assignPerm0) else oneHotOfAssign assignSwap01
  have hdistNe : P.distMat ≠ 0 := by
    intro hzero
    have h01 : P.distMat 0 1 = 0 := by rw [hzero]; rfl
    norm_num [P] at h01
  have hfeas : ∀ q : Fin 2, P.IsPureBinaryFeasible (U q) := fun q ↦ by
    fin_cases q
    · exact isPureBinaryFeasible_const_perm (.inl rfl)
        (by norm_num [P]) (fun _ ↦ by norm_num [P]) (fun _ ↦ by norm_num [P])
    · exact isPureBinaryFeasible_swap (.inl rfl)
        (by norm_num [P]) (fun _ ↦ by norm_num [P]) (fun _ ↦ by norm_num [P])
  have hswPos : 0 < stepChangeCount (U 1) ⟨0, by omega⟩ := by
    have hU1 : U 1 = oneHotOfAssign assignSwap01 := rfl
    rw [hU1, stepChangeCount_assignSwap01]; norm_num
  refine ⟨P, U, by norm_num [P], hdistNe, by norm_num [P], fun _ ↦ by norm_num [P], hfeas, hswPos,
    P.exists_isMIPOptimal_of_feasible (by norm_num [P]) ⟨U 0, hfeas 0⟩, ?_⟩
  refine curbDW_strong_duality ⟨Pi.single 0 1, ?_⟩
  rw [isDWMasterFeasible_single_iff]
  have h0 := P.isPureBinaryFeasible_iff.mp (hfeas 0)
  exact (curbLinkingRes_le_rhs_iff P (U 0)).mpr ⟨h0.2.1, h0.2.2⟩

end IntendedDomainBenchmark

end Papers.arxiv_2207_10232
