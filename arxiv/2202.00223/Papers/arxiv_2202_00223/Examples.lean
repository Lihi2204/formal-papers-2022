module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.InvariantSets
public import Papers.arxiv_2202_00223.Stability
public import Papers.arxiv_2202_00223.Synchronous
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flagship 42-Agent Population Example (Section 3)

This module formalizes Example 1 (, Section 3 , Tables 1 &
2) of Pouria Ramazi and Mohammad Hossein Roohi (`arXiv:2202.00223v1`, `arXiv:2202.00223`) under
standard Lean axioms:

* `examplePop`: the 42-agent population with four anticoordinator types (`nAnti = (4, 3, 1, 3)`,
  `tauAnti = (18, 9, 8, 7)`) and five coordinator types (`nCoord = (3, 2, 10, 1, 15)`,
  `tauCoord = (5, 10, 14, 19, 25)`), together with its temper and size API.
* `tab1State`, `tab1Activation`, `tab1PeriodicTraj`, `isTrajectory_tab1PeriodicTraj`: the 16-step
  cyclic trajectory in Table 1 revisiting $\mathbf{x}(1) = \mathbf{x}(5) =
  \mathbf{x}(17)$ inside $\mathcal{I}_{1,5,3,1}$.
* `tab2State0`–`tab2State3`, `isMinimalPosInvariant_tab2Set`: the 4-state cycle of Table 2
  proven to be a minimal positively invariant set.
* `exampleEquil`, `isEquilibrium_exampleEquil`, `ISet_example_equil`: the asynchronous equilibrium
  $\mathbf{x}^* = (0,0,0,0 \mid 15,1,10,2,3)$ coinciding with $\mathcal{I}_{0,1,6,5}$.
-/

public section

namespace Papers.arxiv_2202_00223

/-! ### Section 3: The 42-Agent Population `examplePop` and State Constructor -/

/-- The 42-agent heterogeneous population with four anticoordinator types of sizes `(4, 3, 1, 3)`
and tempers `(18, 9, 8, 7)` and five coordinator types of sizes `(3, 2, 10, 1, 15)` and tempers
`(5, 10, 14, 19, 25)`. -/
@[expose] noncomputable def examplePop : Population where
  b := 4
  b' := 5
  hb := by decide
  hb' := by decide
  nAnti i := match i.val with | 0 => 4 | 1 => 3 | 2 => 1 | _ => 3
  nCoord j := match j.val with | 0 => 3 | 1 => 2 | 2 => 10 | 3 => 1 | _ => 15
  hnAnti i := by fin_cases i <;> decide
  hnCoord j := by fin_cases j <;> decide
  tauAnti i := match i.val with | 0 => 18 | 1 => 9 | 2 => 8 | _ => 7
  tauCoord j := match j.val with | 0 => 5 | 1 => 10 | 2 => 14 | 3 => 19 | _ => 25
  tauAnti_strictAnti i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  tauCoord_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  tauAnti_mem_Icc i := by
    have hsum : ((∑ k : Fin 4, (match k.val with | 0 => 4 | 1 => 3 | 2 => 1 | _ => 3 : ℕ)) +
      (∑ l : Fin 5,
        (match l.val with | 0 => 3 | 1 => 2 | 2 => 10 | 3 => 1 | _ => 15 : ℕ))) = 42 := by decide
    rw [hsum]
    fin_cases i <;> simp <;> norm_num
  tauCoord_mem_Icc j := by
    have hsum : ((∑ k : Fin 4, (match k.val with | 0 => 4 | 1 => 3 | 2 => 1 | _ => 3 : ℕ)) +
      (∑ l : Fin 5,
        (match l.val with | 0 => 3 | 1 => 2 | 2 => 10 | 3 => 1 | _ => 15 : ℕ))) = 42 := by decide
    rw [hsum]
    fin_cases j <;> simp <;> norm_num

theorem examplePop_b : examplePop.b = 4 := rfl

theorem examplePop_b' : examplePop.b' = 5 := rfl

/-- Total agent count of `examplePop` equals `42`. -/
theorem examplePop_totalPop : examplePop.totalPop = 42 := by
  decide

theorem examplePop_nAnti_vals :
    examplePop.nAnti ⟨0, by decide⟩ = 4 ∧ examplePop.nAnti ⟨1, by decide⟩ = 3 ∧
    examplePop.nAnti ⟨2, by decide⟩ = 1 ∧ examplePop.nAnti ⟨3, by decide⟩ = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem examplePop_nCoord_vals :
    examplePop.nCoord ⟨0, by decide⟩ = 3 ∧ examplePop.nCoord ⟨1, by decide⟩ = 2 ∧
    examplePop.nCoord ⟨2, by decide⟩ = 10 ∧ examplePop.nCoord ⟨3, by decide⟩ = 1 ∧
    examplePop.nCoord ⟨4, by decide⟩ = 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem examplePop_tauAnti_vals :
    examplePop.tauAnti ⟨0, by decide⟩ = 18 ∧ examplePop.tauAnti ⟨1, by decide⟩ = 9 ∧
    examplePop.tauAnti ⟨2, by decide⟩ = 8 ∧ examplePop.tauAnti ⟨3, by decide⟩ = 7 := by
  dsimp [examplePop]; refine ⟨rfl, rfl, rfl, rfl⟩

theorem examplePop_tauCoord_vals :
    examplePop.tauCoord ⟨0, by decide⟩ = 5 ∧ examplePop.tauCoord ⟨1, by decide⟩ = 10 ∧
    examplePop.tauCoord ⟨2, by decide⟩ = 14 ∧ examplePop.tauCoord ⟨3, by decide⟩ = 19 ∧
    examplePop.tauCoord ⟨4, by decide⟩ = 25 := by
  dsimp [examplePop]; refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Anticoordinator temper floors of `examplePop` (`18 > 9 > 8 > 7`) are strictly decreasing. -/
theorem examplePop_tauFloorStrictAnti : TauFloorStrictAnti examplePop := by
  intro i hi
  fin_cases i
  · simp at hi
  · change ⌊(9 : ℝ)⌋ < ⌊(18 : ℝ)⌋; norm_num
  · change ⌊(8 : ℝ)⌋ < ⌊(9 : ℝ)⌋; norm_num
  · change ⌊(7 : ℝ)⌋ < ⌊(8 : ℝ)⌋; norm_num

/-- Construct a state of `examplePop` from 1-based type counts `(a1, a2, a3, a4)` for
anticoordinators and `(c1, c2, c3, c4, c5)` for coordinators. -/
@[expose] def mkExampleState (a1 a2 a3 a4 c1 c2 c3 c4 c5 : ℕ)
    (ha1 : a1 ≤ 4 := by omega) (ha2 : a2 ≤ 3 := by omega)
    (ha3 : a3 ≤ 1 := by omega) (ha4 : a4 ≤ 3 := by omega)
    (hc1 : c1 ≤ 3 := by omega) (hc2 : c2 ≤ 2 := by omega)
    (hc3 : c3 ≤ 10 := by omega) (hc4 : c4 ≤ 1 := by omega)
    (hc5 : c5 ≤ 15 := by omega) : State examplePop where
  xAnti i := match i.val with | 0 => a1 | 1 => a2 | 2 => a3 | _ => a4
  xCoord j := match j.val with | 0 => c1 | 1 => c2 | 2 => c3 | 3 => c4 | _ => c5
  hxAnti i := by fin_cases i <;> dsimp [examplePop] <;> omega
  hxCoord j := by fin_cases j <;> dsimp [examplePop] <;> omega

theorem mkExampleState_xAnti_vals (a1 a2 a3 a4 c1 c2 c3 c4 c5 : ℕ)
    (ha1 : a1 ≤ 4) (ha2 : a2 ≤ 3) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 3)
    (hc1 : c1 ≤ 3) (hc2 : c2 ≤ 2) (hc3 : c3 ≤ 10) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 15) :
    (mkExampleState a1 a2 a3 a4 c1 c2 c3 c4 c5 ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc5).xAnti
        ⟨0, by decide⟩ = a1 ∧
    (mkExampleState a1 a2 a3 a4 c1 c2 c3 c4 c5 ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc5).xAnti
        ⟨1, by decide⟩ = a2 ∧
    (mkExampleState a1 a2 a3 a4 c1 c2 c3 c4 c5 ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc5).xAnti
        ⟨2, by decide⟩ = a3 ∧
    (mkExampleState a1 a2 a3 a4 c1 c2 c3 c4 c5 ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc5).xAnti
        ⟨3, by decide⟩ = a4 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem mkExampleState_xCoord_vals (a1 a2 a3 a4 c1 c2 c3 c4 c5 : ℕ)
    (ha1 : a1 ≤ 4) (ha2 : a2 ≤ 3) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 3)
    (hc1 : c1 ≤ 3) (hc2 : c2 ≤ 2) (hc3 : c3 ≤ 10) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 15) :
    (mkExampleState a1 a2 a3 a4 c1 c2 c3 c4 c5 ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc5).xCoord
        ⟨0, by decide⟩ = c1 ∧
    (mkExampleState a1 a2 a3 a4 c1 c2 c3 c4 c5 ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc5).xCoord
        ⟨1, by decide⟩ = c2 ∧
    (mkExampleState a1 a2 a3 a4 c1 c2 c3 c4 c5 ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc5).xCoord
        ⟨2, by decide⟩ = c3 ∧
    (mkExampleState a1 a2 a3 a4 c1 c2 c3 c4 c5 ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc5).xCoord
        ⟨3, by decide⟩ = c4 ∧
    (mkExampleState a1 a2 a3 a4 c1 c2 c3 c4 c5 ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc5).xCoord
        ⟨4, by decide⟩ = c5 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp] theorem mkExampleState_numA (a1 a2 a3 a4 c1 c2 c3 c4 c5 : ℕ)
    (ha1 : a1 ≤ 4) (ha2 : a2 ≤ 3) (ha3 : a3 ≤ 1) (ha4 : a4 ≤ 3)
    (hc1 : c1 ≤ 3) (hc2 : c2 ≤ 2) (hc3 : c3 ≤ 10) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 15) :
    (mkExampleState a1 a2 a3 a4 c1 c2 c3 c4 c5
      ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc5).numA =
      a1 + a2 + a3 + a4 + (c1 + c2 + c3 + c4 + c5) := by
  rw [State.numA_def]
  change (∑ i : Fin 4, (match i.val with | 0 => a1 | 1 => a2 | 2 => a3 | _ => a4)) +
    (∑ j : Fin 5, (match j.val with | 0 => c1 | 1 => c2 | 2 => c3 | 3 => c4 | _ => c5)) = _
  simp [Fin.sum_univ_four, Fin.sum_univ_five]

theorem examplePop_tauAntiExt_vals :
    examplePop.tauAntiExt 0 = 42 ∧
    examplePop.tauAntiExt 1 = 18 ∧
    examplePop.tauAntiExt 2 = 9 ∧
    examplePop.tauAntiExt 3 = 8 ∧
    examplePop.tauAntiExt 4 = 7 ∧
    examplePop.tauAntiExt 5 = -2 := by
  refine ⟨by rw [Population.tauAntiExt_zero, examplePop_totalPop]; norm_num,
    by simpa [examplePop] using examplePop.tauAntiExt_succ ⟨0, by decide⟩,
    by simpa [examplePop] using examplePop.tauAntiExt_succ ⟨1, by decide⟩,
    by simpa [examplePop] using examplePop.tauAntiExt_succ ⟨2, by decide⟩,
    by simpa [examplePop] using examplePop.tauAntiExt_succ ⟨3, by decide⟩,
    examplePop.tauAntiExt_of_gt (by decide)⟩

theorem examplePop_tauCoordExt_vals :
    examplePop.tauCoordExt 0 = -2 ∧
    examplePop.tauCoordExt 1 = 5 ∧
    examplePop.tauCoordExt 2 = 10 ∧
    examplePop.tauCoordExt 3 = 14 ∧
    examplePop.tauCoordExt 4 = 19 ∧
    examplePop.tauCoordExt 5 = 25 ∧
    examplePop.tauCoordExt 6 = 44 := by
  refine ⟨examplePop.tauCoordExt_zero,
    by simpa [examplePop] using examplePop.tauCoordExt_succ ⟨0, by decide⟩,
    by simpa [examplePop] using examplePop.tauCoordExt_succ ⟨1, by decide⟩,
    by simpa [examplePop] using examplePop.tauCoordExt_succ ⟨2, by decide⟩,
    by simpa [examplePop] using examplePop.tauCoordExt_succ ⟨3, by decide⟩,
    by simpa [examplePop] using examplePop.tauCoordExt_succ ⟨4, by decide⟩,
    by rw [examplePop.tauCoordExt_of_gt (by decide), examplePop_totalPop]; norm_num⟩

theorem examplePop_floor_tauAntiExt :
    ⌊examplePop.tauAntiExt 0⌋ = 42 ∧
    ⌊examplePop.tauAntiExt 1⌋ = 18 ∧
    ⌊examplePop.tauAntiExt 2⌋ = 9 ∧
    ⌊examplePop.tauAntiExt 3⌋ = 8 ∧
    ⌊examplePop.tauAntiExt 4⌋ = 7 ∧
    ⌊examplePop.tauAntiExt 5⌋ = -2 := by
  rcases examplePop_tauAntiExt_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  rw [h0, h1, h2, h3, h4, h5]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem examplePop_ceil_tauCoordExt :
    ⌈examplePop.tauCoordExt 0⌉ = -2 ∧
    ⌈examplePop.tauCoordExt 1⌉ = 5 ∧
    ⌈examplePop.tauCoordExt 2⌉ = 10 ∧
    ⌈examplePop.tauCoordExt 3⌉ = 14 ∧
    ⌈examplePop.tauCoordExt 4⌉ = 19 ∧
    ⌈examplePop.tauCoordExt 5⌉ = 25 ∧
    ⌈examplePop.tauCoordExt 6⌉ = 44 := by
  rcases examplePop_tauCoordExt_vals with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  rw [h0, h1, h2, h3, h4, h5, h6]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

section PrivateHelpers

private lemma isValid_anti_A {P : Population} {x : State P} {i : Fin P.b}
    (h : 0 < x.xAnti i) : (⟨.anti i, .A⟩ : Activation P).IsValid x := h

private lemma isValid_anti_B {P : Population} {x : State P} {i : Fin P.b}
    (h : x.xAnti i < P.nAnti i) : (⟨.anti i, .B⟩ : Activation P).IsValid x := h

private lemma isValid_coord_A {P : Population} {x : State P} {j : Fin P.b'}
    (h : 0 < x.xCoord j) : (⟨.coord j, .A⟩ : Activation P).IsValid x := h

private lemma isValid_coord_B {P : Population} {x : State P} {j : Fin P.b'}
    (h : x.xCoord j < P.nCoord j) : (⟨.coord j, .B⟩ : Activation P).IsValid x := h

private lemma step_anti_B_eq {P : Population} (x y : State P) (i : Fin P.b)
    (hi : x.xAnti i < P.nAnti i) (ht : (x.numA : ℝ) ≤ P.tauAnti i)
    (hy : x.addAnti i hi = y) :
    step x ⟨.anti i, .B⟩ hi = y := by
  change (if Activation.nextStrategy x ⟨.anti i, .B⟩ = .A then x.addAnti i hi else x) = y
  rw [((lem_updateRule x).2.1 i).2.mpr ht]; simpa using hy

private lemma step_anti_A_eq {P : Population} (x y : State P) (i : Fin P.b)
    (hi : 0 < x.xAnti i) (ht : P.tauAnti i + 1 < (x.numA : ℝ))
    (hy : x.subAnti i hi = y) :
    step x ⟨.anti i, .A⟩ hi = y := by
  change (if Activation.nextStrategy x ⟨.anti i, .A⟩ = .B then x.subAnti i hi else x) = y
  rw [((lem_updateRule x).1 i hi).2.mpr ht]; simpa using hy

private lemma step_coord_B_eq {P : Population} (x y : State P) (j : Fin P.b')
    (hj : x.xCoord j < P.nCoord j) (ht : P.tauCoord j ≤ (x.numA : ℝ))
    (hy : x.addCoord j hj = y) :
    step x ⟨.coord j, .B⟩ hj = y := by
  change (if Activation.nextStrategy x ⟨.coord j, .B⟩ = .A then x.addCoord j hj else x) = y
  rw [((lem_updateRule x).2.2.2 j).1.mpr ht]; simpa using hy

private lemma step_coord_A_eq {P : Population} (x y : State P) (j : Fin P.b')
    (hj : 0 < x.xCoord j) (ht : (x.numA : ℝ) < P.tauCoord j + 1)
    (hy : x.subCoord j hj = y) :
    step x ⟨.coord j, .A⟩ hj = y := by
  change (if Activation.nextStrategy x ⟨.coord j, .A⟩ = .B then x.subCoord j hj else x) = y
  rw [((lem_updateRule x).2.2.1 j hj).2.mpr ht]; simpa using hy

private lemma isStep_self_of_anti_A {P : Population} (x : State P) (i : Fin P.b)
    (hi : 0 < x.xAnti i) (ht : (x.numA : ℝ) ≤ P.tauAnti i + 1) :
    IsStep x x := by
  refine ⟨⟨.anti i, .A⟩, hi, ?_⟩
  change (if Activation.nextStrategy x ⟨.anti i, .A⟩ = .B then x.subAnti i hi else x) = x
  have hA : Activation.nextStrategy x ⟨.anti i, .A⟩ = .A := ((lem_updateRule x).1 i hi).1.mpr ht
  rw [hA]
  rfl

end PrivateHelpers

/-! ### Section 3: Table 1 Trajectory, Table 2 Cycle, and Equilibrium `exampleEquil` -/

/-- Initial state $(4, 3, 0, 0 \mid 0, 0, 0, 0, 3)$ belonging to $\mathcal{I}_{1,5,3,1}$. -/
@[expose] def exampleInit0 : State examplePop :=
  mkExampleState 4 3 0 0 3 0 0 0 0

/-- The 17 states of the cyclic trajectory in $\mathcal{I}_{1,5,3,1}$, 0-indexed on `Fin 17`. -/
@[expose] def tab1State (k : Fin 17) : State examplePop :=
  match k.val with
  | 0 => mkExampleState 4 1 1 0 3 0 0 0 0
  | 1 => mkExampleState 4 2 1 0 3 0 0 0 0
  | 2 => mkExampleState 4 2 1 0 3 1 0 0 0
  | 3 => mkExampleState 4 1 1 0 3 1 0 0 0
  | 4 => mkExampleState 4 1 1 0 3 0 0 0 0
  | 5 => mkExampleState 4 2 1 0 3 0 0 0 0
  | 6 => mkExampleState 4 2 1 0 3 1 0 0 0
  | 7 => mkExampleState 4 2 1 0 3 2 0 0 0
  | 8 => mkExampleState 4 1 1 0 3 2 0 0 0
  | 9 => mkExampleState 4 0 1 0 3 2 0 0 0
  | 10 => mkExampleState 4 0 0 0 3 2 0 0 0
  | 11 => mkExampleState 4 0 0 0 3 1 0 0 0
  | 12 => mkExampleState 4 0 0 0 3 0 0 0 0
  | 13 => mkExampleState 4 0 0 1 3 0 0 0 0
  | 14 => mkExampleState 4 1 0 1 3 0 0 0 0
  | 15 => mkExampleState 4 1 0 0 3 0 0 0 0
  | _ => mkExampleState 4 1 1 0 3 0 0 0 0

/-- The 16 active agents generating the cyclic trajectory in $\mathcal{I}_{1,5,3,1}$,
0-indexed on `Fin 16`. -/
@[expose] def tab1Activation (k : Fin 16) : Activation examplePop :=
  match k.val with
  | 0 => ⟨.anti ⟨1, by decide⟩, .B⟩
  | 1 => ⟨.coord ⟨1, by decide⟩, .B⟩
  | 2 => ⟨.anti ⟨1, by decide⟩, .A⟩
  | 3 => ⟨.coord ⟨1, by decide⟩, .A⟩
  | 4 => ⟨.anti ⟨1, by decide⟩, .B⟩
  | 5 => ⟨.coord ⟨1, by decide⟩, .B⟩
  | 6 => ⟨.coord ⟨1, by decide⟩, .B⟩
  | 7 => ⟨.anti ⟨1, by decide⟩, .A⟩
  | 8 => ⟨.anti ⟨1, by decide⟩, .A⟩
  | 9 => ⟨.anti ⟨2, by decide⟩, .A⟩
  | 10 => ⟨.coord ⟨1, by decide⟩, .A⟩
  | 11 => ⟨.coord ⟨1, by decide⟩, .A⟩
  | 12 => ⟨.anti ⟨3, by decide⟩, .B⟩
  | 13 => ⟨.anti ⟨1, by decide⟩, .B⟩
  | 14 => ⟨.anti ⟨3, by decide⟩, .A⟩
  | _ => ⟨.anti ⟨2, by decide⟩, .B⟩

/-- Total $\mathtt{A}$-player counts `(9, 10, 11, 10, 9, 10, 11, 12, 11, 10, 9, 8, 7, 8, 9, 8, 9)`
across all 17 trajectory states in $\mathcal{I}_{1,5,3,1}$. -/
theorem tab1State_numA (k : Fin 17) :
    (tab1State k).numA =
      (![9, 10, 11, 10, 9, 10, 11, 12, 11, 10, 9, 8, 7, 8, 9, 8, 9] : Fin 17 → ℕ) k := by
  fin_cases k <;> decide

/-- Validity of each of the 16 activations along `tab1State`. -/
theorem tab1Activation_isValid (k : Fin 16) :
    (tab1Activation k).IsValid (tab1State k.castSucc) := by
  fin_cases k <;> dsimp only [Fin.castSucc_mk, tab1Activation]
  · exact isValid_anti_B (by decide)
  · exact isValid_coord_B (by decide)
  · exact isValid_anti_A (by decide)
  · exact isValid_coord_A (by decide)
  · exact isValid_anti_B (by decide)
  · exact isValid_coord_B (by decide)
  · exact isValid_coord_B (by decide)
  · exact isValid_anti_A (by decide)
  · exact isValid_anti_A (by decide)
  · exact isValid_anti_A (by decide)
  · exact isValid_coord_A (by decide)
  · exact isValid_coord_A (by decide)
  · exact isValid_anti_B (by decide)
  · exact isValid_anti_B (by decide)
  · exact isValid_anti_A (by decide)
  · exact isValid_anti_B (by decide)

/-- Exact one-step transitions for all 16 steps of `tab1State` under `tab1Activation`. -/
theorem tab1State_step (k : Fin 16) :
    step (tab1State k.castSucc) (tab1Activation k) (tab1Activation_isValid k) =
      tab1State k.succ := by
  fin_cases k <;> dsimp only [Fin.castSucc_mk, Fin.succ_mk, tab1Activation]
  · exact step_anti_B_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨0, by decide⟩).numA = 9 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_coord_B_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨1, by decide⟩).numA = 10 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_anti_A_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨2, by decide⟩).numA = 11 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_coord_A_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨3, by decide⟩).numA = 10 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_anti_B_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨4, by decide⟩).numA = 9 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_coord_B_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨5, by decide⟩).numA = 10 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_coord_B_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨6, by decide⟩).numA = 11 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_anti_A_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨7, by decide⟩).numA = 12 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_anti_A_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨8, by decide⟩).numA = 11 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_anti_A_eq _ _ ⟨2, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨9, by decide⟩).numA = 10 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_coord_A_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨10, by decide⟩).numA = 9 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_coord_A_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨11, by decide⟩).numA = 8 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_anti_B_eq _ _ ⟨3, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨12, by decide⟩).numA = 7 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_anti_B_eq _ _ ⟨1, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨13, by decide⟩).numA = 8 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_anti_A_eq _ _ ⟨3, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨14, by decide⟩).numA = 9 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)
  · exact step_anti_B_eq _ _ ⟨2, by decide⟩ (by decide)
      (by rw [show (tab1State ⟨15, by decide⟩).numA = 8 by decide]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)

/-- Every consecutive pair in `tab1State` is a valid asynchronous transition. -/
theorem tab1State_isStep (k : Fin 16) :
    IsStep (tab1State k.castSucc) (tab1State k.succ) :=
  ⟨tab1Activation k, tab1Activation_isValid k, tab1State_step k⟩

/-- State revisitations `tab1State 4 = tab1State 0` and `tab1State 16 = tab1State 0`. -/
theorem tab1State_revisit : tab1State 4 = tab1State 0 ∧ tab1State 16 = tab1State 0 :=
  ⟨by ext r <;> fin_cases r <;> rfl, by ext r <;> fin_cases r <;> rfl⟩

/-- Infinite 16-periodic trajectory realized by repeating `tab1State`. -/
@[expose] def tab1PeriodicTraj (t : ℕ) : State examplePop :=
  tab1State ⟨t % 16, Nat.lt_succ_of_lt (Nat.mod_lt t (by decide : 0 < 16))⟩

theorem tab1PeriodicTraj_def (t : ℕ) :
    tab1PeriodicTraj t =
      tab1State ⟨t % 16, Nat.lt_succ_of_lt (Nat.mod_lt t (by decide : 0 < 16))⟩ :=
  rfl

/-- Repeating the 16-step cycle of `tab1State` yields a valid infinite asynchronous trajectory. -/
theorem isTrajectory_tab1PeriodicTraj : IsTrajectory tab1PeriodicTraj := by
  intro t
  let r : Fin 16 := ⟨t % 16, Nat.mod_lt t (by decide : 0 < 16)⟩
  have hcur : tab1PeriodicTraj t = tab1State r.castSucc := by
    simp only [tab1PeriodicTraj]
    congr 1
  rw [hcur]
  by_cases h15 : t % 16 = 15
  · have hr : r.succ = (16 : Fin 17) := Fin.ext (by simp [r, h15])
    have hnext : tab1PeriodicTraj (t + 1) = tab1State 0 := by
      have hm : (t + 1) % 16 = 0 := by omega
      simp only [tab1PeriodicTraj]
      congr 1
      exact Fin.ext hm
    rw [hnext, ← tab1State_revisit.2, ← hr]
    exact tab1State_isStep r
  · have hm : (t + 1) % 16 = t % 16 + 1 := by omega
    have hnext : tab1PeriodicTraj (t + 1) = tab1State r.succ := by
      simp only [tab1PeriodicTraj]
      congr 1
      exact Fin.ext hm
    rw [hnext]
    exact tab1State_isStep r

/-- First state $(4, 0, 0, 0 \mid 0, 0, 10, 2, 3)$ of the 4-state invariant cycle. -/
@[expose] def tab2State0 : State examplePop := mkExampleState 4 0 0 0 3 2 10 0 0

/-- Second state $(4, 0, 0, 0 \mid 0, 1, 10, 2, 3)$ of the 4-state invariant cycle. -/
@[expose] def tab2State1 : State examplePop := mkExampleState 4 0 0 0 3 2 10 1 0

/-- Third state $(3, 0, 0, 0 \mid 0, 1, 10, 2, 3)$ of the 4-state invariant cycle. -/
@[expose] def tab2State2 : State examplePop := mkExampleState 3 0 0 0 3 2 10 1 0

/-- Fourth state $(3, 0, 0, 0 \mid 0, 0, 10, 2, 3)$ of the 4-state invariant cycle. -/
@[expose] def tab2State3 : State examplePop := mkExampleState 3 0 0 0 3 2 10 0 0

/-- Total $\mathtt{A}$-player counts `(19, 20, 19, 18)` of `tab2State0..3`. -/
theorem tab2State_numA :
    tab2State0.numA = 19 ∧ tab2State1.numA = 20 ∧
    tab2State2.numA = 19 ∧ tab2State3.numA = 18 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem isStep_tab2State0_tab2State1 : IsStep tab2State0 tab2State1 :=
  ⟨⟨.coord ⟨3, by decide⟩, .B⟩, isValid_coord_B (by decide),
    step_coord_B_eq _ _ ⟨3, by decide⟩ (by decide)
      (by rw [tab2State_numA.1]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)⟩

theorem isStep_tab2State1_tab2State2 : IsStep tab2State1 tab2State2 :=
  ⟨⟨.anti ⟨0, by decide⟩, .A⟩, isValid_anti_A (by decide),
    step_anti_A_eq _ _ ⟨0, by decide⟩ (by decide)
      (by rw [tab2State_numA.2.1]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)⟩

theorem isStep_tab2State2_tab2State3 : IsStep tab2State2 tab2State3 :=
  ⟨⟨.coord ⟨3, by decide⟩, .A⟩, isValid_coord_A (by decide),
    step_coord_A_eq _ _ ⟨3, by decide⟩ (by decide)
      (by rw [tab2State_numA.2.2.1]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)⟩

theorem isStep_tab2State3_tab2State0 : IsStep tab2State3 tab2State0 :=
  ⟨⟨.anti ⟨0, by decide⟩, .B⟩, isValid_anti_B (by decide),
    step_anti_B_eq _ _ ⟨0, by decide⟩ (by decide)
      (by rw [tab2State_numA.2.2.2]; dsimp [examplePop]; norm_num)
      (by ext r <;> fin_cases r <;> rfl)⟩

/-- From `tab2State0`, every asynchronous step either stays at `tab2State0` or advances to
`tab2State1`. -/
theorem isStep_tab2State0_iff (y : State examplePop) :
    IsStep tab2State0 y ↔ y = tab2State0 ∨ y = tab2State1 := by
  constructor
  · intro h
    have hnum := tab2State_numA.1
    rcases isStep_cases h with rfl | ⟨i, hi, ht, rfl⟩ | ⟨i, hi, ht, rfl⟩ |
        ⟨j, hj, ht, rfl⟩ | ⟨j, hj, ht, rfl⟩
    · exact Or.inl rfl
    · rw [hnum] at ht
      fin_cases i <;> [ (dsimp [examplePop] at ht; norm_num at ht);
        simp [tab2State0, mkExampleState] at hi; simp [tab2State0, mkExampleState] at hi;
        simp [tab2State0, mkExampleState] at hi ]
    · rw [hnum] at ht
      fin_cases i <;> [ simp [tab2State0, mkExampleState, examplePop] at hi;
        (dsimp [examplePop] at ht; norm_num at ht); (dsimp [examplePop] at ht; norm_num at ht);
        (dsimp [examplePop] at ht; norm_num at ht) ]
    · rw [hnum] at ht
      fin_cases j <;> [ (dsimp [examplePop] at ht; norm_num at ht);
        (dsimp [examplePop] at ht; norm_num at ht); (dsimp [examplePop] at ht; norm_num at ht);
        simp [tab2State0, mkExampleState] at hj; simp [tab2State0, mkExampleState] at hj ]
    · rw [hnum] at ht
      fin_cases j
      · simp [tab2State0, mkExampleState, examplePop] at hj
      · simp [tab2State0, mkExampleState, examplePop] at hj
      · simp [tab2State0, mkExampleState, examplePop] at hj
      · right; ext k <;> fin_cases k <;> rfl
      · dsimp [examplePop] at ht; norm_num at ht
  · rintro (rfl | rfl)
    · exact isStep_self_of_anti_A tab2State0 ⟨0, by decide⟩ (by decide)
        (by rw [tab2State_numA.1]; dsimp [examplePop]; norm_num)
    · exact isStep_tab2State0_tab2State1

/-- From `tab2State1`, every asynchronous step either stays at `tab2State1` or advances to
`tab2State2`. -/
theorem isStep_tab2State1_iff (y : State examplePop) :
    IsStep tab2State1 y ↔ y = tab2State1 ∨ y = tab2State2 := by
  constructor
  · intro h
    have hnum := tab2State_numA.2.1
    rcases isStep_cases h with rfl | ⟨i, hi, ht, rfl⟩ | ⟨i, hi, ht, rfl⟩ |
        ⟨j, hj, ht, rfl⟩ | ⟨j, hj, ht, rfl⟩
    · exact Or.inl rfl
    · fin_cases i
      · right; ext k <;> fin_cases k <;> rfl
      · simp [tab2State1, mkExampleState] at hi
      · simp [tab2State1, mkExampleState] at hi
      · simp [tab2State1, mkExampleState] at hi
    · rw [hnum] at ht
      fin_cases i <;> [ simp [tab2State1, mkExampleState, examplePop] at hi;
        (dsimp [examplePop] at ht; norm_num at ht); (dsimp [examplePop] at ht; norm_num at ht);
        (dsimp [examplePop] at ht; norm_num at ht) ]
    · rw [hnum] at ht
      fin_cases j <;> [ (dsimp [examplePop] at ht; norm_num at ht);
        (dsimp [examplePop] at ht; norm_num at ht); (dsimp [examplePop] at ht; norm_num at ht);
        (dsimp [examplePop] at ht; norm_num at ht); simp [tab2State1, mkExampleState] at hj ]
    · rw [hnum] at ht
      fin_cases j <;> [ simp [tab2State1, mkExampleState, examplePop] at hj;
        simp [tab2State1, mkExampleState, examplePop] at hj;
        simp [tab2State1, mkExampleState, examplePop] at hj;
        simp [tab2State1, mkExampleState, examplePop] at hj;
        (dsimp [examplePop] at ht; norm_num at ht) ]
  · rintro (rfl | rfl)
    · refine ⟨⟨.coord ⟨0, by decide⟩, .A⟩, isValid_coord_A (by decide), ?_⟩
      change (if Activation.nextStrategy tab2State1 ⟨.coord ⟨0, by decide⟩, .A⟩ = .B
        then tab2State1.subCoord ⟨0, by decide⟩ (by decide) else tab2State1) = tab2State1
      have hA : Activation.nextStrategy tab2State1 ⟨.coord ⟨0, by decide⟩, .A⟩ = .A :=
        ((lem_updateRule tab2State1).2.2.1 ⟨0, by decide⟩ (by decide)).1.mpr
          (by rw [tab2State_numA.2.1]; dsimp [examplePop]; norm_num)
      rw [hA]; rfl
    · exact isStep_tab2State1_tab2State2

/-- From `tab2State2`, every asynchronous step either stays at `tab2State2` or advances to
`tab2State3`. -/
theorem isStep_tab2State2_iff (y : State examplePop) :
    IsStep tab2State2 y ↔ y = tab2State2 ∨ y = tab2State3 := by
  constructor
  · intro h
    have hnum := tab2State_numA.2.2.1
    rcases isStep_cases h with rfl | ⟨i, hi, ht, rfl⟩ | ⟨i, _, ht, rfl⟩ |
        ⟨j, hj, ht, rfl⟩ | ⟨j, hj, ht, rfl⟩
    · exact Or.inl rfl
    · rw [hnum] at ht
      fin_cases i <;> [ (dsimp [examplePop] at ht; norm_num at ht);
        simp [tab2State2, mkExampleState] at hi; simp [tab2State2, mkExampleState] at hi;
        simp [tab2State2, mkExampleState] at hi ]
    · rw [hnum] at ht; fin_cases i <;> (dsimp [examplePop] at ht; norm_num at ht)
    · rw [hnum] at ht
      fin_cases j
      · dsimp [examplePop] at ht; norm_num at ht
      · dsimp [examplePop] at ht; norm_num at ht
      · dsimp [examplePop] at ht; norm_num at ht
      · right; ext k <;> fin_cases k <;> rfl
      · simp [tab2State2, mkExampleState] at hj
    · rw [hnum] at ht
      fin_cases j <;> [ simp [tab2State2, mkExampleState, examplePop] at hj;
        simp [tab2State2, mkExampleState, examplePop] at hj;
        simp [tab2State2, mkExampleState, examplePop] at hj;
        simp [tab2State2, mkExampleState, examplePop] at hj;
        (dsimp [examplePop] at ht; norm_num at ht) ]
  · rintro (rfl | rfl)
    · exact isStep_self_of_anti_A tab2State2 ⟨0, by decide⟩ (by decide)
        (by rw [tab2State_numA.2.2.1]; dsimp [examplePop]; norm_num)
    · exact isStep_tab2State2_tab2State3

/-- From `tab2State3`, every asynchronous step either stays at `tab2State3` or advances to
`tab2State0`. -/
theorem isStep_tab2State3_iff (y : State examplePop) :
    IsStep tab2State3 y ↔ y = tab2State3 ∨ y = tab2State0 := by
  constructor
  · intro h
    have hnum := tab2State_numA.2.2.2
    rcases isStep_cases h with rfl | ⟨i, hi, ht, rfl⟩ | ⟨i, _, ht, rfl⟩ |
        ⟨j, hj, ht, rfl⟩ | ⟨j, hj, ht, rfl⟩
    · exact Or.inl rfl
    · rw [hnum] at ht
      fin_cases i <;> [ (dsimp [examplePop] at ht; norm_num at ht);
        simp [tab2State3, mkExampleState] at hi; simp [tab2State3, mkExampleState] at hi;
        simp [tab2State3, mkExampleState] at hi ]
    · rw [hnum] at ht
      fin_cases i
      · right; ext k <;> fin_cases k <;> rfl
      · dsimp [examplePop] at ht; norm_num at ht
      · dsimp [examplePop] at ht; norm_num at ht
      · dsimp [examplePop] at ht; norm_num at ht
    · rw [hnum] at ht
      fin_cases j <;> [ (dsimp [examplePop] at ht; norm_num at ht);
        (dsimp [examplePop] at ht; norm_num at ht); (dsimp [examplePop] at ht; norm_num at ht);
        simp [tab2State3, mkExampleState] at hj; simp [tab2State3, mkExampleState] at hj ]
    · rw [hnum] at ht
      fin_cases j <;> [ simp [tab2State3, mkExampleState, examplePop] at hj;
        simp [tab2State3, mkExampleState, examplePop] at hj;
        simp [tab2State3, mkExampleState, examplePop] at hj;
        (dsimp [examplePop] at ht; norm_num at ht); (dsimp [examplePop] at ht; norm_num at ht) ]
  · rintro (rfl | rfl)
    · exact isStep_self_of_anti_A tab2State3 ⟨0, by decide⟩ (by decide)
        (by rw [tab2State_numA.2.2.2]; dsimp [examplePop]; norm_num)
    · exact isStep_tab2State3_tab2State0

/-- The 4-state cycle `{tab2State0, tab2State1, tab2State2, tab2State3}` is a minimal positively
invariant set. -/
theorem isMinimalPosInvariant_tab2Set :
    IsMinimalPosInvariant
      ({tab2State0, tab2State1, tab2State2, tab2State3} : Set (State examplePop)) := by
  refine ⟨⟨tab2State0, by simp⟩, ?_, ?_⟩
  · intro x y hx hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · rcases (isStep_tab2State0_iff y).mp hxy with rfl | rfl <;> simp
    · rcases (isStep_tab2State1_iff y).mp hxy with rfl | rfl <;> simp
    · rcases (isStep_tab2State2_iff y).mp hxy with rfl | rfl <;> simp
    · rcases (isStep_tab2State3_iff y).mp hxy with rfl | rfl <;> simp
  · intro U hU ⟨u, hu⟩ hinv
    apply Set.Subset.antisymm hU
    have hu4 := hU hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu4
    have h0 : tab2State0 ∈ U := by
      rcases hu4 with rfl | rfl | rfl | rfl
      · exact hu
      · exact hinv (hinv (hinv hu isStep_tab2State1_tab2State2) isStep_tab2State2_tab2State3)
          isStep_tab2State3_tab2State0
      · exact hinv (hinv hu isStep_tab2State2_tab2State3) isStep_tab2State3_tab2State0
      · exact hinv hu isStep_tab2State3_tab2State0
    have h1 : tab2State1 ∈ U := hinv h0 isStep_tab2State0_tab2State1
    have h2 : tab2State2 ∈ U := hinv h1 isStep_tab2State1_tab2State2
    have h3 : tab2State3 ∈ U := hinv h2 isStep_tab2State2_tab2State3
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption

/-- Asynchronous equilibrium $(0, 0, 0, 0 \mid 15, 1, 10, 2, 3)$ where all 31 coordinators play
$\mathtt{A}$ and all 11 anticoordinators play $\mathtt{B}$. -/
@[expose] def exampleEquil : State examplePop :=
  mkExampleState 0 0 0 0 3 2 10 1 15

theorem exampleEquil_numA : exampleEquil.numA = 31 := by
  decide

/-- The state `exampleEquil` is an equilibrium of the asynchronous dynamics. -/
theorem isEquilibrium_exampleEquil : IsEquilibrium exampleEquil := by
  intro y h
  have hnum := exampleEquil_numA
  rcases isStep_cases h with rfl | ⟨i, hi, _, rfl⟩ | ⟨i, _, ht, rfl⟩ |
      ⟨j, _, ht, rfl⟩ | ⟨j, hj, _, rfl⟩
  · rfl
  · fin_cases i <;> simp [exampleEquil, mkExampleState] at hi
  · rw [hnum] at ht; fin_cases i <;> (dsimp [examplePop] at ht; norm_num at ht)
  · rw [hnum] at ht; fin_cases j <;> (dsimp [examplePop] at ht; norm_num at ht)
  · fin_cases j <;> simp [exampleEquil, mkExampleState, examplePop] at hj

/-- The benchmark invariant set $\mathcal{I}_{0,1,6,5}$ equals the singleton `{exampleEquil}`. -/
theorem ISet_example_equil : ISet examplePop 0 1 6 5 = {exampleEquil} := by
  ext x
  rw [mem_ISet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hA0, hCN, _⟩, _⟩
    ext k
    · fin_cases k <;> exact hA0 _ (by omega)
    · fin_cases k <;> exact hCN _ (by decide)
  · rintro rfl
    refine ⟨⟨fun i hi ↦ by omega, fun i _ ↦ by fin_cases i <;> rfl,
      fun j _ ↦ by fin_cases j <;> rfl, fun j hj ↦ by have : j.val < 5 := j.isLt; omega⟩, ?_⟩
    intro i hi1 hi2; omega

end Papers.arxiv_2202_00223
