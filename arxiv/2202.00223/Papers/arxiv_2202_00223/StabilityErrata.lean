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

public import Papers.arxiv_2202_00223.StabilityDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Literal Source Stability Statements and Boundary Counterexamples

This module formalizes the verbatim source formulations of the stability characterizations in
Section 6 of Ramazi and Roohi (`arXiv:2202.00223v2`, `arXiv:2202.00223`, `Proposition`
`\ref{th_stability}` and `Theorem` `\ref{cor_stability}`) under standard Lean axioms, and proves
three independent boundary counterexamples on genuine `Population` instances satisfying all
standing assumptions (`2 ≤ b`, `2 ≤ b'`, non-vacuous `TauFloorStrictAnti`, `IsQuadruple`,
`1 ≤ p + p'`, `q + q' ≤ b + b' + 1`, and `IsPosInvariant`):

1. **`wBCounterPop` (`zW = nW` sufficiency counterexample)**: setting `wB = q` when `zW = nW`
   vacuously empties `[wB, q)` and hides an unstable boundary equality `1 ∈ RSet`, refuting the
   sufficiency direction of both literal statements even on a singleton equilibrium set.
2. **`vACounterPop` (`zW = 0` dual sufficiency counterexample)**: setting `vA = p` when `zW = 0`
   vacuously empties `(p, vA]` and hides an unstable boundary equality `2 ∈ LSet`, refuting the
   sufficiency direction of both literal statements independently of `wB`.
3. **`cond4CounterPop` (`p = 0, p' = 1, q = b + 1, n'_1 = 1, A(z) = 1` necessity
   counterexample)**: when the sole `A`-player in the population is a single fixed coordinator of
   temper `0`, perturbing that agent to `B` leaves zero `A`-players so no second `A`-player can
   subsequently switch to `B`; `ISet` is Lyapunov stable while violating `⌈τ'_{p'}⌉ + 2 ≤ A(z)`.
-/

public section

namespace Papers.arxiv_2202_00223

/-! ### Literal Source Formulations of Stability -/

/-- Verbatim per-state condition bundle `(1)–(7)` of the source stability proposition for a state
`z ∈ ISet P p q q' p'`. -/
def ThStabilitySourceCond (P : Population) (p q q' p' : ℕ) (z : State P) : Prop :=
  (((z.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt q'⌉ - 1) →
    LSet P p q p' z ∩ Finset.Ioc p (benchE P p q z) = ∅) ∧
  (((z.numA : ℤ) = ⌊P.tauAntiExt q⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt p'⌉ + 1) →
    RSet P p q q' z ∩ Finset.Ico (benchF P p q z) q = ∅) ∧
  (q + q' ≤ P.b + P.b' + 1 →
    (z.numA : ℤ) ≤ min ⌊P.tauAntiExt p⌋ (⌈P.tauCoordExt q'⌉ - 2) ∧
    RSet P p q q' z ∩ Finset.Ico (wB P p q z) q = ∅) ∧
  (1 ≤ p + p' →
    max (⌊P.tauAntiExt q⌋ + 2) (⌈P.tauCoordExt p'⌉ + 2) ≤ (z.numA : ℤ) ∧
    LSet P p q p' z ∩ Finset.Ioc p (vA P p q z) = ∅) ∧
  ((zW P p q z < nW P p q →
      (RSet P p q q' z ∩ Finset.Ico (wB P p q z) (benchE P p q z)).card *
        (LSet P p q p' z ∩ Finset.Ioc (wB P p q z) (benchE P p q z)).card = 0) ∧
    (0 < zW P p q z →
      (RSet P p q q' z ∩ Finset.Ico (benchF P p q z) (vA P p q z)).card *
        (LSet P p q p' z ∩ Finset.Ioc (benchF P p q z) (vA P p q z)).card = 0)) ∧
  (((zW P p q z : ℤ) < (nW P p q : ℤ) - 1 ∨ q + q' ≤ P.b + P.b' + 1) →
    LSet P p q p' z ∩ Finset.Ioc p (wA P p q z) = ∅) ∧
  ((1 < zW P p q z ∨ 1 ≤ p + p') →
    RSet P p q q' z ∩ Finset.Ico (vB P p q z) q = ∅)

theorem thStabilitySourceCond_def (P : Population) (p q q' p' : ℕ) (z : State P) :
    ThStabilitySourceCond P p q q' p' z ↔
      (((z.numA : ℤ) = ⌊P.tauAntiExt p⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt q'⌉ - 1) →
        LSet P p q p' z ∩ Finset.Ioc p (benchE P p q z) = ∅) ∧
      (((z.numA : ℤ) = ⌊P.tauAntiExt q⌋ + 1 ∨ (z.numA : ℤ) = ⌈P.tauCoordExt p'⌉ + 1) →
        RSet P p q q' z ∩ Finset.Ico (benchF P p q z) q = ∅) ∧
      (q + q' ≤ P.b + P.b' + 1 →
        (z.numA : ℤ) ≤ min ⌊P.tauAntiExt p⌋ (⌈P.tauCoordExt q'⌉ - 2) ∧
        RSet P p q q' z ∩ Finset.Ico (wB P p q z) q = ∅) ∧
      (1 ≤ p + p' →
        max (⌊P.tauAntiExt q⌋ + 2) (⌈P.tauCoordExt p'⌉ + 2) ≤ (z.numA : ℤ) ∧
        LSet P p q p' z ∩ Finset.Ioc p (vA P p q z) = ∅) ∧
      ((zW P p q z < nW P p q →
          (RSet P p q q' z ∩ Finset.Ico (wB P p q z) (benchE P p q z)).card *
            (LSet P p q p' z ∩ Finset.Ioc (wB P p q z) (benchE P p q z)).card = 0) ∧
        (0 < zW P p q z →
          (RSet P p q q' z ∩ Finset.Ico (benchF P p q z) (vA P p q z)).card *
            (LSet P p q p' z ∩ Finset.Ioc (benchF P p q z) (vA P p q z)).card = 0)) ∧
      (((zW P p q z : ℤ) < (nW P p q : ℤ) - 1 ∨ q + q' ≤ P.b + P.b' + 1) →
        LSet P p q p' z ∩ Finset.Ioc p (wA P p q z) = ∅) ∧
      ((1 < zW P p q z ∨ 1 ≤ p + p') →
        RSet P p q q' z ∩ Finset.Ico (vB P p q z) q = ∅) := by
  rfl

/-- Verbatim source equivalence for Lyapunov stability of `ISet P p q q' p'`. -/
def ThStabilitySourceStmt (P : Population) (p q q' p' : ℕ) : Prop :=
  IsStable (ISet P p q q' p') ↔ ∀ z ∈ ISet P p q q' p', ThStabilitySourceCond P p q q' p' z

theorem thStabilitySourceStmt_def (P : Population) (p q q' p' : ℕ) :
    ThStabilitySourceStmt P p q q' p' ↔
      (IsStable (ISet P p q q' p') ↔
        ∀ z ∈ ISet P p q q' p', ThStabilitySourceCond P p q q' p' z) := by
  rfl

/-- Verbatim per-state condition bundle of the source simplified stability theorem for a state
`z ∈ ISet P p q q' p'`. -/
def CorStabilitySourceCond (P : Population) (p q q' p' : ℕ) (z : State P) : Prop :=
  (max ⌊P.tauAntiExt q⌋ ⌈P.tauCoordExt p'⌉ + 2 ≤ (z.numA : ℤ) ∧
    (z.numA : ℤ) ≤ min ⌊P.tauAntiExt p⌋ (⌈P.tauCoordExt q'⌉ - 2)) ∧
  LSet P p q p' z ∩ Finset.Ioc p (vA P p q z) = ∅ ∧
  RSet P p q q' z ∩ Finset.Ico (wB P p q z) q = ∅

theorem corStabilitySourceCond_def (P : Population) (p q q' p' : ℕ) (z : State P) :
    CorStabilitySourceCond P p q q' p' z ↔
      (max ⌊P.tauAntiExt q⌋ ⌈P.tauCoordExt p'⌉ + 2 ≤ (z.numA : ℤ) ∧
        (z.numA : ℤ) ≤ min ⌊P.tauAntiExt p⌋ (⌈P.tauCoordExt q'⌉ - 2)) ∧
      LSet P p q p' z ∩ Finset.Ioc p (vA P p q z) = ∅ ∧
      RSet P p q q' z ∩ Finset.Ico (wB P p q z) q = ∅ := by
  rfl

/-- Verbatim source equivalence for the simplified stability theorem on `ISet P p q q' p'`. -/
def CorStabilitySourceStmt (P : Population) (p q q' p' : ℕ) : Prop :=
  IsStable (ISet P p q q' p') ↔ ∀ z ∈ ISet P p q q' p', CorStabilitySourceCond P p q q' p' z

theorem corStabilitySourceStmt_def (P : Population) (p q q' p' : ℕ) :
    CorStabilitySourceStmt P p q q' p' ↔
      (IsStable (ISet P p q q' p') ↔
        ∀ z ∈ ISet P p q q' p', CorStabilitySourceCond P p q q' p' z) := by
  rfl

private lemma singleton_isPosInvariant_of_isEquilibrium {P : Population} {z : State P}
    (heq : IsEquilibrium z) : IsPosInvariant ({z} : Set (State P)) := by
  intro x y hx hxy
  rw [Set.mem_singleton_iff] at hx ⊢
  subst hx
  exact heq y hxy

/-! ### Counterexample 1: `wB` Boundary (`zW = nW`) Refuting Sufficiency -/

/-- Population of `8` agents (`b = 2, b' = 2`, `nAnti = (1, 1)`, `nCoord = (4, 2)`,
`tauAnti = (9/2, 1)`, `tauCoord = (1, 7)`) exhibiting the `zW = nW` boundary discrepancy in
`wB`. -/
@[expose] noncomputable def wBCounterPop : Population where
  b := 2
  b' := 2
  hb := by decide
  hb' := by decide
  nAnti := fun _ ↦ 1
  nCoord := fun j ↦ if j.val = 0 then 4 else 2
  hnAnti _ := by decide
  hnCoord j := by fin_cases j <;> decide
  tauAnti := fun i ↦ if i.val = 0 then 9 / 2 else 1
  tauCoord := fun j ↦ if j.val = 0 then 1 else 7
  tauAnti_strictAnti i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  tauCoord_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  tauAnti_mem_Icc i := by
    have hsum : ((∑ k : Fin 2, (1 : ℕ)) +
      (∑ l : Fin 2, if l.val = 0 then 4 else 2)) = 8 := by decide
    rw [hsum]
    fin_cases i <;> simp <;> norm_num
  tauCoord_mem_Icc j := by
    have hsum : ((∑ k : Fin 2, (1 : ℕ)) +
      (∑ l : Fin 2, if l.val = 0 then 4 else 2)) = 8 := by decide
    rw [hsum]
    fin_cases j <;> simp <;> norm_num

theorem wBCounterPop_totalPop : wBCounterPop.totalPop = 8 := by
  decide

theorem wBCounterPop_tauFloorStrictAnti : TauFloorStrictAnti wBCounterPop := by
  intro i hi
  fin_cases i
  · simp at hi
  · change ⌊(1 : ℝ)⌋ < ⌊(9 / 2 : ℝ)⌋
    have h1 : ⌊(1 : ℝ)⌋ = 1 := by norm_num
    have h2 : ⌊(9 / 2 : ℝ)⌋ = 4 := by rw [Int.floor_eq_iff]; norm_num
    omega

theorem wBCounterPop_isQuadruple : IsQuadruple wBCounterPop 0 2 2 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Unique state `z0 = ((1, 0), (4, 0))` in `ISet wBCounterPop 0 2 2 1`. -/
@[expose] def wBCounterState : State wBCounterPop where
  xAnti := fun i ↦ if i.val = 0 then 1 else 0
  xCoord := fun j ↦ if j.val = 0 then 4 else 0
  hxAnti i := by fin_cases i <;> decide
  hxCoord j := by fin_cases j <;> decide

theorem wBCounterState_numA : wBCounterState.numA = 5 := by
  decide

private lemma tauAntiExt_one_floor_wBCounterPop :
    ⌊wBCounterPop.tauAntiExt 1⌋ = 4 := by
  have heq : wBCounterPop.tauAntiExt 1 = 9 / 2 :=
    wBCounterPop.tauAntiExt_succ ⟨0, by decide⟩
  rw [heq, Int.floor_eq_iff]
  norm_num

theorem ISet_wBCounterPop : ISet wBCounterPop 0 2 2 1 = {wBCounterState} := by
  let i0 : Fin wBCounterPop.b := ⟨0, by decide⟩
  let i1 : Fin wBCounterPop.b := ⟨1, by decide⟩
  let j0 : Fin wBCounterPop.b' := ⟨0, by decide⟩
  let j1 : Fin wBCounterPop.b' := ⟨1, by decide⟩
  ext x
  rw [mem_ISet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hA2, hC1, hC2⟩, hLR⟩
    have hxA1 : x.xAnti i1 = 0 := hA2 i1 (by decide)
    have hxC0 : x.xCoord j0 = 4 := hC1 j0 (by decide)
    have hxC1 : x.xCoord j1 = 0 := hC2 j1 (by decide)
    have hR := (condR_iff wBCounterPop 0 2 2 x 1).mp (hLR 1 le_rfl le_rfl).2
    rw [tauAntiExt_one_floor_wBCounterPop] at hR
    have hsumC : wBCounterPop.sumNCoordLt 1 = 4 := by decide
    have hsumA0 : wBCounterPop.sumNAntiLt 0 = 0 := by decide
    have hsumAN : wBCounterPop.sumNAntiIcc 2 1 = 0 := by decide
    have hflt : (Finset.univ.filter
        fun i : Fin wBCounterPop.b ↦ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 1) = {i0} := by
      ext i; fin_cases i <;> decide
    have hsumX : sumXAntiIcc x 1 1 = x.xAnti i0 := by
      change ∑ i ∈ Finset.univ.filter
        (fun i : Fin wBCounterPop.b ↦ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 1), x.xAnti i = x.xAnti i0
      rw [hflt, Finset.sum_singleton]
    change 4 + 1 ≤ ((wBCounterPop.sumNCoordLt 1 + wBCounterPop.sumNAntiLt 0 +
      sumXAntiIcc x 1 1 + wBCounterPop.sumNAntiIcc 2 1 : ℕ) : ℤ) at hR
    rw [hsumC, hsumA0, hsumAN, hsumX] at hR
    have hxA0_le : x.xAnti i0 ≤ 1 := x.hxAnti i0
    have hxA0 : x.xAnti i0 = 1 := by omega
    ext idx
    · fin_cases idx
      · exact hxA0
      · exact hxA1
    · fin_cases idx
      · exact hxC0
      · exact hxC1
  · rintro rfl
    refine ⟨⟨fun i hi ↦ by simp at hi, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
      fun i hi1 hi2 ↦ ?_⟩
    · fin_cases i
      · simp at hi
      · rfl
    · fin_cases j
      · rfl
      · simp at hj
    · fin_cases j
      · simp at hj
      · rfl
    · have hi : i = 1 := by omega
      subst hi
      rw [condL_iff, condR_iff, tauAntiExt_one_floor_wBCounterPop]
      have hcL : wBCounterPop.sumNCoordLt 1 + wBCounterPop.sumNAntiLt 0 +
          sumXAntiIcc wBCounterState 1 1 = 5 := by decide
      have hcN : wBCounterPop.sumNAntiIcc 2 1 = 0 := by decide
      rw [hcL, hcN]
      omega

theorem isEquilibrium_wBCounterState : IsEquilibrium wBCounterState := by
  rintro y ⟨⟨knd, cur⟩, ha, rfl⟩
  have hnum : (wBCounterState.numA : ℝ) = 5 := by exact_mod_cast wBCounterState_numA
  cases knd with
  | anti i =>
    fin_cases i
    · cases cur with
      | A =>
        have hA : Activation.nextStrategy wBCounterState ⟨.anti ⟨0, by decide⟩, .A⟩ = .A := by
          rw [Activation.nextStrategy_anti_A_iff _ _ ha, hnum]
          change (5 : ℝ) ≤ 9 / 2 + 1; norm_num
        change (if Activation.nextStrategy wBCounterState ⟨.anti ⟨0, by decide⟩, .A⟩ = .B
          then _ else wBCounterState) = wBCounterState
        simp [hA]
      | B => exfalso; exact Nat.lt_irrefl 1 ha
    · cases cur with
      | A => exfalso; exact Nat.lt_irrefl 0 ha
      | B =>
        have hB : Activation.nextStrategy wBCounterState ⟨.anti ⟨1, by decide⟩, .B⟩ = .B := by
          rw [(lem_updateRule wBCounterState).2.1 ⟨1, by decide⟩ |>.1, hnum]
          change (1 : ℝ) < 5; norm_num
        change (if Activation.nextStrategy wBCounterState ⟨.anti ⟨1, by decide⟩, .B⟩ = .A
          then _ else wBCounterState) = wBCounterState
        simp [hB]
  | coord j =>
    fin_cases j
    · cases cur with
      | A =>
        have hA : Activation.nextStrategy wBCounterState ⟨.coord ⟨0, by decide⟩, .A⟩ = .A := by
          rw [Activation.nextStrategy_coord_A_iff _ _ ha, hnum]
          change (1 : ℝ) + 1 ≤ 5; norm_num
        change (if Activation.nextStrategy wBCounterState ⟨.coord ⟨0, by decide⟩, .A⟩ = .B
          then _ else wBCounterState) = wBCounterState
        simp [hA]
      | B => exfalso; exact Nat.lt_irrefl 4 ha
    · cases cur with
      | A => exfalso; exact Nat.lt_irrefl 0 ha
      | B =>
        have hB : Activation.nextStrategy wBCounterState ⟨.coord ⟨1, by decide⟩, .B⟩ = .B := by
          rw [(lem_updateRule wBCounterState).2.2.2 ⟨1, by decide⟩ |>.2, hnum]
          change (5 : ℝ) < 7; norm_num
        change (if Activation.nextStrategy wBCounterState ⟨.coord ⟨1, by decide⟩, .B⟩ = .A
          then _ else wBCounterState) = wBCounterState
        simp [hB]

theorem isPosInvariant_wBCounterPop : IsPosInvariant (ISet wBCounterPop 0 2 2 1) := by
  rw [ISet_wBCounterPop]
  exact singleton_isPosInvariant_of_isEquilibrium isEquilibrium_wBCounterState

theorem mem_RSet_wBCounterState : 1 ∈ RSet wBCounterPop 0 2 2 wBCounterState := by
  rw [mem_RSet_iff, tauAntiExt_one_floor_wBCounterPop]
  have hcR : wBCounterPop.sumNCoordLt 1 + wBCounterPop.sumNAntiLt 0 +
      sumXAntiIcc wBCounterState 1 1 + wBCounterPop.sumNAntiIcc 2 1 = 5 := by decide
  rw [hcR]
  omega

theorem wBUniform_lt_wB_wBCounterState :
    wBUniform wBCounterPop 0 2 wBCounterState = 1 ∧
      wB wBCounterPop 0 2 wBCounterState = 2 := by
  have hgt := wBUniform_gt (P := wBCounterPop) (by decide : 0 < 2) wBCounterState
  have hle : wBUniform wBCounterPop 0 2 wBCounterState ≤ 1 := by
    refine wBUniform_le_of_mem (by decide) (by decide) (by decide) (by decide) ?_
    rw [wBCounterState_numA]
    change (9 / 2 : ℝ) < 5; norm_num
  have hzW : zW wBCounterPop 0 2 wBCounterState = 1 := by decide
  have hnW : nW wBCounterPop 0 2 = 1 := by decide
  have hwB : wB wBCounterPop 0 2 wBCounterState = 2 := by
    change (if zW wBCounterPop 0 2 wBCounterState < nW wBCounterPop 0 2
      then wBUniform wBCounterPop 0 2 wBCounterState else 2) = 2
    rw [hzW, hnW]; simp
  exact ⟨by omega, hwB⟩

private lemma benchmarks_wBCounterState :
    benchE wBCounterPop 0 2 wBCounterState = 0 ∧
      wA wBCounterPop 0 2 wBCounterState = 0 ∧
      vA wBCounterPop 0 2 wBCounterState = 0 ∧
      vB wBCounterPop 0 2 wBCounterState = 2 := by
  have hzW : zW wBCounterPop 0 2 wBCounterState = 1 := by decide
  have hnW : nW wBCounterPop 0 2 = 1 := by decide
  have hbE : benchE wBCounterPop 0 2 wBCounterState = 0 :=
    (benchE_eq_p_iff wBCounterState).mpr (hzW.trans hnW.symm)
  have hwA : wA wBCounterPop 0 2 wBCounterState = 0 := by
    have := wA_le_benchE wBCounterPop 0 2 wBCounterState
    omega
  have hvAU : vAUniform wBCounterPop 0 2 wBCounterState = 0 := by
    by_contra hne
    obtain ⟨hlt2, hb, hzx, _⟩ := vAUniform_mem (Nat.pos_of_ne_zero hne)
    have hleE := le_benchE_of_lt (Nat.pos_of_ne_zero hne) hlt2 hb hzx
    omega
  have hvA : vA wBCounterPop 0 2 wBCounterState = 0 := by
    have := vA_le_vAUniform wBCounterPop 0 2 wBCounterState
    omega
  have hvB : vB wBCounterPop 0 2 wBCounterState = 2 := by
    have hle2 := vB_le wBCounterPop 0 2 wBCounterState
    have hgt0 := vB_gt (P := wBCounterPop) (by decide : 0 < 2) wBCounterState
    by_contra hne2
    have hvB1 : vB wBCounterPop 0 2 wBCounterState = 1 := by omega
    obtain ⟨_, hb, _, htau⟩ := vB_mem (by omega : vB wBCounterPop 0 2 wBCounterState < 2)
    simp only [hvB1, wBCounterState_numA] at htau
    change (9 / 2 : ℝ) + 2 < 5 at htau
    norm_num at htau
  exact ⟨hbE, hwA, hvA, hvB⟩

private lemma floors_ceils_wBCounterPop :
    ⌊wBCounterPop.tauAntiExt 0⌋ = 8 ∧
      ⌊wBCounterPop.tauAntiExt 2⌋ = 1 ∧
      ⌈wBCounterPop.tauCoordExt 2⌉ = 7 ∧
      ⌈wBCounterPop.tauCoordExt 1⌉ = 1 := by
  have h0 : ⌊wBCounterPop.tauAntiExt 0⌋ = 8 := by
    rw [Population.tauAntiExt_zero, wBCounterPop_totalPop]; norm_num
  have h2 : ⌊wBCounterPop.tauAntiExt 2⌋ = 1 := by
    rw [wBCounterPop.tauAntiExt_succ ⟨1, by decide⟩]; change ⌊(1 : ℝ)⌋ = 1; norm_num
  have hc2 : ⌈wBCounterPop.tauCoordExt 2⌉ = 7 := by
    rw [wBCounterPop.tauCoordExt_succ ⟨1, by decide⟩]; change ⌈(7 : ℝ)⌉ = 7; norm_num
  have hc1 : ⌈wBCounterPop.tauCoordExt 1⌉ = 1 := by
    rw [wBCounterPop.tauCoordExt_succ ⟨0, by decide⟩]; change ⌈(1 : ℝ)⌉ = 1; norm_num
  exact ⟨h0, h2, hc2, hc1⟩

theorem thStabilitySourceCond_wBCounterState :
    ThStabilitySourceCond wBCounterPop 0 2 2 1 wBCounterState := by
  obtain ⟨hbE, hwA, hvA, hvB⟩ := benchmarks_wBCounterState
  obtain ⟨_, hwB⟩ := wBUniform_lt_wB_wBCounterState
  obtain ⟨hf0, hf2, hc2, hc1⟩ := floors_ceils_wBCounterPop
  have hzW : zW wBCounterPop 0 2 wBCounterState = 1 := by decide
  have hnW : nW wBCounterPop 0 2 = 1 := by decide
  rw [thStabilitySourceCond_def, wBCounterState_numA, hbE, hwA, hvA, hvB, hwB,
    hf0, hf2, hc2, hc1, hzW, hnW]
  refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨by decide, by simp⟩,
    fun _ ↦ ⟨by decide, by simp⟩, ⟨fun h ↦ by omega, fun _ ↦ ?_⟩,
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hIoc : Finset.Ioc (benchF wBCounterPop 0 2 wBCounterState) 0 = ∅ := by simp
  rw [hIoc, Finset.inter_empty, Finset.card_empty, Nat.mul_zero]

theorem corStabilitySourceCond_wBCounterState :
    CorStabilitySourceCond wBCounterPop 0 2 2 1 wBCounterState := by
  obtain ⟨_, _, hvA, _⟩ := benchmarks_wBCounterState
  obtain ⟨_, hwB⟩ := wBUniform_lt_wB_wBCounterState
  obtain ⟨hf0, hf2, hc2, hc1⟩ := floors_ceils_wBCounterPop
  rw [corStabilitySourceCond_def, wBCounterState_numA, hvA, hwB, hf0, hf2, hc2, hc1]
  exact ⟨⟨by decide, by decide⟩, by simp, by simp⟩

theorem not_isStable_wBCounterPop : ¬ IsStable (ISet wBCounterPop 0 2 2 1) := by
  rw [lem_stabilityDefinition isPosInvariant_wBCounterPop]
  intro hstab
  let i0 : Fin wBCounterPop.b := ⟨0, by decide⟩
  let i1 : Fin wBCounterPop.b := ⟨1, by decide⟩
  let x0 := wBCounterState.addAnti i1 (by decide)
  have hx0_pos : 0 < x0.xAnti i0 := by decide
  let x1 := x0.subAnti i0 hx0_pos
  have hx0_dist : distToSet x0 (ISet wBCounterPop 0 2 2 1) = 1 := by
    rw [ISet_wBCounterPop, distToSet_eq_one_iff]
    refine ⟨?_, wBCounterState, Set.mem_singleton _, ?_⟩
    · intro hmem
      have hval := congrArg (fun s : State wBCounterPop ↦ s.xAnti i1)
        (Set.mem_singleton_iff.mp hmem)
      simp [x0, i1, wBCounterState] at hval
    · rw [l1Dist_comm]
      exact l1Dist_addAnti wBCounterState i1 (by decide)
  have hstep : IsStep x0 x1 := by
    refine ⟨⟨.anti i0, .A⟩, hx0_pos, ?_⟩
    have hx0_numA : (x0.numA : ℝ) = 6 := by
      simp [x0, wBCounterState_numA]
    have hB : Activation.nextStrategy x0 ⟨.anti i0, .A⟩ = .B := by
      rw [(lem_updateRule x0).1 i0 hx0_pos |>.2, hx0_numA]
      change (9 / 2 : ℝ) + 1 < 6; norm_num
    change (if Activation.nextStrategy x0 ⟨.anti i0, .A⟩ = .B
      then x0.subAnti i0 hx0_pos else x0) = x1
    simp [hB, x1]
  have hle := hstab hx0_dist hstep
  rw [ISet_wBCounterPop, distToSet_le_one_iff] at hle
  obtain ⟨y, hy, hdist⟩ := hle
  rw [Set.mem_singleton_iff] at hy
  subst hy
  have hd2 : l1Dist x1 wBCounterState = 2 :=
    (by decide : l1Dist
      ((wBCounterState.addAnti ⟨1, by decide⟩ (by decide)).subAnti ⟨0, by decide⟩ (by decide))
      wBCounterState = 2)
  omega

/-! ### Counterexample 1b: Dual `vA` Boundary (`zW = 0`) Refuting Sufficiency -/

/-- Population of `8` agents (`b = 2, b' = 2`, `nAnti = (1, 1)`, `nCoord = (2, 4)`,
`tauAnti = (6, 5/2)`, `tauCoord = (0, 6)`) exhibiting the dual `zW = 0` boundary discrepancy in
`vA`. -/
@[expose] noncomputable def vACounterPop : Population where
  b := 2
  b' := 2
  hb := by decide
  hb' := by decide
  nAnti := fun _ ↦ 1
  nCoord := fun j ↦ if j.val = 0 then 2 else 4
  hnAnti _ := by decide
  hnCoord j := by fin_cases j <;> decide
  tauAnti := fun i ↦ if i.val = 0 then 6 else 5 / 2
  tauCoord := fun j ↦ if j.val = 0 then 0 else 6
  tauAnti_strictAnti i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  tauCoord_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  tauAnti_mem_Icc i := by
    have hsum : ((∑ k : Fin 2, (1 : ℕ)) +
      (∑ l : Fin 2, if l.val = 0 then 2 else 4)) = 8 := by decide
    rw [hsum]
    fin_cases i <;> simp <;> norm_num
  tauCoord_mem_Icc j := by
    have hsum : ((∑ k : Fin 2, (1 : ℕ)) +
      (∑ l : Fin 2, if l.val = 0 then 2 else 4)) = 8 := by decide
    rw [hsum]
    fin_cases j <;> simp; norm_num

theorem vACounterPop_totalPop : vACounterPop.totalPop = 8 := by
  decide

theorem vACounterPop_tauFloorStrictAnti : TauFloorStrictAnti vACounterPop := by
  intro i hi
  fin_cases i
  · simp at hi
  · change ⌊(5 / 2 : ℝ)⌋ < ⌊(6 : ℝ)⌋
    have h1 : ⌊(5 / 2 : ℝ)⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num
    have h2 : ⌊(6 : ℝ)⌋ = 6 := by norm_num
    omega

theorem vACounterPop_isQuadruple : IsQuadruple vACounterPop 1 3 2 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Unique state `z0 = ((1, 0), (2, 0))` in `ISet vACounterPop 1 3 2 1`. -/
@[expose] def vACounterState : State vACounterPop where
  xAnti := fun i ↦ if i.val = 0 then 1 else 0
  xCoord := fun j ↦ if j.val = 0 then 2 else 0
  hxAnti i := by fin_cases i <;> decide
  hxCoord j := by fin_cases j <;> decide

theorem vACounterState_numA : vACounterState.numA = 3 := by
  decide

private lemma tauAntiExt_two_floor_vACounterPop :
    ⌊vACounterPop.tauAntiExt 2⌋ = 2 := by
  have heq : vACounterPop.tauAntiExt 2 = 5 / 2 :=
    vACounterPop.tauAntiExt_succ ⟨1, by decide⟩
  rw [heq, Int.floor_eq_iff]
  norm_num

theorem ISet_vACounterPop : ISet vACounterPop 1 3 2 1 = {vACounterState} := by
  let i0 : Fin vACounterPop.b := ⟨0, by decide⟩
  let i1 : Fin vACounterPop.b := ⟨1, by decide⟩
  let j0 : Fin vACounterPop.b' := ⟨0, by decide⟩
  let j1 : Fin vACounterPop.b' := ⟨1, by decide⟩
  ext x
  rw [mem_ISet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hA1, _, hC1, hC2⟩, hLR⟩
    have hxA0 : x.xAnti i0 = 1 := hA1 i0 (by decide)
    have hxC0 : x.xCoord j0 = 2 := hC1 j0 (by decide)
    have hxC1 : x.xCoord j1 = 0 := hC2 j1 (by decide)
    have hL := (condL_iff vACounterPop 1 3 1 x 2).mp (hLR 2 le_rfl le_rfl).1
    rw [tauAntiExt_two_floor_vACounterPop] at hL
    have hsumC : vACounterPop.sumNCoordLt 1 = 2 := by decide
    have hsumA0 : vACounterPop.sumNAntiLt 1 = 1 := by decide
    have hflt : (Finset.univ.filter
        fun i : Fin vACounterPop.b ↦ 2 ≤ i.val + 1 ∧ i.val + 1 ≤ 2) = {i1} := by
      ext i; fin_cases i <;> decide
    have hsumX : sumXAntiIcc x 2 2 = x.xAnti i1 := by
      change ∑ i ∈ Finset.univ.filter
        (fun i : Fin vACounterPop.b ↦ 2 ≤ i.val + 1 ∧ i.val + 1 ≤ 2), x.xAnti i = x.xAnti i1
      rw [hflt, Finset.sum_singleton]
    change ((vACounterPop.sumNCoordLt 1 + vACounterPop.sumNAntiLt 1 +
      sumXAntiIcc x 2 2 : ℕ) : ℤ) ≤ 2 + 1 at hL
    rw [hsumC, hsumA0, hsumX] at hL
    have hxA1 : x.xAnti i1 = 0 := by omega
    ext idx
    · fin_cases idx
      · exact hxA0
      · exact hxA1
    · fin_cases idx
      · exact hxC0
      · exact hxC1
  · rintro rfl
    refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
      fun i hi1 hi2 ↦ ?_⟩
    · fin_cases i
      · rfl
      · simp at hi
    · fin_cases i <;> simp at hi
    · fin_cases j
      · rfl
      · simp at hj
    · fin_cases j
      · simp at hj
      · rfl
    · have hi : i = 2 := by omega
      subst hi
      rw [condL_iff, condR_iff, tauAntiExt_two_floor_vACounterPop]
      have hcL : vACounterPop.sumNCoordLt 1 + vACounterPop.sumNAntiLt 1 +
          sumXAntiIcc vACounterState 2 2 = 3 := by decide
      have hcN : vACounterPop.sumNAntiIcc 3 2 = 0 := by decide
      rw [hcL, hcN]
      omega

theorem isEquilibrium_vACounterState : IsEquilibrium vACounterState := by
  rintro y ⟨⟨knd, cur⟩, ha, rfl⟩
  have hnum : (vACounterState.numA : ℝ) = 3 := by exact_mod_cast vACounterState_numA
  cases knd with
  | anti i =>
    fin_cases i
    · cases cur with
      | A =>
        have hA : Activation.nextStrategy vACounterState ⟨.anti ⟨0, by decide⟩, .A⟩ = .A := by
          rw [Activation.nextStrategy_anti_A_iff _ _ ha, hnum]
          change (3 : ℝ) ≤ 6 + 1; norm_num
        change (if Activation.nextStrategy vACounterState ⟨.anti ⟨0, by decide⟩, .A⟩ = .B
          then _ else vACounterState) = vACounterState
        simp [hA]
      | B => exfalso; exact Nat.lt_irrefl 1 ha
    · cases cur with
      | A => exfalso; exact Nat.lt_irrefl 0 ha
      | B =>
        have hB : Activation.nextStrategy vACounterState ⟨.anti ⟨1, by decide⟩, .B⟩ = .B := by
          rw [(lem_updateRule vACounterState).2.1 ⟨1, by decide⟩ |>.1, hnum]
          change (5 / 2 : ℝ) < 3; norm_num
        change (if Activation.nextStrategy vACounterState ⟨.anti ⟨1, by decide⟩, .B⟩ = .A
          then _ else vACounterState) = vACounterState
        simp [hB]
  | coord j =>
    fin_cases j
    · cases cur with
      | A =>
        have hA : Activation.nextStrategy vACounterState ⟨.coord ⟨0, by decide⟩, .A⟩ = .A := by
          rw [Activation.nextStrategy_coord_A_iff _ _ ha, hnum]
          change (0 : ℝ) + 1 ≤ 3; norm_num
        change (if Activation.nextStrategy vACounterState ⟨.coord ⟨0, by decide⟩, .A⟩ = .B
          then _ else vACounterState) = vACounterState
        simp [hA]
      | B => exfalso; exact Nat.lt_irrefl 2 ha
    · cases cur with
      | A => exfalso; exact Nat.lt_irrefl 0 ha
      | B =>
        have hB : Activation.nextStrategy vACounterState ⟨.coord ⟨1, by decide⟩, .B⟩ = .B := by
          rw [(lem_updateRule vACounterState).2.2.2 ⟨1, by decide⟩ |>.2, hnum]
          change (3 : ℝ) < 6; norm_num
        change (if Activation.nextStrategy vACounterState ⟨.coord ⟨1, by decide⟩, .B⟩ = .A
          then _ else vACounterState) = vACounterState
        simp [hB]

theorem isPosInvariant_vACounterPop : IsPosInvariant (ISet vACounterPop 1 3 2 1) := by
  rw [ISet_vACounterPop]
  exact singleton_isPosInvariant_of_isEquilibrium isEquilibrium_vACounterState

theorem mem_LSet_vACounterState : 2 ∈ LSet vACounterPop 1 3 1 vACounterState := by
  rw [mem_LSet_iff, tauAntiExt_two_floor_vACounterPop]
  have hcL : vACounterPop.sumNCoordLt 1 + vACounterPop.sumNAntiLt 1 +
      sumXAntiIcc vACounterState 2 2 = 3 := by decide
  rw [hcL]
  omega

theorem vA_lt_vAUniform_vACounterState :
    vA vACounterPop 1 3 vACounterState = 1 ∧
      vAUniform vACounterPop 1 3 vACounterState = 2 := by
  have hzW : zW vACounterPop 1 3 vACounterState = 0 := by decide
  have hvA : vA vACounterPop 1 3 vACounterState = 1 := by
    change (if 0 < zW vACounterPop 1 3 vACounterState
      then vAUniform vACounterPop 1 3 vACounterState else 1) = 1
    rw [hzW]; simp
  have hlt3 := vAUniform_lt (P := vACounterPop) (by decide : 1 < 3) vACounterState
  have hge2 : 2 ≤ vAUniform vACounterPop 1 3 vACounterState := by
    refine le_vAUniform_of_mem (by decide) (by decide) (by decide) (by decide) ?_
    rw [vACounterState_numA]
    change (3 : ℝ) ≤ 5 / 2 + 1; norm_num
  exact ⟨hvA, by omega⟩

private lemma benchmarks_vACounterState :
    benchF vACounterPop 1 3 vACounterState = 3 ∧
      wB vACounterPop 1 3 vACounterState = 3 ∧
      vB vACounterPop 1 3 vACounterState = 3 ∧
      wA vACounterPop 1 3 vACounterState = 1 := by
  have hzW : zW vACounterPop 1 3 vACounterState = 0 := by decide
  have hbF : benchF vACounterPop 1 3 vACounterState = 3 :=
    (benchF_eq_q_iff vACounterState).mpr hzW
  have hvB : vB vACounterPop 1 3 vACounterState = 3 := by
    have h1 := benchF_le_vB vACounterPop 1 3 vACounterState
    have h2 := vB_le vACounterPop 1 3 vACounterState
    omega
  have hwBU : wBUniform vACounterPop 1 3 vACounterState = 3 := by
    by_contra hne3
    have hle3 := wBUniform_le vACounterPop 1 3 vACounterState
    have hlt3 : wBUniform vACounterPop 1 3 vACounterState < 3 := by omega
    obtain ⟨hge2, hb, hpos, _⟩ := wBUniform_mem hlt3
    have hleF := benchF_le_of_pos (p := 1) (q := 3) (by omega) hlt3 hb hpos
    omega
  have hwB : wB vACounterPop 1 3 vACounterState = 3 := by
    have h1 := wBUniform_le_wB vACounterPop 1 3 vACounterState
    have h2 := wB_le vACounterPop 1 3 vACounterState
    omega
  have hwA : wA vACounterPop 1 3 vACounterState = 1 := by
    have hge1 := wA_ge vACounterPop 1 3 vACounterState
    have hlt3 := wA_lt (P := vACounterPop) (by decide : 1 < 3) vACounterState
    by_contra hne1
    have hwA2 : wA vACounterPop 1 3 vACounterState = 2 := by omega
    obtain ⟨_, hb, _, htau⟩ := wA_mem (by omega : 1 < wA vACounterPop 1 3 vACounterState)
    simp only [hwA2, vACounterState_numA] at htau
    change (3 : ℝ) ≤ 5 / 2 - 1 at htau
    norm_num at htau
  exact ⟨hbF, hwB, hvB, hwA⟩

private lemma floors_ceils_vACounterPop :
    ⌊vACounterPop.tauAntiExt 1⌋ = 6 ∧
      ⌊vACounterPop.tauAntiExt 3⌋ = -2 ∧
      ⌈vACounterPop.tauCoordExt 2⌉ = 6 ∧
      ⌈vACounterPop.tauCoordExt 1⌉ = 0 := by
  have h1 : ⌊vACounterPop.tauAntiExt 1⌋ = 6 := by
    rw [vACounterPop.tauAntiExt_succ ⟨0, by decide⟩]; change ⌊(6 : ℝ)⌋ = 6; norm_num
  have h3 : ⌊vACounterPop.tauAntiExt 3⌋ = -2 := by
    rw [vACounterPop.tauAntiExt_of_gt (by decide : vACounterPop.b < 3)]; norm_num
  have hc2 : ⌈vACounterPop.tauCoordExt 2⌉ = 6 := by
    rw [vACounterPop.tauCoordExt_succ ⟨1, by decide⟩]; change ⌈(6 : ℝ)⌉ = 6; norm_num
  have hc1 : ⌈vACounterPop.tauCoordExt 1⌉ = 0 := by
    rw [vACounterPop.tauCoordExt_succ ⟨0, by decide⟩]; change ⌈(0 : ℝ)⌉ = 0; norm_num
  exact ⟨h1, h3, hc2, hc1⟩

theorem thStabilitySourceCond_vACounterState :
    ThStabilitySourceCond vACounterPop 1 3 2 1 vACounterState := by
  obtain ⟨hbF, hwB, hvB, hwA⟩ := benchmarks_vACounterState
  obtain ⟨hvA, _⟩ := vA_lt_vAUniform_vACounterState
  obtain ⟨hf1, hf3, hc2, hc1⟩ := floors_ceils_vACounterPop
  have hzW : zW vACounterPop 1 3 vACounterState = 0 := by decide
  have hnW : nW vACounterPop 1 3 = 1 := by decide
  have hbE_lt : benchE vACounterPop 1 3 vACounterState < 3 :=
    benchE_lt (by decide : 1 < 3) vACounterState
  rw [thStabilitySourceCond_def, vACounterState_numA, hbF, hwB, hvB, hwA, hvA,
    hf1, hf3, hc2, hc1, hzW, hnW]
  refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨by decide, by simp⟩,
    fun _ ↦ ⟨by decide, by simp⟩, ⟨fun _ ↦ ?_, fun h ↦ by omega⟩,
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hIco : Finset.Ico 3 (benchE vACounterPop 1 3 vACounterState) = ∅ :=
    Finset.Ico_eq_empty (by omega)
  rw [hIco, Finset.inter_empty, Finset.card_empty, Nat.zero_mul]

theorem corStabilitySourceCond_vACounterState :
    CorStabilitySourceCond vACounterPop 1 3 2 1 vACounterState := by
  obtain ⟨_, hwB, _, _⟩ := benchmarks_vACounterState
  obtain ⟨hvA, _⟩ := vA_lt_vAUniform_vACounterState
  obtain ⟨hf1, hf3, hc2, hc1⟩ := floors_ceils_vACounterPop
  rw [corStabilitySourceCond_def, vACounterState_numA, hvA, hwB, hf1, hf3, hc2, hc1]
  exact ⟨⟨by decide, by decide⟩, by simp, by simp⟩

theorem not_isStable_vACounterPop : ¬ IsStable (ISet vACounterPop 1 3 2 1) := by
  rw [lem_stabilityDefinition isPosInvariant_vACounterPop]
  intro hstab
  let i0 : Fin vACounterPop.b := ⟨0, by decide⟩
  let i1 : Fin vACounterPop.b := ⟨1, by decide⟩
  let x0 := vACounterState.subAnti i0 (by decide)
  have hx0_lt : x0.xAnti i1 < vACounterPop.nAnti i1 := by decide
  let x1 := x0.addAnti i1 hx0_lt
  have hx0_dist : distToSet x0 (ISet vACounterPop 1 3 2 1) = 1 := by
    rw [ISet_vACounterPop, distToSet_eq_one_iff]
    refine ⟨?_, vACounterState, Set.mem_singleton _, ?_⟩
    · intro hmem
      have hval := congrArg (fun s : State vACounterPop ↦ s.xAnti i0)
        (Set.mem_singleton_iff.mp hmem)
      simp [x0, i0, vACounterState] at hval
    · rw [l1Dist_comm]
      exact l1Dist_subAnti vACounterState i0 (by decide)
  have hstep : IsStep x0 x1 := by
    refine ⟨⟨.anti i1, .B⟩, hx0_lt, ?_⟩
    have hx0_numA : (x0.numA : ℝ) = 2 := by
      simp [x0, vACounterState_numA]
    have hA : Activation.nextStrategy x0 ⟨.anti i1, .B⟩ = .A := by
      rw [Activation.nextStrategy_anti_B_iff, hx0_numA]
      change (2 : ℝ) ≤ 5 / 2; norm_num
    change (if Activation.nextStrategy x0 ⟨.anti i1, .B⟩ = .A
      then x0.addAnti i1 hx0_lt else x0) = x1
    simp [hA, x1]
  have hle := hstab hx0_dist hstep
  rw [ISet_vACounterPop, distToSet_le_one_iff] at hle
  obtain ⟨y, hy, hdist⟩ := hle
  rw [Set.mem_singleton_iff] at hy
  subst hy
  have hd2 : l1Dist x1 vACounterState = 2 :=
    (by decide : l1Dist
      ((vACounterState.subAnti ⟨0, by decide⟩ (by decide)).addAnti ⟨1, by decide⟩ (by decide))
      vACounterState = 2)
  omega

/-! ### Counterexample 2: Single-Fixed-Coordinator Boundary Refuting Necessity -/

/-- Population of `9` agents (`b = 2, b' = 3`, `nAnti = (1, 1)`, `nCoord = (1, 3, 3)`,
`tauAnti = (3, 2)`, `tauCoord = (0, 2, 8)`) exhibiting the single-fixed-coordinator boundary
failure of Condition `(4)` (`p = 0, p' = 1, q = b + 1 = 3, n'_1 = 1, A(z) = 1`). -/
@[expose] noncomputable def cond4CounterPop : Population where
  b := 2
  b' := 3
  hb := by decide
  hb' := by decide
  nAnti := fun _ ↦ 1
  nCoord := fun j ↦ if j.val = 0 then 1 else 3
  hnAnti _ := by decide
  hnCoord j := by fin_cases j <;> decide
  tauAnti := fun i ↦ if i.val = 0 then 3 else 2
  tauCoord := fun j ↦ if j.val = 0 then 0 else if j.val = 1 then 2 else 8
  tauAnti_strictAnti i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  tauCoord_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  tauAnti_mem_Icc i := by
    have hsum : ((∑ k : Fin 2, (1 : ℕ)) +
      (∑ l : Fin 3, if l.val = 0 then 1 else 3)) = 9 := by decide
    rw [hsum]
    fin_cases i <;> simp <;> norm_num
  tauCoord_mem_Icc j := by
    have hsum : ((∑ k : Fin 2, (1 : ℕ)) +
      (∑ l : Fin 3, if l.val = 0 then 1 else 3)) = 9 := by decide
    rw [hsum]
    fin_cases j <;> simp <;> norm_num

theorem cond4CounterPop_totalPop : cond4CounterPop.totalPop = 9 := by
  decide

theorem cond4CounterPop_tauFloorStrictAnti : TauFloorStrictAnti cond4CounterPop := by
  intro i hi
  fin_cases i
  · simp at hi
  · change ⌊(2 : ℝ)⌋ < ⌊(3 : ℝ)⌋; norm_num

theorem cond4CounterPop_isQuadruple : IsQuadruple cond4CounterPop 0 3 3 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem mem_XSet_cond4CounterPop_iff (x : State cond4CounterPop) :
    x ∈ XSet cond4CounterPop 0 3 3 1 ↔
      x.xCoord ⟨0, by decide⟩ = 1 ∧ x.xCoord ⟨2, by decide⟩ = 0 := by
  constructor
  · rintro ⟨_, _, hC1, hC2⟩
    exact ⟨hC1 ⟨0, by decide⟩ (by decide), hC2 ⟨2, by decide⟩ (by decide)⟩
  · rintro ⟨h0, h2⟩
    refine ⟨fun i hi ↦ by simp at hi, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases i <;> simp at hi
    · fin_cases j
      · exact h0
      · simp at hj
      · simp at hj
    · fin_cases j
      · simp at hj
      · simp at hj
      · exact h2

private lemma cond4_tauAntiExt_floors :
    ⌊cond4CounterPop.tauAntiExt 1⌋ = 3 ∧ ⌊cond4CounterPop.tauAntiExt 2⌋ = 2 := by
  have h1 : ⌊cond4CounterPop.tauAntiExt 1⌋ = 3 := by
    rw [cond4CounterPop.tauAntiExt_succ ⟨0, by decide⟩]; change ⌊(3 : ℝ)⌋ = 3; norm_num
  have h2 : ⌊cond4CounterPop.tauAntiExt 2⌋ = 2 := by
    rw [cond4CounterPop.tauAntiExt_succ ⟨1, by decide⟩]; change ⌊(2 : ℝ)⌋ = 2; norm_num
  exact ⟨h1, h2⟩

private lemma cond4_strict_ineq (z : State cond4CounterPop) :
    cond4CounterPop.sumNCoordLt 1 + cond4CounterPop.sumNAntiLt 0 + sumXAntiIcc z 1 2 < 4 ∧
      4 < cond4CounterPop.sumNCoordLt 2 + cond4CounterPop.sumNAntiLt 0 +
        sumXAntiIcc z 1 1 + cond4CounterPop.sumNAntiIcc 2 2 ∧
      cond4CounterPop.sumNCoordLt 1 + cond4CounterPop.sumNAntiLt 0 + sumXAntiIcc z 2 2 < 3 ∧
      3 < cond4CounterPop.sumNCoordLt 2 + cond4CounterPop.sumNAntiLt 0 +
        sumXAntiIcc z 1 2 + cond4CounterPop.sumNAntiIcc 3 2 := by
  let i0 : Fin cond4CounterPop.b := ⟨0, by decide⟩
  let i1 : Fin cond4CounterPop.b := ⟨1, by decide⟩
  have hA0 : z.xAnti i0 ≤ 1 := z.hxAnti i0
  have hA1 : z.xAnti i1 ≤ 1 := z.hxAnti i1
  have hc1 : cond4CounterPop.sumNCoordLt 1 = 1 := by decide
  have hc2 : cond4CounterPop.sumNCoordLt 2 = 4 := by decide
  have ha0 : cond4CounterPop.sumNAntiLt 0 = 0 := by decide
  have hn22 : cond4CounterPop.sumNAntiIcc 2 2 = 1 := by decide
  have hn32 : cond4CounterPop.sumNAntiIcc 3 2 = 0 := by decide
  have hflt12 : (Finset.univ.filter
      fun i : Fin cond4CounterPop.b ↦ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 2) = {i0, i1} := by
    ext i; fin_cases i <;> decide
  have hx12 : sumXAntiIcc z 1 2 = z.xAnti i0 + z.xAnti i1 := by
    change ∑ i ∈ Finset.univ.filter
      (fun i : Fin cond4CounterPop.b ↦ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 2), z.xAnti i =
        z.xAnti i0 + z.xAnti i1
    rw [hflt12, Finset.sum_pair (by decide : i0 ≠ i1)]
  have hflt11 : (Finset.univ.filter
      fun i : Fin cond4CounterPop.b ↦ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 1) = {i0} := by
    ext i; fin_cases i <;> decide
  have hx11 : sumXAntiIcc z 1 1 = z.xAnti i0 := by
    change ∑ i ∈ Finset.univ.filter
      (fun i : Fin cond4CounterPop.b ↦ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 1), z.xAnti i = z.xAnti i0
    rw [hflt11, Finset.sum_singleton]
  have hflt22 : (Finset.univ.filter
      fun i : Fin cond4CounterPop.b ↦ 2 ≤ i.val + 1 ∧ i.val + 1 ≤ 2) = {i1} := by
    ext i; fin_cases i <;> decide
  have hx22 : sumXAntiIcc z 2 2 = z.xAnti i1 := by
    change ∑ i ∈ Finset.univ.filter
      (fun i : Fin cond4CounterPop.b ↦ 2 ≤ i.val + 1 ∧ i.val + 1 ≤ 2), z.xAnti i = z.xAnti i1
    rw [hflt22, Finset.sum_singleton]
  rw [hc1, hc2, ha0, hn22, hn32, hx12, hx11, hx22]
  omega

theorem LSet_cond4CounterPop_eq_empty (z : State cond4CounterPop) :
    LSet cond4CounterPop 0 3 1 z = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_LSet_iff] at hi
  obtain ⟨hf1, hf2⟩ := cond4_tauAntiExt_floors
  obtain ⟨h1, _, h2, _⟩ := cond4_strict_ineq z
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · change _ ∧ _ ∧ ((cond4CounterPop.sumNCoordLt 1 + cond4CounterPop.sumNAntiLt 0 +
      sumXAntiIcc z 1 2 : ℕ) : ℤ) = _ at hi
    rw [hf1] at hi; omega
  · change _ ∧ _ ∧ ((cond4CounterPop.sumNCoordLt 1 + cond4CounterPop.sumNAntiLt 0 +
      sumXAntiIcc z 2 2 : ℕ) : ℤ) = _ at hi
    rw [hf2] at hi; omega

theorem RSet_cond4CounterPop_eq_empty (z : State cond4CounterPop) :
    RSet cond4CounterPop 0 3 3 z = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_RSet_iff] at hi
  obtain ⟨hf1, hf2⟩ := cond4_tauAntiExt_floors
  obtain ⟨_, h1, _, h2⟩ := cond4_strict_ineq z
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · change _ ∧ _ ∧ ((cond4CounterPop.sumNCoordLt 2 + cond4CounterPop.sumNAntiLt 0 +
      sumXAntiIcc z 1 1 + cond4CounterPop.sumNAntiIcc 2 2 : ℕ) : ℤ) = _ at hi
    rw [hf1] at hi; omega
  · change _ ∧ _ ∧ ((cond4CounterPop.sumNCoordLt 2 + cond4CounterPop.sumNAntiLt 0 +
      sumXAntiIcc z 1 2 + cond4CounterPop.sumNAntiIcc 3 2 : ℕ) : ℤ) = _ at hi
    rw [hf2] at hi; omega

theorem ISet_cond4CounterPop_eq_XSet :
    ISet cond4CounterPop 0 3 3 1 = XSet cond4CounterPop 0 3 3 1 := by
  ext z
  rw [mem_ISet_iff]
  refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun i hi1 hi2 ↦ ?_⟩⟩
  rw [condL_iff, condR_iff]
  obtain ⟨hf1, hf2⟩ := cond4_tauAntiExt_floors
  obtain ⟨hL1, hR1, hL2, hR2⟩ := cond4_strict_ineq z
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · change ((cond4CounterPop.sumNCoordLt 1 + cond4CounterPop.sumNAntiLt 0 +
      sumXAntiIcc z 1 2 : ℕ) : ℤ) ≤ _ ∧ _ ≤ ((cond4CounterPop.sumNCoordLt 2 +
        cond4CounterPop.sumNAntiLt 0 + sumXAntiIcc z 1 1 +
          cond4CounterPop.sumNAntiIcc 2 2 : ℕ) : ℤ)
    rw [hf1]; omega
  · change ((cond4CounterPop.sumNCoordLt 1 + cond4CounterPop.sumNAntiLt 0 +
      sumXAntiIcc z 2 2 : ℕ) : ℤ) ≤ _ ∧ _ ≤ ((cond4CounterPop.sumNCoordLt 2 +
        cond4CounterPop.sumNAntiLt 0 + sumXAntiIcc z 1 2 +
          cond4CounterPop.sumNAntiIcc 3 2 : ℕ) : ℤ)
    rw [hf2]; omega

private lemma numA_expand_cond4 (x : State cond4CounterPop) :
    x.numA = x.xAnti ⟨0, by decide⟩ + x.xAnti ⟨1, by decide⟩ +
      (x.xCoord ⟨0, by decide⟩ + x.xCoord ⟨1, by decide⟩ + x.xCoord ⟨2, by decide⟩) := by
  let i0 : Fin cond4CounterPop.b := ⟨0, by decide⟩
  let i1 : Fin cond4CounterPop.b := ⟨1, by decide⟩
  let j0 : Fin cond4CounterPop.b' := ⟨0, by decide⟩
  let j1 : Fin cond4CounterPop.b' := ⟨1, by decide⟩
  let j2 : Fin cond4CounterPop.b' := ⟨2, by decide⟩
  have huA : (Finset.univ : Finset (Fin cond4CounterPop.b)) = {i0, i1} := by
    ext i; fin_cases i <;> decide
  have huC : (Finset.univ : Finset (Fin cond4CounterPop.b')) = {j0, j1, j2} := by
    ext j; fin_cases j <;> decide
  rw [State.numA_def, huA, huC, Finset.sum_pair (by decide : i0 ≠ i1),
    Finset.sum_insert (by decide : j0 ∉ ({j1, j2} : Finset _)),
    Finset.sum_pair (by decide : j1 ≠ j2)]
  dsimp only [i0, i1, j0, j1, j2]
  omega

private lemma step_xCoord_anti (x : State cond4CounterPop) (i : Fin cond4CounterPop.b)
    (c : Strategy) (ha : Activation.IsValid x ⟨.anti i, c⟩) :
    (step x ⟨.anti i, c⟩ ha).xCoord = x.xCoord := by
  cases c with
  | A =>
    have ha' : 0 < x.xAnti i := ha
    change (if Activation.nextStrategy x ⟨.anti i, .A⟩ = .B
      then x.subAnti i ha' else x).xCoord = x.xCoord
    split_ifs <;> simp
  | B =>
    have ha' : x.xAnti i < cond4CounterPop.nAnti i := ha
    change (if Activation.nextStrategy x ⟨.anti i, .B⟩ = .A
      then x.addAnti i ha' else x).xCoord = x.xCoord
    split_ifs <;> simp

private lemma step_xCoord_one (x : State cond4CounterPop) (c : Strategy)
    (ha : Activation.IsValid x ⟨.coord ⟨1, by decide⟩, c⟩) :
    (step x ⟨.coord ⟨1, by decide⟩, c⟩ ha).xCoord ⟨0, by decide⟩ = x.xCoord ⟨0, by decide⟩ ∧
      (step x ⟨.coord ⟨1, by decide⟩, c⟩ ha).xCoord ⟨2, by decide⟩ = x.xCoord ⟨2, by decide⟩ := by
  let j0 : Fin cond4CounterPop.b' := ⟨0, by decide⟩
  let j1 : Fin cond4CounterPop.b' := ⟨1, by decide⟩
  let j2 : Fin cond4CounterPop.b' := ⟨2, by decide⟩
  cases c with
  | A =>
    have ha' : 0 < x.xCoord j1 := ha
    change (if Activation.nextStrategy x ⟨.coord j1, .A⟩ = .B
      then x.subCoord j1 ha' else x).xCoord j0 = x.xCoord j0 ∧
      (if Activation.nextStrategy x ⟨.coord j1, .A⟩ = .B
      then x.subCoord j1 ha' else x).xCoord j2 = x.xCoord j2
    split_ifs
    · exact ⟨State.subCoord_xCoord_ne x ha' (by decide),
        State.subCoord_xCoord_ne x ha' (by decide)⟩
    · exact ⟨rfl, rfl⟩
  | B =>
    have ha' : x.xCoord j1 < cond4CounterPop.nCoord j1 := ha
    change (if Activation.nextStrategy x ⟨.coord j1, .B⟩ = .A
      then x.addCoord j1 ha' else x).xCoord j0 = x.xCoord j0 ∧
      (if Activation.nextStrategy x ⟨.coord j1, .B⟩ = .A
      then x.addCoord j1 ha' else x).xCoord j2 = x.xCoord j2
    split_ifs
    · exact ⟨State.addCoord_xCoord_ne x ha' (by decide),
        State.addCoord_xCoord_ne x ha' (by decide)⟩
    · exact ⟨rfl, rfl⟩

private lemma step_coord0_A_of_pos (x : State cond4CounterPop)
    (ha : Activation.IsValid x ⟨.coord ⟨0, by decide⟩, .A⟩) :
    step x ⟨.coord ⟨0, by decide⟩, .A⟩ ha = x := by
  have ha' : 0 < x.xCoord ⟨0, by decide⟩ := ha
  have h1 : 1 ≤ x.numA := by rw [numA_expand_cond4]; omega
  have hcast : (1 : ℝ) ≤ (x.numA : ℝ) := by exact_mod_cast h1
  have hA : Activation.nextStrategy x ⟨.coord ⟨0, by decide⟩, .A⟩ = .A := by
    rw [Activation.nextStrategy_coord_A_iff x ⟨0, by decide⟩ ha']
    change (0 : ℝ) + 1 ≤ (x.numA : ℝ)
    linarith
  change (if Activation.nextStrategy x ⟨.coord ⟨0, by decide⟩, .A⟩ = .B
    then x.subCoord ⟨0, by decide⟩ ha' else x) = x
  simp [hA]

private lemma step_coord2_B_of_lt_eight (x : State cond4CounterPop) (hlt : x.numA < 8)
    (ha : Activation.IsValid x ⟨.coord ⟨2, by decide⟩, .B⟩) :
    step x ⟨.coord ⟨2, by decide⟩, .B⟩ ha = x := by
  let j2 : Fin cond4CounterPop.b' := ⟨2, by decide⟩
  have ha' : x.xCoord j2 < cond4CounterPop.nCoord j2 := ha
  have hcast : (x.numA : ℝ) < 8 := by exact_mod_cast hlt
  have hB : Activation.nextStrategy x ⟨.coord j2, .B⟩ = .B := by
    rw [(lem_updateRule x).2.2.2 j2 |>.2]
    change (x.numA : ℝ) < 8
    exact hcast
  change (if Activation.nextStrategy x ⟨.coord j2, .B⟩ = .A then x.addCoord j2 ha' else x) = x
  simp [hB]

theorem isPosInvariant_cond4CounterPop :
    IsPosInvariant (ISet cond4CounterPop 0 3 3 1) := by
  rw [ISet_cond4CounterPop_eq_XSet]
  rintro x y hx ⟨⟨knd, cur⟩, ha, rfl⟩
  rw [mem_XSet_cond4CounterPop_iff] at hx ⊢
  have hA0 : x.xAnti ⟨0, by decide⟩ ≤ 1 := x.hxAnti ⟨0, by decide⟩
  have hA1 : x.xAnti ⟨1, by decide⟩ ≤ 1 := x.hxAnti ⟨1, by decide⟩
  have hC1 : x.xCoord ⟨1, by decide⟩ ≤ 3 := x.hxCoord ⟨1, by decide⟩
  have hnum_lt8 : x.numA < 8 := by rw [numA_expand_cond4]; omega
  cases knd with
  | anti i =>
    have heq := step_xCoord_anti x i cur ha
    exact ⟨(congrFun heq ⟨0, by decide⟩).trans hx.1, (congrFun heq ⟨2, by decide⟩).trans hx.2⟩
  | coord j =>
    fin_cases j
    · cases cur with
      | A => rw [step_coord0_A_of_pos x ha]; exact hx
      | B => exfalso; change x.xCoord ⟨0, by decide⟩ < 1 at ha; omega
    · obtain ⟨e0, e2⟩ := step_xCoord_one x cur ha
      exact ⟨e0.trans hx.1, e2.trans hx.2⟩
    · cases cur with
      | A => exfalso; change 0 < x.xCoord ⟨2, by decide⟩ at ha; omega
      | B => rw [step_coord2_B_of_lt_eight x hnum_lt8 ha]; exact hx

theorem isStable_cond4CounterPop : IsStable (ISet cond4CounterPop 0 3 3 1) := by
  rw [lem_stabilityDefinition isPosInvariant_cond4CounterPop, ISet_cond4CounterPop_eq_XSet]
  rintro x y hx1 ⟨⟨knd, cur⟩, ha, rfl⟩
  rw [distToSet_eq_one_iff] at hx1
  obtain ⟨hxnot, z, hzX, hxz1⟩ := hx1
  rw [l1Dist_comm] at hxz1
  have hzX' := (mem_XSet_cond4CounterPop_iff z).mp hzX
  have hx_cases :
      (x.xCoord ⟨0, by decide⟩ = 0 ∧ x.xCoord ⟨2, by decide⟩ = 0) ∨
        (x.xCoord ⟨0, by decide⟩ = 1 ∧ x.xCoord ⟨2, by decide⟩ = 1) := by
    rcases (l1Dist_eq_one_iff z x).mp hxz1 with
      ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exfalso; exact hxnot ((mem_XSet_cond4CounterPop_iff _).mpr hzX')
    · exfalso; exact hxnot ((mem_XSet_cond4CounterPop_iff _).mpr hzX')
    · fin_cases j
      · dsimp at hj; change z.xCoord ⟨0, by decide⟩ < 1 at hj; rw [hzX'.1] at hj; omega
      · exfalso
        refine hxnot ((mem_XSet_cond4CounterPop_iff _).mpr ⟨?_, ?_⟩)
        · exact (State.addCoord_xCoord_ne z hj (by decide)).trans hzX'.1
        · exact (State.addCoord_xCoord_ne z hj (by decide)).trans hzX'.2
      · dsimp at hj ⊢
        right
        exact ⟨(State.addCoord_xCoord_ne z hj (by decide)).trans hzX'.1,
          (State.addCoord_xCoord_same z ⟨2, by decide⟩ hj).trans (by rw [hzX'.2])⟩
    · fin_cases j
      · dsimp at hj ⊢
        left
        exact ⟨(State.subCoord_xCoord_same z ⟨0, by decide⟩ hj).trans (by rw [hzX'.1]),
          (State.subCoord_xCoord_ne z hj (by decide)).trans hzX'.2⟩
      · exfalso
        refine hxnot ((mem_XSet_cond4CounterPop_iff _).mpr ⟨?_, ?_⟩)
        · exact (State.subCoord_xCoord_ne z hj (by decide)).trans hzX'.1
        · exact (State.subCoord_xCoord_ne z hj (by decide)).trans hzX'.2
      · dsimp at hj; change 0 < z.xCoord ⟨2, by decide⟩ at hj; rw [hzX'.2] at hj; omega
  have hA0 : x.xAnti ⟨0, by decide⟩ ≤ 1 := x.hxAnti ⟨0, by decide⟩
  have hA1 : x.xAnti ⟨1, by decide⟩ ≤ 1 := x.hxAnti ⟨1, by decide⟩
  have hC1 : x.xCoord ⟨1, by decide⟩ ≤ 3 := x.hxCoord ⟨1, by decide⟩
  rw [distToSet_le_one_iff]
  have hpreserve00 : ∀ w : State cond4CounterPop,
      w.xCoord ⟨0, by decide⟩ = 0 → w.xCoord ⟨2, by decide⟩ = 0 →
      ∃ u ∈ XSet cond4CounterPop 0 3 3 1, l1Dist w u ≤ 1 := fun w hw0 hw2 ↦ by
    have hlt : w.xCoord ⟨0, by decide⟩ < cond4CounterPop.nCoord ⟨0, by decide⟩ := by
      rw [hw0]; decide
    refine ⟨w.addCoord ⟨0, by decide⟩ hlt, (mem_XSet_cond4CounterPop_iff _).mpr ⟨?_, ?_⟩,
      (l1Dist_addCoord w ⟨0, by decide⟩ hlt).le⟩
    · rw [State.addCoord_xCoord_same, hw0]
    · rw [State.addCoord_xCoord_ne w hlt (by decide), hw2]
  have hpreserve11 : ∀ w : State cond4CounterPop,
      w.xCoord ⟨0, by decide⟩ = 1 → w.xCoord ⟨2, by decide⟩ = 1 →
      ∃ u ∈ XSet cond4CounterPop 0 3 3 1, l1Dist w u ≤ 1 := fun w hw0 hw2 ↦ by
    have hpos : 0 < w.xCoord ⟨2, by decide⟩ := by rw [hw2]; decide
    refine ⟨w.subCoord ⟨2, by decide⟩ hpos, (mem_XSet_cond4CounterPop_iff _).mpr ⟨?_, ?_⟩,
      (l1Dist_subCoord w ⟨2, by decide⟩ hpos).le⟩
    · rw [State.subCoord_xCoord_ne w hpos (by decide), hw0]
    · rw [State.subCoord_xCoord_same, hw2]
  rcases hx_cases with ⟨hx0, hx2⟩ | ⟨hx0, hx2⟩
  · have hnum_lt8 : x.numA < 8 := by rw [numA_expand_cond4]; omega
    cases knd with
    | anti i =>
      have heq := step_xCoord_anti x i cur ha
      exact hpreserve00 _ ((congrFun heq ⟨0, by decide⟩).trans hx0)
        ((congrFun heq ⟨2, by decide⟩).trans hx2)
    | coord j =>
      fin_cases j
      · cases cur with
        | A => exfalso; change 0 < x.xCoord ⟨0, by decide⟩ at ha; omega
        | B =>
          have ha' : x.xCoord ⟨0, by decide⟩ < cond4CounterPop.nCoord ⟨0, by decide⟩ := ha
          change ∃ u ∈ XSet cond4CounterPop 0 3 3 1,
            l1Dist (if Activation.nextStrategy x ⟨.coord ⟨0, by decide⟩, .B⟩ = .A
              then x.addCoord ⟨0, by decide⟩ ha' else x) u ≤ 1
          split_ifs
          · refine ⟨x.addCoord ⟨0, by decide⟩ ha',
              (mem_XSet_cond4CounterPop_iff _).mpr ⟨?_, ?_⟩, by simp⟩
            · rw [State.addCoord_xCoord_same, hx0]
            · rw [State.addCoord_xCoord_ne x ha' (by decide), hx2]
          · exact hpreserve00 x hx0 hx2
      · obtain ⟨e0, e2⟩ := step_xCoord_one x cur ha
        exact hpreserve00 _ (e0.trans hx0) (e2.trans hx2)
      · cases cur with
        | A => exfalso; change 0 < x.xCoord ⟨2, by decide⟩ at ha; omega
        | B => rw [step_coord2_B_of_lt_eight x hnum_lt8 ha]; exact hpreserve00 x hx0 hx2
  · have hnum_lt8 : x.numA < 8 := by rw [numA_expand_cond4]; omega
    cases knd with
    | anti i =>
      have heq := step_xCoord_anti x i cur ha
      exact hpreserve11 _ ((congrFun heq ⟨0, by decide⟩).trans hx0)
        ((congrFun heq ⟨2, by decide⟩).trans hx2)
    | coord j =>
      fin_cases j
      · cases cur with
        | A => rw [step_coord0_A_of_pos x ha]; exact hpreserve11 x hx0 hx2
        | B => exfalso; change x.xCoord ⟨0, by decide⟩ < 1 at ha; omega
      · obtain ⟨e0, e2⟩ := step_xCoord_one x cur ha
        exact hpreserve11 _ (e0.trans hx0) (e2.trans hx2)
      · cases cur with
        | A =>
          have ha' : 0 < x.xCoord ⟨2, by decide⟩ := ha
          change ∃ u ∈ XSet cond4CounterPop 0 3 3 1,
            l1Dist (if Activation.nextStrategy x ⟨.coord ⟨2, by decide⟩, .A⟩ = .B
              then x.subCoord ⟨2, by decide⟩ ha' else x) u ≤ 1
          split_ifs
          · refine ⟨x.subCoord ⟨2, by decide⟩ ha',
              (mem_XSet_cond4CounterPop_iff _).mpr ⟨?_, ?_⟩, by simp⟩
            · rw [State.subCoord_xCoord_ne x ha' (by decide), hx0]
            · rw [State.subCoord_xCoord_same, hx2]
          · exact hpreserve11 x hx0 hx2
        | B => rw [step_coord2_B_of_lt_eight x hnum_lt8 ha]; exact hpreserve11 x hx0 hx2

/-- Witness state `z = ((0, 0), (1, 0, 0)) ∈ ISet cond4CounterPop 0 3 3 1` with `A(z) = 1`,
violating `⌈τ'_1⌉ + 2 = 2 ≤ A(z)` in Condition `(4)` and `CorStabilitySourceCond`. -/
@[expose] def cond4CounterState : State cond4CounterPop where
  xAnti := fun _ ↦ 0
  xCoord := fun j ↦ if j.val = 0 then 1 else 0
  hxAnti _ := Nat.zero_le _
  hxCoord j := by fin_cases j <;> decide

theorem cond4CounterState_mem_ISet : cond4CounterState ∈ ISet cond4CounterPop 0 3 3 1 := by
  rw [ISet_cond4CounterPop_eq_XSet, mem_XSet_cond4CounterPop_iff]
  exact ⟨rfl, rfl⟩

theorem cond4CounterState_numA : cond4CounterState.numA = 1 := by
  decide

theorem not_thStabilitySourceCond_cond4CounterState :
    ¬ ThStabilitySourceCond cond4CounterPop 0 3 3 1 cond4CounterState := by
  intro h
  have h4 := ((thStabilitySourceCond_def _ _ _ _ _ _).mp h).2.2.2.1 (by decide : 1 ≤ 0 + 1)
  have h4a := h4.1
  have hc1 : ⌈cond4CounterPop.tauCoordExt 1⌉ = 0 := by
    rw [cond4CounterPop.tauCoordExt_succ ⟨0, by decide⟩]; change ⌈(0 : ℝ)⌉ = 0; norm_num
  rw [cond4CounterState_numA, hc1] at h4a
  have hle : (2 : ℤ) ≤ max (⌊cond4CounterPop.tauAntiExt 3⌋ + 2) (0 + 2) := le_max_right _ _
  omega

theorem not_corStabilitySourceCond_cond4CounterState :
    ¬ CorStabilitySourceCond cond4CounterPop 0 3 3 1 cond4CounterState := by
  intro h
  have h1 := ((corStabilitySourceCond_def _ _ _ _ _ _).mp h).1.1
  have hc1 : ⌈cond4CounterPop.tauCoordExt 1⌉ = 0 := by
    rw [cond4CounterPop.tauCoordExt_succ ⟨0, by decide⟩]; change ⌈(0 : ℝ)⌉ = 0; norm_num
  rw [cond4CounterState_numA, hc1] at h1
  have hle : (0 : ℤ) ≤ max ⌊cond4CounterPop.tauAntiExt 3⌋ 0 := le_max_right _ _
  omega

/-! ### Clean Existential and Negated-Universal Summary Theorems -/

/-- Existential summary of the `wB` (`zW = nW`) sufficiency counterexample under all standing
hypotheses. -/
theorem not_th_stability_source_wB :
    ∃ (P : Population) (p q q' p' : ℕ),
      2 ≤ P.b ∧ 2 ≤ P.b' ∧ TauFloorStrictAnti P ∧
      IsQuadruple P p q q' p' ∧ 1 ≤ p + p' ∧ q + q' ≤ P.b + P.b' + 1 ∧
      IsPosInvariant (ISet P p q q' p') ∧
      (∀ z ∈ ISet P p q q' p', zW P p q z = nW P p q) ∧
      (∀ z ∈ ISet P p q q' p', ThStabilitySourceCond P p q q' p' z) ∧
      (∀ z ∈ ISet P p q q' p', CorStabilitySourceCond P p q q' p' z) ∧
      ¬ IsStable (ISet P p q q' p') := by
  refine ⟨wBCounterPop, 0, 2, 2, 1, by decide, by decide, wBCounterPop_tauFloorStrictAnti,
    wBCounterPop_isQuadruple, by decide, by decide, isPosInvariant_wBCounterPop, ?_, ?_, ?_,
    not_isStable_wBCounterPop⟩
  · intro z hz
    rw [ISet_wBCounterPop, Set.mem_singleton_iff] at hz; subst hz; decide
  · intro z hz
    rw [ISet_wBCounterPop, Set.mem_singleton_iff] at hz; subst hz
    exact thStabilitySourceCond_wBCounterState
  · intro z hz
    rw [ISet_wBCounterPop, Set.mem_singleton_iff] at hz; subst hz
    exact corStabilitySourceCond_wBCounterState

/-- Existential summary of the dual `vA` (`zW = 0`) sufficiency counterexample under all standing
hypotheses. -/
theorem not_th_stability_source_vA :
    ∃ (P : Population) (p q q' p' : ℕ),
      2 ≤ P.b ∧ 2 ≤ P.b' ∧ TauFloorStrictAnti P ∧
      IsQuadruple P p q q' p' ∧ 1 ≤ p + p' ∧ q + q' ≤ P.b + P.b' + 1 ∧
      IsPosInvariant (ISet P p q q' p') ∧
      (∀ z ∈ ISet P p q q' p', zW P p q z = 0) ∧
      (∀ z ∈ ISet P p q q' p', ThStabilitySourceCond P p q q' p' z) ∧
      (∀ z ∈ ISet P p q q' p', CorStabilitySourceCond P p q q' p' z) ∧
      ¬ IsStable (ISet P p q q' p') := by
  refine ⟨vACounterPop, 1, 3, 2, 1, by decide, by decide, vACounterPop_tauFloorStrictAnti,
    vACounterPop_isQuadruple, by decide, by decide, isPosInvariant_vACounterPop, ?_, ?_, ?_,
    not_isStable_vACounterPop⟩
  · intro z hz
    rw [ISet_vACounterPop, Set.mem_singleton_iff] at hz; subst hz; decide
  · intro z hz
    rw [ISet_vACounterPop, Set.mem_singleton_iff] at hz; subst hz
    exact thStabilitySourceCond_vACounterState
  · intro z hz
    rw [ISet_vACounterPop, Set.mem_singleton_iff] at hz; subst hz
    exact corStabilitySourceCond_vACounterState

/-- Existential summary of the single-fixed-coordinator necessity counterexample to Condition
`(4)` under all standing hypotheses. -/
theorem not_th_stability_source_cond4 :
    ∃ (P : Population) (p q q' p' : ℕ),
      2 ≤ P.b ∧ 2 ≤ P.b' ∧ TauFloorStrictAnti P ∧
      IsQuadruple P p q q' p' ∧ 1 ≤ p + p' ∧ q + q' ≤ P.b + P.b' + 1 ∧
      IsPosInvariant (ISet P p q q' p') ∧
      IsStable (ISet P p q q' p') ∧
      (∃ z ∈ ISet P p q q' p', ¬ ThStabilitySourceCond P p q q' p' z) ∧
      (∃ z ∈ ISet P p q q' p', ¬ CorStabilitySourceCond P p q q' p' z) :=
  ⟨cond4CounterPop, 0, 3, 3, 1, by decide, by decide, cond4CounterPop_tauFloorStrictAnti,
    cond4CounterPop_isQuadruple, by decide, by decide, isPosInvariant_cond4CounterPop,
    isStable_cond4CounterPop,
    ⟨cond4CounterState, cond4CounterState_mem_ISet,
      not_thStabilitySourceCond_cond4CounterState⟩,
    ⟨cond4CounterState, cond4CounterState_mem_ISet,
      not_corStabilitySourceCond_cond4CounterState⟩⟩

/-- Refutation of the universal literal source stability proposition under all standing
hypotheses. -/
theorem not_th_stability_source_stmt :
    ¬ ∀ (P : Population) (p q q' p' : ℕ),
      2 ≤ P.b → 2 ≤ P.b' → TauFloorStrictAnti P →
      IsQuadruple P p q q' p' → 1 ≤ p + p' → q + q' ≤ P.b + P.b' + 1 →
      IsPosInvariant (ISet P p q q' p') →
      ThStabilitySourceStmt P p q q' p' := by
  intro hall
  obtain ⟨P, p, q, q', p', hb, hb', hTau, hq, hpp, hqq, hinv, _, hcond, _, hnot⟩ :=
    not_th_stability_source_wB
  have hiff := (thStabilitySourceStmt_def P p q q' p').mp
    (hall P p q q' p' hb hb' hTau hq hpp hqq hinv)
  exact hnot (hiff.mpr hcond)

/-- Refutation of the universal literal source simplified stability theorem under all standing
hypotheses. -/
theorem not_cor_stability_source_stmt :
    ¬ ∀ (P : Population) (p q q' p' : ℕ),
      2 ≤ P.b → 2 ≤ P.b' → TauFloorStrictAnti P →
      IsQuadruple P p q q' p' → 1 ≤ p + p' → q + q' ≤ P.b + P.b' + 1 →
      IsPosInvariant (ISet P p q q' p') →
      CorStabilitySourceStmt P p q q' p' := by
  intro hall
  obtain ⟨P, p, q, q', p', hb, hb', hTau, hq, hpp, hqq, hinv, _, _, hcond, hnot⟩ :=
    not_th_stability_source_wB
  have hiff := (corStabilitySourceStmt_def P p q q' p').mp
    (hall P p q q' p' hb hb' hTau hq hpp hqq hinv)
  exact hnot (hiff.mpr hcond)

end Papers.arxiv_2202_00223
