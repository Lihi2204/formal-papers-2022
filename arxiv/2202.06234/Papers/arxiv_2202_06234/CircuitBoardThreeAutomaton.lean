module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2202_06234.TransferMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Row Circuit Board Automaton and Rational Generating Function

This module defines the $15$-state frontier automaton `CB3State` and $22$-transition relation
`CB3Step` for $3 \times k$ Circuit Board spanning trees from Section 6 of George Spahn's
*Enumerating solutions to grid based puzzles with a fixed number of rows* (`arXiv:2202.06234`,
lines 161–165), proves its exact polynomial rationality certificate in
$\mathbb{Z}\llbracket X \rrbracket$:
$$(4 X^4 - 1) F_{\mathrm{accept}}(X) = X^2 (4 X^8 - 6 X^4 - 1),$$
and provides the decidable local-step specification used to prove the bijection with $3 \times k$
Circuit Board spanning trees in `Papers.arxiv_2202_06234.CircuitBoardThree`.

## Main declarations

- `Papers.arxiv_2202_06234.CB3State`, `Papers.arxiv_2202_06234.CB3Col`,
  `Papers.arxiv_2202_06234.cb3StepCol`, `Papers.arxiv_2202_06234.CB3Step`
- `Papers.arxiv_2202_06234.cb3_stateGenFun_accept_eq`
- `Papers.arxiv_2202_06234.cb3ColDegOk`, `Papers.arxiv_2202_06234.cb3LocalRel`,
  `Papers.arxiv_2202_06234.cb3LocalReach`, `Papers.arxiv_2202_06234.cb3LocalAcyclic`,
  `Papers.arxiv_2202_06234.cb3LocalStepCheck`
- `Papers.arxiv_2202_06234.cb3StepCol_iff_localStepCheck`,
  `Papers.arxiv_2202_06234.cb3Step_unique_next`, `Papers.arxiv_2202_06234.cb3Step_exists_next`

## Source correspondence

- `main.tex` (Section 6, lines 161–165):
  three-row Circuit Board transfer automaton and rational generating function
  $x^2 (4 x^8 - 6 x^4 - 1) / (4 x^4 - 1)$.

## Formalization Notes

None.
-/

open Polynomial Finset
open scoped PowerSeries

namespace Papers.arxiv_2202_06234

@[expose] public section

/-! ### 1. The 15-State Frontier Automaton for `r = 3` -/

section AutomatonDef

/-- The 15 reachable frontier states for $3 \times k$ Circuit Board spanning trees. -/
inductive CB3State : Type
  | start | s0_1_2 | s1 | s02 | s0_1 | s1_2 | s2 | s0
  | s01_2 | s0_12 | s0_2 | s12 | s01 | s012 | accept
  deriving DecidableEq, Repr

/-- Bijection between `CB3State` and `Fin 15`. -/
def cb3StateToFin : CB3State → Fin 15
  | .start  => 0
  | .s0_1_2 => 1
  | .s1     => 2
  | .s02    => 3
  | .s0_1   => 4
  | .s1_2   => 5
  | .s2     => 6
  | .s0     => 7
  | .s01_2  => 8
  | .s0_12  => 9
  | .s0_2   => 10
  | .s12    => 11
  | .s01    => 12
  | .s012   => 13
  | .accept => 14

/-- Definitional unfolding of `Papers.arxiv_2202_06234.cb3StateToFin`. -/
theorem cb3StateToFin_def :
    cb3StateToFin = fun s : CB3State ↦ match s with
      | .start  => (0 : Fin 15)
      | .s0_1_2 => 1
      | .s1     => 2
      | .s02    => 3
      | .s0_1   => 4
      | .s1_2   => 5
      | .s2     => 6
      | .s0     => 7
      | .s01_2  => 8
      | .s0_12  => 9
      | .s0_2   => 10
      | .s12    => 11
      | .s01    => 12
      | .s012   => 13
      | .accept => 14 := rfl

/-- Inverse map `Fin 15 → CB3State`. -/
def finToCB3State : Fin 15 → CB3State
  | 0  => .start
  | 1  => .s0_1_2
  | 2  => .s1
  | 3  => .s02
  | 4  => .s0_1
  | 5  => .s1_2
  | 6  => .s2
  | 7  => .s0
  | 8  => .s01_2
  | 9  => .s0_12
  | 10 => .s0_2
  | 11 => .s12
  | 12 => .s01
  | 13 => .s012
  | 14 => .accept

/-- Definitional unfolding of `Papers.arxiv_2202_06234.finToCB3State`. -/
theorem finToCB3State_def :
    finToCB3State = fun i : Fin 15 ↦ match i with
      | 0  => CB3State.start
      | 1  => .s0_1_2
      | 2  => .s1
      | 3  => .s02
      | 4  => .s0_1
      | 5  => .s1_2
      | 6  => .s2
      | 7  => .s0
      | 8  => .s01_2
      | 9  => .s0_12
      | 10 => .s0_2
      | 11 => .s12
      | 12 => .s01
      | 13 => .s012
      | 14 => .accept := rfl

/-- Equivalence `CB3State ≃ Fin 15`. -/
def cb3StateEquivFin : CB3State ≃ Fin 15 where
  toFun := cb3StateToFin
  invFun := finToCB3State
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Fintype instance on `CB3State`. -/
instance instFintypeCB3State : Fintype CB3State :=
  Fintype.ofEquiv (Fin 15) cb3StateEquivFin.symm

/-- Incoming horizontal edges (`h : Fin 3 → Bool`) carried by a frontier state. -/
def CB3State.hMask : CB3State → Fin 3 → Bool
  | .start  => ![false, false, false]
  | .s0_1_2 => ![true, true, true]
  | .s1     => ![false, true, false]
  | .s02    => ![true, false, true]
  | .s0_1   => ![true, true, false]
  | .s1_2   => ![false, true, true]
  | .s2     => ![false, false, true]
  | .s0     => ![true, false, false]
  | .s01_2  => ![true, true, true]
  | .s0_12  => ![true, true, true]
  | .s0_2   => ![true, false, true]
  | .s12    => ![false, true, true]
  | .s01    => ![true, true, false]
  | .s012   => ![true, true, true]
  | .accept => ![false, false, false]

/-- Evaluation of `CB3State.hMask` at `CB3State.start`. -/
@[simp, grind =]
theorem cb3State_hMask_start (i : Fin 3) : CB3State.start.hMask i = false := by
  fin_cases i <;> rfl

/-- Evaluation of `CB3State.hMask` at `CB3State.accept`. -/
@[simp, grind =]
theorem cb3State_hMask_accept (i : Fin 3) : CB3State.accept.hMask i = false := by
  fin_cases i <;> rfl

/-- Component label (`0, 1, 2`) assigned to each active row in a frontier state (`3` if inactive).
-/
def CB3State.compId : CB3State → Fin 3 → Fin 4
  | .start  => ![3, 3, 3]
  | .s0_1_2 => ![0, 1, 2]
  | .s1     => ![3, 1, 3]
  | .s02    => ![0, 3, 0]
  | .s0_1   => ![0, 1, 3]
  | .s1_2   => ![3, 1, 2]
  | .s2     => ![3, 3, 2]
  | .s0     => ![0, 3, 3]
  | .s01_2  => ![0, 0, 2]
  | .s0_12  => ![0, 1, 1]
  | .s0_2   => ![0, 3, 2]
  | .s12    => ![3, 1, 1]
  | .s01    => ![0, 0, 3]
  | .s012   => ![0, 0, 0]
  | .accept => ![3, 3, 3]

/-- Local edge choices in one column of a $3 \times k$ grid: two vertical edges `(0-1, 1-2)` and
three outgoing horizontal edges `(h0, h1, h2)` to the next column. -/
@[ext]
structure CB3Col where
  /-- Vertical edge between rows `0` and `1` in this column. -/
  v01 : Bool
  /-- Vertical edge between rows `1` and `2` in this column. -/
  v12 : Bool
  /-- Outgoing horizontal edge at row `0`. -/
  h0 : Bool
  /-- Outgoing horizontal edge at row `1`. -/
  h1 : Bool
  /-- Outgoing horizontal edge at row `2`. -/
  h2 : Bool
  deriving DecidableEq, Repr

/-- The outgoing horizontal edge mask of a column choice. -/
def CB3Col.hOut (col : CB3Col) : Fin 3 → Bool :=
  ![col.h0, col.h1, col.h2]

/-- Definitional unfolding of `CB3Col.hOut`. -/
theorem cb3Col_hOut_def (col : CB3Col) : col.hOut = ![col.h0, col.h1, col.h2] := rfl

/-- Component evaluations of `CB3Col.hOut` at rows `0`, `1`, and `2`. -/
@[simp, grind =]
theorem cb3Col_hOut_zero (col : CB3Col) : col.hOut 0 = col.h0 := rfl

@[simp, grind =]
theorem cb3Col_hOut_one (col : CB3Col) : col.hOut 1 = col.h1 := rfl

@[simp, grind =]
theorem cb3Col_hOut_two (col : CB3Col) : col.hOut 2 = col.h2 := rfl

/-- If any row of `col.hOut` is `true`, then `(!col.h0 && !col.h1 && !col.h2)` is `false`. -/
theorem cb3Col_not_all_false_of_hOut (col : CB3Col) {b : Fin 3} (hb : col.hOut b = true) :
    (!col.h0 && !col.h1 && !col.h2) = false := by
  fin_cases b <;> simp_all [CB3Col.hOut]

/-- The 22 valid transitions of the $r = 3$ Circuit Board automaton, each paired with its unique
local column configuration `CB3Col`. -/
def cb3StepCol : CB3State → CB3State → Option CB3Col
  | .start,  .s0_1_2 => some ⟨false, false, true,  true,  true⟩
  | .start,  .s1     => some ⟨true,  true,  false, true,  false⟩
  | .s0_1_2, .s02    => some ⟨true,  true,  true,  false, true⟩
  | .s1,     .s0_1   => some ⟨false, true,  true,  true,  false⟩
  | .s1,     .s1_2   => some ⟨true,  false, false, true,  true⟩
  | .s1,     .accept => some ⟨true,  true,  false, false, false⟩
  | .s02,    .s2     => some ⟨false, true,  false, false, true⟩
  | .s02,    .s0     => some ⟨true,  false, true,  false, false⟩
  | .s0_1,   .s0     => some ⟨true,  true,  true,  false, false⟩
  | .s0_1,   .s01_2  => some ⟨true,  false, true,  true,  true⟩
  | .s1_2,   .s2     => some ⟨true,  true,  false, false, true⟩
  | .s1_2,   .s0_12  => some ⟨false, true,  true,  true,  true⟩
  | .s2,     .s0_2   => some ⟨false, true,  true,  false, true⟩
  | .s2,     .s12    => some ⟨true,  true,  false, true,  true⟩
  | .s0,     .s0_2   => some ⟨true,  false, true,  false, true⟩
  | .s0,     .s01    => some ⟨true,  true,  true,  true,  false⟩
  | .s01_2,  .s12    => some ⟨false, true,  false, true,  true⟩
  | .s0_12,  .s01    => some ⟨true,  false, true,  true,  false⟩
  | .s0_2,   .s012   => some ⟨true,  true,  true,  true,  true⟩
  | .s12,    .s1     => some ⟨true,  false, false, true,  false⟩
  | .s01,    .s1     => some ⟨false, true,  false, true,  false⟩
  | .s012,   .accept => some ⟨false, false, false, false, false⟩
  | _,       _       => none

/-- Transition relation of the 15-state $r = 3$ Circuit Board automaton. -/
def CB3Step (s s' : CB3State) : Prop :=
  (cb3StepCol s s').isSome = true

/-- Definitional unfolding of `Papers.arxiv_2202_06234.CB3Step`. -/
theorem cb3Step_def (s s' : CB3State) :
    CB3Step s s' = ((cb3StepCol s s').isSome = true) := rfl

/-- Decidability instance for `Papers.arxiv_2202_06234.CB3Step`. -/
instance instDecidableRelCB3Step : DecidableRel CB3Step := fun s s' ↦
  inferInstanceAs (Decidable ((cb3StepCol s s').isSome = true))

end AutomatonDef

/-! ### 2. Exact Generating Function for `CB3Step` -/

section AutomatonGenFun

private noncomputable def polyQCB3 : ℤ[X] :=
  1 - 4 * Polynomial.X ^ 4

private noncomputable def polyPCB3 : CB3State → ℤ[X]
  | .start  => 1 - 4 * Polynomial.X ^ 4
  | .s0_1_2 => Polynomial.X - 4 * Polynomial.X ^ 5
  | .s1     => Polynomial.X + 2 * Polynomial.X ^ 5
  | .s02    => Polynomial.X ^ 2 - 4 * Polynomial.X ^ 6
  | .s0_1   => Polynomial.X ^ 2 + 2 * Polynomial.X ^ 6
  | .s1_2   => Polynomial.X ^ 2 + 2 * Polynomial.X ^ 6
  | .s2     => 2 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 7
  | .s0     => 2 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 7
  | .s01_2  => Polynomial.X ^ 3 + 2 * Polynomial.X ^ 7
  | .s0_12  => Polynomial.X ^ 3 + 2 * Polynomial.X ^ 7
  | .s0_2   => 4 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 8
  | .s12    => 3 * Polynomial.X ^ 4
  | .s01    => 3 * Polynomial.X ^ 4
  | .s012   => 4 * Polynomial.X ^ 5 - 4 * Polynomial.X ^ 9
  | .accept => Polynomial.X ^ 2 + 6 * Polynomial.X ^ 6 - 4 * Polynomial.X ^ 10

private lemma sum_cb3State {M : Type*} [AddCommMonoid M] (f : CB3State → M) :
    ∑ s : CB3State, f s =
      f .start + f .s0_1_2 + f .s1 + f .s02 + f .s0_1 + f .s1_2 + f .s2 + f .s0 +
      f .s01_2 + f .s0_12 + f .s0_2 + f .s12 + f .s01 + f .s012 + f .accept := by
  rw [← Equiv.sum_comp cb3StateEquivFin.symm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

private def cb3InitVec : CB3State → ℤ :=
  Pi.single CB3State.start (1 : ℤ)

private lemma cb3_poly_system (s : CB3State) :
    polyPCB3 s = Polynomial.C (cb3InitVec s) * polyQCB3 +
      Polynomial.X * ∑ t : CB3State,
        Polynomial.C (adjMatrixOfRel CB3Step ℤ t s) * polyPCB3 t := by
  cases s
  · simp only [polyPCB3, polyQCB3, sum_cb3State, cb3InitVec, Pi.single_apply,
      adjMatrixOfRel_apply, CB3Step, cb3StepCol, Option.isSome]; norm_num
  all_goals
    simp only [polyPCB3, polyQCB3, sum_cb3State, cb3InitVec, Pi.single_apply,
      adjMatrixOfRel_apply, CB3Step, cb3StepCol, Option.isSome]
    norm_num
    ring

/-- The formal power series of length-`k` accepting paths in the 15-state $r = 3$ Circuit Board
automaton satisfies $(4 X^4 - 1) F_{\mathrm{accept}}(X) = X^2 (4 X^8 - 6 X^4 - 1)$. -/
theorem cb3_stateGenFun_accept_eq :
    ((4 * Polynomial.X ^ 4 - 1 : ℤ[X]) : ℤ⟦X⟧) *
      stateGenFun (adjMatrixOfRel CB3Step ℤ) (Pi.single CB3State.start (1 : ℤ))
        CB3State.accept =
    ((Polynomial.X ^ 2 * (4 * Polynomial.X ^ 8 - 6 * Polynomial.X ^ 4 - 1) : ℤ[X]) : ℤ⟦X⟧) := by
  have hcert := poly_mul_stateGenFun_eq (adjMatrixOfRel CB3Step ℤ)
    cb3InitVec polyQCB3 polyPCB3 cb3_poly_system CB3State.accept
  have hneg := congrArg Neg.neg hcert
  have hQ : -((polyQCB3 : ℤ[X]) : ℤ⟦X⟧) = ((4 * Polynomial.X ^ 4 - 1 : ℤ[X]) : ℤ⟦X⟧) := by
    rw [← Polynomial.coe_neg]; congr 1; dsimp only [polyQCB3]; ring
  have hP : -((polyPCB3 CB3State.accept : ℤ[X]) : ℤ⟦X⟧) =
      ((Polynomial.X ^ 2 * (4 * Polynomial.X ^ 8 - 6 * Polynomial.X ^ 4 - 1) : ℤ[X]) : ℤ⟦X⟧) := by
    rw [← Polynomial.coe_neg]; congr 1; dsimp only [polyPCB3]; ring
  rw [← neg_mul, hQ, hP] at hneg
  exact hneg

end AutomatonGenFun

/-! ### 3. Local-Step Specification and Determinism Lemmas -/

section LocalStepSpec

/-- Decidable local degree check (`deg(i) ∈ {1, 3}` for `i = 0, 1, 2`). -/
def cb3ColDegOk (hIn : Fin 3 → Bool) (col : CB3Col) : Bool :=
  let d0 := (if hIn 0 then 1 else 0) + (if col.v01 then 1 else 0) + (if col.h0 then 1 else 0)
  let d1 := (if hIn 1 then 1 else 0) + (if col.v01 then 1 else 0) +
            (if col.v12 then 1 else 0) + (if col.h1 then 1 else 0)
  let d2 := (if hIn 2 then 1 else 0) + (if col.v12 then 1 else 0) + (if col.h2 then 1 else 0)
  (d0 == 1 || d0 == 3) && (d1 == 1 || d1 == 3) && (d2 == 1 || d2 == 3)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.cb3ColDegOk`. -/
theorem cb3ColDegOk_def (hIn : Fin 3 → Bool) (col : CB3Col) :
    cb3ColDegOk hIn col =
      (let d0 := (if hIn 0 then 1 else 0) + (if col.v01 then 1 else 0) + (if col.h0 then 1 else 0)
       let d1 := (if hIn 1 then 1 else 0) + (if col.v01 then 1 else 0) +
                 (if col.v12 then 1 else 0) + (if col.h1 then 1 else 0)
       let d2 := (if hIn 2 then 1 else 0) + (if col.v12 then 1 else 0) + (if col.h2 then 1 else 0)
       (d0 == 1 || d0 == 3) && (d1 == 1 || d1 == 3) && (d2 == 1 || d2 == 3)) := rfl

/-- One-step local adjacency relation on `Fin 3` induced by incoming component IDs `s` and column
vertical edges `col`. -/
def cb3LocalRel (s : CB3State) (col : CB3Col) (a b : Fin 3) : Bool :=
  (a == b) ||
  (s.hMask a && s.hMask b && (s.compId a == s.compId b)) ||
  (col.v01 && ((a == 0 && b == 1) || (a == 1 && b == 0))) ||
  (col.v12 && ((a == 1 && b == 2) || (a == 2 && b == 1)))

/-- Definitional unfolding of `Papers.arxiv_2202_06234.cb3LocalRel`. -/
theorem cb3LocalRel_def (s : CB3State) (col : CB3Col) (a b : Fin 3) :
    cb3LocalRel s col a b =
      ((a == b) ||
       (s.hMask a && s.hMask b && (s.compId a == s.compId b)) ||
       (col.v01 && ((a == 0 && b == 1) || (a == 1 && b == 0))) ||
       (col.v12 && ((a == 1 && b == 2) || (a == 2 && b == 1)))) := rfl

/-- Transitive closure on `Fin 3` (at most 2 hops suffice on 3 vertices). -/
def cb3LocalReach (s : CB3State) (col : CB3Col) (a b : Fin 3) : Bool :=
  cb3LocalRel s col a b ||
  (cb3LocalRel s col a 0 && cb3LocalRel s col 0 b) ||
  (cb3LocalRel s col a 1 && cb3LocalRel s col 1 b) ||
  (cb3LocalRel s col a 2 && cb3LocalRel s col 2 b)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.cb3LocalReach`. -/
theorem cb3LocalReach_def (s : CB3State) (col : CB3Col) (a b : Fin 3) :
    cb3LocalReach s col a b =
      (cb3LocalRel s col a b ||
       (cb3LocalRel s col a 0 && cb3LocalRel s col 0 b) ||
       (cb3LocalRel s col a 1 && cb3LocalRel s col 1 b) ||
       (cb3LocalRel s col a 2 && cb3LocalRel s col 2 b)) := rfl

/-- Transitivity of `Papers.arxiv_2202_06234.cb3LocalReach`. -/
theorem cb3LocalReach_trans (s : CB3State) (col : CB3Col) (a b c : Fin 3)
    (h1 : cb3LocalReach s col a b = true) (h2 : cb3LocalReach s col b c = true) :
    cb3LocalReach s col a c = true := by
  have hall : ∀ st : CB3State, ∀ v01 v12 h0 h1' h2' : Bool, ∀ x y z : Fin 3,
      cb3LocalReach st ⟨v01, v12, h0, h1', h2'⟩ x y = true →
      cb3LocalReach st ⟨v01, v12, h0, h1', h2'⟩ y z = true →
      cb3LocalReach st ⟨v01, v12, h0, h1', h2'⟩ x z = true := by decide
  rcases col with ⟨v01, v12, h0, h1', h2'⟩
  exact hall s v01 v12 h0 h1' h2' a b c h1 h2

/-- Acyclicity check for adding column `col` to frontier state `s`. -/
def cb3LocalAcyclic (s : CB3State) (col : CB3Col) : Bool :=
  (!col.v01 || !s.hMask 0 || !s.hMask 1 || (s.compId 0 != s.compId 1)) &&
  (!col.v12 || !s.hMask 1 || !s.hMask 2 || (s.compId 1 != s.compId 2)) &&
  (!col.v01 || !col.v12 || !s.hMask 0 || !s.hMask 2 || (s.compId 0 != s.compId 2))

/-- Definitional unfolding of `Papers.arxiv_2202_06234.cb3LocalAcyclic`. -/
theorem cb3LocalAcyclic_def (s : CB3State) (col : CB3Col) :
    cb3LocalAcyclic s col =
      ((!col.v01 || !s.hMask 0 || !s.hMask 1 || (s.compId 0 != s.compId 1)) &&
       (!col.v12 || !s.hMask 1 || !s.hMask 2 || (s.compId 1 != s.compId 2)) &&
       (!col.v01 || !col.v12 || !s.hMask 0 || !s.hMask 2 || (s.compId 0 != s.compId 2))) := rfl

/-- Decidable exact specification of `cb3StepCol s s' = some col`. -/
def cb3LocalStepCheck (s : CB3State) (col : CB3Col) (s' : CB3State) : Bool :=
  (s != CB3State.accept) &&
  cb3ColDegOk s.hMask col &&
  cb3LocalAcyclic s col &&
  if !col.h0 && !col.h1 && !col.h2 then
    (s' == CB3State.accept) &&
    cb3LocalReach s col 0 1 && cb3LocalReach s col 1 2
  else
    (s' != CB3State.start) && (s' != CB3State.accept) &&
    (s'.hMask 0 == col.h0) && (s'.hMask 1 == col.h1) && (s'.hMask 2 == col.h2) &&
    ([0, 1, 2].all fun a : Fin 3 ↦
      [0, 1, 2].any fun b : Fin 3 ↦ col.hOut b && cb3LocalReach s col a b) &&
    ([0, 1, 2].all fun a : Fin 3 ↦
      [0, 1, 2].all fun b : Fin 3 ↦
        !(col.hOut a && col.hOut b) ||
          (cb3LocalReach s col a b == (s'.compId a == s'.compId b)))

/-- Definitional unfolding of `Papers.arxiv_2202_06234.cb3LocalStepCheck`. -/
theorem cb3LocalStepCheck_def (s : CB3State) (col : CB3Col) (s' : CB3State) :
    cb3LocalStepCheck s col s' =
      ((s != CB3State.accept) &&
       cb3ColDegOk s.hMask col &&
       cb3LocalAcyclic s col &&
       if !col.h0 && !col.h1 && !col.h2 then
         (s' == CB3State.accept) &&
         cb3LocalReach s col 0 1 && cb3LocalReach s col 1 2
       else
         (s' != CB3State.start) && (s' != CB3State.accept) &&
         (s'.hMask 0 == col.h0) && (s'.hMask 1 == col.h1) && (s'.hMask 2 == col.h2) &&
         ([0, 1, 2].all fun a : Fin 3 ↦
           [0, 1, 2].any fun b : Fin 3 ↦ col.hOut b && cb3LocalReach s col a b) &&
         ([0, 1, 2].all fun a : Fin 3 ↦
           [0, 1, 2].all fun b : Fin 3 ↦
             !(col.hOut a && col.hOut b) ||
               (cb3LocalReach s col a b == (s'.compId a == s'.compId b)))) := rfl

/-- The finite transition table `cb3StepCol` realizes the exact decidable local-step check
`cb3LocalStepCheck`. -/
theorem cb3StepCol_iff_localStepCheck (s s' : CB3State) (col : CB3Col) :
    cb3StepCol s s' = some col ↔ cb3LocalStepCheck s col s' = true := by
  have hall : ∀ a b : CB3State, ∀ v01 v12 h0 h1 h2 : Bool,
      cb3StepCol a b = some ⟨v01, v12, h0, h1, h2⟩ ↔
        cb3LocalStepCheck a ⟨v01, v12, h0, h1, h2⟩ b = true := by decide
  rcases col with ⟨v01, v12, h0, h1, h2⟩
  exact hall s s' v01 v12 h0 h1 h2

/-- Determinism: for fixed incoming state `s` and column choice `col`, there is at most one next
state `s'` with `cb3StepCol s s' = some col`. -/
theorem cb3Step_unique_next (s s₁ s₂ : CB3State) (col : CB3Col)
    (h1 : cb3StepCol s s₁ = some col) (h2 : cb3StepCol s s₂ = some col) : s₁ = s₂ := by
  have hall : ∀ a b₁ b₂ : CB3State, ∀ v01 v12 e0 e1 e2 : Bool,
      cb3StepCol a b₁ = some ⟨v01, v12, e0, e1, e2⟩ →
      cb3StepCol a b₂ = some ⟨v01, v12, e0, e1, e2⟩ → b₁ = b₂ := by decide
  rcases col with ⟨v01, v12, e0, e1, e2⟩
  exact hall s s₁ s₂ v01 v12 e0 e1 e2 h1 h2

/-- Completeness of the 15-state automaton: every locally legal column extension from a
non-accepting state `s` lands in one of the 15 states of `CB3State`. -/
theorem cb3Step_exists_next (s : CB3State) (col : CB3Col)
    (hs : s ≠ CB3State.accept)
    (hdeg : cb3ColDegOk s.hMask col = true)
    (hacyc : cb3LocalAcyclic s col = true)
    (hconn :
      if !col.h0 && !col.h1 && !col.h2 then
        (cb3LocalReach s col 0 1 && cb3LocalReach s col 1 2) = true
      else
        ([0, 1, 2].all fun a : Fin 3 ↦
          [0, 1, 2].any fun b : Fin 3 ↦ col.hOut b && cb3LocalReach s col a b) = true) :
    ∃ s' : CB3State, cb3StepCol s s' = some col := by
  have hall : ∀ a : CB3State, ∀ v01 v12 e0 e1 e2 : Bool,
      let col : CB3Col := ⟨v01, v12, e0, e1, e2⟩
      a ≠ CB3State.accept → cb3ColDegOk a.hMask col = true →
      cb3LocalAcyclic a col = true →
      (if !col.h0 && !col.h1 && !col.h2 then
         (cb3LocalReach a col 0 1 && cb3LocalReach a col 1 2) = true
       else
         ([0, 1, 2].all fun x : Fin 3 ↦
           [0, 1, 2].any fun y : Fin 3 ↦ col.hOut y && cb3LocalReach a col x y) = true) →
      ∃ b : CB3State, cb3StepCol a b = some col := by decide
  rcases col with ⟨v01, v12, e0, e1, e2⟩
  exact hall s v01 v12 e0 e1 e2 hs hdeg hacyc hconn

/-- `CB3State.accept` is a sink with no outgoing transitions. -/
theorem cb3Step_no_exit_accept (s : CB3State) : ¬ CB3Step CB3State.accept s := by
  cases s <;> decide

/-- A transition enters `CB3State.accept` iff all three outgoing horizontal edges are `false`. -/
theorem cb3Step_only_last_accept {s s' : CB3State} {col : CB3Col}
    (h : cb3StepCol s s' = some col) :
    s' = CB3State.accept ↔ (col.h0 = false ∧ col.h1 = false ∧ col.h2 = false) := by
  have hall : ∀ a b : CB3State, ∀ v01 v12 e0 e1 e2 : Bool,
      cb3StepCol a b = some ⟨v01, v12, e0, e1, e2⟩ →
        (b = CB3State.accept ↔ e0 = false ∧ e1 = false ∧ e2 = false) := by decide
  rcases col with ⟨v01, v12, e0, e1, e2⟩
  exact hall s s' v01 v12 e0 e1 e2 h

/-- Every transition updates `hMask` to match `col.hOut`. -/
theorem cb3Step_hMask_eq {s s' : CB3State} {col : CB3Col}
    (h : cb3StepCol s s' = some col) (i : Fin 3) :
    s'.hMask i = col.hOut i := by
  have hall : ∀ a b : CB3State, ∀ v01 v12 e0 e1 e2 : Bool,
      cb3StepCol a b = some ⟨v01, v12, e0, e1, e2⟩ →
        ∀ j : Fin 3, b.hMask j = CB3Col.hOut ⟨v01, v12, e0, e1, e2⟩ j := by decide
  rcases col with ⟨v01, v12, e0, e1, e2⟩
  exact hall s s' v01 v12 e0 e1 e2 h i

end LocalStepSpec

end

end Papers.arxiv_2202_06234
