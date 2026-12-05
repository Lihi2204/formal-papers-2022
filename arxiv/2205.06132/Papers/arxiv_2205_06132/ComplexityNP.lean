module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Martin Bichler, Maximilian
   Fichtl, "Assignment Markets with Budget Constraints", arXiv:2205.06132,
   https://arxiv.org/abs/2205.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06132.Defs
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import Papers.arxiv_2205_06132.RigidBudget
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# MBSBM Decision Problem, Binary-Framed Encoding, and Membership in `NP`

This module defines the finite encoded decision problem **Maximum Welfare Budget Constrained
Stable Bipartite Matching (`MBSBM`, `main.tex:765-772`)** and its balanced zero-reserve variant
`MBSBMZeroReserve` (`main.tex:767, 773`), equips `MBSBMInstance` with the binary-framed encoding
`encMBSBM`, and proves `MBSBM ∈ NP encMBSBM` and `MBSBMZeroReserve ∈ NP encMBSBM`.

Membership in `NP` relies on `AssignmentMarket.exists_int_coreOutcome_of_real` (`RigidBudget.lean`),
which guarantees that every real-price core outcome of a finite integer market admits an integer
core price vector bounded by the input budgets and reserve prices.

## Main definitions

* `Papers.arxiv_2205_06132.MBSBMInstance`: finite encoded instance
  `(valuations, budgets, reserves, target)`.
* `Papers.arxiv_2205_06132.encMBSBM`: binary-framed encoding `MBSBMInstance ↪ List Bool`.
* `Papers.arxiv_2205_06132.MBSBMInstance.IsWellFormed`, `MBSBMInstance.toMarket`: well-formedness
  and conversion to `AssignmentMarket`.
* `Papers.arxiv_2205_06132.MBSBM`, `Papers.arxiv_2205_06132.MBSBMZeroReserve`: the general and
  balanced zero-reserve `MBSBM` decision problems.

## Main results

* `Papers.arxiv_2205_06132.mbsbm_mem_NP`: `MBSBM ∈ Cslib.Complexity.NP encMBSBM`.
* `Papers.arxiv_2205_06132.mbsbmZeroReserve_mem_NP`:
  `MBSBMZeroReserve ∈ Cslib.Complexity.NP encMBSBM`.
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Problem Definition and Binary-Framed Encoding -/

/-- A finite instance of **Maximum Welfare Budget Constrained Stable Bipartite Matching**
(`MBSBM`, `main.tex:765-772`), storing the valuation matrix `v_i(j)`, buyer budgets `b^i`, seller
reserve prices `r_j`, and target social welfare `k` in binary. -/
@[ext]
structure MBSBMInstance where
  /-- Valuation matrix: entry `(i, j)` is `v_i(j) ∈ ℕ`. -/
  valuations : List (List ℕ)
  /-- Positive buyer budgets `b^i ∈ ℕ`. -/
  budgets : List ℕ
  /-- Seller reserve prices `r_j ∈ ℕ`. -/
  reserves : List ℕ
  /-- Target social welfare `k ∈ ℕ`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple encoding underlying `encMBSBM`. -/
abbrev encMBSBMFields :
    List (List ℕ) × (List ℕ × (List ℕ × ℕ)) ↪ List Bool :=
  encPair (encList (encList encNat))
    (encPair (encList encNat) (encPair (encList encNat) encNat))

/-- Binary-framed encoding of `MBSBMInstance` as `(valuations, (budgets, (reserves, target)))`. -/
@[expose] def encMBSBM : MBSBMInstance ↪ List Bool :=
  ⟨fun x => encMBSBMFields (x.valuations, (x.budgets, (x.reserves, x.target))),
   fun ⟨v₁, b₁, r₁, t₁⟩ ⟨v₂, b₂, r₂, t₂⟩ h => by
    have h' := encMBSBMFields.injective h
    have hv : v₁ = v₂ := congrArg Prod.fst h'
    have hb : b₁ = b₂ := congrArg (fun p => p.2.1) h'
    have hr : r₁ = r₂ := congrArg (fun p => p.2.2.1) h'
    have ht : t₁ = t₂ := congrArg (fun p => p.2.2.2) h'
    subst hv; subst hb; subst hr; subst ht; rfl⟩

/-- Well-formedness of an `MBSBMInstance`: every buyer budget is strictly positive and `valuations`
is a `budgets.length × reserves.length` rectangular matrix. -/
@[expose] def MBSBMInstance.IsWellFormed (x : MBSBMInstance) : Prop :=
  (∀ b ∈ x.budgets, 0 < b) ∧
  x.valuations.length = x.budgets.length ∧
  ∀ row ∈ x.valuations, row.length = x.reserves.length

/-- The `AssignmentMarket` associated with an `MBSBMInstance`. On well-formed instances,
`max 1 (x.budgets.getD i 0) = x.budgets.getD i 0`. -/
@[expose] def MBSBMInstance.toMarket (x : MBSBMInstance) :
    AssignmentMarket (Fin x.budgets.length) (Fin x.reserves.length) where
  val i s := (x.valuations.getD i.val []).getD s.val 0
  budget i := max 1 (x.budgets.getD i.val 0)
  budget_pos _ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  reserve s := x.reserves.getD s.val 0

/-- **MBSBM (`main.tex:765-772`)**: well-formed assignment market instances admitting a core-stable
outcome `(μ, p)` (Definition 1) whose social welfare is at least `x.target`. -/
@[expose] def MBSBM : Set MBSBMInstance :=
  {x | x.IsWellFormed ∧
    ∃ (μ : Fin x.budgets.length → Option (Fin x.reserves.length))
      (p : Option (Fin x.reserves.length) → ℝ),
      x.toMarket.IsCoreOutcome μ p ∧ (x.target : ℤ) ≤ x.toMarket.socialWelfare μ}

/-- **Zero-reserve balanced MBSBM (`main.tex:767, 773`)**: instances of `MBSBM` with equal numbers
of buyers and sellers (`|B| = |S|`) and all seller reserve prices equal to `0`. -/
@[expose] def MBSBMZeroReserve : Set MBSBMInstance :=
  {x | x ∈ MBSBM ∧ x.reserves.length = x.budgets.length ∧ ∀ r ∈ x.reserves, r = 0}

/-- On a well-formed instance, `x.toMarket.budget i` equals `x.budgets.getD i.val 0`. -/
theorem toMarket_budget_eq {x : MBSBMInstance} (hx : x.IsWellFormed)
    (i : Fin x.budgets.length) :
    x.toMarket.budget i = x.budgets.getD i.val 0 := by
  have hmem : x.budgets.getD i.val 0 ∈ x.budgets := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact List.getElem_mem i.isLt
  have hpos := hx.1 _ hmem
  dsimp only [MBSBMInstance.toMarket]
  omega

/-- Valuation entry `(i, s)` of `x.toMarket`. -/
theorem toMarket_val_eq (x : MBSBMInstance) (i : Fin x.budgets.length)
    (s : Fin x.reserves.length) :
    x.toMarket.val i s = (x.valuations.getD i.val []).getD s.val 0 := rfl

/-- Reserve price of seller `s` in `x.toMarket`. -/
theorem toMarket_reserve_eq (x : MBSBMInstance) (s : Fin x.reserves.length) :
    x.toMarket.reserve s = x.reserves.getD s.val 0 := rfl

private theorem encMBSBM_toTuple :
    ComputableInPolyTime
      (fun x : MBSBMInstance => (x.valuations, (x.budgets, (x.reserves, x.target))))
      encMBSBM encMBSBMFields :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `valuations` from an encoded `MBSBMInstance` is polynomial-time. -/
theorem encMBSBM_valuations_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → MBSBMInstance} (hf : ComputableInPolyTime f encIn encMBSBM) :
    ComputableInPolyTime (fun c => (f c).valuations) encIn (encList (encList encNat)) :=
  ((fst _ _).comp encMBSBM_toTuple).comp hf

/-- Reading `budgets` from an encoded `MBSBMInstance` is polynomial-time. -/
theorem encMBSBM_budgets_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → MBSBMInstance} (hf : ComputableInPolyTime f encIn encMBSBM) :
    ComputableInPolyTime (fun c => (f c).budgets) encIn (encList encNat) :=
  ((fst _ _).comp ((snd _ _).comp encMBSBM_toTuple)).comp hf

/-- Reading `reserves` from an encoded `MBSBMInstance` is polynomial-time. -/
theorem encMBSBM_reserves_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → MBSBMInstance} (hf : ComputableInPolyTime f encIn encMBSBM) :
    ComputableInPolyTime (fun c => (f c).reserves) encIn (encList encNat) :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp encMBSBM_toTuple))).comp hf

/-- Reading `target` from an encoded `MBSBMInstance` is polynomial-time. -/
theorem encMBSBM_target_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → MBSBMInstance} (hf : ComputableInPolyTime f encIn encMBSBM) :
    ComputableInPolyTime (fun c => (f c).target) encIn encNat :=
  ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp encMBSBM_toTuple))).comp hf

/-- Constructing an encoded `MBSBMInstance` from polynomial-time fields is polynomial-time. -/
theorem encMBSBM_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → List (List ℕ)} {b r : γ → List ℕ} {t : γ → ℕ}
    (hv : ComputableInPolyTime v encIn (encList (encList encNat)))
    (hb : ComputableInPolyTime b encIn (encList encNat))
    (hr : ComputableInPolyTime r encIn (encList encNat))
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun c => (⟨v c, b c, r c, t c⟩ : MBSBMInstance)) encIn encMBSBM :=
  (ComputableInPolyTime.of_eq
    (f := fun p : List (List ℕ) × (List ℕ × (List ℕ × ℕ)) =>
      (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : MBSBMInstance))
    (encIn := encMBSBMFields) (encOut := encMBSBM) fun _ => rfl).comp
    (hv.prod (hb.prod (hr.prod ht)))

/-! ### Section 2: Membership in `NP` -/

private theorem sum_map_natCast (l : List ℕ) :
    (l.map (fun n : ℕ => (n : ℤ))).sum = (l.sum : ℤ) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]

/-- Binary equality of naturals via two `≤` checks (unambiguously on `encNat`). -/
private def binEq (a b : ℕ) : Bool :=
  decide (a ≤ b) && decide (b ≤ a)

private theorem binEq_eq_true_iff (a b : ℕ) : binEq a b = true ↔ a = b := by
  simp only [binEq, Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem computableInPolyTime_binEq {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → ℕ} (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun c => binEq (a c) (b c)) encIn encBool := by
  unfold binEq
  exact bool_and' (binary_le' ha hb) (binary_le' hb ha)

/-- Polynomial-time check for `MBSBM` given an integer witness `(assign, prices)`:
`assign[i] = 0` encodes `μ(i) = none`, `assign[i] = s + 1` encodes `μ(i) = some s`, and
`prices[s]` encodes the integer price `p(some s) ∈ ℕ`. -/
private def mbsbmCheck (inp : MBSBMInstance × (List ℕ × List ℕ)) : Bool :=
  let x := inp.1
  let assign := inp.2.1
  let prices := inp.2.2
  let nB := x.budgets.length
  let nS := x.reserves.length
  let wf :=
    x.budgets.all (fun b => decide (0 < b)) &&
    (x.valuations.length == nB) &&
    x.valuations.all (fun row => row.length == nS)
  let dims := (assign.length == nB) && (prices.length == nS)
  let assignRange := assign.all (fun a => decide (a ≤ nS))
  let assignInj :=
    (List.range nB).all fun i₁ =>
      (List.range nB).all fun i₂ =>
        (i₁ == i₂) || binEq (assign.getD i₁ 0) 0 ||
          !(binEq (assign.getD i₁ 0) (assign.getD i₂ 0))
  let priceOk :=
    (List.range nS).all fun j =>
      decide (x.reserves.getD j 0 ≤ prices.getD j 0) &&
      ((List.range nB).any (fun i => binEq (assign.getD i 0) (j + 1)) ||
        binEq (prices.getD j 0) (x.reserves.getD j 0))
  let budgetIR :=
    (List.range nB).all fun i =>
      let a := assign.getD i 0
      if decide (0 < a) then
        decide (prices.getD (a - 1) 0 ≤ x.budgets.getD i 0) &&
        decide (prices.getD (a - 1) 0 ≤ (x.valuations.getD i []).getD (a - 1) 0)
      else true
  let noBlock :=
    (List.range nB).all fun i =>
      (List.range nS).all fun j =>
        if decide (prices.getD j 0 < x.budgets.getD i 0) then
          let a := assign.getD i 0
          if decide (0 < a) then
            decide ((x.valuations.getD i []).getD j 0 + prices.getD (a - 1) 0 ≤
              (x.valuations.getD i []).getD (a - 1) 0 + prices.getD j 0)
          else
            decide ((x.valuations.getD i []).getD j 0 ≤ prices.getD j 0)
        else true
  let welfare :=
    decide (x.target ≤
      ((List.range nB).map fun i =>
        let a := assign.getD i 0
        if decide (0 < a) then
          (x.valuations.getD i []).getD (a - 1) 0 - x.reserves.getD (a - 1) 0
        else 0).sum)
  wf && dims && assignRange && assignInj && priceOk && budgetIR && noBlock && welfare

private theorem computableInPolyTime_mbsbmCheck :
    ComputableInPolyTime mbsbmCheck
      (encPair encMBSBM (encPair (encList encNat) (encList encNat))) encBool := by
  let encIn := encPair encMBSBM (encPair (encList encNat) (encList encNat))
  have hx : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) => p.1)
      encIn encMBSBM := fst _ _
  have hAssign : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) => p.2.1)
      encIn (encList encNat) := (fst _ _).comp (snd _ _)
  have hPrices : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) => p.2.2)
      encIn (encList encNat) := (snd _ _).comp (snd _ _)
  have hnB : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) => p.1.budgets.length)
      encIn encUnary := (length_list encNat).comp (encMBSBM_budgets_polyTime hx)
  have hnS :
      ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) => p.1.reserves.length)
        encIn encUnary := (length_list encNat).comp (encMBSBM_reserves_polyTime hx)
  have hwf : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) =>
      p.1.budgets.all (fun b => decide (0 < b)) &&
      (p.1.valuations.length == p.1.budgets.length) &&
      p.1.valuations.all (fun row => row.length == p.1.reserves.length)) encIn encBool := by
    refine bool_and' (bool_and' ?_ ?_) ?_
    · exact allWithInput (encMBSBM_budgets_polyTime hx) (binary_lt' (const 0) (snd _ _))
    · exact unary_beq ((length_list (encList encNat)).comp (encMBSBM_valuations_polyTime hx)) hnB
    · exact allWithInput (encMBSBM_valuations_polyTime hx)
        (unary_beq ((length_list encNat).comp (snd _ _)) (hnS.comp (fst _ _)))
  have hdims : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) =>
      (p.2.1.length == p.1.budgets.length) && (p.2.2.length == p.1.reserves.length))
      encIn encBool :=
    bool_and' (unary_beq ((length_list encNat).comp hAssign) hnB)
      (unary_beq ((length_list encNat).comp hPrices) hnS)
  have hRange : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) =>
      p.2.1.all (fun a => decide (a ≤ p.1.reserves.length))) encIn encBool :=
    allWithInput hAssign (binary_le' (snd _ _) (unary_to_binary.comp (hnS.comp (fst _ _))))
  have hInj : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) =>
      (List.range p.1.budgets.length).all fun i₁ =>
        (List.range p.1.budgets.length).all fun i₂ =>
          (i₁ == i₂) || binEq (p.2.1.getD i₁ 0) 0 ||
            !(binEq (p.2.1.getD i₁ 0) (p.2.1.getD i₂ 0))) encIn encBool := by
    refine allWithInput (range.comp hnB) (allWithInput (range.comp (hnB.comp (fst _ _))) ?_)
    let eQ := encPair (encPair encIn encUnary) encUnary
    have ha₁ : ComputableInPolyTime
        (fun q : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => q.1.1.2.1.getD q.1.2 0)
        eQ encNat :=
      listGetDWithInput (hAssign.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) 0
    have ha₂ : ComputableInPolyTime
        (fun q : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => q.1.1.2.1.getD q.2 0)
        eQ encNat :=
      listGetDWithInput (hAssign.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0
    exact bool_or'
      (bool_or' (unary_beq ((snd _ _).comp (fst _ _)) (snd _ _))
        (computableInPolyTime_binEq ha₁ (const 0)))
      (bool_not.comp (computableInPolyTime_binEq ha₁ ha₂))
  have hPrice : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) =>
      (List.range p.1.reserves.length).all fun j =>
        decide (p.1.reserves.getD j 0 ≤ p.2.2.getD j 0) &&
        ((List.range p.1.budgets.length).any (fun i => binEq (p.2.1.getD i 0) (j + 1)) ||
          binEq (p.2.2.getD j 0) (p.1.reserves.getD j 0))) encIn encBool := by
    refine allWithInput (range.comp hnS) ?_
    let eJ := encPair encIn encUnary
    have hResJ : ComputableInPolyTime
        (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ => q.1.1.reserves.getD q.2 0)
        eJ encNat :=
      listGetDWithInput (encMBSBM_reserves_polyTime (hx.comp (fst _ _))) (snd _ _) 0
    have hPrJ : ComputableInPolyTime
        (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ => q.1.2.2.getD q.2 0) eJ encNat :=
      listGetDWithInput (hPrices.comp (fst _ _)) (snd _ _) 0
    have hAny : ComputableInPolyTime
        (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ =>
          (List.range q.1.1.budgets.length).any (fun i => binEq (q.1.2.1.getD i 0) (q.2 + 1)))
        eJ encBool := by
      refine anyWithInput (range.comp (hnB.comp (fst _ _))) ?_
      have hAi : ComputableInPolyTime
          (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => r.1.1.2.1.getD r.2 0)
          (encPair eJ encUnary) encNat :=
        listGetDWithInput (hAssign.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0
      have hJ1 : ComputableInPolyTime
          (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => r.1.2 + 1)
          (encPair eJ encUnary) encNat :=
        unary_to_binary.comp (unary_add' ((snd _ _).comp (fst _ _)) (const 1))
      exact computableInPolyTime_binEq hAi hJ1
    exact bool_and' (binary_le' hResJ hPrJ) (bool_or' hAny (computableInPolyTime_binEq hPrJ hResJ))
  have hBudgetIR : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) =>
      (List.range p.1.budgets.length).all fun i =>
        let a := p.2.1.getD i 0
        if decide (0 < a) then
          decide (p.2.2.getD (a - 1) 0 ≤ p.1.budgets.getD i 0) &&
          decide (p.2.2.getD (a - 1) 0 ≤ (p.1.valuations.getD i []).getD (a - 1) 0)
        else true) encIn encBool := by
    refine allWithInput (range.comp hnB) ?_
    let eI := encPair encIn encUnary
    have hAi : ComputableInPolyTime
        (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ => q.1.2.1.getD q.2 0) eI encNat :=
      listGetDWithInput (hAssign.comp (fst _ _)) (snd _ _) 0
    have hAm1 : ComputableInPolyTime
        (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ => q.1.2.1.getD q.2 0 - 1) eI encNat :=
      binary_sub' hAi (const 1)
    have hPrA : ComputableInPolyTime
        (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ =>
          q.1.2.2.getD (q.1.2.1.getD q.2 0 - 1) 0) eI encNat :=
      listGetD_binary 0 (hPrices.comp (fst _ _)) hAm1
    have hBudI : ComputableInPolyTime
        (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ => q.1.1.budgets.getD q.2 0) eI encNat :=
      listGetDWithInput (encMBSBM_budgets_polyTime (hx.comp (fst _ _))) (snd _ _) 0
    have hRowI : ComputableInPolyTime
        (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ => q.1.1.valuations.getD q.2 [])
        eI (encList encNat) :=
      listGetDWithInput (encMBSBM_valuations_polyTime (hx.comp (fst _ _))) (snd _ _) []
    have hValA : ComputableInPolyTime
        (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ =>
          (q.1.1.valuations.getD q.2 []).getD (q.1.2.1.getD q.2 0 - 1) 0) eI encNat :=
      listGetD_binary 0 hRowI hAm1
    exact ite' (binary_lt' (const 0) hAi)
      (bool_and' (binary_le' hPrA hBudI) (binary_le' hPrA hValA)) (const true)
  have hNoBlock : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) =>
      (List.range p.1.budgets.length).all fun i =>
        (List.range p.1.reserves.length).all fun j =>
          if decide (p.2.2.getD j 0 < p.1.budgets.getD i 0) then
            let a := p.2.1.getD i 0
            if decide (0 < a) then
              decide ((p.1.valuations.getD i []).getD j 0 + p.2.2.getD (a - 1) 0 ≤
                (p.1.valuations.getD i []).getD (a - 1) 0 + p.2.2.getD j 0)
            else
              decide ((p.1.valuations.getD i []).getD j 0 ≤ p.2.2.getD j 0)
          else true) encIn encBool := by
    refine allWithInput (range.comp hnB) (allWithInput (range.comp (hnS.comp (fst _ _))) ?_)
    let eIJ := encPair (encPair encIn encUnary) encUnary
    have hBase : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => r.1.1) eIJ encIn :=
      (fst _ _).comp (fst _ _)
    have hI : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => r.1.2) eIJ encUnary :=
      (snd _ _).comp (fst _ _)
    have hJ : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => r.2) eIJ encUnary := snd _ _
    have hPrJ : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => r.1.1.2.2.getD r.2 0)
        eIJ encNat := listGetDWithInput (hPrices.comp hBase) hJ 0
    have hBudI : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => r.1.1.1.budgets.getD r.1.2 0)
        eIJ encNat := listGetDWithInput (encMBSBM_budgets_polyTime (hx.comp hBase)) hI 0
    have hAi : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => r.1.1.2.1.getD r.1.2 0)
        eIJ encNat := listGetDWithInput (hAssign.comp hBase) hI 0
    have hAm1 : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ => r.1.1.2.1.getD r.1.2 0 - 1)
        eIJ encNat := binary_sub' hAi (const 1)
    have hRowI : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ =>
          r.1.1.1.valuations.getD r.1.2 []) eIJ (encList encNat) :=
      listGetDWithInput (encMBSBM_valuations_polyTime (hx.comp hBase)) hI []
    have hValJ : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ =>
          (r.1.1.1.valuations.getD r.1.2 []).getD r.2 0) eIJ encNat :=
      listGetDWithInput hRowI hJ 0
    have hValA : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ =>
          (r.1.1.1.valuations.getD r.1.2 []).getD (r.1.1.2.1.getD r.1.2 0 - 1) 0) eIJ encNat :=
      listGetD_binary 0 hRowI hAm1
    have hPrA : ComputableInPolyTime
        (fun r : ((MBSBMInstance × (List ℕ × List ℕ)) × ℕ) × ℕ =>
          r.1.1.2.2.getD (r.1.1.2.1.getD r.1.2 0 - 1) 0) eIJ encNat :=
      listGetD_binary 0 (hPrices.comp hBase) hAm1
    exact ite' (binary_lt' hPrJ hBudI)
      (ite' (binary_lt' (const 0) hAi)
        (binary_le' (binary_add' hValJ hPrA) (binary_add' hValA hPrJ))
        (binary_le' hValJ hPrJ))
      (const true)
  have hWelfare : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) =>
      decide (p.1.target ≤
        ((List.range p.1.budgets.length).map fun i =>
          let a := p.2.1.getD i 0
          if decide (0 < a) then
            (p.1.valuations.getD i []).getD (a - 1) 0 - p.1.reserves.getD (a - 1) 0
          else 0).sum)) encIn encBool := by
    have hTerms : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) =>
        (List.range p.1.budgets.length).map fun i =>
          let a := p.2.1.getD i 0
          if decide (0 < a) then
            (p.1.valuations.getD i []).getD (a - 1) 0 - p.1.reserves.getD (a - 1) 0
          else 0) encIn (encList encNat) := by
      refine mapWithInput (range.comp hnB) ?_
      let eI := encPair encIn encUnary
      have hAi : ComputableInPolyTime
          (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ => q.1.2.1.getD q.2 0) eI encNat :=
        listGetDWithInput (hAssign.comp (fst _ _)) (snd _ _) 0
      have hAm1 : ComputableInPolyTime
          (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ => q.1.2.1.getD q.2 0 - 1) eI encNat :=
        binary_sub' hAi (const 1)
      have hRowI : ComputableInPolyTime
          (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ => q.1.1.valuations.getD q.2 [])
          eI (encList encNat) :=
        listGetDWithInput (encMBSBM_valuations_polyTime (hx.comp (fst _ _))) (snd _ _) []
      have hValA : ComputableInPolyTime
          (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ =>
            (q.1.1.valuations.getD q.2 []).getD (q.1.2.1.getD q.2 0 - 1) 0) eI encNat :=
        listGetD_binary 0 hRowI hAm1
      have hResA : ComputableInPolyTime
          (fun q : (MBSBMInstance × (List ℕ × List ℕ)) × ℕ =>
            q.1.1.reserves.getD (q.1.2.1.getD q.2 0 - 1) 0) eI encNat :=
        listGetD_binary 0 (encMBSBM_reserves_polyTime (hx.comp (fst _ _))) hAm1
      exact ite' (binary_lt' (const 0) hAi) (binary_sub' hValA hResA) (const 0)
    exact binary_le' (encMBSBM_target_polyTime hx) (binary_sum.comp hTerms)
  unfold mbsbmCheck
  exact bool_and'
    (bool_and'
      (bool_and'
        (bool_and'
          (bool_and' (bool_and' (bool_and' hwf hdims) hRange) hInj) hPrice)
        hBudgetIR)
      hNoBlock)
    hWelfare

private theorem mbsbmCheck_sound (x : MBSBMInstance) (w : List ℕ × List ℕ)
    (h : mbsbmCheck (x, w) = true) : x ∈ MBSBM := by
  rcases w with ⟨assign, prices⟩
  simp only [mbsbmCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hBudPos, hValLen⟩, hRowLen⟩, ⟨hAssLen, _hPrLen⟩⟩,
    hAssRange⟩, hAssInj⟩, hPrOk⟩, hBudIR⟩, hNoBlk⟩, hWelf⟩
  have hwf : x.IsWellFormed := ⟨hBudPos, hValLen, hRowLen⟩
  have hAssLe : ∀ i : Fin x.budgets.length, assign.getD i.val 0 ≤ x.reserves.length := fun i => by
    have hi : i.val < assign.length := by omega
    have hmem : assign.getD i.val 0 ∈ assign := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    exact hAssRange _ hmem
  let μ : Fin x.budgets.length → Option (Fin x.reserves.length) := fun i =>
    if hpos : 0 < assign.getD i.val 0 then
      some ⟨assign.getD i.val 0 - 1, by have := hAssLe i; omega⟩
    else none
  let p : Option (Fin x.reserves.length) → ℝ := fun j =>
    match j with
    | none => 0
    | some s => (prices.getD s.val 0 : ℝ)
  have hBudFeas : ∀ i : Fin x.budgets.length, p (μ i) ≤ (x.toMarket.budget i : ℝ) := by
    intro i
    by_cases hpos : 0 < assign.getD i.val 0
    · have hbi := hBudIR i.val i.isLt
      simp only [hpos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbi
      have hμi : μ i = some ⟨assign.getD i.val 0 - 1, by have := hAssLe i; omega⟩ := by
        simp only [μ, hpos, ↓reduceDIte]
      rw [hμi, toMarket_budget_eq hwf i]
      exact Nat.cast_le.mpr hbi.1
    · have hμi : μ i = none := by simp only [μ, hpos, ↓reduceDIte]
      rw [hμi]; dsimp only [p]; positivity
  refine ⟨hwf, μ, p, ⟨⟨?_, ?_, hBudFeas, ?_⟩, ?_⟩, ?_⟩
  · -- IsAssignment μ
    intro i₁ i₂ s h1 h2
    have hpos1 : 0 < assign.getD i₁.val 0 := by
      by_contra h0; simp only [μ, h0, ↓reduceDIte] at h1; cases h1
    have hpos2 : 0 < assign.getD i₂.val 0 := by
      by_contra h0; simp only [μ, h0, ↓reduceDIte] at h2; cases h2
    simp only [μ, hpos1, hpos2, ↓reduceDIte, Option.some.injEq, Fin.ext_iff] at h1 h2
    have heqA : assign.getD i₁.val 0 = assign.getD i₂.val 0 := by omega
    have hinj := hAssInj i₁.val i₁.isLt i₂.val i₂.isLt
    simp only [Bool.or_eq_true, beq_iff_eq, binEq_eq_true_iff, Bool.not_eq_true'] at hinj
    rcases hinj with (heq | h0) | hne
    · exact Fin.ext heq
    · omega
    · exact absurd ((binEq_eq_true_iff _ _).mpr heqA) (by rw [hne]; decide)
  · -- IsPriceVector p
    refine ⟨rfl, fun s => ?_⟩
    exact Nat.cast_le.mpr (hPrOk s.val s.isLt).1
  · -- Unassigned items priced at reserve
    intro s hun
    have hp := (hPrOk s.val s.isLt).2
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, binEq_eq_true_iff] at hp
    rcases hp with ⟨i, hi, hai⟩ | heq
    · exfalso
      have hμi : μ ⟨i, hi⟩ = some s := by
        have hpos : 0 < assign.getD i 0 := by omega
        simp only [μ, hpos, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext (by dsimp only; omega)
      exact hun ⟨i, hi⟩ hμi
    · exact congrArg (fun n : ℕ => (n : ℝ)) heq
  · -- No blocking pair
    intro i j ⟨hutil, hlt⟩
    rw [x.toMarket.utility_lt_utility_iff_of_le (hBudFeas i) (le_of_lt hlt)] at hutil
    cases j with
    | none =>
      by_cases hpos : 0 < assign.getD i.val 0
      · have hbi := hBudIR i.val i.isLt
        simp only [hpos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbi
        have hμi : μ i = some ⟨assign.getD i.val 0 - 1, by have := hAssLe i; omega⟩ := by
          simp only [μ, hpos, ↓reduceDIte]
        rw [hμi] at hutil
        simp only [AssignmentMarket.itemVal_some, AssignmentMarket.itemVal_none, Nat.cast_zero, p,
          sub_zero, MBSBMInstance.toMarket] at hutil
        have hleR : (prices.getD (assign.getD i.val 0 - 1) 0 : ℝ) ≤
            ((x.valuations.getD i.val []).getD (assign.getD i.val 0 - 1) 0 : ℝ) :=
          Nat.cast_le.mpr hbi.2
        linarith
      · have hμi : μ i = none := by simp only [μ, hpos, ↓reduceDIte]
        rw [hμi] at hutil
        linarith
    | some s =>
      have hPsLtB : prices.getD s.val 0 < x.budgets.getD i.val 0 := by
        rw [toMarket_budget_eq hwf i] at hlt
        exact Nat.cast_lt.mp hlt
      have hnb := hNoBlk i.val i.isLt s.val s.isLt
      simp only [hPsLtB, ↓reduceIte] at hnb
      by_cases hpos : 0 < assign.getD i.val 0
      · simp only [hpos, ↓reduceIte, decide_eq_true_eq] at hnb
        have hμi : μ i = some ⟨assign.getD i.val 0 - 1, by have := hAssLe i; omega⟩ := by
          simp only [μ, hpos, ↓reduceDIte]
        rw [hμi] at hutil
        simp only [AssignmentMarket.itemVal_some, p, MBSBMInstance.toMarket] at hutil
        have hnbR : ((x.valuations.getD i.val []).getD s.val 0 : ℝ) +
            (prices.getD (assign.getD i.val 0 - 1) 0 : ℝ) ≤
            ((x.valuations.getD i.val []).getD (assign.getD i.val 0 - 1) 0 : ℝ) +
              (prices.getD s.val 0 : ℝ) := by exact_mod_cast hnb
        linarith
      · simp only [hpos, ↓reduceIte, decide_eq_true_eq] at hnb
        have hμi : μ i = none := by simp only [μ, hpos, ↓reduceDIte]
        rw [hμi] at hutil
        simp only [AssignmentMarket.itemVal_some, AssignmentMarket.itemVal_none, Nat.cast_zero, p,
          sub_zero, MBSBMInstance.toMarket] at hutil
        have hnbR : ((x.valuations.getD i.val []).getD s.val 0 : ℝ) ≤ (prices.getD s.val 0 : ℝ) :=
          Nat.cast_le.mpr hnb
        linarith
  · -- Social welfare ≥ target
    rw [AssignmentMarket.socialWelfare_eq_sum_val_sub_sum_reserve, ← Finset.sum_sub_distrib]
    have hsum_eq :
        (((List.range x.budgets.length).map fun i =>
          if 0 < assign.getD i 0 then
            (x.valuations.getD i []).getD (assign.getD i 0 - 1) 0 -
              x.reserves.getD (assign.getD i 0 - 1) 0
          else 0).sum : ℤ) =
        ∑ i : Fin x.budgets.length,
          ((x.toMarket.itemVal i (μ i) : ℤ) - (x.toMarket.itemReserve (μ i) : ℤ)) := by
      rw [← List.sum_ofFn, ← sum_map_natCast]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      by_cases hpos : 0 < assign.getD i 0
      · have hbi := hBudIR i hi1
        simp only [hpos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbi
        have hsLt : assign.getD i 0 - 1 < x.reserves.length := by
          have := hAssLe ⟨i, hi1⟩; dsimp only at this; omega
        have hresLe := (hPrOk (assign.getD i 0 - 1) hsLt).1
        have hleV : x.reserves.getD (assign.getD i 0 - 1) 0 ≤
            (x.valuations.getD i []).getD (assign.getD i 0 - 1) 0 := hresLe.trans hbi.2
        have hμi : μ ⟨i, hi1⟩ = some ⟨assign.getD i 0 - 1, hsLt⟩ := by
          simp only [μ, hpos, ↓reduceDIte]
        simp only [hpos, ↓reduceIte, hμi, AssignmentMarket.itemVal_some,
          AssignmentMarket.itemReserve_some, MBSBMInstance.toMarket]
        exact Nat.cast_sub hleV
      · have hμi : μ ⟨i, hi1⟩ = none := by simp only [μ, hpos, ↓reduceDIte]
        simp only [hpos, ↓reduceIte, hμi, AssignmentMarket.itemVal_none,
          AssignmentMarket.itemReserve_none, Nat.cast_zero, sub_self]
    rw [← hsum_eq]
    exact Nat.cast_le.mpr hWelf

private theorem mbsbmCheck_complete (x : MBSBMInstance) (hx : x ∈ MBSBM) :
    ∃ w : List ℕ × List ℕ, mbsbmCheck (x, w) = true ∧
      (encPair (encList encNat) (encList encNat) w).length ≤
        (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + 1).eval
          (encMBSBM x).length := by
  rcases hx with ⟨hwf, μ, p, hcore, hwelf⟩
  obtain ⟨pNat, _hpNone, hpRes, hpUn, hpBud, hcoreNat⟩ :=
    AssignmentMarket.exists_int_coreOutcome_of_real x.toMarket hcore
  let assign : List ℕ := List.ofFn fun i : Fin x.budgets.length =>
    match μ i with | none => 0 | some s => s.val + 1
  let prices : List ℕ := List.ofFn fun s : Fin x.reserves.length => pNat (some s)
  have hAssLen : assign.length = x.budgets.length := by simp [assign]
  have hPrLen : prices.length = x.reserves.length := by simp [prices]
  have hAssGet : ∀ i : Fin x.budgets.length, assign.getD i.val 0 =
      match μ i with | none => 0 | some s => s.val + 1 := fun i => by
    have hi : i.val < assign.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    simp [assign]
  have hPrGet : ∀ s : Fin x.reserves.length, prices.getD s.val 0 = pNat (some s) := fun s => by
    have hs : s.val < prices.length := by omega
    rw [List.getD_eq_getElem _ _ hs]
    simp [prices]
  have hcheck : mbsbmCheck (x, (assign, prices)) = true := by
    simp only [mbsbmCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf.1, hwf.2.1⟩, hwf.2.2⟩, ⟨hAssLen, hPrLen⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- assignRange
      intro a ha
      rw [List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      cases μ i with
      | none => exact Nat.zero_le _
      | some s => exact s.isLt
    · -- assignInj
      intro i₁ hi₁ i₂ hi₂
      simp only [Bool.or_eq_true, beq_iff_eq, binEq_eq_true_iff, Bool.not_eq_true']
      by_cases heq : i₁ = i₂
      · exact Or.inl (Or.inl heq)
      · rw [hAssGet ⟨i₁, hi₁⟩, hAssGet ⟨i₂, hi₂⟩]
        cases h1 : μ ⟨i₁, hi₁⟩ with
        | none => exact Or.inl (Or.inr rfl)
        | some s₁ =>
          cases h2 : μ ⟨i₂, hi₂⟩ with
          | none =>
            right
            rw [Bool.eq_false_iff]
            intro htr
            have h0 := (binEq_eq_true_iff _ _).mp htr
            exact Nat.succ_ne_zero s₁.val h0
          | some s₂ =>
            right
            rw [Bool.eq_false_iff]
            intro htr
            have hseq : s₁ = s₂ := Fin.ext (Nat.succ.inj ((binEq_eq_true_iff _ _).mp htr))
            subst hseq
            have := hcoreNat.1.1 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ s₁ h1 h2
            exact heq (congrArg Fin.val this)
    · -- priceOk
      intro j hj
      let s : Fin x.reserves.length := ⟨j, hj⟩
      rw [hPrGet s]
      refine ⟨hpRes s, ?_⟩
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, binEq_eq_true_iff]
      by_cases hex : ∃ i : Fin x.budgets.length, μ i = some s
      · rcases hex with ⟨i, hi⟩
        exact Or.inl ⟨i.val, i.isLt, by rw [hAssGet i, hi]⟩
      · push Not at hex
        exact Or.inr (hpUn s hex)
    · -- budgetIR
      intro i hi
      let fi : Fin x.budgets.length := ⟨i, hi⟩
      rw [hAssGet fi]
      cases hμi : μ fi with
      | none => simp
      | some s =>
        have hpos : 0 < s.val + 1 := Nat.succ_pos _
        simp only [hpos, ↓reduceIte, Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq]
        rw [hPrGet s]
        refine ⟨?_, ?_⟩
        · have hb := hpBud fi s hμi
          rwa [toMarket_budget_eq hwf fi] at hb
        · have hir := hcoreNat.buyer_ir fi
          rw [hμi, AssignmentMarket.itemVal_some] at hir
          exact Nat.cast_le.mp hir
    · -- noBlock
      intro i hi j hj
      let fi : Fin x.budgets.length := ⟨i, hi⟩
      let fs : Fin x.reserves.length := ⟨j, hj⟩
      rw [hPrGet fs]
      by_cases hlt : pNat (some fs) < x.budgets.getD i 0
      · simp only [hlt, ↓reduceIte]
        rw [hAssGet fi]
        have hltR : (pNat (some fs) : ℝ) < (x.toMarket.budget fi : ℝ) := by
          rw [toMarket_budget_eq hwf fi]; exact Nat.cast_lt.mpr hlt
        have hval := hcoreNat.val_sub_price_ge_of_lt_budget (i := fi) (j := some fs) hltR
        cases hμi : μ fi with
        | none =>
          simp only [lt_self_iff_false, ↓reduceIte, decide_eq_true_eq]
          rw [hμi, AssignmentMarket.itemVal_some, AssignmentMarket.itemVal_none,
            _hpNone] at hval
          simp only [Nat.cast_zero, sub_zero, MBSBMInstance.toMarket] at hval
          have hleR : ((x.valuations.getD i []).getD j 0 : ℝ) ≤ (pNat (some fs) : ℝ) := by
            linarith
          exact Nat.cast_le.mp hleR
        | some s₀ =>
          have hpos : 0 < s₀.val + 1 := Nat.succ_pos _
          simp only [hpos, ↓reduceIte, Nat.add_sub_cancel, decide_eq_true_eq]
          rw [hPrGet s₀]
          rw [hμi, AssignmentMarket.itemVal_some, AssignmentMarket.itemVal_some] at hval
          dsimp only [MBSBMInstance.toMarket] at hval
          have hleR : (((x.valuations.getD i []).getD j 0 + pNat (some s₀) : ℕ) : ℝ) ≤
              (((x.valuations.getD i []).getD s₀.val 0 + pNat (some fs) : ℕ) : ℝ) := by
            push_cast; linarith
          exact Nat.cast_le.mp hleR
      · simp only [hlt, ↓reduceIte]
    · -- welfare
      have hsum_eq :
          (((List.range x.budgets.length).map fun i =>
            if 0 < assign.getD i 0 then
              (x.valuations.getD i []).getD (assign.getD i 0 - 1) 0 -
                x.reserves.getD (assign.getD i 0 - 1) 0
            else 0).sum : ℤ) =
          x.toMarket.socialWelfare μ := by
        rw [AssignmentMarket.socialWelfare_eq_sum_val_sub_sum_reserve, ← Finset.sum_sub_distrib,
          ← List.sum_ofFn, ← sum_map_natCast]
        congr 1
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        let fi : Fin x.budgets.length := ⟨i, hi1⟩
        rw [hAssGet fi]
        cases hμi : μ fi with
        | none =>
          simp only [lt_self_iff_false, ↓reduceIte, AssignmentMarket.itemVal_none,
            AssignmentMarket.itemReserve_none, Nat.cast_zero, sub_self]
        | some s =>
          have hpos : 0 < s.val + 1 := Nat.succ_pos _
          have hir := hcoreNat.buyer_ir fi
          rw [hμi, AssignmentMarket.itemVal_some] at hir
          have hpLeV : pNat (some s) ≤ x.toMarket.val fi s := Nat.cast_le.mp hir
          have hrLeV : x.toMarket.reserve s ≤ x.toMarket.val fi s := (hpRes s).trans hpLeV
          simp only [hpos, ↓reduceIte, Nat.add_sub_cancel, AssignmentMarket.itemVal_some,
            AssignmentMarket.itemReserve_some]
          exact Nat.cast_sub hrLeV
      have hcast : (x.target : ℤ) ≤
          (((List.range x.budgets.length).map fun i =>
            if 0 < assign.getD i 0 then
              (x.valuations.getD i []).getD (assign.getD i 0 - 1) 0 -
                x.reserves.getD (assign.getD i 0 - 1) 0
            else 0).sum : ℤ) := hsum_eq ▸ hwelf
      exact Int.ofNat_le.mp hcast
  -- Polynomial encoding-length bound on `(assign, prices)`
  let L := (encMBSBM x).length
  have hBudLen : (encList encNat x.budgets).length ≤ L := by
    have hL : L = (encMBSBMFields (x.valuations, (x.budgets, (x.reserves, x.target)))).length := rfl
    rw [hL]
    simp only [encMBSBMFields, length_encPair]
    omega
  have hResLen : (encList encNat x.reserves).length ≤ L := by
    have hL : L = (encMBSBMFields (x.valuations, (x.budgets, (x.reserves, x.target)))).length := rfl
    rw [hL]
    simp only [encMBSBMFields, length_encPair]
    omega
  have hnB_le : x.budgets.length ≤ L := (length_le_length_encList encNat x.budgets).trans hBudLen
  have hnS_le : x.reserves.length ≤ L := (length_le_length_encList encNat x.reserves).trans hResLen
  have hAssElem : ∀ a ∈ assign, (encNat a).length ≤ L := by
    intro a ha
    rw [List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩
    have ha_le : (match μ i with | none => 0 | some s => s.val + 1) ≤ x.reserves.length := by
      cases μ i with
      | none => exact Nat.zero_le _
      | some s => exact s.isLt
    have hsz : (encNat (match μ i with | none => 0 | some s => s.val + 1)).length ≤
        (match μ i with | none => 0 | some s => s.val + 1) := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr Nat.lt_two_pow_self
    exact (hsz.trans ha_le).trans hnS_le
  have hPrElem : ∀ q ∈ prices, (encNat q).length ≤ L := by
    intro q hq
    rw [List.mem_ofFn] at hq
    rcases hq with ⟨s, rfl⟩
    by_cases hex : ∃ i : Fin x.budgets.length, μ i = some s
    · rcases hex with ⟨i, hi⟩
      have hle : pNat (some s) ≤ x.budgets.getD i.val 0 := by
        have := hpBud i s hi; rwa [toMarket_budget_eq hwf i] at this
      have hmem : x.budgets.getD i.val 0 ∈ x.budgets := by
        rw [List.getD_eq_getElem _ _ i.isLt]; exact List.getElem_mem i.isLt
      have h1 : (encNat (pNat (some s))).length ≤ (encNat (x.budgets.getD i.val 0)).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_size hle
      exact (h1.trans (length_le_encList_of_mem encNat hmem)).trans hBudLen
    · push Not at hex
      have heq : pNat (some s) = x.reserves.getD s.val 0 := hpUn s hex
      have hmem : x.reserves.getD s.val 0 ∈ x.reserves := by
        rw [List.getD_eq_getElem _ _ s.isLt]; exact List.getElem_mem s.isLt
      rw [heq]
      exact (length_le_encList_of_mem encNat hmem).trans hResLen
  have hLenA : (encList encNat assign).length ≤ L * (2 * L + 1) :=
    (length_encList_le encNat assign hAssElem).trans
      (Nat.mul_le_mul_right _ (hAssLen ▸ hnB_le))
  have hLenP : (encList encNat prices).length ≤ L * (2 * L + 1) :=
    (length_encList_le encNat prices hPrElem).trans
      (Nat.mul_le_mul_right _ (hPrLen ▸ hnS_le))
  refine ⟨(assign, prices), hcheck, ?_⟩
  simp only [length_encPair, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-- **`MBSBM ∈ NP`** (`main.tex:773`): verified in polynomial time via bounded integer core-price
certificates (`AssignmentMarket.exists_int_coreOutcome_of_real`). -/
theorem mbsbm_mem_NP : MBSBM ∈ NP encMBSBM :=
  mem_NP_of_check (p := Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + 1)
    (Decoder.pair (.list .nat) (.list .nat))
    computableInPolyTime_mbsbmCheck mbsbmCheck_sound mbsbmCheck_complete

/-- **`MBSBMZeroReserve ∈ NP`**: verified by adding the balanced zero-reserve test to
`mbsbmCheck`. -/
theorem mbsbmZeroReserve_mem_NP : MBSBMZeroReserve ∈ NP encMBSBM := by
  let checkZero : MBSBMInstance × (List ℕ × List ℕ) → Bool := fun inp =>
    mbsbmCheck inp && (inp.1.reserves.length == inp.1.budgets.length) &&
      inp.1.reserves.all (fun r => binEq r 0)
  have hcheck : ComputableInPolyTime checkZero
      (encPair encMBSBM (encPair (encList encNat) (encList encNat))) encBool := by
    let encIn := encPair encMBSBM (encPair (encList encNat) (encList encNat))
    have hx : ComputableInPolyTime (fun p : MBSBMInstance × (List ℕ × List ℕ) => p.1)
        encIn encMBSBM := fst _ _
    refine bool_and' (bool_and' computableInPolyTime_mbsbmCheck ?_) ?_
    · exact unary_beq ((length_list encNat).comp (encMBSBM_reserves_polyTime hx))
        ((length_list encNat).comp (encMBSBM_budgets_polyTime hx))
    · exact allWithInput (encMBSBM_reserves_polyTime hx)
        (computableInPolyTime_binEq (snd _ _) (const 0))
  refine mem_NP_of_check
    (p := Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + 1)
    (Decoder.pair (.list .nat) (.list .nat)) hcheck ?_ ?_
  · intro x w hw
    simp only [checkZero, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, binEq_eq_true_iff] at hw
    exact ⟨mbsbmCheck_sound x w hw.1.1, hw.1.2, hw.2⟩
  · intro x ⟨hxM, hbal, hzr⟩
    obtain ⟨w, hw, hlen⟩ := mbsbmCheck_complete x hxM
    refine ⟨w, ?_, hlen⟩
    simp only [checkZero, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, binEq_eq_true_iff]
    exact ⟨⟨hw, hbal⟩, hzr⟩

end Papers.arxiv_2205_06132
