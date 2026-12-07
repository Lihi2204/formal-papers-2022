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
public import «Papers».arxiv_2211_17199.MRMPolyTime
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Encodable Advice Generation Instances and `NP` Membership (Section 5)

Defines the concrete poly-time encodable representation `RawAGInstance` of an Advice Generation
instance (`main.tex:872-909`), the three decision languages `AGMRMLang`, `AGMRMOneGtOneLang`
(exactly one agent with `ρ_i > 1`, `main.tex:1373-1375`), and `AGMaxSAMRMLang`, proves that all
three belong to `NP`, and establishes the reduction `AGMRMLang ≤_p AGMaxSAMRMLang`
(`main.tex:1396-1403`).

## Main definitions

- `RawAGInstance`, `encRawAGInstance`, `RawAGInstance.IsWellFormed`, `RawAGInstance.toAGInstance`,
  `RawAGInstance.HasOneGtOne`.
- `AGMRMLang`, `AGMRMOneGtOneLang`, `AGMaxSAMRMLang`.

## Main results

- `AGMaxSAMRMLang_mem_NP`, `polyTimeReducible_AGMRM_AGMaxSAMRM`,
  `AGMRMLang_mem_NP`, `AGMRMOneGtOneLang_mem_NP`.
-/

public section

namespace Papers.arxiv_2211_17199

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

/-! ### Encodable Advice Generation instances -/

/-- Poly-time encodable representation of an `AGInstance` (`main.tex:872-909`):
- `numResources` (`m`) and `numRounds` (`k`) are unary-encoded;
- each agent entry `(((K_i, ρ_i), labelCosts_i), β_i)` stores permissible rounds `K_i` (unary),
  round requirement `ρ_i` (unary), positive label removal costs `labelCosts_i` (binary `encNat`),
  and relaxation budget `β_i` (binary `encNat`);
- each restricted edge entry `((i, j), Γ)` records `{x_i, y_j} ∈ E_R` together with its list of
  restriction label indices `Γ` (unary). -/
@[ext]
structure RawAGInstance where
  /-- Number of resources `m`. -/
  numResources : ℕ
  /-- Number of matching rounds `k`. -/
  numRounds : ℕ
  /-- Per-agent specifications `(((K_i, ρ_i), labelCosts_i), β_i)`. -/
  agents : List (((List ℕ × ℕ) × List ℕ) × ℕ)
  /-- Restricted edges `((i, j), Γ_e)` in `E_R`. -/
  restrictedEdges : List ((ℕ × ℕ) × List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `RawAGInstance` with unary indices and binary costs/budgets. -/
enc_structure encRawAGInstance : RawAGInstance where
  numResources : encUnary,
  numRounds : encUnary,
  agents :
    (encList (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat)),
  restrictedEdges : (encList (encPair (encPair encUnary encUnary) (encList encUnary)))

attribute [local fun_prop] encRawAGInstance_numResources_polyTime
  encRawAGInstance_numRounds_polyTime encRawAGInstance_agents_polyTime
  encRawAGInstance_restrictedEdges_polyTime encRawAGInstance_mk_polyTime

namespace RawAGInstance

/-- Executable well-formedness check: every agent satisfies `ρ_i ≤ |K_i ∩ Fin k|` and every label
removal cost is strictly positive (`main.tex:784`). -/
@[expose] def isWellFormedBool (x : RawAGInstance) : Bool :=
  x.agents.all fun a =>
    decide (a.1.1.2 ≤ RawMRMInstance.validRoundCount x.numRounds a.1.1.1) &&
    a.1.2.all fun c => decide (0 < c)

/-- Well-formedness predicate for `RawAGInstance`. -/
def IsWellFormed (x : RawAGInstance) : Prop :=
  (∀ i : Fin x.agents.length,
    (x.agents[i]).1.1.2 ≤ (univ.filter fun r : Fin x.numRounds => r.val ∈ (x.agents[i]).1.1.1).card)
  ∧ ∀ (i : Fin x.agents.length) (t : Fin (x.agents[i]).1.2.length), 0 < (x.agents[i]).1.2[t]

theorem isWellFormedBool_eq_true_iff (x : RawAGInstance) :
    x.isWellFormedBool = true ↔ x.IsWellFormed := by
  simp only [isWellFormedBool, IsWellFormed, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i t => ?_⟩
    · rw [← RawMRMInstance.validRoundCount_eq_card]
      exact (h _ (List.getElem_mem i.isLt)).1
    · exact (h _ (List.getElem_mem i.isLt)).2 _ (List.getElem_mem t.isLt)
  · rintro ⟨h1, h2⟩ a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    refine ⟨?_, fun c hc => ?_⟩
    · rw [RawMRMInstance.validRoundCount_eq_card]
      exact h1 ⟨i, hi⟩
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
      exact h2 ⟨i, hi⟩ ⟨t, ht⟩

theorem computableInPolyTime_isWellFormedBool :
    ComputableInPolyTime isWellFormedBool encRawAGInstance encBool := by
  have hvalid : ComputableInPolyTime
      (fun p : ℕ × (((List ℕ × ℕ) × List ℕ) × ℕ) =>
        RawMRMInstance.validRoundCount p.1 p.2.1.1.1)
      (encPair encUnary
        (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat))
      encUnary := by
    have hfilt : ComputableInPolyTime
        (fun p : ℕ × (((List ℕ × ℕ) × List ℕ) × ℕ) =>
          (List.range p.1).filter fun r => decide (r ∈ p.2.1.1.1))
        (encPair encUnary
          (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat))
        (encList encUnary) :=
      filterWithInput (by fun_prop) (decide_mem (by fun_prop) (by fun_prop))
    exact (length_list encUnary).comp hfilt
  have hreq : ComputableInPolyTime
      (fun p : ℕ × (((List ℕ × ℕ) × List ℕ) × ℕ) =>
        decide (p.2.1.1.2 ≤ RawMRMInstance.validRoundCount p.1 p.2.1.1.1))
      (encPair encUnary
        (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat))
      encBool :=
    unary_le.comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : ℕ × (((List ℕ × ℕ) × List ℕ) × ℕ) => p.2.1.1.2)
        (encPair encUnary
          (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat))
        encUnary).prod hvalid)
  have hposRow : ComputableInPolyTime
      (fun q : Unit × ℕ => decide (0 < q.2)) (encPair encUnit encNat) encBool :=
    binary_lt' (const 0) (by fun_prop)
  have hpos : ComputableInPolyTime
      (fun p : ℕ × (((List ℕ × ℕ) × List ℕ) × ℕ) => p.2.1.2.all fun c => decide (0 < c))
      (encPair encUnary
        (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat))
      encBool :=
    allWith hposRow (const ()) (by fun_prop)
  exact allWith (bool_and' hreq hpos) (by fun_prop) (by fun_prop)

/-- Canonical `AGInstance` decoded from a `RawAGInstance`. -/
@[expose] def toAGInstance (x : RawAGInstance) : AGInstance where
  n := x.agents.length
  m := x.numResources
  k := x.numRounds
  permRounds := fun i => univ.filter fun r : Fin x.numRounds => r.val ∈ (x.agents[i]).1.1.1
  req := fun i =>
    min (x.agents[i]).1.1.2
      (univ.filter fun r : Fin x.numRounds => r.val ∈ (x.agents[i]).1.1.1).card
  req_le_card := fun _ => Nat.min_le_right _ _
  numLabels := fun i => (x.agents[i]).1.2.length
  cost := fun i t => ((max 1 ((x.agents[i]).1.2[t]) : ℕ) : ℝ)
  cost_pos := fun _ _ => Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _))
  budget := fun i => ((x.agents[i]).2 : ℝ)
  edgeInGR := fun e => x.restrictedEdges.any fun p => decide (p.1 = (e.1.val, e.2.val))
  edgeLabels := fun i j =>
    univ.filter fun t =>
      x.restrictedEdges.any fun p => decide (p.1 = (i.val, j.val)) && decide (t.val ∈ p.2)

theorem toAGInstance_req_of_isWellFormed {x : RawAGInstance} (h : x.IsWellFormed)
    (i : Fin x.toAGInstance.n) :
    x.toAGInstance.req i = (x.agents[i.val]'i.isLt).1.1.2 :=
  Nat.min_eq_left (h.1 i)

theorem toAGInstance_cost_of_isWellFormed {x : RawAGInstance} (h : x.IsWellFormed)
    (i : Fin x.toAGInstance.n) (t : Fin (x.toAGInstance.numLabels i)) :
    x.toAGInstance.cost i t = (((x.agents[i.val]'i.isLt).1.2[t.val]'t.isLt : ℕ) : ℝ) :=
  congrArg (Nat.cast : ℕ → ℝ) (Nat.max_eq_right (h.2 i t))

/-- Predicate asserting that exactly one agent has `ρ_i > 1` (`main.tex:1374-1375`). -/
def HasOneGtOne (x : RawAGInstance) : Prop :=
  (univ.filter fun i : Fin x.toAGInstance.n => 1 < x.toAGInstance.req i).card = 1

/-- Executable test for `HasOneGtOne` on well-formed `RawAGInstance`s. -/
@[expose] def hasOneGtOneBool (x : RawAGInstance) : Bool :=
  decide (((List.range x.agents.length).filter fun i =>
    decide (1 < (x.agents.getD i ((([], 0), []), 0)).1.1.2)).length = 1)

theorem hasOneGtOneBool_eq_true_iff {x : RawAGInstance} (hwf : x.IsWellFormed) :
    x.hasOneGtOneBool = true ↔ x.HasOneGtOne := by
  unfold hasOneGtOneBool HasOneGtOne
  simp only [decide_eq_true_eq]
  have hnd : ((List.range x.agents.length).filter fun i =>
      decide (1 < (x.agents.getD i ((([], 0), []), 0)).1.1.2)).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hcard :
      (((List.range x.agents.length).filter fun i =>
        decide (1 < (x.agents.getD i ((([], 0), []), 0)).1.1.2)).toFinset).card =
      (univ.filter fun i : Fin x.toAGInstance.n => 1 < x.toAGInstance.req i).card := by
    refine Finset.card_bij
      (fun i hi => ⟨i, (List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hi)).1)⟩)
      ?_ (fun _ _ _ _ h => congrArg Fin.val h) ?_
    · intro i hi
      have hi' := List.mem_filter.1 (List.mem_toFinset.1 hi)
      have hilt : i < x.agents.length := List.mem_range.1 hi'.1
      have hgt : 1 < (x.agents[i]'hilt).1.1.2 := by
        simpa only [decide_eq_true_eq, List.getD_eq_getElem _ _ hilt] using hi'.2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rwa [toAGInstance_req_of_isWellFormed hwf ⟨i, hilt⟩]
    · intro i hi
      have hgt : 1 < x.toAGInstance.req i := (Finset.mem_filter.1 hi).2
      rw [toAGInstance_req_of_isWellFormed hwf i] at hgt
      refine ⟨i.val, List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_range.2 i.isLt, ?_⟩), rfl⟩
      have hiLt : i.val < x.agents.length := i.isLt
      simp only [List.getD_eq_getElem _ _ hiLt, decide_eq_true_eq]
      exact hgt
  rw [hcard]

theorem computableInPolyTime_hasOneGtOneBool :
    ComputableInPolyTime hasOneGtOneBool encRawAGInstance encBool := by
  have hag : ComputableInPolyTime
      (fun p : RawAGInstance × ℕ => p.1.agents.getD p.2 ((([], 0), []), 0))
      (encPair encRawAGInstance encUnary)
      (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat) :=
    listGetDWithInput (by fun_prop) (by fun_prop) ((([], 0), []), 0)
  have hgt : ComputableInPolyTime
      (fun p : RawAGInstance × ℕ => decide (1 < (p.1.agents.getD p.2 ((([], 0), []), 0)).1.1.2))
      (encPair encRawAGInstance encUnary) encBool :=
    unary_lt.comp ((const 1).prod (hag.fst'.fst'.snd'))
  have hfilt : ComputableInPolyTime
      (fun x : RawAGInstance => (List.range x.agents.length).filter fun i =>
        decide (1 < (x.agents.getD i ((([], 0), []), 0)).1.1.2))
      encRawAGInstance (encList encUnary) :=
    filterWithInput (by fun_prop) hgt
  have hlen : ComputableInPolyTime
      (fun x : RawAGInstance => ((List.range x.agents.length).filter fun i =>
        decide (1 < (x.agents.getD i ((([], 0), []), 0)).1.1.2)).length)
      encRawAGInstance encUnary :=
    (length_list encUnary).comp hfilt
  exact hlen.decide_eq' (const 1)

end RawAGInstance

/-! ### Decision languages for `AG-MRM` and `AG-MaxSA-MRM` -/

/-- Decision language for `AG-MaxSA-MRM` (`main.tex:905-908`): pairs `(x, Q)` where `x` is a
well-formed `RawAGInstance` admitting valid advice and a `k`-round matching with `≥ Q` satisfied
agents. -/
def AGMaxSAMRMLang : Set (RawAGInstance × ℕ) :=
  { p | p.1.IsWellFormed ∧ p.1.toAGInstance.HasAGMaxSASolution p.2 }

/-- Decision language for `AG-MRM` (`main.tex:894-898`). -/
def AGMRMLang : Set RawAGInstance :=
  { x | x.IsWellFormed ∧ x.toAGInstance.IsAGMRMSolvable }

/-- Decision language for `AG-MRM` restricted to instances where exactly one agent has `ρ_i > 1`
(`main.tex:1373-1375`). -/
def AGMRMOneGtOneLang : Set RawAGInstance :=
  { x | x ∈ AGMRMLang ∧ x.HasOneGtOne }

theorem mem_AGMaxSAMRMLang_iff {x : RawAGInstance} {Q : ℕ} :
    (x, Q) ∈ AGMaxSAMRMLang ↔ x.IsWellFormed ∧ x.toAGInstance.HasAGMaxSASolution Q :=
  Iff.rfl

theorem mem_AGMRMLang_iff {x : RawAGInstance} :
    x ∈ AGMRMLang ↔ x.IsWellFormed ∧ x.toAGInstance.IsAGMRMSolvable :=
  Iff.rfl

theorem mem_AGMRMOneGtOneLang_iff {x : RawAGInstance} :
    x ∈ AGMRMOneGtOneLang ↔ x ∈ AGMRMLang ∧ x.HasOneGtOne :=
  Iff.rfl

/-! ### `NP` membership for `AGMaxSAMRMLang`, `AGMRMLang`, and `AGMRMOneGtOneLang` -/

private abbrev encQuadU : (ℕ × ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encUnary)

private def agCandidates (p : RawAGInstance × ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((List.range p.1.agents.length).flatMap fun i =>
    (List.range (p.1.agents.getD i ((([], 0), []), 0)).1.2.length).map fun t => ((0, 0), (i, t))) ++
  ((List.range p.1.numRounds).flatMap fun r =>
    (List.range p.1.agents.length).flatMap fun i =>
      (List.range p.1.numResources).map fun j => ((1, r), (i, j)))

private def agEdgeAllowed (x : RawAGInstance) (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (e : ℕ × ℕ) : Bool :=
  (x.restrictedEdges.any fun p => decide (p.1 = e)) &&
  ((List.range (x.agents.getD e.1 ((([], 0), []), 0)).1.2.length).all fun t =>
    !(x.restrictedEdges.any fun p => decide (p.1 = e) && decide (t ∈ p.2)) ||
      decide (((0, 0), (e.1, t)) ∈ L))

private def agEntryValid (x : RawAGInstance) (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (e : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  if e.1.1 = 0 then
    decide (e.1.2 = 0) &&
    decide (e.2.1 < x.agents.length) &&
    decide (e.2.2 < (x.agents.getD e.2.1 ((([], 0), []), 0)).1.2.length)
  else
    decide (e.1.1 = 1) &&
    decide (e.1.2 < x.numRounds) &&
    decide (e.2.1 < x.agents.length) &&
    decide (e.2.2 < x.numResources) &&
    decide (e.1.2 ∈ (x.agents.getD e.2.1 ((([], 0), []), 0)).1.1.1) &&
    agEdgeAllowed x L e.2

private def agNoConflict (e₁ e₂ : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  decide (e₁.1.1 ≠ 1) || decide (e₂.1.1 ≠ 1) ||
    decide (e₁ = e₂) || decide (e₁.1.2 ≠ e₂.1.2) ||
    (decide (e₁.2.1 ≠ e₂.2.1) && decide (e₁.2.2 ≠ e₂.2.2))

private def agAgentCost (x : RawAGInstance) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) : ℕ :=
  let costs := (x.agents.getD i ((([], 0), []), 0)).1.2
  (((List.range costs.length).filter fun t =>
    decide (((0, 0), (i, t)) ∈ L)).map fun t => costs.getD t 0).sum

private def agBudgetOk (x : RawAGInstance) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  (List.range x.agents.length).all fun i =>
    decide (agAgentCost x L i ≤ (x.agents.getD i ((([], 0), []), 0)).2)

private def agSatCount (x : RawAGInstance) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ :=
  ((List.range x.agents.length).filter fun i =>
    decide ((x.agents.getD i ((([], 0), []), 0)).1.1.2 ≤
      (L.filter fun e => decide (e.1.1 = 1) && decide (e.2.1 = i)).length)).length

private def agCheck (q : (RawAGInstance × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  let x := q.1.1
  let Q := q.1.2
  let L := q.2
  x.isWellFormedBool &&
  L.all (agEntryValid x L) &&
  L.all (fun e₁ => L.all (agNoConflict e₁)) &&
  agBudgetOk x L &&
  decide (Q ≤ agSatCount x L)

private theorem computableInPolyTime_agCandidates :
    ComputableInPolyTime agCandidates (encPair encRawAGInstance encNat) (encList encQuadU) := by
  have h1 : ComputableInPolyTime
      (fun p : RawAGInstance × ℕ =>
        (List.range p.1.agents.length).flatMap fun i =>
          (List.range (p.1.agents.getD i ((([], 0), []), 0)).1.2.length).map fun t =>
            ((0, 0), (i, t)))
      (encPair encRawAGInstance encNat) (encList encQuadU) := by
    have hag : ComputableInPolyTime
        (fun q : (RawAGInstance × ℕ) × ℕ => q.1.1.agents.getD q.2 ((([], 0), []), 0))
        (encPair (encPair encRawAGInstance encNat) encUnary)
        (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat) :=
      listGetDWithInput (by fun_prop) (by fun_prop) ((([], 0), []), 0)
    have hlen : ComputableInPolyTime
        (fun q : (RawAGInstance × ℕ) × ℕ =>
          (q.1.1.agents.getD q.2 ((([], 0), []), 0)).1.2.length)
        (encPair (encPair encRawAGInstance encNat) encUnary) encUnary :=
      (length_list encNat).comp (hag.fst'.snd')
    have hmap : ComputableInPolyTime
        (fun s : ℕ × ℕ => ((0, 0), (s.1, s.2)))
        (encPair encUnary encUnary) encQuadU := by
      fun_prop
    have hinner : ComputableInPolyTime
        (fun q : (RawAGInstance × ℕ) × ℕ =>
          (List.range (q.1.1.agents.getD q.2 ((([], 0), []), 0)).1.2.length).map fun t =>
            ((0, 0), (q.2, t)))
        (encPair (encPair encRawAGInstance encNat) encUnary) (encList encQuadU) :=
      mapWith hmap (by fun_prop) (ComputableInPolyTime.range.comp hlen)
    exact flatMapWithInput (by fun_prop) hinner
  have h2 : ComputableInPolyTime
      (fun p : RawAGInstance × ℕ =>
        (List.range p.1.numRounds).flatMap fun r =>
          (List.range p.1.agents.length).flatMap fun i =>
            (List.range p.1.numResources).map fun j => ((1, r), (i, j)))
      (encPair encRawAGInstance encNat) (encList encQuadU) := by
    have hmap : ComputableInPolyTime
        (fun s : (((RawAGInstance × ℕ) × ℕ) × ℕ) × ℕ => ((1, s.1.1.2), (s.1.2, s.2)))
        (encPair (encPair (encPair (encPair encRawAGInstance encNat) encUnary) encUnary) encUnary)
        encQuadU := by fun_prop
    have hid : ComputableInPolyTime
        (fun q : ((RawAGInstance × ℕ) × ℕ) × ℕ => q)
        (encPair (encPair (encPair encRawAGInstance encNat) encUnary) encUnary)
        (encPair (encPair (encPair encRawAGInstance encNat) encUnary) encUnary) := by fun_prop
    have hinner2 : ComputableInPolyTime
        (fun q : ((RawAGInstance × ℕ) × ℕ) × ℕ =>
          (List.range q.1.1.1.numResources).map fun j => ((1, q.1.2), (q.2, j)))
        (encPair (encPair (encPair encRawAGInstance encNat) encUnary) encUnary)
        (encList encQuadU) :=
      mapWith hmap hid (by fun_prop)
    have hinner1 : ComputableInPolyTime
        (fun q : (RawAGInstance × ℕ) × ℕ =>
          (List.range q.1.1.agents.length).flatMap fun i =>
            (List.range q.1.1.numResources).map fun j => ((1, q.2), (i, j)))
        (encPair (encPair encRawAGInstance encNat) encUnary) (encList encQuadU) :=
      flatMapWithInput (by fun_prop) hinner2
    exact flatMapWithInput (by fun_prop) hinner1
  exact (listAppend encQuadU).comp (h1.prod h2)

private theorem computableInPolyTime_agEdgeAllowed :
    ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        agEdgeAllowed s.1.1 s.1.2 s.2)
      (encPair (encPair encRawAGInstance (encList encQuadU)) (encPair encUnary encUnary))
      encBool := by
  have hEdgeTest : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ((ℕ × ℕ) × List ℕ) => decide (r.2.1 = r.1))
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encUnary encUnary) (encList encUnary))) encBool := by fun_prop
  have hhasEdge : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        s.1.1.restrictedEdges.any fun p => decide (p.1 = s.2))
      (encPair (encPair encRawAGInstance (encList encQuadU)) (encPair encUnary encUnary))
      encBool :=
    anyWith hEdgeTest (by fun_prop) (by fun_prop)
  have hag : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        s.1.1.agents.getD s.2.1 ((([], 0), []), 0))
      (encPair (encPair encRawAGInstance (encList encQuadU)) (encPair encUnary encUnary))
      (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat) :=
    listGetDWithInput (by fun_prop) (by fun_prop) ((([], 0), []), 0)
  have hlen : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        (s.1.1.agents.getD s.2.1 ((([], 0), []), 0)).1.2.length)
      (encPair (encPair encRawAGInstance (encList encQuadU)) (encPair encUnary encUnary))
      encUnary :=
    (length_list encNat).comp (hag.fst'.snd')
  have hhasLab : ComputableInPolyTime
      (fun q : ((RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ =>
        q.1.1.1.restrictedEdges.any fun p => decide (p.1 = q.1.2) && decide (q.2 ∈ p.2))
      (encPair (encPair (encPair encRawAGInstance (encList encQuadU))
        (encPair encUnary encUnary)) encUnary) encBool := by
    have htest : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × List ℕ) =>
          decide (r.2.1 = r.1.1) && decide (r.1.2 ∈ r.2.2))
        (encPair (encPair (encPair encUnary encUnary) encUnary)
          (encPair (encPair encUnary encUnary) (encList encUnary))) encBool :=
      bool_and' (by fun_prop) (decide_mem (by fun_prop) (by fun_prop))
    have hpar : ComputableInPolyTime
        (fun q : ((RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => (q.1.2, q.2))
        (encPair (encPair (encPair encRawAGInstance (encList encQuadU))
          (encPair encUnary encUnary)) encUnary)
        (encPair (encPair encUnary encUnary) encUnary) := by fun_prop
    have hlist : ComputableInPolyTime
        (fun q : ((RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ =>
          q.1.1.1.restrictedEdges)
        (encPair (encPair (encPair encRawAGInstance (encList encQuadU))
          (encPair encUnary encUnary)) encUnary)
        (encList (encPair (encPair encUnary encUnary) (encList encUnary))) := by fun_prop
    exact anyWith htest hpar hlist
  have hinL : ComputableInPolyTime
      (fun q : ((RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ =>
        decide (((0, 0), (q.1.2.1, q.2)) ∈ q.1.1.2))
      (encPair (encPair (encPair encRawAGInstance (encList encQuadU))
        (encPair encUnary encUnary)) encUnary) encBool :=
    decide_mem (by fun_prop) (by fun_prop)
  have hstep : ComputableInPolyTime
      (fun q : ((RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ =>
        !(q.1.1.1.restrictedEdges.any fun p => decide (p.1 = q.1.2) && decide (q.2 ∈ p.2)) ||
          decide (((0, 0), (q.1.2.1, q.2)) ∈ q.1.1.2))
      (encPair (encPair (encPair encRawAGInstance (encList encQuadU))
        (encPair encUnary encUnary)) encUnary) encBool :=
    bool_or' (bool_not.comp hhasLab) hinL
  have hid : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) => s)
      (encPair (encPair encRawAGInstance (encList encQuadU)) (encPair encUnary encUnary))
      (encPair (encPair encRawAGInstance (encList encQuadU)) (encPair encUnary encUnary)) := by
    fun_prop
  have hallLabs : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        (List.range (s.1.1.agents.getD s.2.1 ((([], 0), []), 0)).1.2.length).all fun t =>
          !(s.1.1.restrictedEdges.any fun p => decide (p.1 = s.2) && decide (t ∈ p.2)) ||
            decide (((0, 0), (s.2.1, t)) ∈ s.1.2))
      (encPair (encPair encRawAGInstance (encList encQuadU)) (encPair encUnary encUnary))
      encBool :=
    allWith hstep hid (ComputableInPolyTime.range.comp hlen)
  exact bool_and' hhasEdge hallLabs

private theorem computableInPolyTime_agEntryValid :
    ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        agEntryValid s.1.1 s.1.2 s.2)
      (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU) encBool := by
  have hag : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        s.1.1.agents.getD s.2.2.1 ((([], 0), []), 0))
      (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU)
      (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat) :=
    listGetDWithInput (by fun_prop) (by fun_prop) ((([], 0), []), 0)
  have hlenC : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        (s.1.1.agents.getD s.2.2.1 ((([], 0), []), 0)).1.2.length)
      (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU) encUnary :=
    (length_list encNat).comp (hag.fst'.snd')
  have hcond : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        decide (s.2.1.1 = 0))
      (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU) encBool := by fun_prop
  have hs222 : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) => s.2.2.2)
      (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU) encUnary := by fun_prop
  have h0 : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        decide (s.2.1.2 = 0) &&
        decide (s.2.2.1 < s.1.1.agents.length) &&
        decide (s.2.2.2 < (s.1.1.agents.getD s.2.2.1 ((([], 0), []), 0)).1.2.length))
      (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU) encBool :=
    bool_and' (bool_and' (by fun_prop) (by fun_prop)) (unary_lt.comp (hs222.prod hlenC))
  have hperm : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        decide (s.2.1.2 ∈ (s.1.1.agents.getD s.2.2.1 ((([], 0), []), 0)).1.1.1))
      (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU) encBool :=
    decide_mem (hag.fst'.fst'.fst') (by fun_prop)
  have hallow : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        agEdgeAllowed s.1.1 s.1.2 s.2.2)
      (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU) encBool :=
    computableInPolyTime_agEdgeAllowed.comp
      ((by fun_prop : ComputableInPolyTime
        (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) => s.1)
        (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU)
        (encPair encRawAGInstance (encList encQuadU))).prod
       (by fun_prop : ComputableInPolyTime
        (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) => s.2.2)
        (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU)
        (encPair encUnary encUnary)))
  have h1 : ComputableInPolyTime
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        decide (s.2.1.1 = 1) &&
        decide (s.2.1.2 < s.1.1.numRounds) &&
        decide (s.2.2.1 < s.1.1.agents.length) &&
        decide (s.2.2.2 < s.1.1.numResources) &&
        decide (s.2.1.2 ∈ (s.1.1.agents.getD s.2.2.1 ((([], 0), []), 0)).1.1.1) &&
        agEdgeAllowed s.1.1 s.1.2 s.2.2)
      (encPair (encPair encRawAGInstance (encList encQuadU)) encQuadU) encBool :=
    bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (by fun_prop) (by fun_prop))
      (by fun_prop)) (by fun_prop)) hperm) hallow
  have hite := ComputableInPolyTime.ite hcond h0 h1
  have hfn :
      (fun s : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        agEntryValid s.1.1 s.1.2 s.2) =
      fun s => if decide (s.2.1.1 = 0) = true then
        decide (s.2.1.2 = 0) &&
        decide (s.2.2.1 < s.1.1.agents.length) &&
        decide (s.2.2.2 < (s.1.1.agents.getD s.2.2.1 ((([], 0), []), 0)).1.2.length)
      else
        decide (s.2.1.1 = 1) &&
        decide (s.2.1.2 < s.1.1.numRounds) &&
        decide (s.2.2.1 < s.1.1.agents.length) &&
        decide (s.2.2.2 < s.1.1.numResources) &&
        decide (s.2.1.2 ∈ (s.1.1.agents.getD s.2.2.1 ((([], 0), []), 0)).1.1.1) &&
        agEdgeAllowed s.1.1 s.1.2 s.2.2 := by
    funext s; simp only [agEntryValid, decide_eq_true_eq]
  rw [hfn]; exact hite

private theorem computableInPolyTime_agNoConflict :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => agNoConflict p.1 p.2)
      (encPair encQuadU encQuadU) encBool := by
  unfold agNoConflict
  fun_prop

private theorem computableInPolyTime_agBudgetOk :
    ComputableInPolyTime
      (fun p : RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ)) => agBudgetOk p.1 p.2)
      (encPair encRawAGInstance (encList encQuadU)) encBool := by
  let encQ := encPair (encPair encRawAGInstance (encList encQuadU)) encUnary
  have hag : ComputableInPolyTime
      (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        q.1.1.agents.getD q.2 ((([], 0), []), 0))
      encQ (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat) :=
    listGetDWithInput (by fun_prop) (by fun_prop) ((([], 0), []), 0)
  have hcosts : ComputableInPolyTime
      (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        (q.1.1.agents.getD q.2 ((([], 0), []), 0)).1.2)
      encQ (encList encNat) := hag.fst'.snd'
  have hlen : ComputableInPolyTime
      (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        (q.1.1.agents.getD q.2 ((([], 0), []), 0)).1.2.length)
      encQ encUnary := (length_list encNat).comp hcosts
  have hfilt : ComputableInPolyTime
      (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        (List.range (q.1.1.agents.getD q.2 ((([], 0), []), 0)).1.2.length).filter fun t =>
          decide (((0, 0), (q.2, t)) ∈ q.1.2))
      encQ (encList encUnary) :=
    filterWithInput (ComputableInPolyTime.range.comp hlen) (decide_mem (by fun_prop) (by fun_prop))
  have hgetC : ComputableInPolyTime
      (fun r : List ℕ × ℕ => r.1.getD r.2 0) (encPair (encList encNat) encUnary) encNat :=
    listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hmapped : ComputableInPolyTime
      (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        ((List.range (q.1.1.agents.getD q.2 ((([], 0), []), 0)).1.2.length).filter fun t =>
          decide (((0, 0), (q.2, t)) ∈ q.1.2)).map fun t =>
            (q.1.1.agents.getD q.2 ((([], 0), []), 0)).1.2.getD t 0)
      encQ (encList encNat) :=
    mapWith hgetC hcosts hfilt
  have hsum : ComputableInPolyTime
      (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ => agAgentCost q.1.1 q.1.2 q.2)
      encQ encNat :=
    binary_sum.comp hmapped
  have hrow : ComputableInPolyTime
      (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        decide (agAgentCost q.1.1 q.1.2 q.2 ≤ (q.1.1.agents.getD q.2 ((([], 0), []), 0)).2))
      encQ encBool :=
    binary_le' hsum (hag.snd')
  have hid : ComputableInPolyTime
      (fun p : RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ)) => p)
      (encPair encRawAGInstance (encList encQuadU))
      (encPair encRawAGInstance (encList encQuadU)) := by fun_prop
  exact allWith hrow hid (by fun_prop)

private theorem computableInPolyTime_agSatCount :
    ComputableInPolyTime
      (fun p : RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ)) => agSatCount p.1 p.2)
      (encPair encRawAGInstance (encList encQuadU)) encUnary := by
  let encQ := encPair (encPair encRawAGInstance (encList encQuadU)) encUnary
  have hcnt : ComputableInPolyTime
      (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        (q.1.2.filter fun e => decide (e.1.1 = 1) && decide (e.2.1 = q.2)).length)
      encQ encUnary := by
    have hfilt : ComputableInPolyTime
        (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
          q.1.2.filter fun e => decide (e.1.1 = 1) && decide (e.2.1 = q.2))
        encQ (encList encQuadU) :=
      filterWithInput (by fun_prop) (by fun_prop)
    exact (length_list encQuadU).comp hfilt
  have hag : ComputableInPolyTime
      (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        q.1.1.agents.getD q.2 ((([], 0), []), 0))
      encQ (encPair (encPair (encPair (encList encUnary) encUnary) (encList encNat)) encNat) :=
    listGetDWithInput (by fun_prop) (by fun_prop) ((([], 0), []), 0)
  have hpred : ComputableInPolyTime
      (fun q : (RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
        decide ((q.1.1.agents.getD q.2 ((([], 0), []), 0)).1.1.2 ≤
          (q.1.2.filter fun e => decide (e.1.1 = 1) && decide (e.2.1 = q.2)).length))
      encQ encBool :=
    unary_le.comp ((hag.fst'.fst'.snd').prod hcnt)
  have hfiltAg : ComputableInPolyTime
      (fun p : RawAGInstance × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        (List.range p.1.agents.length).filter fun i =>
          decide ((p.1.agents.getD i ((([], 0), []), 0)).1.1.2 ≤
            (p.2.filter fun e => decide (e.1.1 = 1) && decide (e.2.1 = i)).length))
      (encPair encRawAGInstance (encList encQuadU)) (encList encUnary) :=
    filterWithInput (by fun_prop) hpred
  exact (length_list encUnary).comp hfiltAg

private theorem computableInPolyTime_agCheck_1 :
    ComputableInPolyTime
      (fun q : (RawAGInstance × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        q.1.1.isWellFormedBool && q.2.all (agEntryValid q.1.1 q.2))
      (encPair (encPair encRawAGInstance encNat) (encList encQuadU)) encBool := by
  have h1 := ComputableInPolyTime.fst (encPair encRawAGInstance encNat) (encList encQuadU)
  have h11 := (ComputableInPolyTime.fst encRawAGInstance encNat).comp h1
  have h2 := ComputableInPolyTime.snd (encPair encRawAGInstance encNat) (encList encQuadU)
  have hwf := RawAGInstance.computableInPolyTime_isWellFormedBool.comp h11
  have hvalid := allWith computableInPolyTime_agEntryValid (h11.prod h2) h2
  exact bool_and' hwf hvalid

private theorem computableInPolyTime_agCheck_2 :
    ComputableInPolyTime
      (fun q : (RawAGInstance × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        (q.2.all fun e₁ => q.2.all (agNoConflict e₁)) && agBudgetOk q.1.1 q.2)
      (encPair (encPair encRawAGInstance encNat) (encList encQuadU)) encBool := by
  have h1 := ComputableInPolyTime.fst (encPair encRawAGInstance encNat) (encList encQuadU)
  have h11 := (ComputableInPolyTime.fst encRawAGInstance encNat).comp h1
  have h2 := ComputableInPolyTime.snd (encPair encRawAGInstance encNat) (encList encQuadU)
  have hncRow : ComputableInPolyTime
      (fun s : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        s.1.all (agNoConflict s.2))
      (encPair (encList encQuadU) encQuadU) encBool :=
    allWith computableInPolyTime_agNoConflict
      (ComputableInPolyTime.snd (encList encQuadU) encQuadU)
      (ComputableInPolyTime.fst (encList encQuadU) encQuadU)
  have hncL : ComputableInPolyTime
      (fun L : List ((ℕ × ℕ) × (ℕ × ℕ)) => L.all fun e₁ => L.all (agNoConflict e₁))
      (encList encQuadU) encBool :=
    allWith hncRow
      (by fun_prop : ComputableInPolyTime
        (fun L : List ((ℕ × ℕ) × (ℕ × ℕ)) => L) (encList encQuadU) (encList encQuadU))
      (by fun_prop : ComputableInPolyTime
        (fun L : List ((ℕ × ℕ) × (ℕ × ℕ)) => L) (encList encQuadU) (encList encQuadU))
  have hnc := hncL.comp h2
  have hbud := computableInPolyTime_agBudgetOk.comp (h11.prod h2)
  exact bool_and' hnc hbud

private theorem computableInPolyTime_agCheck_3 :
    ComputableInPolyTime
      (fun q : (RawAGInstance × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        decide (q.1.2 ≤ agSatCount q.1.1 q.2))
      (encPair (encPair encRawAGInstance encNat) (encList encQuadU)) encBool := by
  have h1 := ComputableInPolyTime.fst (encPair encRawAGInstance encNat) (encList encQuadU)
  have h11 := (ComputableInPolyTime.fst encRawAGInstance encNat).comp h1
  have h12 := (ComputableInPolyTime.snd encRawAGInstance encNat).comp h1
  have h2 := ComputableInPolyTime.snd (encPair encRawAGInstance encNat) (encList encQuadU)
  exact binary_le' h12 (unary_to_binary.comp (computableInPolyTime_agSatCount.comp (h11.prod h2)))

private theorem computableInPolyTime_agCheck :
    ComputableInPolyTime agCheck
      (encWithEntries (encPair encRawAGInstance encNat) encQuadU) encBool := by
  have hall := bool_and' (bool_and' computableInPolyTime_agCheck_1 computableInPolyTime_agCheck_2)
    computableInPolyTime_agCheck_3
  have hfn : agCheck = fun q : (RawAGInstance × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
      ((q.1.1.isWellFormedBool && q.2.all (agEntryValid q.1.1 q.2)) &&
        ((q.2.all fun e₁ => q.2.all (agNoConflict e₁)) && agBudgetOk q.1.1 q.2)) &&
      decide (q.1.2 ≤ agSatCount q.1.1 q.2) := by
    funext q
    simp only [agCheck, Bool.and_assoc]
  rw [hfn]; exact hall

/-- `AG-MaxSA-MRM` belongs to `NP`. -/
theorem AGMaxSAMRMLang_mem_NP :
    AGMaxSAMRMLang ∈ NP (encPair encRawAGInstance encNat) := by
  classical
  let P : (RawAGInstance × ℕ) → Finset ((ℕ × ℕ) × (ℕ × ℕ)) → Prop := fun p S =>
    p.1.IsWellFormed ∧
    (∀ e ∈ S,
      (e.1.1 = 0 ∧ e.1.2 = 0 ∧ e.2.1 < p.1.agents.length ∧
        e.2.2 < (p.1.agents.getD e.2.1 ((([], 0), []), 0)).1.2.length) ∨
      (e.1.1 = 1 ∧ e.1.2 < p.1.numRounds ∧ e.2.1 < p.1.agents.length ∧ e.2.2 < p.1.numResources ∧
        e.1.2 ∈ (p.1.agents.getD e.2.1 ((([], 0), []), 0)).1.1.1 ∧
        (∃ r ∈ p.1.restrictedEdges, r.1 = e.2) ∧
        ∀ t < (p.1.agents.getD e.2.1 ((([], 0), []), 0)).1.2.length,
          (∃ r ∈ p.1.restrictedEdges, r.1 = e.2 ∧ t ∈ r.2) → ((0, 0), (e.2.1, t)) ∈ S)) ∧
    (∀ e₁ ∈ S, ∀ e₂ ∈ S,
      e₁.1.1 ≠ 1 ∨ e₂.1.1 ≠ 1 ∨ e₁ = e₂ ∨ e₁.1.2 ≠ e₂.1.2 ∨
        (e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2)) ∧
    (∀ i < p.1.agents.length,
      (∑ t ∈ (Finset.range (p.1.agents.getD i ((([], 0), []), 0)).1.2.length).filter
          (fun t => ((0, 0), (i, t)) ∈ S),
        (p.1.agents.getD i ((([], 0), []), 0)).1.2.getD t 0) ≤
        (p.1.agents.getD i ((([], 0), []), 0)).2) ∧
    p.2 ≤ ((Finset.range p.1.agents.length).filter fun i =>
      (p.1.agents.getD i ((([], 0), []), 0)).1.1.2 ≤
        (S.filter fun e => e.1.1 = 1 ∧ e.2.1 = i).card).card
  have hP : ∀ (p : RawAGInstance × ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))), L.Nodup →
      (∀ e ∈ L, e ∈ agCandidates p) → (agCheck (p, L) = true ↔ P p L.toFinset) := by
    intro ⟨x, Q⟩ L hnd _
    have hcostEq : ∀ i : ℕ, agAgentCost x L i =
        ∑ t ∈ (Finset.range (x.agents.getD i ((([], 0), []), 0)).1.2.length).filter
            (fun t => ((0, 0), (i, t)) ∈ L.toFinset),
          (x.agents.getD i ((([], 0), []), 0)).1.2.getD t 0 := by
      intro i
      unfold agAgentCost
      set costs := (x.agents.getD i ((([], 0), []), 0)).1.2
      have hndF : ((List.range costs.length).filter fun t =>
          decide (((0, 0), (i, t)) ∈ L)).Nodup := (List.nodup_range).filter _
      rw [← List.sum_toFinset _ hndF]
      congr 1; ext t; simp
    have hsatEq : agSatCount x L =
        ((Finset.range x.agents.length).filter fun i =>
          (x.agents.getD i ((([], 0), []), 0)).1.1.2 ≤
            (L.toFinset.filter fun e => e.1.1 = 1 ∧ e.2.1 = i).card).card := by
      unfold agSatCount
      have hndR : ((List.range x.agents.length).filter fun i =>
          decide ((x.agents.getD i ((([], 0), []), 0)).1.1.2 ≤
            (L.filter fun e => decide (e.1.1 = 1) && decide (e.2.1 = i)).length)).Nodup :=
        (List.nodup_range).filter _
      rw [← List.toFinset_card_of_nodup hndR]
      congr 1; ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_filter, Finset.mem_range]
      constructor <;> (rintro ⟨hi, hle⟩; refine ⟨hi, ?_⟩)
      · rw [← List.toFinset_card_of_nodup (hnd.filter _)] at hle
        convert hle using 2; ext e; simp
      · rw [← List.toFinset_card_of_nodup (hnd.filter _)]
        convert hle using 2; ext e; simp
    have hval_iff : ∀ e : (ℕ × ℕ) × (ℕ × ℕ), agEntryValid x L e = true ↔
        (e.1.1 = 0 ∧ e.1.2 = 0 ∧ e.2.1 < x.agents.length ∧
          e.2.2 < (x.agents.getD e.2.1 ((([], 0), []), 0)).1.2.length) ∨
        (e.1.1 = 1 ∧ e.1.2 < x.numRounds ∧ e.2.1 < x.agents.length ∧ e.2.2 < x.numResources ∧
          e.1.2 ∈ (x.agents.getD e.2.1 ((([], 0), []), 0)).1.1.1 ∧
          (∃ r ∈ x.restrictedEdges, r.1 = e.2) ∧
          ∀ t < (x.agents.getD e.2.1 ((([], 0), []), 0)).1.2.length,
            (∃ r ∈ x.restrictedEdges, r.1 = e.2 ∧ t ∈ r.2) →
              ((0, 0), (e.2.1, t)) ∈ L.toFinset) := by
      intro e
      unfold agEntryValid agEdgeAllowed
      by_cases h0 : e.1.1 = 0
      · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, true_and,
          Nat.zero_ne_one, false_and, or_false]
        tauto
      · simp only [h0, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.any_eq_true, List.any_eq_false, List.all_eq_true, List.mem_range,
          decide_eq_true_eq, List.mem_toFinset, false_and, false_or]
        constructor
        · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6, h7⟩
          refine ⟨h1, h2, h3, h4, h5, h6, fun t ht ⟨r, hr, hre, htr⟩ => ?_⟩
          rcases h7 t ht with hno | hin
          · exact absurd ⟨hre, htr⟩ (hno r hr)
          · exact hin
        · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
          refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6, fun t ht => ?_⟩
          by_cases hex : ∃ r ∈ x.restrictedEdges, r.1 = e.2 ∧ t ∈ r.2
          · exact Or.inr (h7 t ht hex)
          · push Not at hex
            exact Or.inl fun r hr hpair => hex r hr hpair.1 hpair.2
    simp only [agCheck, agBudgetOk, agNoConflict, P, Bool.and_eq_true, Bool.or_eq_true,
      List.all_eq_true, List.mem_range, decide_eq_true_eq,
      x.isWellFormedBool_eq_true_iff, List.mem_toFinset, hval_iff, hcostEq, hsatEq]
    constructor
    · rintro ⟨⟨⟨⟨hwf, hv⟩, hnc⟩, hbud⟩, hQ⟩
      refine ⟨hwf, hv, fun e₁ h₁ e₂ h₂ => ?_, hbud, hQ⟩
      have := hnc e₁ h₁ e₂ h₂
      tauto
    · rintro ⟨hwf, hv, hnc, hbud, hQ⟩
      refine ⟨⟨⟨⟨hwf, hv⟩, fun e₁ h₁ e₂ h₂ => ?_⟩, hbud⟩, hQ⟩
      have := hnc e₁ h₁ e₂ h₂
      tauto
  have hmem := mem_NP_of_subsetWitness (encγ := encQuadU) (P := P)
    computableInPolyTime_agCandidates computableInPolyTime_agCheck hP
  have hEq : AGMaxSAMRMLang =
      { p | ∃ S : Finset ((ℕ × ℕ) × (ℕ × ℕ)), (∀ v ∈ S, v ∈ agCandidates p) ∧ P p S } := by
    ext ⟨x, Q⟩
    simp only [mem_AGMaxSAMRMLang_iff, AGInstance.hasAGMaxSASolution_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hwf, C, hC, M, hQ⟩
      let S₀ : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
        (univ : Finset (Fin x.toAGInstance.n)).biUnion fun i =>
          (C i).image fun t => ((0, 0), (i.val, t.val))
      let S₁ : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
        (univ : Finset (Fin (x.toAGInstance.inducedMRM C).k)).biUnion fun r =>
          (M.round r).image fun e => ((1, r.val), (e.1.val, e.2.val))
      let S := S₀ ∪ S₁
      have hmemS0 : ∀ (i : Fin x.toAGInstance.n) (t : Fin (x.toAGInstance.numLabels i)),
          ((0, 0), (i.val, t.val)) ∈ S ↔ t ∈ C i := by
        intro i t
        simp only [S, S₀, S₁, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          Finset.mem_image, true_and, Prod.mk.injEq, Nat.one_ne_zero, false_and, and_false,
          exists_false, or_false]
        constructor
        · rintro ⟨i', t', ht', hiEq, htEq⟩
          have hii : i' = i := Fin.ext hiEq; subst hii
          have htt : t' = t := Fin.ext htEq; subst htt
          exact ht'
        · intro ht; exact ⟨i, t, ht, rfl, rfl⟩
      refine ⟨S, ?_, hwf, ?_, ?_, ?_, ?_⟩
      · intro e he
        simp only [S, S₀, S₁, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          Finset.mem_image, true_and] at he
        simp only [agCandidates, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
        rcases he with ⟨i, t, _, rfl⟩ | ⟨r, ⟨i, j⟩, _, rfl⟩
        · have hiLt : i.val < x.agents.length := i.isLt
          exact Or.inl ⟨i.val, hiLt, t.val,
            by rw [List.getD_eq_getElem _ _ hiLt]; exact t.isLt, rfl⟩
        · exact Or.inr ⟨r.val, r.isLt, i.val, i.isLt, j.val, j.isLt, rfl⟩
      · intro e he
        simp only [S, S₀, S₁, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          Finset.mem_image, true_and] at he
        rcases he with ⟨i, t, _, rfl⟩ | ⟨r, ⟨i, j⟩, hm, rfl⟩
        · have hiLt : i.val < x.agents.length := i.isLt
          exact Or.inl ⟨rfl, rfl, hiLt, by rw [List.getD_eq_getElem _ _ hiLt]; exact t.isLt⟩
        · have hperm := M.mem_permRounds r (i, j) hm
          have hcomp := (AGInstance.inducedMRM_compat_eq_true_iff x.toAGInstance C i j).1
            ((M.isMatching r).1 (i, j) hm)
          have hiLt : i.val < x.agents.length := i.isLt
          refine Or.inr ⟨rfl, r.isLt, hiLt, j.isLt, ?_, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ hiLt]
            exact (Finset.mem_filter.1 hperm).2
          · simpa only [RawAGInstance.toAGInstance, List.any_eq_true, decide_eq_true_eq]
              using hcomp.1
          · intro t ht ⟨p, hp, hpe, htp⟩
            rw [List.getD_eq_getElem _ _ hiLt] at ht
            let ft : Fin (x.toAGInstance.numLabels i) := ⟨t, ht⟩
            have hft : ft ∈ x.toAGInstance.edgeLabels i j := by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨p, hp, hpe, htp⟩
            exact (hmemS0 i ft).2 (hcomp.2 hft)
      · intro e₁ h₁ e₂ h₂
        simp only [S, S₀, S₁, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          Finset.mem_image, true_and] at h₁ h₂
        rcases h₁ with ⟨_, _, _, rfl⟩ | ⟨r₁, ⟨i₁, j₁⟩, hm₁, rfl⟩
        · exact Or.inl Nat.zero_ne_one
        · rcases h₂ with ⟨_, _, _, rfl⟩ | ⟨r₂, ⟨i₂, j₂⟩, hm₂, rfl⟩
          · exact Or.inr (Or.inl Nat.zero_ne_one)
          · by_cases hr : r₁.val = r₂.val
            · have hr' : r₁ = r₂ := Fin.ext hr; subst hr'
              by_cases hi : i₁.val = i₂.val
              · have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
                have hj' : j₁ = j₂ := (M.isMatching r₁).2.1 i₁ j₁ j₂ hm₁ hm₂
                subst hj'; exact Or.inr (Or.inr (Or.inl rfl))
              · by_cases hj : j₁.val = j₂.val
                · have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
                  exact absurd (congrArg Fin.val ((M.isMatching r₁).2.2 i₁ i₂ j₁ hm₁ hm₂)) hi
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, hj⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
      · intro i hi
        let fi : Fin x.toAGInstance.n := ⟨i, hi⟩
        have hbud := (AGInstance.isValidAdvice_iff x.toAGInstance C).1 hC fi
        rw [AGInstance.removalCost_eq_sum] at hbud
        have hsum_eq :
            (((∑ t ∈ (Finset.range (x.agents.getD i ((([], 0), []), 0)).1.2.length).filter
                (fun t => ((0, 0), (i, t)) ∈ S),
              (x.agents.getD i ((([], 0), []), 0)).1.2.getD t 0 : ℕ) : ℝ)) =
            ∑ t ∈ C fi, x.toAGInstance.cost fi t := by
          rw [Nat.cast_sum]
          refine Finset.sum_bij (fun t ht => ⟨t, by
              have ht' := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
              rwa [List.getD_eq_getElem _ _ hi] at ht'⟩) ?_
            (fun _ _ _ _ h => congrArg Fin.val h) ?_ ?_
          · intro t ht
            have ht' := Finset.mem_filter.1 ht
            have htlt : t < (x.agents[i]'hi).1.2.length := by
              have := Finset.mem_range.1 ht'.1; rwa [List.getD_eq_getElem _ _ hi] at this
            exact (hmemS0 fi ⟨t, htlt⟩).1 ht'.2
          · intro ft hft
            refine ⟨ft.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, (hmemS0 fi ft).2 hft⟩, rfl⟩
            rw [List.getD_eq_getElem _ _ hi]; exact ft.isLt
          · intro t ht
            have htlt : t < (x.agents[i]'hi).1.2.length := by
              have := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
              rwa [List.getD_eq_getElem _ _ hi] at this
            rw [x.toAGInstance_cost_of_isWellFormed hwf fi ⟨t, htlt⟩,
              List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ htlt]
            rfl
        have hleR : (((∑ t ∈ (Finset.range (x.agents.getD i ((([], 0), []), 0)).1.2.length).filter
                (fun t => ((0, 0), (i, t)) ∈ S),
              (x.agents.getD i ((([], 0), []), 0)).1.2.getD t 0 : ℕ) : ℝ)) ≤
            ((x.agents.getD i ((([], 0), []), 0)).2 : ℝ) := by
          rw [hsum_eq, List.getD_eq_getElem _ _ hi]
          exact hbud
        exact_mod_cast hleR
      · refine hQ.trans (le_of_eq ?_)
        rw [KRoundMatching.satCount_eq_card]
        refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
        · intro i hi
          have hsat : M.IsSatisfied i := (Finset.mem_filter.1 hi).2
          have hiLt : i.val < x.agents.length := i.isLt
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hiLt, ?_⟩
          have hreq : (x.toAGInstance.inducedMRM C).req i = (x.agents[i.val]'hiLt).1.1.2 :=
            x.toAGInstance_req_of_isWellFormed hwf i
          rw [List.getD_eq_getElem _ _ hiLt, ← hreq]
          have hcnt : M.assignedCount i ≤ (S.filter fun e => e.1.1 = 1 ∧ e.2.1 = i.val).card := by
            rw [KRoundMatching.assignedCount_eq_card]
            refine Finset.card_le_card_of_injOn
              (fun r => ((1, r.val), (i.val,
                if h : ∃ j : Fin (x.toAGInstance.inducedMRM C).m, (i, j) ∈ M.round r then
                  (Classical.choose h).val
                else 0))) ?_ ?_
            · intro r hr
              have hr' : ∃ j : Fin (x.toAGInstance.inducedMRM C).m, (i, j) ∈ M.round r :=
                (KRoundMatching.mem_matchedRounds_iff M).1 hr
              simp only [hr', ↓reduceDIte]
              refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2
                ⟨r, Finset.mem_univ _, Finset.mem_image.2
                  ⟨(i, Classical.choose hr'), Classical.choose_spec hr', rfl⟩⟩),
                ⟨rfl, rfl⟩⟩
            · intro r₁ _ r₂ _ heq
              exact Fin.ext (Prod.mk.inj (Prod.mk.inj heq).1).2
          exact ((KRoundMatching.isSatisfied_iff M i).1 hsat).trans hcnt
        · intro i hi
          have hi' := Finset.mem_filter.1 hi
          have hiLt : i < x.agents.length := Finset.mem_range.1 hi'.1
          let fi : Fin (x.toAGInstance.inducedMRM C).n := ⟨i, hiLt⟩
          refine ⟨fi, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [KRoundMatching.isSatisfied_iff]
          have hreq : (x.toAGInstance.inducedMRM C).req fi = (x.agents[i]'hiLt).1.1.2 :=
            x.toAGInstance_req_of_isWellFormed hwf fi
          rw [hreq]
          have hle := hi'.2
          rw [List.getD_eq_getElem _ _ hiLt] at hle
          have hcnt : (S.filter fun e => e.1.1 = 1 ∧ e.2.1 = i).card ≤ M.assignedCount fi := by
            rw [KRoundMatching.assignedCount_eq_card,
              ← Finset.card_image_of_injective (M.matchedRounds fi) Fin.val_injective]
            refine Finset.card_le_card_of_injOn (fun e => e.1.2) ?_ ?_
            · intro e he
              have he' := Finset.mem_filter.1 he
              have heS : e ∈ S₁ := by
                rcases Finset.mem_union.1 he'.1 with h0 | h1
                · simp only [S₀, Finset.mem_biUnion, Finset.mem_image] at h0
                  obtain ⟨_, _, _, _, rfl⟩ := h0; exact absurd he'.2.1 Nat.zero_ne_one
                · exact h1
              simp only [S₁, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and] at heS
              obtain ⟨r, ⟨i', j'⟩, hm, rfl⟩ := heS
              have hi_eq : i' = fi := Fin.ext he'.2.2
              subst hi_eq
              exact Finset.mem_image.2 ⟨r, (KRoundMatching.mem_matchedRounds_iff M).2 ⟨j', hm⟩, rfl⟩
            · intro e₁ he₁ e₂ he₂ hr_eq
              have h1 := Finset.mem_filter.1 he₁; have h2 := Finset.mem_filter.1 he₂
              have h1S : e₁ ∈ S₁ := by
                rcases Finset.mem_union.1 h1.1 with h0 | h1'
                · simp only [S₀, Finset.mem_biUnion, Finset.mem_image] at h0
                  obtain ⟨_, _, _, _, rfl⟩ := h0; exact absurd h1.2.1 Nat.zero_ne_one
                · exact h1'
              have h2S : e₂ ∈ S₁ := by
                rcases Finset.mem_union.1 h2.1 with h0 | h2'
                · simp only [S₀, Finset.mem_biUnion, Finset.mem_image] at h0
                  obtain ⟨_, _, _, _, rfl⟩ := h0; exact absurd h2.2.1 Nat.zero_ne_one
                · exact h2'
              simp only [S₁, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and] at h1S
              simp only [S₁, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and] at h2S
              obtain ⟨r₁, ⟨i₁, j₁⟩, hm₁, rfl⟩ := h1S
              obtain ⟨r₂, ⟨i₂, j₂⟩, hm₂, rfl⟩ := h2S
              have hr' : r₁ = r₂ := Fin.ext hr_eq
              have hi' : i₁ = i₂ := Fin.ext (h1.2.2.trans h2.2.2.symm)
              subst hr'; subst hi'
              have hj' : j₁ = j₂ := (M.isMatching r₁).2.1 i₁ j₁ j₂ hm₁ hm₂
              subst hj'; rfl
          exact hle.trans hcnt
    · rintro ⟨S, _, hwf, hvalid, hnc, hbud, hQ⟩
      let C : ∀ i : Fin x.toAGInstance.n, Finset (Fin (x.toAGInstance.numLabels i)) := fun i =>
        univ.filter fun t => ((0, 0), (i.val, t.val)) ∈ S
      have hC : x.toAGInstance.IsValidAdvice C := by
        rw [AGInstance.isValidAdvice_iff]
        intro i
        rw [AGInstance.removalCost_eq_sum]
        have hiLt : i.val < x.agents.length := i.isLt
        have hsum_eq :
            (∑ t ∈ C i, x.toAGInstance.cost i t) =
            (((∑ t ∈ (Finset.range (x.agents.getD i.val ((([], 0), []), 0)).1.2.length).filter
                (fun t => ((0, 0), (i.val, t)) ∈ S),
              (x.agents.getD i.val ((([], 0), []), 0)).1.2.getD t 0 : ℕ) : ℝ)) := by
          rw [Nat.cast_sum]
          refine Finset.sum_bij (fun t _ => t.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ ?_
          · intro t ht
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, (Finset.mem_filter.1 ht).2⟩
            rw [List.getD_eq_getElem _ _ hiLt]; exact t.isLt
          · intro t ht
            have ht' := Finset.mem_filter.1 ht
            have htlt : t < (x.agents[i.val]'hiLt).1.2.length := by
              have := Finset.mem_range.1 ht'.1; rwa [List.getD_eq_getElem _ _ hiLt] at this
            exact ⟨⟨t, htlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht'.2⟩, rfl⟩
          · intro t _
            have htLt : t.val < (x.agents[i.val]'hiLt).1.2.length := t.isLt
            rw [x.toAGInstance_cost_of_isWellFormed hwf i t,
              List.getD_eq_getElem _ _ hiLt, List.getD_eq_getElem _ _ htLt]
            rfl
        rw [hsum_eq]
        have hbudR :
            (((∑ t ∈ (Finset.range (x.agents.getD i.val ((([], 0), []), 0)).1.2.length).filter
                  (fun t => ((0, 0), (i.val, t)) ∈ S),
                (x.agents.getD i.val ((([], 0), []), 0)).1.2.getD t 0 : ℕ) : ℝ)) ≤
            (((x.agents[i.val]'hiLt).2 : ℕ) : ℝ) := by
          exact_mod_cast
            (hbud i.val hiLt).trans_eq (congrArg Prod.snd (List.getD_eq_getElem _ _ hiLt))
        exact hbudR
      let M : KRoundMatching (x.toAGInstance.inducedMRM C) :=
        { round := fun r => univ.filter fun e => ((1, r.val), (e.1.val, e.2.val)) ∈ S
          isMatching := fun r => by
            refine ⟨?_, ?_, ?_⟩
            · intro e he
              have hS : ((1, r.val), (e.1.val, e.2.val)) ∈ S := (Finset.mem_filter.1 he).2
              rcases hvalid _ hS with h0 | ⟨_, _, _, _, _, hER, hLabs⟩
              · exact absurd h0.1 Nat.one_ne_zero
              · refine (AGInstance.inducedMRM_compat_eq_true_iff x.toAGInstance C e.1 e.2).2
                  ⟨?_, ?_⟩
                · simp only [RawAGInstance.toAGInstance, List.any_eq_true, decide_eq_true_eq]
                  exact hER
                · intro t ht
                  have ht' := (Finset.mem_filter.1 ht).2
                  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht'
                  have he1 : e.1.val < x.agents.length := e.1.isLt
                  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hLabs t.val ?_ ht'⟩
                  rw [List.getD_eq_getElem _ _ he1]; exact t.isLt
            · intro i j₁ j₂ h₁ h₂
              have hS₁ := (Finset.mem_filter.1 h₁).2; have hS₂ := (Finset.mem_filter.1 h₂).2
              rcases hnc _ hS₁ _ hS₂ with h | h | heq | hne | ⟨hne, _⟩
              · exact absurd rfl h
              · exact absurd rfl h
              · exact Fin.ext (Prod.mk.inj (Prod.mk.inj heq).2).2
              · exact absurd rfl hne
              · exact absurd rfl hne
            · intro i₁ i₂ j h₁ h₂
              have hS₁ := (Finset.mem_filter.1 h₁).2; have hS₂ := (Finset.mem_filter.1 h₂).2
              rcases hnc _ hS₁ _ hS₂ with h | h | heq | hne | ⟨_, hne⟩
              · exact absurd rfl h
              · exact absurd rfl h
              · exact Fin.ext (Prod.mk.inj (Prod.mk.inj heq).2).1
              · exact absurd rfl hne
              · exact absurd rfl hne
          mem_permRounds := fun r e he => by
            have hS := (Finset.mem_filter.1 he).2
            rcases hvalid _ hS with h0 | ⟨_, _, _, _, hperm, _, _⟩
            · exact absurd h0.1 Nat.one_ne_zero
            · have he1 : e.1.val < x.agents.length := e.1.isLt
              rw [List.getD_eq_getElem _ _ he1] at hperm
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hperm⟩ }
      refine ⟨hwf, C, hC, M, hQ.trans (le_of_eq ?_)⟩
      rw [KRoundMatching.satCount_eq_card]
      refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.1 (Finset.mem_filter.1 hi).1⟩)
        ?_ (fun _ _ _ _ h => congrArg Fin.val h) ?_
      · intro i hi
        have hi' := Finset.mem_filter.1 hi
        have hilt : i < x.agents.length := Finset.mem_range.1 hi'.1
        let fi : Fin (x.toAGInstance.inducedMRM C).n := ⟨i, hilt⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [KRoundMatching.isSatisfied_iff]
        have hreq : (x.toAGInstance.inducedMRM C).req fi = (x.agents[i]'hilt).1.1.2 :=
          x.toAGInstance_req_of_isWellFormed hwf fi
        rw [hreq]
        have hle := hi'.2
        rw [List.getD_eq_getElem _ _ hilt] at hle
        have hcnt : (S.filter fun e => e.1.1 = 1 ∧ e.2.1 = i).card ≤ M.assignedCount fi := by
          rw [KRoundMatching.assignedCount_eq_card,
            ← Finset.card_image_of_injective (M.matchedRounds fi) Fin.val_injective]
          refine Finset.card_le_card_of_injOn (fun e => e.1.2) ?_ ?_
          · intro e he
            have he' := Finset.mem_filter.1 he
            rcases hvalid e he'.1 with h0 | ⟨_, hr, _, hj, _, _, _⟩
            · exact absurd (h0.1.symm.trans he'.2.1) (by decide)
            · refine Finset.mem_image.2 ⟨⟨e.1.2, hr⟩, (KRoundMatching.mem_matchedRounds_iff M).2
                ⟨⟨e.2.2, hj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
              have h1 : e.1.1 = 1 := he'.2.1
              have h2 : e.2.1 = fi.val := he'.2.2
              have he_eq : ((1, e.1.2), (fi.val, e.2.2)) = e := by
                cases e with | mk a b => cases a; cases b; simp_all
              rw [he_eq]; exact he'.1
          · intro e₁ h₁ e₂ h₂ hreq
            have he₁ := Finset.mem_filter.1 h₁; have he₂ := Finset.mem_filter.1 h₂
            rcases hnc e₁ he₁.1 e₂ he₂.1 with h | h | heq | hne | ⟨hne, _⟩
            · exact absurd he₁.2.1 h
            · exact absurd he₂.2.1 h
            · exact heq
            · exact absurd hreq hne
            · exact absurd (he₁.2.2.trans he₂.2.2.symm) hne
        exact hle.trans hcnt
      · intro fi hfi
        have hsat : M.IsSatisfied fi := (Finset.mem_filter.1 hfi).2
        have hfiLt : fi.val < x.agents.length := fi.isLt
        refine ⟨fi.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 hfiLt, ?_⟩, rfl⟩
        have hreq : (x.toAGInstance.inducedMRM C).req fi = (x.agents[fi.val]'hfiLt).1.1.2 :=
          x.toAGInstance_req_of_isWellFormed hwf fi
        rw [List.getD_eq_getElem _ _ hfiLt, ← hreq]
        have hcnt : M.assignedCount fi ≤ (S.filter fun e => e.1.1 = 1 ∧ e.2.1 = fi.val).card := by
          rw [KRoundMatching.assignedCount_eq_card]
          refine Finset.card_le_card_of_injOn
            (fun r => ((1, r.val), (fi.val,
              if h : ∃ j : Fin (x.toAGInstance.inducedMRM C).m, (fi, j) ∈ M.round r then
                (Classical.choose h).val
              else 0))) ?_ ?_
          · intro r hr
            have hr' : ∃ j : Fin (x.toAGInstance.inducedMRM C).m, (fi, j) ∈ M.round r :=
              (KRoundMatching.mem_matchedRounds_iff M).1 hr
            simp only [hr', ↓reduceDIte]
            exact Finset.mem_filter.2
              ⟨(Finset.mem_filter.1 (Classical.choose_spec hr')).2, ⟨rfl, rfl⟩⟩
          · intro r₁ _ r₂ _ heq
            exact Fin.ext (Prod.mk.inj (Prod.mk.inj heq).1).2
        exact ((KRoundMatching.isSatisfied_iff M fi).1 hsat).trans hcnt
  rwa [hEq]

/-- `AG-MRM` polynomial-time reduces to `AG-MaxSA-MRM` via `x ↦ (x, x.agents.length)`
(`main.tex:1396-1403`). -/
theorem polyTimeReducible_AGMRM_AGMaxSAMRM :
    PolyTimeReducible encRawAGInstance (encPair encRawAGInstance encNat)
      AGMRMLang AGMaxSAMRMLang := by
  refine ⟨fun x => (x, x.agents.length), ?_, fun x => ?_⟩
  · have hid : ComputableInPolyTime (fun x : RawAGInstance => x)
        encRawAGInstance encRawAGInstance := by fun_prop
    have hlen : ComputableInPolyTime (fun x : RawAGInstance => x.agents.length)
        encRawAGInstance encUnary := by fun_prop
    exact hid.prod (unary_to_binary.comp hlen)
  · simp only [mem_AGMRMLang_iff, mem_AGMaxSAMRMLang_iff]
    exact and_congr_right fun _ => x.toAGInstance.isAGMRMSolvable_iff_hasAGMaxSASolution

/-- `AG-MRM` belongs to `NP`. -/
theorem AGMRMLang_mem_NP : AGMRMLang ∈ NP encRawAGInstance :=
  polyTimeReducible_AGMRM_AGMaxSAMRM.mem_NP AGMaxSAMRMLang_mem_NP

/-- `AG-MRM` restricted to instances with exactly one agent having `ρ_i > 1` belongs to `NP`. -/
theorem AGMRMOneGtOneLang_mem_NP : AGMRMOneGtOneLang ∈ NP encRawAGInstance := by
  refine mem_NP_of_guard RawAGInstance.computableInPolyTime_hasOneGtOneBool AGMRMLang_mem_NP ?_
  intro x
  simp only [mem_AGMRMOneGtOneLang_iff, mem_AGMRMLang_iff]
  constructor
  · rintro ⟨⟨hwf, hsol⟩, hone⟩
    exact ⟨(RawAGInstance.hasOneGtOneBool_eq_true_iff hwf).2 hone, ⟨hwf, hsol⟩⟩
  · rintro ⟨hbool, hwf, hsol⟩
    exact ⟨⟨hwf, hsol⟩, (RawAGInstance.hasOneGtOneBool_eq_true_iff hwf).1 hbool⟩

end Papers.arxiv_2211_17199
