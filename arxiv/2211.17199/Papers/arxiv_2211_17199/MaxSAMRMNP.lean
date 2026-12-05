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
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# `MaxSA-MRM` Step Benefit and `NP` Membership (Section 5.1)

Formalizes the step benefit characterization and `NP` membership of `MaxSA-MRM` and its `3`-round
restriction `MaxSAMRM3Lang` (`main.tex:1319-1349`):

- `stepBenefit`: `μ_i(ℓ) = 1` if `ρ_i ≤ ℓ` and `0` otherwise (`main.tex:1324-1326`), satisfying
  `totalBenefit (stepBenefit inst) M = M.satCount` and violating diminishing returns `P3` whenever
  some agent has `ρ_i ≥ 2` (`stepBenefit_not_valid`).
- `MaxSAMRMLang`, `MaxSAMRM3Lang`: decision languages for `MaxSA-MRM` and `3`-round `MaxSA-MRM`,
  both proved to lie in `NP` (`MaxSAMRMLang_mem_NP`, `MaxSAMRM3Lang_mem_NP`).

## Main definitions

- `stepBenefit`, `MaxSAMRMLang`, `MaxSAMRM3Lang`.

## Main results

- `stepBenefit_totalBenefit_eq_satCount`, `stepBenefit_not_valid`.
- `MaxSAMRMLang_mem_NP`, `MaxSAMRM3Lang_mem_NP`.
-/

public section

namespace Papers.arxiv_2211_17199

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

attribute [local fun_prop] encRawMRMInstance_numResources_polyTime
  encRawMRMInstance_numRounds_polyTime encRawMRMInstance_edges_polyTime
  encRawMRMInstance_agents_polyTime encRawMRMInstance_mk_polyTime

/-! ### Step benefit function for `MaxSA-MRM` (`main.tex:1324-1331`) -/

/-- The step benefit family modeling `MaxSA-MRM`: `μ_i(ℓ) = 1` if `ρ_i ≤ ℓ` and `0` otherwise
(`main.tex:1325-1326`). -/
def stepBenefit (inst : MRMInstance) : BenefitFamily inst :=
  fun i ℓ => if inst.req i ≤ ℓ then (1 : ℝ) else 0

theorem stepBenefit_totalBenefit_eq_satCount (inst : MRMInstance) (M : KRoundMatching inst) :
    totalBenefit (stepBenefit inst) M = (M.satCount : ℝ) := by
  classical
  rw [totalBenefit_eq_sum, KRoundMatching.satCount_eq_card]
  have hterm : ∀ i : Fin inst.n,
      stepBenefit inst i (M.assignedCount i) = if M.IsSatisfied i then (1 : ℝ) else 0 := fun i => by
    simp only [stepBenefit, KRoundMatching.isSatisfied_iff]
  simp_rw [hterm]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]

/-- The step benefit family fails `P3` (diminishing returns) whenever some agent has `ρ_i ≥ 2`
(`main.tex:1329-1331`). -/
theorem stepBenefit_not_valid (inst : MRMInstance) (i : Fin inst.n) (hρ : 2 ≤ inst.req i) :
    ¬ IsValidBenefit (inst.req i) (stepBenefit inst i) := by
  intro h
  have hdim := h.diminishing (ℓ := inst.req i) hρ le_rfl
  rw [incrementalBenefit_eq, incrementalBenefit_eq] at hdim
  simp only [stepBenefit] at hdim
  have h1 : ¬ inst.req i ≤ inst.req i - 1 := by omega
  have h2 : ¬ inst.req i ≤ inst.req i - 1 - 1 := by omega
  simp only [le_refl, ↓reduceIte, h1, h2, sub_zero] at hdim
  linarith

/-! ### `MaxSA-MRM` decision languages and `NP` membership -/

/-- Decision language for `MaxSA-MRM` (`main.tex:860-870`): pairs `(x, Q)` where `x` is a
well-formed `RawMRMInstance` admitting a `k`-round matching with at least `Q` satisfied agents. -/
def MaxSAMRMLang : Set (RawMRMInstance × ℕ) :=
  { p | p.1.IsWellFormed ∧ ∃ M : KRoundMatching p.1.toMRMInstance, p.2 ≤ M.satCount }

/-- Decision language for `MaxSA-MRM` restricted to `k = 3` rounds (`main.tex:1335-1337`). -/
def MaxSAMRM3Lang : Set (RawMRMInstance × ℕ) :=
  { p | p ∈ MaxSAMRMLang ∧ p.1.numRounds = 3 }

theorem mem_MaxSAMRMLang_iff {x : RawMRMInstance} {Q : ℕ} :
    (x, Q) ∈ MaxSAMRMLang ↔
      x.IsWellFormed ∧ ∃ M : KRoundMatching x.toMRMInstance, Q ≤ M.satCount :=
  Iff.rfl

theorem mem_MaxSAMRM3Lang_iff {x : RawMRMInstance} {Q : ℕ} :
    (x, Q) ∈ MaxSAMRM3Lang ↔ (x, Q) ∈ MaxSAMRMLang ∧ x.numRounds = 3 :=
  Iff.rfl

private abbrev encTripleU : ℕ × (ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

private def maxSACandidates (p : RawMRMInstance × ℕ) : List (ℕ × (ℕ × ℕ)) :=
  (List.range p.1.numRounds).flatMap fun r =>
    (List.range p.1.agents.length).flatMap fun i =>
      (List.range p.1.numResources).map fun j => (r, (i, j))

private def maxSAEdgeValid (x : RawMRMInstance) (e : ℕ × (ℕ × ℕ)) : Bool :=
  decide (e.1 < x.numRounds) &&
  decide (e.2.1 < x.agents.length) &&
  decide (e.2.2 < x.numResources) &&
  decide (e.1 ∈ (x.agents.getD e.2.1 ([], 0)).1) &&
  decide (e.2 ∈ x.edges)

private def maxSANoConflict (e₁ e₂ : ℕ × (ℕ × ℕ)) : Bool :=
  decide (e₁ = e₂) || decide (e₁.1 ≠ e₂.1) ||
    (decide (e₁.2.1 ≠ e₂.2.1) && decide (e₁.2.2 ≠ e₂.2.2))

private def maxSASatCount (x : RawMRMInstance) (L : List (ℕ × (ℕ × ℕ))) : ℕ :=
  ((List.range x.agents.length).filter fun i =>
    decide ((x.agents.getD i ([], 0)).2 ≤ (L.filter fun e => decide (e.2.1 = i)).length)).length

private def maxSACheck (require3 : Bool) (q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ))) : Bool :=
  let x := q.1.1
  let Q := q.1.2
  let L := q.2
  x.isWellFormedBool &&
  (!require3 || decide (x.numRounds = 3)) &&
  L.all (maxSAEdgeValid x) &&
  L.all (fun e₁ => L.all (maxSANoConflict e₁)) &&
  decide (Q ≤ maxSASatCount x L)

private theorem computableInPolyTime_maxSACandidates :
    ComputableInPolyTime maxSACandidates (encPair encRawMRMInstance encNat)
      (encList encTripleU) := by
  have hinner2 : ComputableInPolyTime
      (fun q : ((RawMRMInstance × ℕ) × ℕ) × ℕ =>
        (List.range q.1.1.1.numResources).map fun j => (q.1.2, (q.2, j)))
      (encPair (encPair (encPair encRawMRMInstance encNat) encUnary) encUnary)
      (encList encTripleU) := by
    have hmap : ComputableInPolyTime
        (fun s : (((RawMRMInstance × ℕ) × ℕ) × ℕ) × ℕ => (s.1.1.2, (s.1.2, s.2)))
        (encPair (encPair (encPair (encPair encRawMRMInstance encNat) encUnary) encUnary) encUnary)
        encTripleU := by fun_prop
    have hid : ComputableInPolyTime
        (fun q : ((RawMRMInstance × ℕ) × ℕ) × ℕ => q)
        (encPair (encPair (encPair encRawMRMInstance encNat) encUnary) encUnary)
        (encPair (encPair (encPair encRawMRMInstance encNat) encUnary) encUnary) := by fun_prop
    exact mapWith hmap hid (by fun_prop)
  have hinner1 : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × ℕ =>
        (List.range q.1.1.agents.length).flatMap fun i =>
          (List.range q.1.1.numResources).map fun j => (q.2, (i, j)))
      (encPair (encPair encRawMRMInstance encNat) encUnary) (encList encTripleU) :=
    flatMapWithInput (by fun_prop) hinner2
  unfold maxSACandidates
  exact flatMapWithInput (by fun_prop) hinner1

private theorem computableInPolyTime_maxSAEdgeValid :
    ComputableInPolyTime (fun p : RawMRMInstance × (ℕ × (ℕ × ℕ)) => maxSAEdgeValid p.1 p.2)
      (encPair encRawMRMInstance encTripleU) encBool := by
  have hag : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × (ℕ × ℕ)) => p.1.agents.getD p.2.2.1 ([], 0))
      (encPair encRawMRMInstance encTripleU) (encPair (encList encUnary) encUnary) :=
    listGetDWithInput (by fun_prop) (by fun_prop) ([], 0)
  have hperm : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × (ℕ × ℕ)) =>
        decide (p.2.1 ∈ (p.1.agents.getD p.2.2.1 ([], 0)).1))
      (encPair encRawMRMInstance encTripleU) encBool :=
    decide_mem (hag.fst') (by fun_prop)
  have hedge : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × (ℕ × ℕ)) => decide (p.2.2 ∈ p.1.edges))
      (encPair encRawMRMInstance encTripleU) encBool :=
    decide_mem (by fun_prop) (by fun_prop)
  unfold maxSAEdgeValid
  fun_prop

private theorem computableInPolyTime_maxSANoConflict :
    ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => maxSANoConflict p.1 p.2)
      (encPair encTripleU encTripleU) encBool := by
  unfold maxSANoConflict
  fun_prop

private theorem computableInPolyTime_maxSASatCount :
    ComputableInPolyTime
      (fun p : RawMRMInstance × List (ℕ × (ℕ × ℕ)) => maxSASatCount p.1 p.2)
      (encPair encRawMRMInstance (encList encTripleU)) encUnary := by
  have hcnt : ComputableInPolyTime
      (fun q : (RawMRMInstance × List (ℕ × (ℕ × ℕ))) × ℕ =>
        (q.1.2.filter fun e => decide (e.2.1 = q.2)).length)
      (encPair (encPair encRawMRMInstance (encList encTripleU)) encUnary) encUnary := by
    have hfilt : ComputableInPolyTime
        (fun q : (RawMRMInstance × List (ℕ × (ℕ × ℕ))) × ℕ =>
          q.1.2.filter fun e => decide (e.2.1 = q.2))
        (encPair (encPair encRawMRMInstance (encList encTripleU)) encUnary) (encList encTripleU) :=
      filterWithInput (by fun_prop) (by fun_prop)
    exact (length_list encTripleU).comp hfilt
  have hag : ComputableInPolyTime
      (fun q : (RawMRMInstance × List (ℕ × (ℕ × ℕ))) × ℕ => q.1.1.agents.getD q.2 ([], 0))
      (encPair (encPair encRawMRMInstance (encList encTripleU)) encUnary)
      (encPair (encList encUnary) encUnary) :=
    listGetDWithInput (by fun_prop) (by fun_prop) ([], 0)
  have hpred : ComputableInPolyTime
      (fun q : (RawMRMInstance × List (ℕ × (ℕ × ℕ))) × ℕ =>
        decide ((q.1.1.agents.getD q.2 ([], 0)).2 ≤
          (q.1.2.filter fun e => decide (e.2.1 = q.2)).length))
      (encPair (encPair encRawMRMInstance (encList encTripleU)) encUnary) encBool :=
    unary_le.comp ((hag.snd').prod hcnt)
  have hfiltAg : ComputableInPolyTime
      (fun p : RawMRMInstance × List (ℕ × (ℕ × ℕ)) =>
        (List.range p.1.agents.length).filter fun i =>
          decide ((p.1.agents.getD i ([], 0)).2 ≤
            (p.2.filter fun e => decide (e.2.1 = i)).length))
      (encPair encRawMRMInstance (encList encTripleU)) (encList encUnary) :=
    filterWithInput (by fun_prop) hpred
  exact (length_list encUnary).comp hfiltAg

private theorem computableInPolyTime_maxSACheck (require3 : Bool) :
    ComputableInPolyTime (maxSACheck require3)
      (encWithEntries (encPair encRawMRMInstance encNat) encTripleU) encBool := by
  dsimp only [encWithEntries]
  have h11 : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) => q.1.1)
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) encRawMRMInstance := by
    fun_prop
  have h12 : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) => q.1.2)
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) encNat := by fun_prop
  have h2 : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) => q.2)
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) (encList encTripleU) := by
    fun_prop
  have hid : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) => q)
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU))
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) := by fun_prop
  have hwf : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) => q.1.1.isWellFormedBool)
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) encBool :=
    computableInPolyTime_isWellFormedBool.comp h11
  have hnumR : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) => q.1.1.numRounds)
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) encUnary :=
    (by fun_prop : ComputableInPolyTime (fun x : RawMRMInstance => x.numRounds)
      encRawMRMInstance encUnary).comp h11
  have hr3 : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) =>
        !require3 || decide (q.1.1.numRounds = 3))
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) encBool :=
    bool_or' (const (!require3)) (hnumR.decide_eq' (const 3))
  have hvalid : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) => q.2.all (maxSAEdgeValid q.1.1))
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) encBool :=
    allWith computableInPolyTime_maxSAEdgeValid h11 h2
  have hncRow : ComputableInPolyTime
      (fun s : ((RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)) =>
        s.1.2.all (maxSANoConflict s.2))
      (encPair (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) encTripleU)
      encBool :=
    allWith computableInPolyTime_maxSANoConflict (by fun_prop) (by fun_prop)
  have hnc : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) =>
        q.2.all fun e₁ => q.2.all (maxSANoConflict e₁))
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) encBool :=
    allWith hncRow hid h2
  have hsat : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) =>
        decide (q.1.2 ≤ maxSASatCount q.1.1 q.2))
      (encPair (encPair encRawMRMInstance encNat) (encList encTripleU)) encBool :=
    binary_le' h12 (unary_to_binary.comp (computableInPolyTime_maxSASatCount.comp (h11.prod h2)))
  have hall := bool_and' (bool_and' (bool_and' (bool_and' hwf hr3) hvalid) hnc) hsat
  have hfn : maxSACheck require3 = fun q : (RawMRMInstance × ℕ) × List (ℕ × (ℕ × ℕ)) =>
      q.1.1.isWellFormedBool &&
      (!require3 || decide (q.1.1.numRounds = 3)) &&
      q.2.all (maxSAEdgeValid q.1.1) &&
      (q.2.all fun e₁ => q.2.all (maxSANoConflict e₁)) &&
      decide (q.1.2 ≤ maxSASatCount q.1.1 q.2) := by
    funext q; rfl
  rw [hfn]; exact hall

private theorem maxSA_mem_NP_aux (require3 : Bool) :
    { p : RawMRMInstance × ℕ |
        p.1.IsWellFormed ∧ (require3 = true → p.1.numRounds = 3) ∧
        ∃ M : KRoundMatching p.1.toMRMInstance, p.2 ≤ M.satCount } ∈
      NP (encPair encRawMRMInstance encNat) := by
  classical
  let P : (RawMRMInstance × ℕ) → Finset (ℕ × (ℕ × ℕ)) → Prop := fun p S =>
    p.1.IsWellFormed ∧
    (require3 = true → p.1.numRounds = 3) ∧
    (∀ e ∈ S, e.1 < p.1.numRounds ∧ e.2.1 < p.1.agents.length ∧ e.2.2 < p.1.numResources ∧
      e.1 ∈ (p.1.agents.getD e.2.1 ([], 0)).1 ∧ e.2 ∈ p.1.edges) ∧
    (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ = e₂ ∨ e₁.1 ≠ e₂.1 ∨ (e₁.2.1 ≠ e₂.2.1 ∧ e₁.2.2 ≠ e₂.2.2)) ∧
    p.2 ≤ ((Finset.range p.1.agents.length).filter fun i =>
      (p.1.agents.getD i ([], 0)).2 ≤ (S.filter fun e => e.2.1 = i).card).card
  have hP : ∀ (p : RawMRMInstance × ℕ) (L : List (ℕ × (ℕ × ℕ))), L.Nodup →
      (∀ e ∈ L, e ∈ maxSACandidates p) →
        (maxSACheck require3 (p, L) = true ↔ P p L.toFinset) := by
    intro ⟨x, Q⟩ L hnd _
    have hsatEq : maxSASatCount x L =
        ((Finset.range x.agents.length).filter fun i =>
          (x.agents.getD i ([], 0)).2 ≤ (L.toFinset.filter fun e => e.2.1 = i).card).card := by
      unfold maxSASatCount
      have hndR : ((List.range x.agents.length).filter fun i =>
          decide ((x.agents.getD i ([], 0)).2 ≤
            (L.filter fun e => decide (e.2.1 = i)).length)).Nodup :=
        (List.nodup_range).filter _
      rw [← List.toFinset_card_of_nodup hndR]
      congr 1; ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hle⟩
        refine ⟨hi, ?_⟩
        rw [← List.toFinset_card_of_nodup (hnd.filter _)] at hle
        convert hle using 2; ext e; simp
      · rintro ⟨hi, hle⟩
        refine ⟨hi, ?_⟩
        rw [← List.toFinset_card_of_nodup (hnd.filter _)]
        convert hle using 2; ext e; simp
    simp only [maxSACheck, maxSAEdgeValid, maxSANoConflict, P, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq, x.isWellFormedBool_eq_true_iff,
      List.mem_toFinset, hsatEq]
    constructor
    · rintro ⟨⟨⟨⟨hwf, hr3⟩, hv⟩, hnc⟩, hQ⟩
      refine ⟨hwf, fun h => by rw [h] at hr3; exact hr3.resolve_left (by decide),
        fun e he => by
          have := hv e he
          exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩,
        fun e₁ h₁ e₂ h₂ => by
          have := hnc e₁ h₁ e₂ h₂
          rcases this with (h | h) | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h1, h2⟩), hQ⟩
    · rintro ⟨hwf, hr3, hv, hnc, hQ⟩
      refine ⟨⟨⟨⟨hwf, ?_⟩, fun e he => ?_⟩, fun e₁ h₁ e₂ h₂ => ?_⟩, hQ⟩
      · cases require3
        · exact Or.inl rfl
        · exact Or.inr (hr3 rfl)
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hv e he
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      · rcases hnc e₁ h₁ e₂ h₂ with h | h | ⟨h1, h2⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨h1, h2⟩
  have hmem := mem_NP_of_subsetWitness (encγ := encTripleU) (P := P)
    computableInPolyTime_maxSACandidates (computableInPolyTime_maxSACheck require3) hP
  have hEq : { p : RawMRMInstance × ℕ |
        p.1.IsWellFormed ∧ (require3 = true → p.1.numRounds = 3) ∧
        ∃ M : KRoundMatching p.1.toMRMInstance, p.2 ≤ M.satCount } =
      { p | ∃ S : Finset (ℕ × (ℕ × ℕ)), (∀ v ∈ S, v ∈ maxSACandidates p) ∧ P p S } := by
    ext ⟨x, Q⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hwf, hr3, M, hQ⟩
      let S : Finset (ℕ × (ℕ × ℕ)) :=
        ((univ : Finset (Fin x.toMRMInstance.k ×
            (Fin x.toMRMInstance.n × Fin x.toMRMInstance.m))).filter
          fun t => t.2 ∈ M.round t.1).image fun t => (t.1.val, (t.2.1.val, t.2.2.val))
      refine ⟨S, ?_, hwf, hr3, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨⟨r, i, j⟩, _, rfl⟩ := Finset.mem_image.1 he
        simp only [maxSACandidates, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨r.val, r.isLt, i.val, i.isLt, j.val, j.isLt, rfl⟩
      · intro e he
        obtain ⟨⟨r, i, j⟩, ht, rfl⟩ := Finset.mem_image.1 he
        have hm : (i, j) ∈ M.round r := (Finset.mem_filter.1 ht).2
        have hperm := M.mem_permRounds r (i, j) hm
        have hcomp := (M.isMatching r).1 (i, j) hm
        refine ⟨r.isLt, i.isLt, j.isLt, ?_, of_decide_eq_true hcomp⟩
        rw [List.getD_eq_getElem _ _ i.isLt]
        exact (Finset.mem_filter.1 hperm).2
      · intro e₁ h₁ e₂ h₂
        obtain ⟨⟨r₁, i₁, j₁⟩, ht₁, rfl⟩ := Finset.mem_image.1 h₁
        obtain ⟨⟨r₂, i₂, j₂⟩, ht₂, rfl⟩ := Finset.mem_image.1 h₂
        by_cases hr : r₁.val = r₂.val
        · have hr' : r₁ = r₂ := Fin.ext hr; subst hr'
          have hm₁ : (i₁, j₁) ∈ M.round r₁ := (Finset.mem_filter.1 ht₁).2
          have hm₂ : (i₂, j₂) ∈ M.round r₁ := (Finset.mem_filter.1 ht₂).2
          by_cases hi : i₁.val = i₂.val
          · have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
            have hj' : j₁ = j₂ := (M.isMatching r₁).2.1 i₁ j₁ j₂ hm₁ hm₂
            subst hj'; exact Or.inl rfl
          · by_cases hj : j₁.val = j₂.val
            · have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
              exact absurd (congrArg Fin.val ((M.isMatching r₁).2.2 i₁ i₂ j₁ hm₁ hm₂)) hi
            · exact Or.inr (Or.inr ⟨hi, hj⟩)
        · exact Or.inr (Or.inl hr)
      · refine hQ.trans (le_of_eq ?_)
        rw [KRoundMatching.satCount_eq_card]
        refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
        · intro i hi
          have hsat : M.IsSatisfied i := (Finset.mem_filter.1 hi).2
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 i.isLt, ?_⟩
          have hiLt : i.val < x.agents.length := i.isLt
          have hreq : x.toMRMInstance.req i = (x.agents[i.val]'hiLt).2 :=
            x.toMRMInstance_req_of_isWellFormed hwf i
          rw [List.getD_eq_getElem _ _ hiLt, ← hreq]
          have hcnt : M.assignedCount i ≤ (S.filter fun e => e.2.1 = i.val).card := by
            rw [KRoundMatching.assignedCount_eq_card]
            refine Finset.card_le_card_of_injOn
              (fun r => (r.val, (i.val,
                if h : ∃ j : Fin x.toMRMInstance.m, (i, j) ∈ M.round r then (Classical.choose h).val
                else 0))) ?_ ?_
            · intro r hr
              have hr' : ∃ j : Fin x.toMRMInstance.m, (i, j) ∈ M.round r :=
                (KRoundMatching.mem_matchedRounds_iff M).1 hr
              simp only [hr', ↓reduceDIte]
              refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨⟨r, i, Classical.choose hr'⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, Classical.choose_spec hr'⟩, rfl⟩, rfl⟩
            · intro r₁ _ r₂ _ heq
              exact Fin.ext (Prod.mk.inj heq).1
          exact ((KRoundMatching.isSatisfied_iff M i).1 hsat).trans hcnt
        · intro i hi
          have hi' := Finset.mem_filter.1 hi
          have hilt : i < x.toMRMInstance.n := Finset.mem_range.1 hi'.1
          let fi : Fin x.toMRMInstance.n := ⟨i, hilt⟩
          refine ⟨fi, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [KRoundMatching.isSatisfied_iff, x.toMRMInstance_req_of_isWellFormed hwf fi]
          have hle := hi'.2
          rw [List.getD_eq_getElem _ _ hilt] at hle
          have hcnt : (S.filter fun e => e.2.1 = i).card ≤ M.assignedCount fi := by
            rw [KRoundMatching.assignedCount_eq_card,
              ← Finset.card_image_of_injective (M.matchedRounds fi) Fin.val_injective]
            refine Finset.card_le_card_of_injOn (fun e => e.1) ?_ ?_
            · intro e he
              have he' := Finset.mem_filter.1 he
              obtain ⟨⟨r, i', j'⟩, ht, rfl⟩ := Finset.mem_image.1 he'.1
              have hi_eq : i' = fi := Fin.ext he'.2
              subst hi_eq
              exact Finset.mem_image.2
                ⟨r, (KRoundMatching.mem_matchedRounds_iff M).2 ⟨j', (Finset.mem_filter.1 ht).2⟩,
                  rfl⟩
            · intro e₁ he₁ e₂ he₂ hr_eq
              have h1 := Finset.mem_filter.1 he₁; have h2 := Finset.mem_filter.1 he₂
              obtain ⟨⟨r₁, i₁, j₁⟩, ht₁, rfl⟩ := Finset.mem_image.1 h1.1
              obtain ⟨⟨r₂, i₂, j₂⟩, ht₂, rfl⟩ := Finset.mem_image.1 h2.1
              have hr' : r₁ = r₂ := Fin.ext hr_eq
              have hi' : i₁ = i₂ := Fin.ext (h1.2.trans h2.2.symm)
              subst hr'; subst hi'
              have hj' : j₁ = j₂ := (M.isMatching r₁).2.1 i₁ j₁ j₂
                (Finset.mem_filter.1 ht₁).2 (Finset.mem_filter.1 ht₂).2
              subst hj'; rfl
          exact hle.trans hcnt
    · rintro ⟨S, _, hwf, hr3, hvalid, hnc, hQ⟩
      let M : KRoundMatching x.toMRMInstance :=
        { round := fun r => univ.filter fun e => (r.val, (e.1.val, e.2.val)) ∈ S
          isMatching := fun r => by
            refine ⟨?_, ?_, ?_⟩
            · intro e he
              have hS : (r.val, (e.1.val, e.2.val)) ∈ S := (Finset.mem_filter.1 he).2
              exact decide_eq_true (hvalid _ hS).2.2.2.2
            · intro i j₁ j₂ h₁ h₂
              have hS₁ := (Finset.mem_filter.1 h₁).2; have hS₂ := (Finset.mem_filter.1 h₂).2
              rcases hnc _ hS₁ _ hS₂ with heq | hne | ⟨hne, _⟩
              · exact Fin.ext (Prod.mk.inj (Prod.mk.inj heq).2).2
              · exact absurd rfl hne
              · exact absurd rfl hne
            · intro i₁ i₂ j h₁ h₂
              have hS₁ := (Finset.mem_filter.1 h₁).2; have hS₂ := (Finset.mem_filter.1 h₂).2
              rcases hnc _ hS₁ _ hS₂ with heq | hne | ⟨_, hne⟩
              · exact Fin.ext (Prod.mk.inj (Prod.mk.inj heq).2).1
              · exact absurd rfl hne
              · exact absurd rfl hne
          mem_permRounds := fun r e he => by
            have hS := (Finset.mem_filter.1 he).2
            have hperm := (hvalid _ hS).2.2.2.1
            rw [List.getD_eq_getElem _ _ e.1.isLt] at hperm
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hperm⟩ }
      refine ⟨hwf, hr3, M, hQ.trans (le_of_eq ?_)⟩
      rw [KRoundMatching.satCount_eq_card]
      refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.1 (Finset.mem_filter.1 hi).1⟩)
        ?_ (fun _ _ _ _ h => congrArg Fin.val h) ?_
      · intro i hi
        have hi' := Finset.mem_filter.1 hi
        have hilt : i < x.toMRMInstance.n := Finset.mem_range.1 hi'.1
        let fi : Fin x.toMRMInstance.n := ⟨i, hilt⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [KRoundMatching.isSatisfied_iff, x.toMRMInstance_req_of_isWellFormed hwf fi]
        have hle := hi'.2
        rw [List.getD_eq_getElem _ _ hilt] at hle
        have hcnt : (S.filter fun e => e.2.1 = i).card ≤ M.assignedCount fi := by
          rw [KRoundMatching.assignedCount_eq_card,
            ← Finset.card_image_of_injective (M.matchedRounds fi) Fin.val_injective]
          refine Finset.card_le_card_of_injOn (fun e => e.1) ?_ ?_
          · intro e he
            have he' := Finset.mem_filter.1 he
            have hv := hvalid e he'.1
            refine Finset.mem_image.2 ⟨⟨e.1, hv.1⟩, (KRoundMatching.mem_matchedRounds_iff M).2
              ⟨⟨e.2.2, hv.2.2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
            have hfi : fi.val = e.2.1 := he'.2.symm
            simpa only [hfi] using he'.1
          · intro e₁ h₁ e₂ h₂ hreq
            have he₁ := Finset.mem_filter.1 h₁; have he₂ := Finset.mem_filter.1 h₂
            rcases hnc e₁ he₁.1 e₂ he₂.1 with heq | hne | ⟨hne, _⟩
            · exact heq
            · exact absurd hreq hne
            · exact absurd (he₁.2.trans he₂.2.symm) hne
        exact hle.trans hcnt
      · intro fi hfi
        have hsat : M.IsSatisfied fi := (Finset.mem_filter.1 hfi).2
        refine ⟨fi.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 fi.isLt, ?_⟩, rfl⟩
        have hfiLt : fi.val < x.agents.length := fi.isLt
        have hreq : x.toMRMInstance.req fi = (x.agents[fi.val]'hfiLt).2 :=
          x.toMRMInstance_req_of_isWellFormed hwf fi
        rw [List.getD_eq_getElem _ _ hfiLt, ← hreq]
        have hcnt : M.assignedCount fi ≤ (S.filter fun e => e.2.1 = fi.val).card := by
          rw [KRoundMatching.assignedCount_eq_card]
          refine Finset.card_le_card_of_injOn
            (fun r => (r.val, (fi.val,
              if h : ∃ j : Fin x.toMRMInstance.m, (fi, j) ∈ M.round r then (Classical.choose h).val
              else 0))) ?_ ?_
          · intro r hr
            have hr' : ∃ j : Fin x.toMRMInstance.m, (fi, j) ∈ M.round r :=
              (KRoundMatching.mem_matchedRounds_iff M).1 hr
            simp only [hr', ↓reduceDIte]
            exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Classical.choose_spec hr')).2, rfl⟩
          · intro r₁ _ r₂ _ heq
            exact Fin.ext (Prod.mk.inj heq).1
        exact ((KRoundMatching.isSatisfied_iff M fi).1 hsat).trans hcnt
  rwa [hEq]

theorem MaxSAMRMLang_mem_NP : MaxSAMRMLang ∈ NP (encPair encRawMRMInstance encNat) := by
  have h := maxSA_mem_NP_aux false
  have hEq : MaxSAMRMLang = { p : RawMRMInstance × ℕ |
      p.1.IsWellFormed ∧ (false = true → p.1.numRounds = 3) ∧
      ∃ M : KRoundMatching p.1.toMRMInstance, p.2 ≤ M.satCount } := by
    ext p; simp [MaxSAMRMLang]
  rwa [hEq]

theorem MaxSAMRM3Lang_mem_NP : MaxSAMRM3Lang ∈ NP (encPair encRawMRMInstance encNat) := by
  have h := maxSA_mem_NP_aux true
  have hEq : MaxSAMRM3Lang = { p : RawMRMInstance × ℕ |
      p.1.IsWellFormed ∧ (true = true → p.1.numRounds = 3) ∧
      ∃ M : KRoundMatching p.1.toMRMInstance, p.2 ≤ M.satCount } := by
    ext p; simp [MaxSAMRM3Lang, MaxSAMRMLang]; tauto
  rwa [hEq]

end Papers.arxiv_2211_17199
