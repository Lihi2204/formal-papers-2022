module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Naifeng Zhang, Marijn J. H.
   Heule, "Towards the shortest DRAT proof of the Pigeonhole Principle", arXiv:2207.11284,
   https://arxiv.org/abs/2207.11284. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
import Mathlib.Data.List.Nodup

/-!
# DRAT Proof System and Unit Propagation

This module formalizes the DRAT (Deletion Resolution Asymmetric Tautology) propositional proof
system over `Cslib.Logic.PL.CNF`, following Section 2 (`sec:background`) of Grosof, Zhang, and
Heule, *Towards the shortest DRAT proof of the Pigeonhole Principle* (`arXiv:2207.11284`).

## Main definitions

* `Papers.arxiv_2207_11284.resolvent`: the resolvent `C ⋈ D = (C \ {l}) ∪ (D \ {l̄})` of two
  clauses on a literal `l`.
* `Papers.arxiv_2207_11284.UnitImplies` (`IsRUP`): unit-propagation implication `F ⊢₁ C`,
  defined via `Cslib.Logic.PL.CNF.unitPropagate`.
* `Papers.arxiv_2207_11284.IsRAT`: the Resolution Asymmetric Tautology property on a literal
  `l ∈ C` with respect to `F`.
* `Papers.arxiv_2207_11284.DRATStep`, `ValidDRATSteps`, `IsDRATRefutation`, `dratProofLength`:
  DRAT proof steps, validity, refutation certificates, and proof length (counting added clauses).

## Main results

* `Papers.arxiv_2207_11284.mem_unitTrail_of_clause_nodup`: forward-chaining unit-propagation
  rule for duplicate-free clauses.
* `Papers.arxiv_2207_11284.eval_of_unitImplies`: soundness of RUP / unit-propagation implication.
* `Papers.arxiv_2207_11284.satisfiable_append_singleton_of_isRAT`: RAT clause addition preserves
  satisfiability (Section 2.2, citing Heule et al. 2013).
* `Papers.arxiv_2207_11284.not_satisfiable_of_isDRATRefutation`: soundness of DRAT refutations.
* `Papers.arxiv_2207_11284.unitProp_example_conflict` and
  `Papers.arxiv_2207_11284.rat_example_valid`: the worked examples from Sections 2.1–2.2.
-/

public section

namespace Papers.arxiv_2207_11284

open Cslib.Logic.PL

section UnitProp

variable {V : Type*} [DecidableEq V]

private theorem mem_restrictList_of_not_sat {φ : CNF V} {assign : List (Literal V)}
    {c : Clause V} (hc : c ∈ φ) (hsat : ∀ u ∈ assign, u ∉ c) :
    c.filter (fun m ↦ decide (Std.Sat.Literal.negate m ∉ assign)) ∈ φ.restrictList assign := by
  induction assign generalizing φ c with
  | nil =>
    simpa [List.filter_true] using hc
  | cons u us ih =>
    rw [CNF.restrictList_cons]
    have hu : u ∉ c := hsat u List.mem_cons_self
    have hc' : c.filter (· ≠ (u.1, !u.2)) ∈ φ.restrict u.1 u.2 :=
      CNF.mem_restrict.mpr ⟨c, hc, hu, rfl⟩
    have hsat' : ∀ v ∈ us, v ∉ c.filter (· ≠ (u.1, !u.2)) := fun v hv hmem ↦
      hsat v (List.mem_cons_of_mem _ hv) (List.mem_filter.mp hmem).1
    have hres := ih hc' hsat'
    have hfilt : (c.filter (· ≠ (u.1, !u.2))).filter
        (fun m ↦ decide (Std.Sat.Literal.negate m ∉ us)) =
        c.filter (fun m ↦ decide (Std.Sat.Literal.negate m ∉ u :: us)) := by
      rw [List.filter_filter]
      refine List.filter_congr fun m _ ↦ ?_
      rw [Bool.eq_iff_iff]
      simp only [List.mem_cons, not_or, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hm_us, hm_u⟩
        refine ⟨fun h ↦ hm_u ?_, hm_us⟩
        have h' := congrArg Std.Sat.Literal.negate h
        simpa [Std.Sat.Literal.negate] using h'
      · rintro ⟨hm_u, hm_us⟩
        refine ⟨hm_us, fun h ↦ hm_u ?_⟩
        rw [h]
        cases u with
        | mk v b => cases b <;> rfl
    rwa [hfilt] at hres

/-- A literal and its negation cannot both belong to `φ.unitTrail`. -/
theorem unitTrail_contradiction {φ : CNF V} {l : Literal V}
    (h₁ : l ∈ φ.unitTrail) (h₂ : l.negate ∈ φ.unitTrail) : False := by
  have hnd := CNF.unitTrail_nodup_vars φ
  have hne : l ≠ l.negate := by
    cases l with
    | mk v b => cases b <;> simp [Std.Sat.Literal.negate]
  have hfst : l.1 = l.negate.1 := by
    cases l; rfl
  have hmem : ∀ {xs : List (Literal V)}, (xs.map Prod.fst).Nodup →
      l ∈ xs → l.negate ∈ xs → False := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
      intro hnd' hl1 hl2
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.mp hl1 with rfl | hl1'
      · rcases List.mem_cons.mp hl2 with heq | hl2'
        · exact hne heq.symm
        · exact hnd'.1 (List.mem_map.mpr ⟨l.negate, hl2', hfst.symm⟩)
      · rcases List.mem_cons.mp hl2 with rfl | hl2'
        · exact hnd'.1 (List.mem_map.mpr ⟨l, hl1', hfst⟩)
        · exact ih hnd'.2 hl1' hl2'
  exact hmem hnd h₁ h₂

/-- If every literal of a clause `c ∈ φ` is falsified by `φ.unitTrail`, then unit propagation
derives the empty clause `[] ∈ φ.unitPropagate`. -/
theorem nil_mem_unitPropagate_of_clause_all_neg {φ : CNF V} {c : Clause V}
    (hc : c ∈ φ) (hall : ∀ m ∈ c, m.negate ∈ φ.unitTrail) :
    [] ∈ φ.unitPropagate := by
  have hsat : ∀ u ∈ φ.unitTrail, u ∉ c := fun u hu huc ↦
    unitTrail_contradiction hu (hall u huc)
  have hmem := mem_restrictList_of_not_sat hc hsat
  rw [← CNF.unitPropagate_eq_restrictList] at hmem
  have hnil : c.filter (fun m ↦ decide (Std.Sat.Literal.negate m ∉ φ.unitTrail)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro m hm
    simp [hall m hm]
  rwa [hnil] at hmem

/-- Forward-chaining unit-propagation rule: if `c ∈ φ` is duplicate-free, every literal of `c`
other than `l` has its negation in `φ.unitTrail`, and no conflict has occurred, then `l` belongs
to `φ.unitTrail`. -/
theorem mem_unitTrail_of_clause_nodup {φ : CNF V} {c : Clause V} {l : Literal V}
    (hc : c ∈ φ) (hnd : c.Nodup)
    (hother : ∀ m ∈ c, m ≠ l → m.negate ∈ φ.unitTrail)
    (hno : [] ∉ φ.unitPropagate) : l ∈ φ.unitTrail := by
  by_contra hnot
  have hsat : ∀ u ∈ φ.unitTrail, u ∉ c := by
    intro u hu huc
    by_cases hul : u = l
    · exact hnot (hul ▸ hu)
    · exact unitTrail_contradiction hu (hother u huc hul)
  have hmem := mem_restrictList_of_not_sat hc hsat
  rw [← CNF.unitPropagate_eq_restrictList] at hmem
  set c' := c.filter (fun m ↦ decide (Std.Sat.Literal.negate m ∉ φ.unitTrail))
  have hc'nd : c'.Nodup := hnd.filter _
  have hall_eq : ∀ m ∈ c', m = l := by
    intro m hm
    obtain ⟨hmc, hmn⟩ := List.mem_filter.mp hm
    by_contra hne
    exact (of_decide_eq_true hmn) (hother m hmc hne)
  cases hc' : c' with
  | nil =>
    rw [hc'] at hmem
    exact hno hmem
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hc'] at hmem
      exact CNF.length_ne_one_of_mem_unitPropagate hmem rfl
    | cons b tail =>
      have ha : a = l := hall_eq a (by rw [hc']; exact List.mem_cons_self)
      have hb : b = l := hall_eq b (by rw [hc']; exact List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hc', List.nodup_cons] at hc'nd
      exact hc'nd.1 (ha.trans hb.symm ▸ List.mem_cons_self)

/-- If a unit clause `[l]` belongs to `φ` and unit propagation derives no conflict, then
`l ∈ φ.unitTrail`. -/
theorem mem_unitTrail_of_mem_singleton {φ : CNF V} {l : Literal V}
    (hl : [l] ∈ φ) (hno : [] ∉ φ.unitPropagate) : l ∈ φ.unitTrail :=
  mem_unitTrail_of_clause_nodup hl (List.nodup_singleton l)
    (fun _ hm hne ↦ absurd (List.mem_singleton.mp hm) hne) hno

/-- Forward-chaining on a binary clause `[a, b] ∈ φ`: if `a.negate` is forced, then `b` is forced.
-/
theorem mem_unitTrail_of_pair_left {φ : CNF V} {a b : Literal V}
    (hc : [a, b] ∈ φ) (ha : a.negate ∈ φ.unitTrail) (hno : [] ∉ φ.unitPropagate) :
    b ∈ φ.unitTrail := by
  by_cases hab : a = b
  · subst hab
    exact absurd (nil_mem_unitPropagate_of_clause_all_neg hc (by simp [ha])) hno
  · exact mem_unitTrail_of_clause_nodup hc (by simp [hab])
      (fun m hm hne ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact ha
        · exact absurd rfl hne) hno

/-- Forward-chaining on a binary clause `[a, b] ∈ φ`: if `b.negate` is forced, then `a` is forced.
-/
theorem mem_unitTrail_of_pair_right {φ : CNF V} {a b : Literal V}
    (hc : [a, b] ∈ φ) (hb : b.negate ∈ φ.unitTrail) (hno : [] ∉ φ.unitPropagate) :
    a ∈ φ.unitTrail := by
  by_cases hab : a = b
  · subst hab
    exact absurd (nil_mem_unitPropagate_of_clause_all_neg hc (by simp [hb])) hno
  · exact mem_unitTrail_of_clause_nodup hc (by simp [hab])
      (fun m hm hne ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact absurd rfl hne
        · exact hb) hno

/-- Forward-chaining on a ternary clause `[a, b, c] ∈ φ`: if `b.negate` and `c.negate` are forced,
then `a` is forced. -/
theorem mem_unitTrail_of_triple_first {φ : CNF V} {a b c : Literal V}
    (hmem : [a, b, c] ∈ φ) (hnd : ([a, b, c] : Clause V).Nodup)
    (hb : b.negate ∈ φ.unitTrail) (hc : c.negate ∈ φ.unitTrail)
    (hno : [] ∉ φ.unitPropagate) : a ∈ φ.unitTrail :=
  mem_unitTrail_of_clause_nodup hmem hnd
    (fun m hm hne ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hb
      · exact hc) hno

/-- Forward-chaining on a ternary clause `[a, b, c] ∈ φ`: if `a.negate` and `b.negate` are forced,
then `c` is forced. -/
theorem mem_unitTrail_of_triple_third {φ : CNF V} {a b c : Literal V}
    (hmem : [a, b, c] ∈ φ) (hnd : ([a, b, c] : Clause V).Nodup)
    (ha : a.negate ∈ φ.unitTrail) (hb : b.negate ∈ φ.unitTrail)
    (hno : [] ∉ φ.unitPropagate) : c ∈ φ.unitTrail :=
  mem_unitTrail_of_clause_nodup hmem hnd
    (fun m hm hne ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact absurd rfl hne) hno

/-- Forward-chaining on a 4-literal clause `[a, b, c, d] ∈ φ`: if `b.negate`, `c.negate`, and
`d.negate` are forced, then `a` is forced. -/
theorem mem_unitTrail_of_quad_first {φ : CNF V} {a b c d : Literal V}
    (hmem : [a, b, c, d] ∈ φ) (hnd : ([a, b, c, d] : Clause V).Nodup)
    (hb : b.negate ∈ φ.unitTrail) (hc : c.negate ∈ φ.unitTrail)
    (hd : d.negate ∈ φ.unitTrail) (hno : [] ∉ φ.unitPropagate) : a ∈ φ.unitTrail :=
  mem_unitTrail_of_clause_nodup hmem hnd
    (fun m hm hne ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hb
      · exact hc
      · exact hd) hno

private theorem unitPropagateWithTrailAux_of_none {n : ℕ} {φ : CNF V} (h : φ.findUnit? = none) :
    CNF.unitPropagateWithTrailAux n φ = ([], φ) := by
  cases n with
  | zero => rfl
  | succ k => simp [CNF.unitPropagateWithTrailAux, h]

private theorem unitPropagateWithTrailAux_eq_of_le {n m : ℕ} {φ : CNF V}
    (hn : φ.length ≤ n) (hm : φ.length ≤ m) :
    CNF.unitPropagateWithTrailAux n φ = CNF.unitPropagateWithTrailAux m φ := by
  induction n generalizing m φ with
  | zero =>
    obtain rfl : φ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
    exact (unitPropagateWithTrailAux_of_none (φ := []) rfl).symm
  | succ k ih =>
    cases h : φ.findUnit? with
    | none =>
      rw [unitPropagateWithTrailAux_of_none h, unitPropagateWithTrailAux_of_none h]
    | some l =>
      have hpos : 0 < φ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some h)
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hlt : (φ.restrict l.1 l.2).length < φ.length :=
        CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some h) List.mem_cons_self
      simp only [CNF.unitPropagateWithTrailAux, h]
      rw [ih (by omega) (by omega : _ ≤ m')]

private theorem unitPropagate_of_none {φ : CNF V} (h : φ.findUnit? = none) :
    φ.unitPropagate = φ := by
  simp [CNF.unitPropagate, CNF.unitPropagateWithTrail, unitPropagateWithTrailAux_of_none h]

private theorem unitPropagate_of_some {φ : CNF V} {l : Literal V} (h : φ.findUnit? = some l) :
    φ.unitPropagate = (φ.restrict l.1 l.2).unitPropagate := by
  have hpos : 0 < φ.length := List.length_pos_of_mem (CNF.mem_of_findUnit?_eq_some h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hlt : (φ.restrict l.1 l.2).length < φ.length :=
    CNF.length_restrict_lt (CNF.mem_of_findUnit?_eq_some h) List.mem_cons_self
  have hfuel := unitPropagateWithTrailAux_eq_of_le (φ := φ.restrict l.1 l.2)
    (n := k) (m := (φ.restrict l.1 l.2).length) (by omega) le_rfl
  simp only [CNF.unitPropagate, CNF.unitPropagateWithTrail]
  rw [hk]
  simp only [CNF.unitPropagateWithTrailAux, h, hfuel]

private theorem not_nil_mem_unitPropagate_of_subsumed {φ ψ : CNF V}
    (hno : [] ∉ φ.unitPropagate)
    (hsub : ∀ c ∈ ψ, (∃ m ∈ c, m ∈ φ.unitTrail) ∨
      (∃ d ∈ φ, d.Nodup ∧ ∀ m ∈ d, m ∈ c ∨ m.negate ∈ φ.unitTrail)) :
    [] ∉ ψ.unitPropagate := by
  induction ψ using CNF.unitPropagate_ind with
  | base ψ hnone =>
    rw [unitPropagate_of_none hnone]
    intro hnil
    rcases hsub [] hnil with ⟨m, hm, _⟩ | ⟨d, hd, _, hdm⟩
    · exact List.not_mem_nil hm
    · exact hno (nil_mem_unitPropagate_of_clause_all_neg hd fun m hm ↦
        (hdm m hm).resolve_left List.not_mem_nil)
  | step ψ v hv ih =>
    rw [unitPropagate_of_some hv]
    have hv_mem : [v] ∈ ψ := CNF.mem_of_findUnit?_eq_some hv
    have hv_in : v ∈ φ.unitTrail := by
      rcases hsub [v] hv_mem with ⟨m, hm, hm_in⟩ | ⟨d, hd, hdnd, hdm⟩
      · exact (List.mem_singleton.mp hm) ▸ hm_in
      · exact mem_unitTrail_of_clause_nodup hd hdnd
          (fun m hm hne ↦ (hdm m hm).resolve_left (by simp [hne])) hno
    refine ih fun c' hc' ↦ ?_
    obtain ⟨c, hc, -, rfl⟩ := CNF.mem_restrict.mp hc'
    rcases hsub c hc with ⟨m, hmc, hm_in⟩ | ⟨d, hd, hdnd, hdm⟩
    · left
      refine ⟨m, List.mem_filter.mpr ⟨hmc, decide_eq_true fun heq ↦ ?_⟩, hm_in⟩
      have hneg : Std.Sat.Literal.negate v = (v.1, !v.2) := by cases v; rfl
      exact unitTrail_contradiction hv_in (hneg.symm ▸ heq ▸ hm_in)
    · right
      refine ⟨d, hd, hdnd, fun m hm ↦ ?_⟩
      rcases hdm m hm with hmc | hmneg
      · by_cases hmv : m = (v.1, !v.2)
        · right
          have hneg : Std.Sat.Literal.negate m = v := by
            rw [hmv]
            cases v with
            | mk x b => cases b <;> rfl
          exact hneg ▸ hv_in
        · left
          exact List.mem_filter.mpr ⟨hmc, decide_eq_true hmv⟩
      · exact Or.inr hmneg

end UnitProp

/-! ### Resolvent, Unit-Propagation Implication (RUP), RAT, and DRAT -/

/-- A single line of a DRAT proof: either adding or deleting a clause (Section 2.2 of
`arXiv:2207.11284`). -/
inductive DRATStep (V : Type*) where
  /-- Add a clause to the working formula. -/
  | add (c : Clause V)
  /-- Delete a clause from the working formula. -/
  | del (c : Clause V)
  deriving DecidableEq, Repr

/-- The length of a DRAT proof, measured by the number of clause additions (deletions are not
counted; Section 3 and Section 4 of `arXiv:2207.11284`). -/
@[expose] def dratProofLength {V : Type*} (steps : List (DRATStep V)) : ℕ :=
  (steps.filter fun s ↦ match s with | .add _ => true | .del _ => false).length

/-- Adding a list of clauses as DRAT addition steps. -/
@[expose] def dratAddClauses {V : Type*} (cs : CNF V) : List (DRATStep V) :=
  cs.map DRATStep.add

@[simp] theorem dratAddClauses_nil {V : Type*} : dratAddClauses ([] : CNF V) = [] := rfl

@[simp] theorem dratAddClauses_cons {V : Type*} (c : Clause V) (cs : CNF V) :
    dratAddClauses (c :: cs) = DRATStep.add c :: dratAddClauses cs := rfl

@[simp] theorem dratAddClauses_singleton {V : Type*} (c : Clause V) :
    dratAddClauses [c] = [DRATStep.add c] := rfl

@[simp] theorem dratAddClauses_append {V : Type*} (c₁ c₂ : CNF V) :
    dratAddClauses (c₁ ++ c₂) = dratAddClauses c₁ ++ dratAddClauses c₂ :=
  List.map_append

theorem getLast?_dratAddClauses_append_nil {V : Type*} (cs : CNF V) :
    (dratAddClauses (cs ++ [[]])).getLast? = some (.add []) := by
  simp [dratAddClauses, List.getLast?_append]

@[simp] theorem dratProofLength_dratAddClauses {V : Type*} (cs : CNF V) :
    dratProofLength (dratAddClauses cs) = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simpa [dratProofLength, dratAddClauses] using ih

@[simp] theorem dratProofLength_append {V : Type*} (s₁ s₂ : List (DRATStep V)) :
    dratProofLength (s₁ ++ s₂) = dratProofLength s₁ + dratProofLength s₂ := by
  simp [dratProofLength, List.filter_append]

section DRATDefs

variable {V : Type*} [DecidableEq V]

/-- The resolvent `C ⋈ D := (C \ {l}) ∪ (D \ {l̄})` of clauses `C` and `D` on literal `l`
(Section 2.2 of `arXiv:2207.11284`). -/
@[expose] def resolvent (C D : Clause V) (l : Literal V) : Clause V :=
  C.filter (· ≠ l) ++ D.filter (· ≠ l.negate)

/-- Membership in `resolvent C D l`. -/
theorem mem_resolvent {C D : Clause V} {l m : Literal V} :
    m ∈ resolvent C D l ↔ (m ∈ C ∧ m ≠ l) ∨ (m ∈ D ∧ m ≠ l.negate) := by
  simp [resolvent]

/-- A formula `F` implies a clause `C` via unit propagation (`F ⊢₁ C`) when adding the negation of
every literal in `C` as a unit clause to `F` derives a conflict `[]` by unit propagation
(Section 2.2 of `arXiv:2207.11284`). Also known as the Reverse Unit Propagation (RUP) property. -/
@[expose] def UnitImplies (F : CNF V) (C : Clause V) : Prop :=
  [] ∈ (F ++ C.map fun l ↦ [l.negate]).unitPropagate

/-- Alias for `UnitImplies`: Reverse Unit Propagation (RUP) property. -/
abbrev IsRUP (F : CNF V) (C : Clause V) : Prop := UnitImplies F C

/-- A clause `C` has the Resolution Asymmetric Tautology (RAT) property on literal `l ∈ C` with
respect to `F` if every resolvent `C ⋈ D` with `D ∈ F` containing `l̄` is implied by `F` via unit
propagation (Section 2.2 of `arXiv:2207.11284`). -/
@[expose] def IsRAT (F : CNF V) (C : Clause V) (l : Literal V) : Prop :=
  l ∈ C ∧ ∀ D ∈ F, l.negate ∈ D → UnitImplies F (resolvent C D l)

/-- Apply a DRAT step to a working formula `F`. -/
@[expose] def DRATStep.apply (F : CNF V) : DRATStep V → CNF V
  | .add c => F ++ [c]
  | .del c => F.erase c

@[simp] theorem DRATStep.apply_add (F : CNF V) (c : Clause V) :
    (DRATStep.add c).apply F = F ++ [c] := rfl

@[simp] theorem DRATStep.apply_del (F : CNF V) (c : Clause V) :
    (DRATStep.del c).apply F = F.erase c := rfl

/-- Refuting `UnitImplies F C` directly from non-membership of `[]` in the propagated formula. -/
theorem not_unitImplies_of_notMem {F : CNF V} {C : Clause V}
    (h : [] ∉ (F ++ C.map fun l ↦ [l.negate]).unitPropagate) : ¬ UnitImplies F C := h

/-- Computing `resolvent [a, b] [c, d] a` explicitly when `a ≠ b`, `c = a.negate`, and `d ≠ c`. -/
theorem resolvent_pair_pair {a b c d : Literal V}
    (hab : b ≠ a) (hca : c = a.negate) (hd : d ≠ a.negate) :
    resolvent [a, b] [c, d] a = [b, d] := by
  simp [resolvent, hab, hca, hd]

/-- A DRAT step is valid with respect to the current working formula `F`:
* an addition `add c` requires `c ∉ F` and that `c` is either RUP (which covers the empty clause
  `[]`) or RAT on some literal `l ∈ c`;
* a deletion `del c` requires `c ∈ F`. -/
@[expose] def DRATStep.Valid (F : CNF V) : DRATStep V → Prop
  | .add c => c ∉ F ∧ (IsRUP F c ∨ ∃ l, IsRAT F c l)
  | .del c => c ∈ F

/-- Validity of a sequence of DRAT steps starting from a formula `F`. -/
@[expose] def ValidDRATSteps : CNF V → List (DRATStep V) → Prop
  | _, [] => True
  | F, s :: ss => s.Valid F ∧ ValidDRATSteps (s.apply F) ss

/-- A sequence of DRAT steps is a valid DRAT refutation of `F` if every step is valid and the proof
terminates with the addition of the empty clause `[]` (Section 2.2 of `arXiv:2207.11284`). -/
@[expose] def IsDRATRefutation (F : CNF V) (steps : List (DRATStep V)) : Prop :=
  ValidDRATSteps F steps ∧ steps.getLast? = some (.add [])

@[simp] theorem foldl_apply_dratAddClauses (F cs : CNF V) :
    (dratAddClauses cs).foldl DRATStep.apply F = F ++ cs := by
  induction cs generalizing F with
  | nil => simp [dratAddClauses]
  | cons c cs ih =>
    simp only [dratAddClauses, List.map_cons, List.foldl_cons, DRATStep.apply]
    change (dratAddClauses cs).foldl DRATStep.apply (F ++ [c]) = F ++ c :: cs
    rw [ih, List.append_assoc, List.singleton_append]

/-- Concatenation of valid DRAT step sequences is valid. -/
theorem validDRATSteps_append {F : CNF V} {s₁ s₂ : List (DRATStep V)}
    (h₁ : ValidDRATSteps F s₁) (h₂ : ValidDRATSteps (s₁.foldl DRATStep.apply F) s₂) :
    ValidDRATSteps F (s₁ ++ s₂) := by
  induction s₁ generalizing F with
  | nil => exact h₂
  | cons s ss ih =>
    exact ⟨h₁.1, ih h₁.2 h₂⟩

/-! ### Helper criteria for RUP and RAT -/

/-- Convenience lemma to establish `UnitImplies F C` by assuming no conflict and deriving `False`
with every clause of `F` in `φ` and every negated literal of `C` in `φ.unitTrail`. -/
theorem unitImplies_of_contradiction {F : CNF V} {C : Clause V}
    (h : ∀ (φ : CNF V), (∀ D ∈ F, D ∈ φ) → (∀ l ∈ C, l.negate ∈ φ.unitTrail) →
      [] ∉ φ.unitPropagate → False) : UnitImplies F C := by
  by_contra hno
  refine h (F ++ C.map fun l ↦ [l.negate]) (fun D hD ↦ List.mem_append_left _ hD)
    (fun l hl ↦ mem_unitTrail_of_mem_singleton
      (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)) hno) hno

/-- Any tautological clause (containing a literal and its complement) is implied by unit
propagation. -/
theorem unitImplies_of_tautology {F : CNF V} {C : Clause V} {l : Literal V}
    (h₁ : l ∈ C) (h₂ : l.negate ∈ C) : UnitImplies F C := by
  refine unitImplies_of_contradiction fun φ _ htrail _ ↦ ?_
  have ht1 : l.negate ∈ φ.unitTrail := htrail l h₁
  have ht2 : l ∈ φ.unitTrail := by simpa using htrail l.negate h₂
  exact unitTrail_contradiction ht2 ht1

/-- Any clause whose pivot's complement does not occur in `F` satisfies `IsRAT` vacuously. -/
theorem isRAT_of_no_neg_occ {F : CNF V} {C : Clause V} {l : Literal V}
    (hl : l ∈ C) (hno : ∀ D ∈ F, l.negate ∉ D) : IsRAT F C l :=
  ⟨hl, fun D hD hneg ↦ absurd hneg (hno D hD)⟩

/-- Any RUP clause with `l ∈ C` is also RAT on `l`, provided every clause of `F` is duplicate-free
(so RUP is a subset of RAT for nonempty clauses; Section 4.1 of `arXiv:2207.11284`). -/
theorem isRAT_of_isRUP {F : CNF V} {C : Clause V} {l : Literal V}
    (hF : ∀ D ∈ F, D.Nodup) (hl : l ∈ C) (hrup : IsRUP F C) : IsRAT F C l := by
  refine ⟨hl, fun D hD hneg ↦ ?_⟩
  refine unitImplies_of_contradiction fun φ hFφ htrail hno ↦ ?_
  have hneg_trail : l.negate ∈ φ.unitTrail := by
    refine mem_unitTrail_of_clause_nodup (hFφ D hD) (hF D hD) (fun m hm hne ↦ ?_) hno
    exact htrail m (mem_resolvent.mpr (Or.inr ⟨hm, hne⟩))
  have hC_trail : ∀ m ∈ C, m.negate ∈ φ.unitTrail := by
    intro m hm
    by_cases hml : m = l
    · exact hml ▸ hneg_trail
    · exact htrail m (mem_resolvent.mpr (Or.inl ⟨hm, hml⟩))
  refine not_nil_mem_unitPropagate_of_subsumed hno (fun c hc ↦ ?_) hrup
  rcases List.mem_append.mp hc with hcF | hcC
  · exact Or.inr ⟨c, hFφ c hcF, hF c hcF, fun m hm ↦ Or.inl hm⟩
  · obtain ⟨m, hmC, rfl⟩ := List.mem_map.mp hcC
    exact Or.inl ⟨m.negate, List.mem_cons_self, hC_trail m hmC⟩

/-! ### Soundness of RUP, RAT, and DRAT -/

/-- **Soundness of unit-propagation implication (RUP)**: if `F ⊢₁ C`, then every assignment
satisfying `F` also satisfies `C`. -/
theorem eval_of_unitImplies {F : CNF V} {C : Clause V} {σ : V → Bool}
    (h : UnitImplies F C) (hF : F.eval σ = true) : C.eval σ = true := by
  have hunsat := CNF.not_satisfiable_of_nil_mem_unitPropagate h
  by_contra hC
  refine hunsat ⟨σ, ?_⟩
  rw [CNF.eval_append, Bool.and_eq_true]
  refine ⟨hF, (CNF.eval_map_eq_true_iff _ _ _).mpr fun l hl ↦ ?_⟩
  have hlfalse : σ l.1 ≠ l.2 := fun heq ↦
    hC ((Clause.eval_eq_true_iff σ C).mpr ⟨l, hl, heq⟩)
  rw [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_negate,
    Bool.not_eq_true', Bool.eq_false_iff]
  intro hlt
  exact hlfalse ((Literal.eval_eq_true_iff σ l).mp hlt)

/-- **Soundness of RAT addition** (Section 2.2 of `arXiv:2207.11284`, citing Heule et al. 2013):
if `C` has the RAT property on literal `l` with respect to `F`, then `F` and `F ∪ {C}` are
equisatisfiable. -/
theorem satisfiable_append_singleton_of_isRAT {F : CNF V} {C : Clause V} {l : Literal V}
    (hrat : IsRAT F C l) : (F ++ [C]).Satisfiable ↔ F.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact ⟨σ, hσ.1⟩
  · rintro ⟨σ, hσ⟩
    by_cases hC : C.eval σ = true
    · exact ⟨σ, by simp [hσ, hC]⟩
    · refine ⟨Function.update σ l.1 l.2, ?_⟩
      rw [CNF.eval_append, Bool.and_eq_true]
      refine ⟨(CNF.eval_eq_true_iff _ _).mpr fun D hD ↦ ?_, ?_⟩
      · have hl_false : σ l.1 ≠ l.2 := fun heq ↦
          hC ((Clause.eval_eq_true_iff σ C).mpr ⟨l, hrat.1, heq⟩)
        by_cases hneg : l.negate ∈ D
        · have hres := eval_of_unitImplies (hrat.2 D hD hneg) hσ
          obtain ⟨m, hm, hmσ⟩ := (Clause.eval_eq_true_iff σ _).mp hres
          rcases mem_resolvent.mp hm with ⟨hmC, -⟩ | ⟨hmD, hmne⟩
          · exact absurd ((Clause.eval_eq_true_iff σ C).mpr ⟨m, hmC, hmσ⟩) hC
          · have hmv : m.1 ≠ l.1 := by
              intro hfst
              apply hmne
              cases m with
              | mk mv mb =>
                cases l with
                | mk lv lb =>
                  dsimp only at hfst hmσ
                  subst hfst
                  cases lb <;> cases mb <;> simp_all [Std.Sat.Literal.negate]
            exact (Clause.eval_eq_true_iff _ _).mpr
              ⟨m, hmD, by rwa [Function.update_of_ne hmv]⟩
        · have hDσ := (CNF.eval_eq_true_iff σ F).mp hσ D hD
          obtain ⟨m, hmD, hmσ⟩ := (Clause.eval_eq_true_iff σ D).mp hDσ
          have hmv : m.1 ≠ l.1 := by
            intro hfst
            apply hneg
            cases m with
            | mk mv mb =>
              cases l with
              | mk lv lb =>
                dsimp only at hfst hmσ
                subst hfst
                cases lb <;> cases mb <;> simp_all [Std.Sat.Literal.negate]
          exact (Clause.eval_eq_true_iff _ _).mpr
            ⟨m, hmD, by rwa [Function.update_of_ne hmv]⟩
      · rw [CNF.eval_cons, CNF.eval_nil, Bool.and_true]
        exact (Clause.eval_eq_true_iff _ _).mpr ⟨l, hrat.1, Function.update_self l.1 l.2 σ⟩

/-- A single valid DRAT step preserves satisfiability (forward direction: if `F` is satisfiable,
then `s.apply F` is satisfiable). -/
theorem satisfiable_apply_of_valid {F : CNF V} {s : DRATStep V}
    (hv : s.Valid F) (hsat : F.Satisfiable) : (s.apply F).Satisfiable := by
  cases s with
  | add c =>
    rcases hv.2 with hrup | ⟨l, hrat⟩
    · obtain ⟨σ, hσ⟩ := hsat
      exact ⟨σ, by simp [DRATStep.apply, hσ, eval_of_unitImplies hrup hσ]⟩
    · exact (satisfiable_append_singleton_of_isRAT hrat).mpr hsat
  | del c =>
    obtain ⟨σ, hσ⟩ := hsat
    refine ⟨σ, (CNF.eval_eq_true_iff σ _).mpr fun d hd ↦ ?_⟩
    exact (CNF.eval_eq_true_iff σ F).mp hσ d (List.mem_of_mem_erase hd)

/-- A valid sequence of DRAT steps preserves satisfiability. -/
theorem satisfiable_foldl_of_validDRATSteps {F : CNF V} {steps : List (DRATStep V)}
    (hv : ValidDRATSteps F steps) (hsat : F.Satisfiable) :
    (steps.foldl DRATStep.apply F).Satisfiable := by
  induction steps generalizing F with
  | nil => exact hsat
  | cons s ss ih =>
    exact ih hv.2 (satisfiable_apply_of_valid hv.1 hsat)

/-- **Soundness of DRAT refutations**: any CNF formula admitting a valid DRAT refutation is
unsatisfiable. -/
theorem not_satisfiable_of_isDRATRefutation {F : CNF V} {steps : List (DRATStep V)}
    (href : IsDRATRefutation F steps) : ¬ F.Satisfiable := by
  intro hsat
  have hfinal := satisfiable_foldl_of_validDRATSteps href.1 hsat
  obtain ⟨init, rfl⟩ : ∃ init, steps = init ++ [.add []] := by
    rcases List.eq_nil_or_concat steps with rfl | ⟨init, last, rfl⟩
    · simp [IsDRATRefutation] at href
    · rw [List.concat_eq_append] at href ⊢
      have hlast : last = .add [] := by
        simpa [IsDRATRefutation, List.getLast?_append] using href.2
      exact ⟨init, by rw [hlast]⟩
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hfinal
  obtain ⟨σ, hσ⟩ := hfinal
  simp [DRATStep.apply] at hσ

end DRATDefs

/-! ### Worked Examples from Sections 2.1–2.2 (`main.tex:207-208`, `252-259`) -/

/-- Worked example from Section 2.1 (`main.tex:207-208`): unit propagation derives a conflict on
`F = (¬x ∨ y) ∧ (¬y) ∧ (x)`. -/
theorem unitProp_example_conflict :
    [] ∈ CNF.unitPropagate
      ([[(0, false), (1, true)], [(1, false)], [(0, true)]] : CNF ℕ) := by
  decide

/-- Worked example from Section 2.2 (`main.tex:252-259`): for
`F = (a ∨ ¬b) ∧ (¬a ∨ b) ∧ (b ∨ ¬c) ∧ (c)`, the unit clause `(a)` has the RAT property on `a`. -/
theorem rat_example_valid :
    let F : CNF ℕ := [[(0, true), (1, false)], [(0, false), (1, true)],
      [(1, true), (2, false)], [(2, true)]]
    IsRAT F [(0, true)] (0, true) := by
  refine ⟨List.mem_cons_self, fun D hD hneg ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · simp [Std.Sat.Literal.negate] at hneg
  · unfold UnitImplies resolvent
    decide
  · simp [Std.Sat.Literal.negate] at hneg
  · simp [Std.Sat.Literal.negate] at hneg

end Papers.arxiv_2207_11284
