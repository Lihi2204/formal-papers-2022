module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushovan Majhi, Carola Wenk, "Distance
   Measures for Geometric Graphs", arXiv:2209.12869, https://arxiv.org/abs/2209.12869. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# Strong NP-Hardness of 3-Dimensional Matching (3DM)

This module proves that unary-encoded 3-Dimensional Matching (`ThreeDM`) is `NP`-hard via a
polynomial-time many-one reduction from `Cslib.Complexity.PositiveOneInExactThreeSATThree`
(already proved `NP`-hard in `CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT`).
This serves as the intermediate problem for proving strong `NP`-hardness of `3-PARTITION`
(`Papers.arxiv_2209_12869.ThreePartition`), which in turn underpins Proposition 6 (`prop:hard-2D`)
of Sushovan Majhi and Carola Wenk, *Distance Measures for Geometric Graphs* (`arXiv:2209.12869`).

## Main definitions

- `ThreeDMInstance`: an instance `(q, triples)` of 3-Dimensional Matching over `{0, ..., q - 1}`.
- `encThreeDMUnary`: unary Turing-machine encoding of `ThreeDMInstance`.
- `ThreeDM`: the language of satisfiable 3-Dimensional Matching instances.
- `oneInThreeToThreeDM`: polynomial-time reduction from `PositiveOneInExactThreeSATThree` to
  `ThreeDM`.

## Main results

- `oneInThreeToThreeDM_mem_iff`: correctness of the reduction.
- `computableInPolyTime_oneInThreeToThreeDM`: polynomial-time computability of the reduction.
- `threeDM_unary_npHard`: `NPHard encThreeDMUnary ThreeDM`.
-/

public section

namespace Papers.arxiv_2209_12869

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of 3-Dimensional Matching: universe size `q` and list of triples in
`ℕ × ℕ × ℕ`. -/
@[ext]
structure ThreeDMInstance where
  /-- Size `q` of each of the three disjoint ground sets `W`, `X`, `Y` (indexed `0, ..., q - 1`). -/
  q : ℕ
  /-- Candidate triples `(w, x, y)`. -/
  triples : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Unary encoding of a triple `(w, x, y) : ℕ × ℕ × ℕ`. -/
@[expose] def encTripleUnary : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

/-- First coordinate projection on a unary-encoded triple is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_triple_fst :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ ↦ t.1) encTripleUnary encUnary :=
  ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)

/-- Second coordinate projection on a unary-encoded triple is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_triple_snd_fst :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ ↦ t.2.1) encTripleUnary encUnary :=
  (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary))

/-- Third coordinate projection on a unary-encoded triple is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_triple_snd_snd :
    ComputableInPolyTime (fun t : ℕ × ℕ × ℕ ↦ t.2.2) encTripleUnary encUnary :=
  (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary))

/-- Unary encoding of a `ThreeDMInstance` as `(q, triples)`. -/
def encThreeDMUnary : ThreeDMInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encUnary (encList encTripleUnary) (x.q, x.triples), fun x y h ↦ by
    have h' := (encPair encUnary (encList encTripleUnary)).injective h
    exact ThreeDMInstance.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

private theorem threeDM_toProd_polyTime :
    ComputableInPolyTime (fun x : ThreeDMInstance ↦ (x.q, x.triples))
      encThreeDMUnary (encPair encUnary (encList encTripleUnary)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Projection `q` of a unary-encoded `ThreeDMInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_threeDM_q :
    ComputableInPolyTime ThreeDMInstance.q encThreeDMUnary encUnary :=
  (ComputableInPolyTime.fst encUnary (encList encTripleUnary)).comp threeDM_toProd_polyTime

/-- Projection `triples` of a unary-encoded `ThreeDMInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_threeDM_triples :
    ComputableInPolyTime ThreeDMInstance.triples encThreeDMUnary (encList encTripleUnary) :=
  (ComputableInPolyTime.snd encUnary (encList encTripleUnary)).comp threeDM_toProd_polyTime

/-- Constructor `ThreeDMInstance.mk` in unary encoding is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_threeDM_mk {α : Type} {encIn : α ↪ List Bool}
    {q : α → ℕ} {triples : α → List (ℕ × ℕ × ℕ)}
    (hq : ComputableInPolyTime q encIn encUnary)
    (ht : ComputableInPolyTime triples encIn (encList encTripleUnary)) :
    ComputableInPolyTime (fun a ↦ ThreeDMInstance.mk (q a) (triples a)) encIn encThreeDMUnary :=
  (ComputableInPolyTime.of_eq
    (f := fun p : ℕ × List (ℕ × ℕ × ℕ) ↦ ThreeDMInstance.mk p.1 p.2) fun _ ↦ rfl).comp
    (hq.prod ht)

/-- The decision problem **3-Dimensional Matching** (`ThreeDM`): `q > 0`, all triples lie in
`{0, ..., q - 1}^3`, and there exists a selection `S` of `q` triple indices covering every element
of `{0, ..., q - 1}` in each of the three coordinates. -/
def ThreeDM : Set ThreeDMInstance :=
  { x | 0 < x.q ∧
        (∀ t ∈ x.triples, t.1 < x.q ∧ t.2.1 < x.q ∧ t.2.2 < x.q) ∧
        ∃ S : Finset (Fin x.triples.length),
          S.card = x.q ∧
          S.image (fun i ↦ (x.triples[i]).1) = Finset.range x.q ∧
          S.image (fun i ↦ (x.triples[i]).2.1) = Finset.range x.q ∧
          S.image (fun i ↦ (x.triples[i]).2.2) = Finset.range x.q }

/-- Characterization of membership in `ThreeDM`. -/
theorem mem_ThreeDM_iff {x : ThreeDMInstance} :
    x ∈ ThreeDM ↔
      0 < x.q ∧
      (∀ t ∈ x.triples, t.1 < x.q ∧ t.2.1 < x.q ∧ t.2.2 < x.q) ∧
      ∃ S : Finset (Fin x.triples.length),
        S.card = x.q ∧
        S.image (fun i ↦ (x.triples[i]).1) = Finset.range x.q ∧
        S.image (fun i ↦ (x.triples[i]).2.1) = Finset.range x.q ∧
        S.image (fun i ↦ (x.triples[i]).2.2) = Finset.range x.q := by rfl

/-! ### Reduction from `PositiveOneInExactThreeSATThree` to `ThreeDM` -/

/-- The list of clause indices `j < φ.length` in which the `i`-th distinct variable of `φ`
occurs. -/
def varOccClauses (φ : CNF ℕ) (i : ℕ) : List ℕ :=
  let v := φ.distinctVars.getD i 0
  (List.range φ.length).filter fun j ↦ (φ.getD j []).any fun l ↦ l.1 == v

/-- Unused occurrence slots `(i, r)` (`i < n`, `r ∈ {0, 1, 2}`) where variable `i` has fewer than
`r + 1` occurrences in `φ`. -/
def unusedOccPairs (φ : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range φ.distinctVars.length).flatMap fun i ↦
    let d := (varOccClauses φ i).length
    ((List.range 3).filter fun r ↦ decide (d ≤ r)).map fun r ↦ (i, r)

/-- Variable-gadget triples for variable `i` (`r ∈ {0, 1, 2}`): forms a 3-cycle forcing either all
three `wT` or all three `wF` elements of variable `i` to be consumed internally. -/
def varGadgetTriples (i : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 3).flatMap fun r ↦
    let rNext := if r == 2 then 0 else r + 1
    [ (2 * (3 * i + r), 3 * i + r, 3 * i + r),
      (2 * (3 * i + r) + 1, 3 * i + r, 3 * i + rNext) ]

/-- Clause-gadget triples generated by variable `i`'s occurrences in `φ`. -/
def clauseGadgetTriples (φ : CNF ℕ) (i : ℕ) : List (ℕ × ℕ × ℕ) :=
  let n := φ.distinctVars.length
  (varOccClauses φ i).zipIdx.flatMap fun p ↦
    let j := p.1
    let r := p.2
    [ (2 * (3 * i + r),     3 * n + 3 * j,     3 * n + 3 * j),
      (2 * (3 * i + r) + 1, 3 * n + 3 * j + 1, 3 * n + 3 * j + 1),
      (2 * (3 * i + r) + 1, 3 * n + 3 * j + 2, 3 * n + 3 * j + 2) ]

/-- Padding triples matching each unused occurrence `(i, r)` to a dedicated pad slot
`3n + 3m + p`. -/
def padGadgetTriples (φ : CNF ℕ) : List (ℕ × ℕ × ℕ) :=
  let base := 3 * φ.distinctVars.length + 3 * φ.length
  (unusedOccPairs φ).zipIdx.flatMap fun entry ↦
    let i := entry.1.1
    let r := entry.1.2
    let slot := base + entry.2
    [ (2 * (3 * i + r),     slot, slot),
      (2 * (3 * i + r) + 1, slot, slot) ]

/-- Full triple list for a non-empty syntactically valid `PositiveOneInExactThreeSATThree`
formula `φ`. -/
def formulaTriples (φ : CNF ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range φ.distinctVars.length).flatMap varGadgetTriples) ++
  ((List.range φ.distinctVars.length).flatMap (clauseGadgetTriples φ)) ++
  padGadgetTriples φ

/-- Polynomial-time reduction from `PositiveOneInExactThreeSATThree` to `ThreeDM`. -/
def oneInThreeToThreeDM (φ : CNF ℕ) : ThreeDMInstance :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    if φ.isEmpty then ⟨1, [(0, 0, 0)]⟩
    else ⟨6 * φ.distinctVars.length, formulaTriples φ⟩
  else
    ⟨1, []⟩

/-! ### Combinatorial lemmas for the reduction -/

private theorem varOccClauses_nodup (φ : CNF ℕ) (i : ℕ) : (varOccClauses φ i).Nodup :=
  List.nodup_range.filter _

private theorem mem_varOccClauses_iff {φ : CNF ℕ} {i j : ℕ} :
    j ∈ varOccClauses φ i ↔
      j < φ.length ∧ ∃ l ∈ φ.getD j [], l.1 = φ.distinctVars.getD i 0 := by
  simp [varOccClauses]

private theorem count_var_in_clause_eq {c : Clause ℕ} (hnd : (c.map Prod.fst).Nodup) (v : ℕ) :
    (c.map Prod.fst).count v = if c.any (fun l ↦ l.1 == v) then 1 else 0 := by
  by_cases h : ∃ l ∈ c, l.1 = v
  · have hmem : v ∈ c.map Prod.fst := List.mem_map.mpr h
    have hany : c.any (fun l ↦ l.1 == v) = true := by simpa using h
    simp only [hany, ↓reduceIte]
    exact List.count_eq_one_of_mem hnd hmem
  · have hnot : v ∉ c.map Prod.fst := by simpa using h
    have hany : c.any (fun l ↦ l.1 == v) = false := by
      rw [Bool.eq_false_iff]; simpa using h
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    exact List.count_eq_zero.mpr hnot

private theorem varOccClauses_length_eq_count {φ : CNF ℕ}
    (hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup) {i : ℕ} :
    (varOccClauses φ i).length = φ.vars.count (φ.distinctVars.getD i 0) := by
  let v := φ.distinctVars.getD i 0
  have h1 : ∀ (ψ : CNF ℕ) (w : ℕ),
      ψ.vars.count w = (ψ.map fun c ↦ (c.map Prod.fst).count w).sum := by
    intro ψ w
    unfold CNF.vars
    induction ψ with
    | nil => simp
    | cons c rest ih =>
      simp only [List.flatten_cons, List.map_append, List.count_append, List.map_cons,
        List.sum_cons, ih]
  rw [h1 φ v]
  have h2 : (varOccClauses φ i).length =
      ((List.range φ.length).map fun j ↦
        if (φ.getD j []).any (fun l ↦ l.1 == v) then 1 else 0).sum := by
    unfold varOccClauses
    change ((List.range φ.length).filter fun j ↦ (φ.getD j []).any fun l ↦ l.1 == v).length = _
    generalize List.range φ.length = rs
    induction rs with
    | nil => simp
    | cons j rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split_ifs <;> simp only [List.length_cons, ih] <;> omega
  rw [h2]
  have hmap : (List.range φ.length).map (fun j ↦
      if (φ.getD j []).any (fun l ↦ l.1 == v) then 1 else 0) =
      φ.map (fun c ↦ (c.map Prod.fst).count v) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      rw [List.length_map] at hj2
      simp only [List.getElem_map, List.getElem_range]
      have hget : φ.getD j [] = φ[j] := by simp [List.getD_eq_getElem?_getD, hj2]
      rw [hget, count_var_in_clause_eq (hnd φ[j] (List.getElem_mem hj2)) v]
  rw [hmap]

private theorem sum_varOccClauses_length {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) :
    ((List.range φ.distinctVars.length).map fun i ↦ (varOccClauses φ i).length).sum =
      3 * φ.length := by
  rcases PositiveOneInExactThreeSATThree.syntaxCheck_iff φ |>.mp hsyn with ⟨hc, _, _⟩
  have hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup := fun c h ↦ (hc c h).2
  have hsum_eq :
      ((List.range φ.distinctVars.length).map fun i ↦ (varOccClauses φ i).length).sum =
      (φ.distinctVars.map fun v ↦ φ.vars.count v).sum := by
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.length_map] at hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [varOccClauses_length_eq_count hnd]
      simp [List.getD_eq_getElem?_getD, hi2]
  rw [hsum_eq]
  have htot : (φ.distinctVars.map fun v ↦ φ.vars.count v).sum = φ.vars.length := by
    have hnd_dv : φ.distinctVars.Nodup := CNF.nodup_distinctVars φ
    have hsub : ∀ v ∈ φ.vars, v ∈ φ.distinctVars := fun v hv ↦ CNF.mem_distinctVars.mpr hv
    have hfin : (φ.distinctVars.map fun v ↦ φ.vars.count v).sum =
        ∑ v ∈ φ.distinctVars.toFinset, φ.vars.count v := by
      rw [List.sum_toFinset _ hnd_dv]
    rw [hfin]
    have hlen : φ.vars.length = ∑ v ∈ φ.distinctVars.toFinset, φ.vars.count v := by
      have hcard : ∀ l : List ℕ, (∀ v ∈ l, v ∈ φ.distinctVars.toFinset) →
          l.length = ∑ v ∈ φ.distinctVars.toFinset, l.count v := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a rest ih =>
          intro hmem
          have ha : a ∈ φ.distinctVars.toFinset := hmem a (List.mem_cons_self ..)
          have hrest : ∀ v ∈ rest, v ∈ φ.distinctVars.toFinset :=
            fun v hv ↦ hmem v (List.mem_cons_of_mem a hv)
          rw [List.length_cons, ih hrest]
          have hstep : ∑ v ∈ φ.distinctVars.toFinset, (a :: rest).count v =
              (∑ v ∈ φ.distinctVars.toFinset, rest.count v) +
              ∑ v ∈ φ.distinctVars.toFinset, (if a = v then 1 else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hav : a = v
            · subst hav; simp [List.count_cons_self]
            · simp [hav]
          rw [hstep, Finset.sum_ite_eq]
          simp [ha]
      exact hcard φ.vars fun v hv ↦ List.mem_toFinset.mpr (hsub v hv)
    exact hlen.symm
  rw [htot, CNF.length_vars]
  have hsum3 : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length = 3) → (ψ.map List.length).sum = 3 * ψ.length := by
    intro ψ
    induction ψ with
    | nil => intro _; simp
    | cons c rest ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hc1 : c.length = 3 := h c (List.mem_cons_self ..)
      have hrest := ih (fun c' hc' ↦ h c' (List.mem_cons_of_mem c hc'))
      omega
  exact hsum3 φ fun c h ↦ (hc c h).1

private theorem unusedOccPairs_length {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) :
    (unusedOccPairs φ).length = 3 * φ.distinctVars.length - 3 * φ.length ∧
    3 * φ.length ≤ 3 * φ.distinctVars.length := by
  rcases PositiveOneInExactThreeSATThree.syntaxCheck_iff φ |>.mp hsyn with ⟨hc, _, hcnt⟩
  have hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup := fun c h ↦ (hc c h).2
  have hle3 : ∀ i, (varOccClauses φ i).length ≤ 3 := fun i ↦ by
    rw [varOccClauses_length_eq_count hnd]
    exact hcnt _
  have hlen_each : ∀ i,
      (((List.range 3).filter fun r ↦ decide ((varOccClauses φ i).length ≤ r)).map
        fun r ↦ (i, r)).length = 3 - (varOccClauses φ i).length := by
    intro i
    have hi := hle3 i
    rw [List.length_map]
    change ((([0, 1, 2] : List ℕ).filter fun r ↦ decide ((varOccClauses φ i).length ≤ r)).length) =
      3 - (varOccClauses φ i).length
    interval_cases (varOccClauses φ i).length <;> decide
  have htot : (unusedOccPairs φ).length +
      ((List.range φ.distinctVars.length).map fun i ↦ (varOccClauses φ i).length).sum =
      3 * φ.distinctVars.length := by
    unfold unusedOccPairs
    rw [List.length_flatMap]
    have hmap : ((List.range φ.distinctVars.length).map fun i ↦
        (((List.range 3).filter fun r ↦ decide ((varOccClauses φ i).length ≤ r)).map
          fun r ↦ (i, r)).length) =
        (List.range φ.distinctVars.length).map fun i ↦ 3 - (varOccClauses φ i).length :=
      List.map_congr_left fun i _ ↦ hlen_each i
    rw [hmap]
    have hadd : ∀ l : List ℕ, (∀ i ∈ l, (varOccClauses φ i).length ≤ 3) →
        (l.map fun i ↦ 3 - (varOccClauses φ i).length).sum +
        (l.map fun i ↦ (varOccClauses φ i).length).sum = 3 * l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro h
        have ha := h a (List.mem_cons_self ..)
        have hrest := ih fun i hi ↦ h i (List.mem_cons_of_mem a hi)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    simpa [List.length_range] using hadd (List.range φ.distinctVars.length) fun i _ ↦ hle3 i
  rw [sum_varOccClauses_length hsyn] at htot
  omega

private theorem unusedOccPairs_nodup (φ : CNF ℕ) : (unusedOccPairs φ).Nodup := by
  unfold unusedOccPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun r₁ r₂ h ↦ (Prod.mk.inj h).2
  · exact List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne p hp₁ hp₂ ↦ by
      rcases List.mem_map.mp hp₁ with ⟨r₁, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨r₂, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm

private theorem mem_unusedOccPairs_iff {φ : CNF ℕ} {i r : ℕ} :
    (i, r) ∈ unusedOccPairs φ ↔
      i < φ.distinctVars.length ∧ r < 3 ∧ (varOccClauses φ i).length ≤ r := by
  simp only [unusedOccPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', r', ⟨hr', hd⟩, rfl, rfl⟩
    exact ⟨hi', hr', hd⟩
  · rintro ⟨hi, hr, hd⟩
    exact ⟨i, hi, r, ⟨hr, hd⟩, rfl, rfl⟩

private theorem mem_formulaTriples_iff {φ : CNF ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ formulaTriples φ ↔
      (∃ i < φ.distinctVars.length, ∃ r < 3,
        t = (2 * (3 * i + r), 3 * i + r, 3 * i + r) ∨
        t = (2 * (3 * i + r) + 1, 3 * i + r, 3 * i + (if r == 2 then 0 else r + 1))) ∨
      (∃ i < φ.distinctVars.length, ∃ (r : ℕ) (j : ℕ),
        (j, r) ∈ (varOccClauses φ i).zipIdx ∧
        (t = (2 * (3 * i + r), 3 * φ.distinctVars.length + 3 * j,
                3 * φ.distinctVars.length + 3 * j) ∨
         t = (2 * (3 * i + r) + 1, 3 * φ.distinctVars.length + 3 * j + 1,
                3 * φ.distinctVars.length + 3 * j + 1) ∨
         t = (2 * (3 * i + r) + 1, 3 * φ.distinctVars.length + 3 * j + 2,
                3 * φ.distinctVars.length + 3 * j + 2))) ∨
      (∃ (i r p : ℕ),
        ((i, r), p) ∈ (unusedOccPairs φ).zipIdx ∧
        let slot := 3 * φ.distinctVars.length + 3 * φ.length + p
        (t = (2 * (3 * i + r), slot, slot) ∨
         t = (2 * (3 * i + r) + 1, slot, slot))) := by
  simp only [formulaTriples, List.mem_append, List.mem_flatMap, List.mem_range, varGadgetTriples,
    clauseGadgetTriples, padGadgetTriples, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨i, hi, r, hr, h⟩ | ⟨i, hi, ⟨j, r⟩, hjr, h⟩) | ⟨⟨⟨i, r⟩, p⟩, hp, h⟩)
    · exact Or.inl ⟨i, hi, r, hr, h⟩
    · exact Or.inr (Or.inl ⟨i, hi, r, j, hjr, h⟩)
    · exact Or.inr (Or.inr ⟨i, r, p, hp, h⟩)
  · rintro (⟨i, hi, r, hr, h⟩ | ⟨i, hi, r, j, hjr, h⟩ | ⟨i, r, p, hp, h⟩)
    · exact Or.inl (Or.inl ⟨i, hi, r, hr, h⟩)
    · exact Or.inl (Or.inr ⟨i, hi, (j, r), hjr, h⟩)
    · exact Or.inr ⟨((i, r), p), hp, h⟩

private theorem formulaTriples_bounds {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ formulaTriples φ) :
    t.1 < 6 * φ.distinctVars.length ∧
    t.2.1 < 6 * φ.distinctVars.length ∧
    t.2.2 < 6 * φ.distinctVars.length := by
  rcases PositiveOneInExactThreeSATThree.syntaxCheck_iff φ |>.mp hsyn with ⟨hc, _, hcnt⟩
  have hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup := fun c h ↦ (hc c h).2
  have hunused := unusedOccPairs_length hsyn
  rcases mem_formulaTriples_iff.mp ht with
    ⟨i, hi, r, hr, rfl | rfl⟩ | ⟨i, hi, r, j, hjr, rfl | rfl | rfl⟩ | ⟨i, r, p, hp, rfl | rfl⟩
  · dsimp only; omega
  · dsimp only; split_ifs <;> omega
  · have hmem := List.mem_zipIdx hjr
    have hr_lt : r < (varOccClauses φ i).length := by omega
    have hr3 : r < 3 :=
      lt_of_lt_of_le hr_lt (by rw [varOccClauses_length_eq_count hnd]; exact hcnt _)
    have hj_mem : j ∈ varOccClauses φ i := by simp [hmem.2]
    have hj_lt : j < φ.length := (mem_varOccClauses_iff.mp hj_mem).1
    dsimp only; omega
  · have hmem := List.mem_zipIdx hjr
    have hr_lt : r < (varOccClauses φ i).length := by omega
    have hr3 : r < 3 :=
      lt_of_lt_of_le hr_lt (by rw [varOccClauses_length_eq_count hnd]; exact hcnt _)
    have hj_mem : j ∈ varOccClauses φ i := by simp [hmem.2]
    have hj_lt : j < φ.length := (mem_varOccClauses_iff.mp hj_mem).1
    dsimp only; omega
  · have hmem := List.mem_zipIdx hjr
    have hr_lt : r < (varOccClauses φ i).length := by omega
    have hr3 : r < 3 :=
      lt_of_lt_of_le hr_lt (by rw [varOccClauses_length_eq_count hnd]; exact hcnt _)
    have hj_mem : j ∈ varOccClauses φ i := by simp [hmem.2]
    have hj_lt : j < φ.length := (mem_varOccClauses_iff.mp hj_mem).1
    dsimp only; omega
  · have hmem := List.mem_zipIdx hp
    have hp_lt : p < (unusedOccPairs φ).length := by omega
    have hir : (i, r) ∈ unusedOccPairs φ := by simp [hmem.2]
    rcases mem_unusedOccPairs_iff.mp hir with ⟨hi, hr, _⟩
    dsimp only; omega
  · have hmem := List.mem_zipIdx hp
    have hp_lt : p < (unusedOccPairs φ).length := by omega
    have hir : (i, r) ∈ unusedOccPairs φ := by simp [hmem.2]
    rcases mem_unusedOccPairs_iff.mp hir with ⟨hi, hr, _⟩
    dsimp only; omega

/-- Helper: if a finset `S` of size `q` has image `Finset.range q` under `f`, then `f` is
injective on `S`. -/
private theorem injOn_of_image_eq_range {α : Type*} {S : Finset α}
    {f : α → ℕ} {q : ℕ} (hcard : S.card = q) (him : S.image f = Finset.range q) :
    Set.InjOn f S :=
  Finset.injOn_of_card_image_eq (by rw [him, Finset.card_range, hcard])

/-- Helper: given a `Finset` `M ⊆ T.toFinset` with `M.card = q` and each projection onto
`Finset.range q`, there exists a corresponding `S : Finset (Fin T.length)`. -/
private theorem exists_finIdx_of_finset_triples {T : List (ℕ × ℕ × ℕ)} {q : ℕ}
    (M : Finset (ℕ × ℕ × ℕ)) (hsub : ∀ t ∈ M, t ∈ T)
    (hcard : M.card = q)
    (h0 : M.image Prod.fst = Finset.range q)
    (h1 : M.image (fun t ↦ t.2.1) = Finset.range q)
    (h2 : M.image (fun t ↦ t.2.2) = Finset.range q) :
    ∃ S : Finset (Fin T.length),
      S.card = q ∧
      S.image (fun i ↦ (T[i]).1) = Finset.range q ∧
      S.image (fun i ↦ (T[i]).2.1) = Finset.range q ∧
      S.image (fun i ↦ (T[i]).2.2) = Finset.range q := by
  classical
  by_cases hq0 : q = 0
  · subst hq0
    exact ⟨∅, rfl, by simp, by simp, by simp⟩
  have hTpos : 0 < T.length := by
    have hne : M.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨t0, ht0⟩
    rcases List.mem_iff_getElem.mp (hsub t0 ht0) with ⟨k, hk, _⟩
    omega
  have hchoose : ∀ t : M, ∃ i : Fin T.length, T[i] = t.1 := fun ⟨t, ht⟩ ↦ by
    rcases List.mem_iff_getElem.mp (hsub t ht) with ⟨k, hk, hEq⟩
    exact ⟨⟨k, hk⟩, hEq⟩
  let g' : (ℕ × ℕ × ℕ) → Fin T.length := fun t ↦
    if ht : t ∈ M then (hchoose ⟨t, ht⟩).choose else ⟨0, hTpos⟩
  have hg'_spec : ∀ t ∈ M, T[g' t] = t := fun t ht ↦ by
    simp only [g', ht, ↓reduceDIte]
    exact (hchoose ⟨t, ht⟩).choose_spec
  have hg'_inj : Set.InjOn g' M := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have := congrArg (fun i : Fin T.length ↦ T[i]) heq
    rwa [hg'_spec t₁ ht₁, hg'_spec t₂ ht₂] at this
  refine ⟨M.image g', ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hg'_inj, hcard]
  · rw [Finset.image_image, ← h0]
    exact Finset.image_congr fun t ht ↦ congrArg Prod.fst (hg'_spec t ht)
  · rw [Finset.image_image, ← h1]
    exact Finset.image_congr fun t ht ↦ congrArg (fun p ↦ p.2.1) (hg'_spec t ht)
  · rw [Finset.image_image, ← h2]
    exact Finset.image_congr fun t ht ↦ congrArg (fun p ↦ p.2.2) (hg'_spec t ht)

private theorem countP_three_of_distinct {α : Type*} {p : α → Bool} {a b e x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ [a, b, e]) (hy : y ∈ [a, b, e]) (hz : z ∈ [a, b, e])
    (hpx : p x = true) (hpy : p y = false) (hpz : p z = false) :
    [a, b, e].countP p = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  all_goals first | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz |
    simp [hpx, hpy, hpz]

private theorem list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (d : α) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem list_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) : l.idxOf l[i] = i := by
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)

/-- Soundness direction of `oneInThreeToThreeDM_mem_iff` for nonempty valid formulas. -/
private theorem oneInThreeToThreeDM_mp (φ : CNF ℕ)
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (h3dm : ThreeDMInstance.mk (6 * φ.distinctVars.length) (formulaTriples φ) ∈ ThreeDM) :
    ∃ σ : ℕ → Bool, φ.evalOne σ = true := by
  classical
  rcases PositiveOneInExactThreeSATThree.syntaxCheck_iff φ |>.mp hsyn with ⟨hc, hpos, hcnt⟩
  have hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup := fun c h ↦ (hc c h).2
  have hpos' := (OneSAT.positiveCheck_iff φ).mp hpos
  set n := φ.distinctVars.length with hn_def
  set m := φ.length with hm_def
  rw [mem_ThreeDM_iff] at h3dm
  rcases h3dm with ⟨_, _, S, hScard, hS0, hS1, hS2⟩
  let M : Finset (ℕ × ℕ × ℕ) := S.image (fun idx ↦ (formulaTriples φ)[idx])
  have hM_sub : ∀ t ∈ M, t ∈ formulaTriples φ := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨idx, _, rfl⟩
    exact List.getElem_mem idx.2
  have hS_inj0 := injOn_of_image_eq_range hScard hS0
  have hS_inj1 := injOn_of_image_eq_range hScard hS1
  have hS_inj2 := injOn_of_image_eq_range hScard hS2
  have hM_eq : ∀ {t₁ t₂ : ℕ × ℕ × ℕ}, t₁ ∈ M → t₂ ∈ M →
      (t₁.1 = t₂.1 ∨ t₁.2.1 = t₂.2.1 ∨ t₁.2.2 = t₂.2.2) → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ hdisj
    rcases Finset.mem_image.mp ht₁ with ⟨idx₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨idx₂, hi₂, rfl⟩
    have hidx : idx₁ = idx₂ := by
      rcases hdisj with h | h | h
      · exact hS_inj0 hi₁ hi₂ h
      · exact hS_inj1 hi₁ hi₂ h
      · exact hS_inj2 hi₁ hi₂ h
    rw [hidx]
  have hcov1 : ∀ x < 6 * n, ∃ t ∈ M, t.2.1 = x := fun x hx ↦ by
    have : x ∈ S.image (fun idx ↦ ((formulaTriples φ)[idx]).2.1) := by
      rw [hS1]; exact Finset.mem_range.mpr hx
    rcases Finset.mem_image.mp this with ⟨idx, hi, hEq⟩
    exact ⟨(formulaTriples φ)[idx], Finset.mem_image_of_mem _ hi, hEq⟩
  -- Classify triples in `M` whose X-coordinate is an inner variable slot `3*i + r`.
  have hinner : ∀ i < n, ∀ r < 3,
      (2 * (3 * i + r), 3 * i + r, 3 * i + r) ∈ M ∨
      (2 * (3 * i + r) + 1, 3 * i + r, 3 * i + (if r == 2 then 0 else r + 1)) ∈ M := by
    intro i hi r hr
    obtain ⟨t, htM, htx⟩ := hcov1 (3 * i + r) (by omega)
    rcases mem_formulaTriples_iff.mp (hM_sub t htM) with
      ⟨i', hi', r', hr', rfl | rfl⟩ | ⟨i', _, r', j', _, rfl | rfl | rfl⟩ |
      ⟨i', r', p', _, rfl | rfl⟩
    · dsimp only at htx
      have hi_eq : i' = i := by omega
      have hr_eq : r' = r := by omega
      subst hi_eq; subst hr_eq; exact Or.inl htM
    · dsimp only at htx
      have hi_eq : i' = i := by omega
      have hr_eq : r' = r := by omega
      subst hi_eq; subst hr_eq; exact Or.inr htM
    · dsimp only at htx; omega
    · dsimp only at htx; omega
    · dsimp only at htx; omega
    · dsimp only at htx; omega
    · dsimp only at htx; omega
  -- Variable consistency: for each `i < n`, either all 3 `varTrue` or all 3 `varFalse`.
  have hvar_cons : ∀ i < n,
      (∀ r < 3, (2 * (3 * i + r), 3 * i + r, 3 * i + r) ∈ M) ∨
      (∀ r < 3, (2 * (3 * i + r) + 1, 3 * i + r,
        3 * i + (if r == 2 then 0 else r + 1)) ∈ M) := by
    intro i hi
    rcases hinner i hi 0 (by omega) with h0T | h0F
    · left
      have h2T : (2 * (3 * i + 2), 3 * i + 2, 3 * i + 2) ∈ M := by
        rcases hinner i hi 2 (by omega) with h2 | h2
        · exact h2
        · exfalso
          have heq := hM_eq h0T h2 (Or.inr (Or.inr (by simp)))
          have := (Prod.mk.inj heq).1; omega
      have h1T : (2 * (3 * i + 1), 3 * i + 1, 3 * i + 1) ∈ M := by
        rcases hinner i hi 1 (by omega) with h1 | h1
        · exact h1
        · exfalso
          have heq := hM_eq h2T h1 (Or.inr (Or.inr (by simp)))
          have := (Prod.mk.inj heq).1; omega
      intro r hr
      interval_cases r
      · exact h0T
      · exact h1T
      · exact h2T
    · right
      have h1F : (2 * (3 * i + 1) + 1, 3 * i + 1, 3 * i + 2) ∈ M := by
        rcases hinner i hi 1 (by omega) with h1 | h1
        · exfalso
          have heq := hM_eq h0F h1 (Or.inr (Or.inr (by simp)))
          have := (Prod.mk.inj heq).1; omega
        · simpa using h1
      have h2F : (2 * (3 * i + 2) + 1, 3 * i + 2, 3 * i + 0) ∈ M := by
        rcases hinner i hi 2 (by omega) with h2 | h2
        · exfalso
          have heq := hM_eq h1F h2 (Or.inr (Or.inr (by simp)))
          have := (Prod.mk.inj heq).1; omega
        · simpa using h2
      intro r hr
      interval_cases r
      · exact h0F
      · simpa using h1F
      · simpa using h2F
  let σ : ℕ → Bool := fun v ↦
    let i := φ.distinctVars.idxOf v
    decide (i < n ∧ (2 * (3 * i) + 1, 3 * i, 3 * i + 1) ∈ M)
  refine ⟨σ, ?_⟩
  rw [CNF.evalOne_eq_true_iff]
  intro c hc_mem
  rcases List.mem_iff_getElem.mp hc_mem with ⟨j, hj, rfl⟩
  rw [Clause.evalOne_eq_true_iff]
  have hslot_ext : ∀ (off : ℕ), off < 3 →
      ∃ i < n, ∃ r, (j, r) ∈ (varOccClauses φ i).zipIdx ∧
        (if off = 0 then (2 * (3 * i + r), 3 * n + 3 * j, 3 * n + 3 * j)
         else (2 * (3 * i + r) + 1, 3 * n + 3 * j + off, 3 * n + 3 * j + off)) ∈ M := by
    intro off hoff
    have h3m_le : 3 * m ≤ 3 * n := (unusedOccPairs_length hsyn).2
    obtain ⟨t, htM, htx⟩ := hcov1 (3 * n + 3 * j + off) (by omega)
    rcases mem_formulaTriples_iff.mp (hM_sub t htM) with
      ⟨i', hi', r', hr', rfl | rfl⟩ | ⟨i', hi', r', j', hjr', h | h | h⟩ |
      ⟨i', r', p', hp', rfl | rfl⟩
    · dsimp only at htx; omega
    · dsimp only at htx; omega
    · subst h; dsimp only at htx
      have hj_eq : j' = j := by omega
      have hoff0 : off = 0 := by omega
      subst hj_eq; subst hoff0
      exact ⟨i', hi', r', hjr', by simpa using htM⟩
    · subst h; dsimp only at htx
      have hj_eq : j' = j := by omega
      have hoff1 : off = 1 := by omega
      subst hj_eq; subst hoff1
      exact ⟨i', hi', r', hjr', by simpa using htM⟩
    · subst h; dsimp only at htx
      have hj_eq : j' = j := by omega
      have hoff2 : off = 2 := by omega
      subst hj_eq; subst hoff2
      exact ⟨i', hi', r', hjr', by simpa using htM⟩
    · dsimp only at htx; omega
    · dsimp only at htx; omega
  obtain ⟨i0, hi0, r0, hjr0, ht0⟩ := hslot_ext 0 (by omega)
  obtain ⟨i1, hi1, r1, hjr1, ht1⟩ := hslot_ext 1 (by omega)
  obtain ⟨i2, hi2, r2, hjr2, ht2⟩ := hslot_ext 2 (by omega)
  simp only [↓reduceIte, OfNat.ofNat_ne_zero] at ht0 ht1 ht2
  have hocc_info : ∀ i < n, ∀ r, (j, r) ∈ (varOccClauses φ i).zipIdx →
      r < 3 ∧ (φ.distinctVars.getD i 0, true) ∈ φ[j] := by
    intro i hi r hjr
    have hm := List.mem_zipIdx hjr
    have hr_lt : r < (varOccClauses φ i).length := by omega
    have hr3 : r < 3 :=
      lt_of_lt_of_le hr_lt (by rw [varOccClauses_length_eq_count hnd]; exact hcnt _)
    have hj_mem : j ∈ varOccClauses φ i := by simp [hm.2]
    rcases (mem_varOccClauses_iff.mp hj_mem).2 with ⟨l, hl, hlv⟩
    rw [list_getD_eq_getElem φ hj []] at hl
    have hl2 : l.2 = true := hpos' φ[j] hc_mem l hl
    have hl_eq : l = (φ.distinctVars.getD i 0, true) := Prod.ext hlv hl2
    exact ⟨hr3, hl_eq ▸ hl⟩
  have ho0 := hocc_info i0 hi0 r0 hjr0
  have ho1 := hocc_info i1 hi1 r1 hjr1
  have ho2 := hocc_info i2 hi2 r2 hjr2
  have hidx_getD : ∀ i < n, φ.distinctVars.idxOf (φ.distinctVars.getD i 0) = i := fun i hi ↦ by
    have hi' : i < φ.distinctVars.length := hi
    rw [list_getD_eq_getElem φ.distinctVars hi' 0,
      list_idxOf_getElem (CNF.nodup_distinctVars φ) hi']
  have hσ0 : σ (φ.distinctVars.getD i0 0) = true := by
    simp only [σ, hidx_getD i0 hi0, decide_eq_true_eq]
    refine ⟨hi0, ?_⟩
    rcases hvar_cons i0 hi0 with hallT | hallF
    · exfalso
      have hvt := hallT r0 ho0.1
      have heq := hM_eq hvt ht0 (Or.inl rfl)
      have := (Prod.mk.inj (Prod.mk.inj heq).2).1
      omega
    · simpa using hallF 0 (by omega)
  have hσ_false : ∀ i < n, ∀ r < 3, ∀ slot, 3 * n ≤ slot →
      (2 * (3 * i + r) + 1, slot, slot) ∈ M → σ (φ.distinctVars.getD i 0) = false := by
    intro i hi r hr slot hslot htM
    simp only [σ, hidx_getD i hi, decide_eq_false_iff_not, not_and]
    intro _ h0F
    rcases hvar_cons i hi with hallT | hallF
    · have h0T := hallT 0 (by omega)
      have heq := hM_eq h0T h0F (Or.inr (Or.inl rfl))
      have := (Prod.mk.inj heq).1; omega
    · have hvf := hallF r hr
      have heq := hM_eq hvf htM (Or.inl rfl)
      have := (Prod.mk.inj (Prod.mk.inj heq).2).1
      omega
  have hσ1 : σ (φ.distinctVars.getD i1 0) = false :=
    hσ_false i1 hi1 r1 ho1.1 (3 * n + 3 * j + 1) (by omega) ht1
  have hσ2 : σ (φ.distinctVars.getD i2 0) = false :=
    hσ_false i2 hi2 r2 ho2.1 (3 * n + 3 * j + 2) (by omega) ht2
  have h12_ne : i1 ≠ i2 := by
    intro hEq; subst hEq
    have hr_eq : r1 = r2 := by
      have h1 := (List.mem_zipIdx hjr1).2
      have h2 := (List.mem_zipIdx hjr2).2
      have hr1_lt : r1 < (varOccClauses φ i1).length := by omega
      have hr2_lt : r2 < (varOccClauses φ i1).length := by omega
      have he : (varOccClauses φ i1)[r1]'hr1_lt = (varOccClauses φ i1)[r2]'hr2_lt :=
        h1.2.symm.trans h2.2
      exact (List.Nodup.getElem_inj_iff (varOccClauses_nodup φ i1)).mp he
    subst hr_eq
    have heq := hM_eq ht1 ht2 (Or.inl rfl)
    have := (Prod.mk.inj (Prod.mk.inj heq).2).1
    omega
  have h01_ne : i0 ≠ i1 := fun h ↦ by rw [h, hσ1] at hσ0; exact Bool.false_ne_true hσ0
  have h02_ne : i0 ≠ i2 := fun h ↦ by rw [h, hσ2] at hσ0; exact Bool.false_ne_true hσ0
  have hv_inj : ∀ a < n, ∀ b < n,
      φ.distinctVars.getD a 0 = φ.distinctVars.getD b 0 → a = b := fun a ha b hb h ↦ by
    have := congrArg φ.distinctVars.idxOf h
    rwa [hidx_getD a ha, hidx_getD b hb] at this
  have hne01 : (φ.distinctVars.getD i0 0, true) ≠ (φ.distinctVars.getD i1 0, true) :=
    fun h ↦ h01_ne (hv_inj i0 hi0 i1 hi1 (Prod.mk.inj h).1)
  have hne02 : (φ.distinctVars.getD i0 0, true) ≠ (φ.distinctVars.getD i2 0, true) :=
    fun h ↦ h02_ne (hv_inj i0 hi0 i2 hi2 (Prod.mk.inj h).1)
  have hne12 : (φ.distinctVars.getD i1 0, true) ≠ (φ.distinctVars.getD i2 0, true) :=
    fun h ↦ h12_ne (hv_inj i1 hi1 i2 hi2 (Prod.mk.inj h).1)
  have hlen3 : φ[j].length = 3 := (hc φ[j] hc_mem).1
  rcases List.length_eq_three.mp hlen3 with ⟨a, b, e, hcj⟩
  have ha_mem : (φ.distinctVars.getD i0 0, true) ∈ [a, b, e] := hcj ▸ ho0.2
  have hb_mem : (φ.distinctVars.getD i1 0, true) ∈ [a, b, e] := hcj ▸ ho1.2
  have he_mem : (φ.distinctVars.getD i2 0, true) ∈ [a, b, e] := hcj ▸ ho2.2
  have hev0 : Literal.eval σ (φ.distinctVars.getD i0 0, true) = true := by
    change (σ (φ.distinctVars.getD i0 0) == true) = true; rw [hσ0]; rfl
  have hev1 : Literal.eval σ (φ.distinctVars.getD i1 0, true) = false := by
    change (σ (φ.distinctVars.getD i1 0) == true) = false; rw [hσ1]; rfl
  have hev2 : Literal.eval σ (φ.distinctVars.getD i2 0, true) = false := by
    change (σ (φ.distinctVars.getD i2 0) == true) = false; rw [hσ2]; rfl
  rw [hcj]
  exact countP_three_of_distinct hne01 hne02 hne12 ha_mem hb_mem he_mem hev0 hev1 hev2

/-- Completeness direction of `oneInThreeToThreeDM_mem_iff` for nonempty valid formulas. -/
private theorem oneInThreeToThreeDM_mpr (φ : CNF ℕ)
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (hne_nil : φ ≠ []) (σ : ℕ → Bool) (hσ : φ.evalOne σ = true) :
    ThreeDMInstance.mk (6 * φ.distinctVars.length) (formulaTriples φ) ∈ ThreeDM := by
  classical
  rcases PositiveOneInExactThreeSATThree.syntaxCheck_iff φ |>.mp hsyn with ⟨hc, hpos, hcnt⟩
  have hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup := fun c h ↦ (hc c h).2
  have hpos' := (OneSAT.positiveCheck_iff φ).mp hpos
  set n := φ.distinctVars.length with hn_def
  set m := φ.length with hm_def
  have hn_pos : 0 < n := by
    rcases List.exists_mem_of_ne_nil φ hne_nil with ⟨c, hc_mem⟩
    have hlen3 : c.length = 3 := (hc c hc_mem).1
    rcases List.exists_mem_of_ne_nil c (fun h ↦ by simp [h] at hlen3) with ⟨l, hl_mem⟩
    have hmem : l.1 ∈ φ.distinctVars :=
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c, hc_mem, l.2, hl_mem⟩)
    exact List.length_pos_of_mem hmem
  have hunused : (unusedOccPairs φ).length = 3 * n - 3 * m ∧ 3 * m ≤ 3 * n := by
    simpa only [← hn_def, ← hm_def] using unusedOccPairs_length hsyn
  rw [CNF.evalOne_eq_true_iff] at hσ
  let val : ℕ → Bool := fun i ↦ σ (φ.distinctVars.getD i 0)
  have hidx_getD : ∀ i < n, φ.distinctVars.idxOf (φ.distinctVars.getD i 0) = i := fun i hi ↦ by
    have hi' : i < φ.distinctVars.length := hi
    rw [list_getD_eq_getElem φ.distinctVars hi' 0,
      list_idxOf_getElem (CNF.nodup_distinctVars φ) hi']
  have hclause_tri : ∀ j < m,
      ∃ iT iF0 iF1, iT < n ∧ iF0 < n ∧ iF1 < n ∧ iF0 ≠ iF1 ∧
        val iT = true ∧ val iF0 = false ∧ val iF1 = false ∧
        (∀ i < n, j ∈ varOccClauses φ i ↔ i = iT ∨ i = iF0 ∨ i = iF1) := by
    intro j hj
    have hj' : j < φ.length := hj
    have hc_mem : φ[j] ∈ φ := List.getElem_mem hj'
    have hlen3 : φ[j].length = 3 := (hc φ[j] hc_mem).1
    have hnd_c : (φ[j].map Prod.fst).Nodup := (hc φ[j] hc_mem).2
    have hev := (Clause.evalOne_eq_true_iff σ φ[j]).mp (hσ φ[j] hc_mem)
    rcases List.length_eq_three.mp hlen3 with ⟨l0, l1, l2, hcj⟩
    have hl0_2 : l0.2 = true := hpos' φ[j] hc_mem l0 (by simp [hcj])
    have hl1_2 : l1.2 = true := hpos' φ[j] hc_mem l1 (by simp [hcj])
    have hl2_2 : l2.2 = true := hpos' φ[j] hc_mem l2 (by simp [hcj])
    have hidx_lt : ∀ l ∈ φ[j], φ.distinctVars.idxOf l.1 < n := fun l hl ↦
      List.idxOf_lt_length_iff.mpr
        (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[j], hc_mem, l.2, hl⟩))
    let k0 := φ.distinctVars.idxOf l0.1
    let k1 := φ.distinctVars.idxOf l1.1
    let k2 := φ.distinctVars.idxOf l2.1
    have hk0 : k0 < n := hidx_lt l0 (by simp [hcj])
    have hk1 : k1 < n := hidx_lt l1 (by simp [hcj])
    have hk2 : k2 < n := hidx_lt l2 (by simp [hcj])
    have hget_k : ∀ l ∈ φ[j],
        φ.distinctVars.getD (φ.distinctVars.idxOf l.1) 0 = l.1 := fun l hl ↦ by
      have hlt : φ.distinctVars.idxOf l.1 < φ.distinctVars.length := hidx_lt l hl
      rw [list_getD_eq_getElem φ.distinctVars hlt 0, List.getElem_idxOf hlt]
    have hg0 : φ.distinctVars.getD k0 0 = l0.1 := hget_k l0 (by simp [hcj])
    have hg1 : φ.distinctVars.getD k1 0 = l1.1 := hget_k l1 (by simp [hcj])
    have hg2 : φ.distinctVars.getD k2 0 = l2.1 := hget_k l2 (by simp [hcj])
    have hne01 : k0 ≠ k1 := fun h ↦ by
      have : l0.1 = l1.1 := by rw [← hg0, ← hg1, h]
      simp [hcj, this] at hnd_c
    have hne02 : k0 ≠ k2 := fun h ↦ by
      have : l0.1 = l2.1 := by rw [← hg0, ← hg2, h]
      simp [hcj, this] at hnd_c
    have hne12 : k1 ≠ k2 := fun h ↦ by
      have : l1.1 = l2.1 := by rw [← hg1, ← hg2, h]
      simp [hcj, this] at hnd_c
    have hmem_occ : ∀ i < n, j ∈ varOccClauses φ i ↔ i = k0 ∨ i = k1 ∨ i = k2 := by
      intro i hi
      rw [mem_varOccClauses_iff, list_getD_eq_getElem φ hj' [], hcj]
      simp only [hj', true_and, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨l, rfl | rfl | rfl, hlv⟩
        · left; have := congrArg φ.distinctVars.idxOf hlv
          rw [hidx_getD i hi] at this; exact this.symm
        · right; left; have := congrArg φ.distinctVars.idxOf hlv
          rw [hidx_getD i hi] at this; exact this.symm
        · right; right; have := congrArg φ.distinctVars.idxOf hlv
          rw [hidx_getD i hi] at this; exact this.symm
      · rintro (rfl | rfl | rfl)
        · exact ⟨l0, Or.inl rfl, hg0.symm⟩
        · exact ⟨l1, Or.inr (Or.inl rfl), hg1.symm⟩
        · exact ⟨l2, Or.inr (Or.inr rfl), hg2.symm⟩
    rw [hcj] at hev
    simp only [List.countP_cons, List.countP_nil, Literal.eval, hl0_2, hl1_2, hl2_2,
      beq_true] at hev
    cases hs0 : σ l0.1 <;> cases hs1 : σ l1.1 <;> cases hs2 : σ l2.1 <;>
      simp [hs0, hs1, hs2] at hev
    · exact ⟨k2, k0, k1, hk2, hk0, hk1, hne01,
        by dsimp only [val]; rw [hg2, hs2],
        by dsimp only [val]; rw [hg0, hs0],
        by dsimp only [val]; rw [hg1, hs1],
        fun i hi ↦ (hmem_occ i hi).trans (by tauto)⟩
    · exact ⟨k1, k0, k2, hk1, hk0, hk2, hne02,
        by dsimp only [val]; rw [hg1, hs1],
        by dsimp only [val]; rw [hg0, hs0],
        by dsimp only [val]; rw [hg2, hs2],
        fun i hi ↦ (hmem_occ i hi).trans (by tauto)⟩
    · exact ⟨k0, k1, k2, hk0, hk1, hk2, hne12,
        by dsimp only [val]; rw [hg0, hs0],
        by dsimp only [val]; rw [hg1, hs1],
        by dsimp only [val]; rw [hg2, hs2], hmem_occ⟩
  let fVar : ℕ × ℕ → ℕ × ℕ × ℕ := fun p ↦
    let i := p.1; let r := p.2
    if σ (φ.distinctVars.getD i 0) then
      (2 * (3 * i + r) + 1, 3 * i + r, 3 * i + (if r == 2 then 0 else r + 1))
    else
      (2 * (3 * i + r), 3 * i + r, 3 * i + r)
  let M_var : Finset (ℕ × ℕ × ℕ) := (Finset.range n ×ˢ Finset.range 3).image fVar
  let iT : ℕ → ℕ := fun j ↦ if hj : j < m then (hclause_tri j hj).choose else 0
  let iF0 : ℕ → ℕ := fun j ↦
    if hj : j < m then (hclause_tri j hj).choose_spec.choose else 0
  let iF1 : ℕ → ℕ := fun j ↦
    if hj : j < m then (hclause_tri j hj).choose_spec.choose_spec.choose else 0
  have htri_spec : ∀ j (hj : j < m),
      iT j < n ∧ iF0 j < n ∧ iF1 j < n ∧ iF0 j ≠ iF1 j ∧
      σ (φ.distinctVars.getD (iT j) 0) = true ∧
      σ (φ.distinctVars.getD (iF0 j) 0) = false ∧
      σ (φ.distinctVars.getD (iF1 j) 0) = false ∧
      (∀ i < n, j ∈ varOccClauses φ i ↔ i = iT j ∨ i = iF0 j ∨ i = iF1 j) := fun j hj ↦ by
    simp only [iT, iF0, iF1, hj, ↓reduceDIte]
    exact (hclause_tri j hj).choose_spec.choose_spec.choose_spec
  let occIdx : ℕ → ℕ → ℕ := fun i j ↦ (varOccClauses φ i).idxOf j
  have hocc_zip : ∀ i < n, ∀ j < m, j ∈ varOccClauses φ i →
      (j, occIdx i j) ∈ (varOccClauses φ i).zipIdx ∧
      occIdx i j < (varOccClauses φ i).length ∧ occIdx i j < 3 := by
    intro i _ j _ hmem
    have hlt : occIdx i j < (varOccClauses φ i).length := List.idxOf_lt_length_iff.mpr hmem
    have h3 : occIdx i j < 3 :=
      lt_of_lt_of_le hlt (by rw [varOccClauses_length_eq_count hnd]; exact hcnt _)
    have hz : (j, occIdx i j) ∈ (varOccClauses φ i).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp only [List.getElem?_eq_getElem hlt, Option.some.injEq]
      exact List.getElem_idxOf hlt
    exact ⟨hz, hlt, h3⟩
  let fCls : ℕ × ℕ → ℕ × ℕ × ℕ := fun p ↦
    let j := p.1; let off := p.2
    if off = 0 then
      let i := iT j; let r := occIdx i j
      (2 * (3 * i + r), 3 * n + 3 * j, 3 * n + 3 * j)
    else if off = 1 then
      let i := iF0 j; let r := occIdx i j
      (2 * (3 * i + r) + 1, 3 * n + 3 * j + 1, 3 * n + 3 * j + 1)
    else
      let i := iF1 j; let r := occIdx i j
      (2 * (3 * i + r) + 1, 3 * n + 3 * j + 2, 3 * n + 3 * j + 2)
  let M_cls : Finset (ℕ × ℕ × ℕ) := (Finset.range m ×ˢ Finset.range 3).image fCls
  let fPad : ℕ → ℕ × ℕ × ℕ := fun p ↦
    let ir := (unusedOccPairs φ).getD p (0, 0)
    let i := ir.1; let r := ir.2
    let slot := 3 * n + 3 * m + p
    if σ (φ.distinctVars.getD i 0) then
      (2 * (3 * i + r), slot, slot)
    else
      (2 * (3 * i + r) + 1, slot, slot)
  let M_pad : Finset (ℕ × ℕ × ℕ) := (Finset.range (unusedOccPairs φ).length).image fPad
  let M : Finset (ℕ × ℕ × ℕ) := M_var ∪ M_cls ∪ M_pad
  have hM_sub : ∀ t ∈ M, t ∈ formulaTriples φ := by
    intro t ht
    simp only [M, M_var, M_cls, M_pad, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, Finset.mem_range] at ht
    rcases ht with (⟨⟨i, r⟩, ⟨hi, hr⟩, rfl⟩ | ⟨⟨j, off⟩, ⟨hj, hoff⟩, rfl⟩) | ⟨p, hp, rfl⟩
    · rw [mem_formulaTriples_iff]; left
      refine ⟨i, hi, r, hr, ?_⟩
      dsimp only [fVar]; split_ifs <;> simp
    · rw [mem_formulaTriples_iff]; right; left
      have hs := htri_spec j hj
      dsimp only [fCls]
      interval_cases off
      · simp only [↓reduceIte]
        have hz := hocc_zip (iT j) hs.1 j hj ((hs.2.2.2.2.2.2.2 (iT j) hs.1).mpr (Or.inl rfl))
        exact ⟨iT j, hs.1, occIdx (iT j) j, j, hz.1, Or.inl rfl⟩
      · simp only [Nat.one_ne_zero, ↓reduceIte]
        have hz := hocc_zip (iF0 j) hs.2.1 j hj
          ((hs.2.2.2.2.2.2.2 (iF0 j) hs.2.1).mpr (Or.inr (Or.inl rfl)))
        exact ⟨iF0 j, hs.2.1, occIdx (iF0 j) j, j, hz.1, Or.inr (Or.inl rfl)⟩
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        have hz := hocc_zip (iF1 j) hs.2.2.1 j hj
          ((hs.2.2.2.2.2.2.2 (iF1 j) hs.2.2.1).mpr (Or.inr (Or.inr rfl)))
        exact ⟨iF1 j, hs.2.2.1, occIdx (iF1 j) j, j, hz.1, Or.inr (Or.inr rfl)⟩
    · rw [mem_formulaTriples_iff]; right; right
      have hget : (unusedOccPairs φ).getD p (0, 0) = (unusedOccPairs φ)[p] :=
        list_getD_eq_getElem (unusedOccPairs φ) hp (0, 0)
      have hz : ((unusedOccPairs φ)[p], p) ∈ (unusedOccPairs φ).zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [hp]
      refine ⟨((unusedOccPairs φ)[p]).1, ((unusedOccPairs φ)[p]).2, p, hz, ?_⟩
      dsimp only [fPad]; rw [hget, hn_def, hm_def]; split_ifs <;> simp
  have hM_card_le : M.card ≤ 6 * n := by
    have h1 : M_var.card ≤ 3 * n := by
      calc M_var.card ≤ (Finset.range n ×ˢ Finset.range 3).card := Finset.card_image_le
        _ = 3 * n := by simp [Finset.card_product]; ring
    have h2 : M_cls.card ≤ 3 * m := by
      calc M_cls.card ≤ (Finset.range m ×ˢ Finset.range 3).card := Finset.card_image_le
        _ = 3 * m := by simp [Finset.card_product]; ring
    have h3 : M_pad.card ≤ (unusedOccPairs φ).length := Finset.card_image_le.trans (by simp)
    have hu1 := Finset.card_union_le (M_var ∪ M_cls) M_pad
    have hu2 := Finset.card_union_le M_var M_cls
    dsimp only [M]
    omega
  have hM_cov0 : Finset.range (6 * n) ⊆ M.image Prod.fst := by
    intro w hw
    rw [Finset.mem_range] at hw
    obtain ⟨k, hk_def⟩ : ∃ k, k = w / 2 := ⟨_, rfl⟩
    obtain ⟨b, hb_def⟩ : ∃ b, b = w % 2 := ⟨_, rfl⟩
    obtain ⟨i, hi_def⟩ : ∃ i, i = k / 3 := ⟨_, rfl⟩
    obtain ⟨r, hr_def⟩ : ∃ r, r = k % 3 := ⟨_, rfl⟩
    have hi : i < n := by omega
    have hr : r < 3 := by omega
    have hw_eq : w = 2 * (3 * i + r) + b := by omega
    by_cases hmv : (fVar (i, r)).1 = w
    · exact Finset.mem_image.mpr ⟨fVar (i, r),
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem fVar (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hr⟩))), hmv⟩
    · have hsign : (σ (φ.distinctVars.getD i 0) = true ∧ b = 0) ∨
          (σ (φ.distinctVars.getD i 0) = false ∧ b = 1) := by
        dsimp only [fVar] at hmv
        cases hs : σ (φ.distinctVars.getD i 0)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hmv
          exact Or.inr ⟨rfl, by omega⟩
        · simp only [hs, ↓reduceIte] at hmv
          exact Or.inl ⟨rfl, by omega⟩
      by_cases hrd : r < (varOccClauses φ i).length
      · let j := (varOccClauses φ i)[r]
        have hj_mem : j ∈ varOccClauses φ i := List.getElem_mem hrd
        have hj : j < m := (mem_varOccClauses_iff.mp hj_mem).1
        have hidx_eq : occIdx i j = r := list_idxOf_getElem (varOccClauses_nodup φ i) hrd
        have hs := htri_spec j hj
        have hi_cases := (hs.2.2.2.2.2.2.2 i hi).mp hj_mem
        rcases hsign with ⟨hσT, hb0⟩ | ⟨hσF, hb1⟩
        · have hiT : i = iT j := by
            rcases hi_cases with h | h | h
            · exact h
            · rw [h, hs.2.2.2.2.2.1] at hσT; exact absurd hσT Bool.false_ne_true
            · rw [h, hs.2.2.2.2.2.2.1] at hσT; exact absurd hσT Bool.false_ne_true
          refine Finset.mem_image.mpr ⟨fCls (j, 0),
            Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem fCls (Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr (by omega)⟩))), ?_⟩
          dsimp only [fCls]; simp only [↓reduceIte]; rw [← hiT, hidx_eq]; omega
        · have hiF : i = iF0 j ∨ i = iF1 j := by
            rcases hi_cases with h | h | h
            · rw [h, hs.2.2.2.2.1] at hσF; exact absurd hσF.symm Bool.false_ne_true
            · exact Or.inl h
            · exact Or.inr h
          rcases hiF with hi0 | hi1
          · refine Finset.mem_image.mpr ⟨fCls (j, 1),
              Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem fCls (Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr (by omega)⟩))), ?_⟩
            dsimp only [fCls]; simp only [Nat.one_ne_zero, ↓reduceIte]
            rw [← hi0, hidx_eq]; omega
          · refine Finset.mem_image.mpr ⟨fCls (j, 2),
              Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem fCls (Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr (by omega)⟩))), ?_⟩
            dsimp only [fCls]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
            rw [← hi1, hidx_eq]; omega
      · have hir_mem : (i, r) ∈ unusedOccPairs φ :=
          mem_unusedOccPairs_iff.mpr ⟨hi, hr, Nat.le_of_not_lt hrd⟩
        rcases List.mem_iff_getElem.mp hir_mem with ⟨p, hp, hEq⟩
        refine Finset.mem_image.mpr ⟨fPad p,
          Finset.mem_union_right _ (Finset.mem_image_of_mem fPad (Finset.mem_range.mpr hp)),
          ?_⟩
        have hget : (unusedOccPairs φ).getD p (0, 0) = (i, r) := by
          rw [list_getD_eq_getElem (unusedOccPairs φ) hp (0, 0), hEq]
        dsimp only [fPad]; rw [hget]
        rcases hsign with ⟨hσT, hb0⟩ | ⟨hσF, hb1⟩
        · simp only [hσT, ↓reduceIte]; omega
        · simp only [hσF, Bool.false_eq_true, ↓reduceIte]; omega
  have hM_cov1 : Finset.range (6 * n) ⊆ M.image (fun t ↦ t.2.1) := by
    intro x hx
    rw [Finset.mem_range] at hx
    by_cases h1 : x < 3 * n
    · refine Finset.mem_image.mpr ⟨fVar (x / 3, x % 3),
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem fVar (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩))), ?_⟩
      dsimp only [fVar]; split_ifs <;> dsimp only <;> omega
    · by_cases h2 : x < 3 * n + 3 * m
      · obtain ⟨j, hj_def⟩ : ∃ j, j = (x - 3 * n) / 3 := ⟨_, rfl⟩
        obtain ⟨off, hoff_def⟩ : ∃ off, off = (x - 3 * n) % 3 := ⟨_, rfl⟩
        refine Finset.mem_image.mpr ⟨fCls (j, off),
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem fCls (Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩))), ?_⟩
        dsimp only [fCls]
        have hoff3 : off < 3 := by omega
        interval_cases off <;> simp only [↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one] <;> omega
      · let p := x - (3 * n + 3 * m)
        have hp : p < (unusedOccPairs φ).length := by omega
        refine Finset.mem_image.mpr ⟨fPad p,
          Finset.mem_union_right _ (Finset.mem_image_of_mem fPad (Finset.mem_range.mpr hp)),
          ?_⟩
        dsimp only [fPad]; split_ifs <;> dsimp only <;> omega
  have hM_cov2 : Finset.range (6 * n) ⊆ M.image (fun t ↦ t.2.2) := by
    intro y hy
    rw [Finset.mem_range] at hy
    by_cases h1 : y < 3 * n
    · obtain ⟨i, hi_def⟩ : ∃ i, i = y / 3 := ⟨_, rfl⟩
      obtain ⟨r, hr_def⟩ : ∃ r, r = y % 3 := ⟨_, rfl⟩
      let rPrev := if σ (φ.distinctVars.getD i 0) then (if r == 0 then 2 else r - 1) else r
      refine Finset.mem_image.mpr ⟨fVar (i, rPrev),
        Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem fVar (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by
              dsimp only [rPrev]; split_ifs <;> omega)⟩))), ?_⟩
      dsimp only [fVar, rPrev]
      cases hs : σ (φ.distinctVars.getD i 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]
        have hr3 : r < 3 := by omega
        interval_cases r <;> simp <;> omega
    · by_cases h2 : y < 3 * n + 3 * m
      · obtain ⟨j, hj_def⟩ : ∃ j, j = (y - 3 * n) / 3 := ⟨_, rfl⟩
        obtain ⟨off, hoff_def⟩ : ∃ off, off = (y - 3 * n) % 3 := ⟨_, rfl⟩
        refine Finset.mem_image.mpr ⟨fCls (j, off),
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem fCls (Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩))), ?_⟩
        dsimp only [fCls]
        have hoff3 : off < 3 := by omega
        interval_cases off <;> simp only [↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one] <;> omega
      · let p := y - (3 * n + 3 * m)
        have hp : p < (unusedOccPairs φ).length := by omega
        refine Finset.mem_image.mpr ⟨fPad p,
          Finset.mem_union_right _ (Finset.mem_image_of_mem fPad (Finset.mem_range.mpr hp)),
          ?_⟩
        dsimp only [fPad]; split_ifs <;> dsimp only <;> omega
  have hM_card : M.card = 6 * n := by
    have hge : 6 * n ≤ M.card := by
      calc 6 * n = (Finset.range (6 * n)).card := (Finset.card_range _).symm
        _ ≤ (M.image Prod.fst).card := Finset.card_le_card hM_cov0
        _ ≤ M.card := Finset.card_image_le
    omega
  have hsub0 : M.image Prod.fst ⊆ Finset.range (6 * n) := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨t, htM, rfl⟩
    exact Finset.mem_range.mpr (formulaTriples_bounds hsyn (hM_sub t htM)).1
  have hsub1 : M.image (fun t ↦ t.2.1) ⊆ Finset.range (6 * n) := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨t, htM, rfl⟩
    exact Finset.mem_range.mpr (formulaTriples_bounds hsyn (hM_sub t htM)).2.1
  have hsub2 : M.image (fun t ↦ t.2.2) ⊆ Finset.range (6 * n) := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨t, htM, rfl⟩
    exact Finset.mem_range.mpr (formulaTriples_bounds hsyn (hM_sub t htM)).2.2
  rw [mem_ThreeDM_iff]
  refine ⟨by change 0 < 6 * n; omega, fun t ht ↦ formulaTriples_bounds hsyn ht, ?_⟩
  exact exists_finIdx_of_finset_triples M hM_sub hM_card
    (Finset.Subset.antisymm hsub0 hM_cov0)
    (Finset.Subset.antisymm hsub1 hM_cov1)
    (Finset.Subset.antisymm hsub2 hM_cov2)

/-- **Correctness of the reduction `PositiveOneInExactThreeSATThree → ThreeDM`.** -/
theorem oneInThreeToThreeDM_mem_iff (φ : CNF ℕ) :
    oneInThreeToThreeDM φ ∈ ThreeDM ↔ φ ∈ PositiveOneInExactThreeSATThree := by
  classical
  rw [PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  unfold oneInThreeToThreeDM
  by_cases hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · simp only [hsyn, ↓reduceIte, true_and]
    by_cases hemp : φ.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hnil : φ = [] := List.isEmpty_iff.mp hemp
      subst hnil
      constructor
      · intro _; exact ⟨fun _ ↦ false, by simp⟩
      · intro _
        rw [mem_ThreeDM_iff]
        let s0 : Fin [(0, 0, 0)].length := ⟨0, by decide⟩
        refine ⟨by decide, by simp, ({s0} : Finset _), by decide, ?_, ?_, ?_⟩ <;>
          ext x <;> simp [s0]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hne_nil : φ ≠ [] := fun h ↦ hemp (by simp [h])
      exact ⟨oneInThreeToThreeDM_mp φ hsyn,
        fun ⟨σ, hσ⟩ ↦ oneInThreeToThreeDM_mpr φ hsyn hne_nil σ hσ⟩
  · simp only [hsyn, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
    rw [mem_ThreeDM_iff]
    rintro ⟨_, _, S, hcard, _⟩
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨⟨k, hk⟩, _⟩
    simp at hk

/-! ### Polynomial-time computability of `oneInThreeToThreeDM` -/

@[local fun_prop]
private theorem computableInPolyTime_varOccClauses :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ varOccClauses p.1 p.2)
      (encPair encCNF encUnary) (encList encUnary) := by
  unfold varOccClauses
  have hdv : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.distinctVars)
      (encPair encCNF encUnary) (encList encNat) :=
    (CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encUnary)
  have hv : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.distinctVars.getD p.2 0)
      (encPair encCNF encUnary) encNat :=
    listGetDWithInput hdv (snd encCNF encUnary) 0
  have hrange : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ List.range p.1.length)
      (encPair encCNF encUnary) (encList encUnary) := by
    fun_prop
  refine filterWithInput hrange ?_
  have hclause : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ q.1.1.getD q.2 [])
      (encPair (encPair encCNF encUnary) encUnary) (encClause encNat) :=
    listGetDWithInput (fst encCNF encUnary |>.comp (fst _ _)) (snd _ _) []
  refine anyWithInput hclause ?_
  have hlit : ComputableInPolyTime (fun r : ((CNF ℕ × ℕ) × ℕ) × Literal ℕ ↦ r.2.1)
      (encPair (encPair (encPair encCNF encUnary) encUnary) (encPair encNat encBool)) encNat :=
    (fst encNat encBool).comp (snd _ _)
  have hvar : ComputableInPolyTime
      (fun r : ((CNF ℕ × ℕ) × ℕ) × Literal ℕ ↦ r.1.1.1.distinctVars.getD r.1.1.2 0)
      (encPair (encPair (encPair encCNF encUnary) encUnary) (encPair encNat encBool)) encNat :=
    hv.comp ((fst _ _).comp (fst _ _))
  exact hlit.beq hvar

@[local fun_prop]
private theorem computableInPolyTime_unusedOccPairs :
    ComputableInPolyTime unusedOccPairs encCNF (encList (encPair encUnary encUnary)) := by
  unfold unusedOccPairs
  have hrange : ComputableInPolyTime (fun φ : CNF ℕ ↦ List.range φ.distinctVars.length)
      encCNF (encList encUnary) := by
    have hdv := CNF.computableInPolyTime_distinctVars encNat
    have hlen : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
      (length encNat).comp hdv
    exact range.comp hlen
  refine flatMapWithInput hrange ?_
  have hd : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (varOccClauses p.1 p.2).length)
      (encPair encCNF encUnary) encUnary :=
    (length encUnary).comp computableInPolyTime_varOccClauses
  have hfil : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦
        (List.range 3).filter fun r ↦ decide ((varOccClauses p.1 p.2).length ≤ r))
      (encPair encCNF encUnary) (encList encUnary) := by
    refine filterWithInput (encA := encUnary) (const (List.range 3)) ?_
    -- `decide (d ≤ r)` in unary: `d - r == 0`!
    have hsub : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ ↦ (varOccClauses q.1.1 q.1.2).length - q.2 == 0)
        (encPair (encPair encCNF encUnary) encUnary) encBool :=
      unary_beq (unary_sub' (hd.comp (fst _ _)) (snd _ _)) (const 0)
    have hfun : (fun q : (CNF ℕ × ℕ) × ℕ ↦ decide ((varOccClauses q.1.1 q.1.2).length ≤ q.2)) =
        (fun q : (CNF ℕ × ℕ) × ℕ ↦ (varOccClauses q.1.1 q.1.2).length - q.2 == 0) :=
      funext fun q ↦ Bool.eq_iff_iff.mpr (by simp [Nat.sub_eq_zero_iff_le])
    exact hfun ▸ hsub
  exact mapWithInput hfil ((snd encCNF encUnary |>.comp (fst _ _)).prod (snd _ _))

@[local fun_prop]
private theorem computableInPolyTime_varGadgetTriples :
    ComputableInPolyTime varGadgetTriples encUnary (encList encTripleUnary) := by
  unfold varGadgetTriples
  refine flatMapWithInput (encA := encUnary) (const (List.range 3)) ?_
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encUnary :=
    fst encUnary encUnary
  have hr : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encUnary :=
    snd encUnary encUnary
  have h3ir : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 3 * p.1 + p.2)
      (encPair encUnary encUnary) encUnary := by fun_prop
  have hrNext : ComputableInPolyTime (fun p : ℕ × ℕ ↦ if p.2 == 2 then 0 else p.2 + 1)
      (encPair encUnary encUnary) encUnary := by fun_prop
  have ht1 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (2 * (3 * p.1 + p.2), 3 * p.1 + p.2, 3 * p.1 + p.2))
      (encPair encUnary encUnary) encTripleUnary := by
    have ha : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 * (3 * p.1 + p.2))
        (encPair encUnary encUnary) encUnary := by fun_prop
    exact ha.prod (h3ir.prod h3ir)
  have ht2 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (2 * (3 * p.1 + p.2) + 1, 3 * p.1 + p.2,
        3 * p.1 + (if p.2 == 2 then 0 else p.2 + 1)))
      (encPair encUnary encUnary) encTripleUnary := by
    have ha : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 * (3 * p.1 + p.2) + 1)
        (encPair encUnary encUnary) encUnary := by fun_prop
    have hc : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ 3 * p.1 + (if p.2 == 2 then 0 else p.2 + 1))
        (encPair encUnary encUnary) encUnary := by fun_prop
    exact ha.prod (h3ir.prod hc)
  exact cons' ht1 (cons' ht2 (const []))

@[local fun_prop]
private theorem computableInPolyTime_clauseGadgetTriples :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ clauseGadgetTriples p.1 p.2)
      (encPair encCNF encUnary) (encList encTripleUnary) := by
  unfold clauseGadgetTriples
  have hzip : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (varOccClauses p.1 p.2).zipIdx)
      (encPair encCNF encUnary) (encList (encPair encUnary encUnary)) :=
    (zipIdx encUnary).comp computableInPolyTime_varOccClauses
  refine flatMapWithInput hzip ?_
  have hn : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.1.distinctVars.length)
      (encPair (encPair encCNF encUnary) (encPair encUnary encUnary)) encUnary :=
    ((length encNat).comp (CNF.computableInPolyTime_distinctVars encNat)).comp
      ((fst encCNF encUnary).comp (fst _ _))
  have hi : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.2)
      (encPair (encPair encCNF encUnary) (encPair encUnary encUnary)) encUnary :=
    (snd encCNF encUnary).comp (fst _ _)
  have hj : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.1)
      (encPair (encPair encCNF encUnary) (encPair encUnary encUnary)) encUnary :=
    (fst encUnary encUnary).comp (snd _ _)
  have hr : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.2)
      (encPair (encPair encCNF encUnary) (encPair encUnary encUnary)) encUnary :=
    (snd encUnary encUnary).comp (snd _ _)
  have hw0 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ 2 * (3 * q.1.2 + q.2.2))
      (encPair (encPair encCNF encUnary) (encPair encUnary encUnary)) encUnary := by fun_prop
  have hw1 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ 2 * (3 * q.1.2 + q.2.2) + 1)
      (encPair (encPair encCNF encUnary) (encPair encUnary encUnary)) encUnary := by fun_prop
  have hs0 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ 3 * q.1.1.distinctVars.length + 3 * q.2.1)
      (encPair (encPair encCNF encUnary) (encPair encUnary encUnary)) encUnary := by fun_prop
  have hs1 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ 3 * q.1.1.distinctVars.length + 3 * q.2.1 + 1)
      (encPair (encPair encCNF encUnary) (encPair encUnary encUnary)) encUnary := by fun_prop
  have hs2 : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × (ℕ × ℕ) ↦ 3 * q.1.1.distinctVars.length + 3 * q.2.1 + 2)
      (encPair (encPair encCNF encUnary) (encPair encUnary encUnary)) encUnary := by fun_prop
  exact cons' (hw0.prod (hs0.prod hs0))
    (cons' (hw1.prod (hs1.prod hs1))
      (cons' (hw1.prod (hs2.prod hs2)) (const [])))

@[local fun_prop]
private theorem computableInPolyTime_padGadgetTriples :
    ComputableInPolyTime padGadgetTriples encCNF (encList encTripleUnary) := by
  unfold padGadgetTriples
  have hzip : ComputableInPolyTime (fun φ : CNF ℕ ↦ (unusedOccPairs φ).zipIdx)
      encCNF (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    (zipIdx (encPair encUnary encUnary)).comp computableInPolyTime_unusedOccPairs
  refine flatMapWithInput hzip ?_
  have hn : ComputableInPolyTime (fun q : CNF ℕ × ((ℕ × ℕ) × ℕ) ↦ q.1.distinctVars.length)
      (encPair encCNF (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    ((length encNat).comp (CNF.computableInPolyTime_distinctVars encNat)).comp (fst _ _)
  have hm : ComputableInPolyTime (fun q : CNF ℕ × ((ℕ × ℕ) × ℕ) ↦ q.1.length)
      (encPair encCNF (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    CNF.computableInPolyTime_length (fst encCNF (encPair (encPair encUnary encUnary) encUnary))
  have hi : ComputableInPolyTime (fun q : CNF ℕ × ((ℕ × ℕ) × ℕ) ↦ q.2.1.1)
      (encPair encCNF (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    (fst encUnary encUnary).comp ((fst (encPair encUnary encUnary) encUnary).comp (snd _ _))
  have hr : ComputableInPolyTime (fun q : CNF ℕ × ((ℕ × ℕ) × ℕ) ↦ q.2.1.2)
      (encPair encCNF (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    (snd encUnary encUnary).comp ((fst (encPair encUnary encUnary) encUnary).comp (snd _ _))
  have hp : ComputableInPolyTime (fun q : CNF ℕ × ((ℕ × ℕ) × ℕ) ↦ q.2.2)
      (encPair encCNF (encPair (encPair encUnary encUnary) encUnary)) encUnary :=
    (snd (encPair encUnary encUnary) encUnary).comp (snd _ _)
  have hw0 : ComputableInPolyTime (fun q : CNF ℕ × ((ℕ × ℕ) × ℕ) ↦ 2 * (3 * q.2.1.1 + q.2.1.2))
      (encPair encCNF (encPair (encPair encUnary encUnary) encUnary)) encUnary := by fun_prop
  have hw1 : ComputableInPolyTime (fun q : CNF ℕ × ((ℕ × ℕ) × ℕ) ↦ 2 * (3 * q.2.1.1 + q.2.1.2) + 1)
      (encPair encCNF (encPair (encPair encUnary encUnary) encUnary)) encUnary := by fun_prop
  have hslot : ComputableInPolyTime
      (fun q : CNF ℕ × ((ℕ × ℕ) × ℕ) ↦ 3 * q.1.distinctVars.length + 3 * q.1.length + q.2.2)
      (encPair encCNF (encPair (encPair encUnary encUnary) encUnary)) encUnary := by fun_prop
  exact cons' (hw0.prod (hslot.prod hslot)) (cons' (hw1.prod (hslot.prod hslot)) (const []))

/-- The reduction `oneInThreeToThreeDM` is computable in polynomial time. -/
theorem computableInPolyTime_oneInThreeToThreeDM :
    ComputableInPolyTime oneInThreeToThreeDM encCNF encThreeDMUnary := by
  unfold oneInThreeToThreeDM
  have hdv_len : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (length encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  have hrange : ComputableInPolyTime (fun φ : CNF ℕ ↦ List.range φ.distinctVars.length)
      encCNF (encList encUnary) := range.comp hdv_len
  have hvar : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.distinctVars.length).flatMap varGadgetTriples)
      encCNF (encList encTripleUnary) :=
    flatMapWithInput hrange (computableInPolyTime_varGadgetTriples.comp (snd encCNF encUnary))
  have hcls : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.distinctVars.length).flatMap (clauseGadgetTriples φ))
      encCNF (encList encTripleUnary) :=
    flatMapWithInput hrange computableInPolyTime_clauseGadgetTriples
  have htri : ComputableInPolyTime formulaTriples encCNF (encList encTripleUnary) :=
    listAppend' (listAppend' hvar hcls) computableInPolyTime_padGadgetTriples
  have hq : ComputableInPolyTime (fun φ : CNF ℕ ↦ 6 * φ.distinctVars.length) encCNF encUnary := by
    fun_prop
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ ThreeDMInstance.mk (6 * φ.distinctVars.length) (formulaTriples φ))
      encCNF encThreeDMUnary :=
    computableInPolyTime_threeDM_mk hq htri
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool :=
    listIsEmpty' (encClause encNat)
  have hinner : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ if φ.isEmpty then ThreeDMInstance.mk 1 [(0, 0, 0)]
        else ThreeDMInstance.mk (6 * φ.distinctVars.length) (formulaTriples φ))
      encCNF encThreeDMUnary := by fun_prop
  have hsyn : ComputableInPolyTime PositiveOneInExactThreeSATThree.syntaxCheck encCNF encBool :=
    PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck
  fun_prop

/-- Polynomial-time many-one reduction from `PositiveOneInExactThreeSATThree` to unary `ThreeDM`. -/
theorem polyTimeReducible_oneInThree_threeDM :
    PolyTimeReducible encCNF encThreeDMUnary PositiveOneInExactThreeSATThree ThreeDM :=
  ⟨oneInThreeToThreeDM, computableInPolyTime_oneInThreeToThreeDM,
    fun φ ↦ (oneInThreeToThreeDM_mem_iff φ).symm⟩

/-- **Strong NP-hardness of 3-Dimensional Matching**: `ThreeDM` under unary encoding is
`NP`-hard. -/
theorem threeDM_unary_npHard : NPHard encThreeDMUnary ThreeDM :=
  PositiveOneInExactThreeSATThree_npHard.trans polyTimeReducible_oneInThree_threeDM

end Papers.arxiv_2209_12869
