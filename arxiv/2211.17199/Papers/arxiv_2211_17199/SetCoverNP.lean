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

public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Unconditional NP-Completeness of `Cslib.Complexity.SetCover`

Establishes a polynomial-time reduction `VertexCover ≤_p SetCover` (`vcToSetCover`) to ground the
hardness reduction for `AG-MRM` (Section 6.1, Theorem `thm:hardness`, `main.tex:1373-1382,
2506-2582`) unconditionally under standard Lean axioms.

## Main definitions

- `vcEdgePairs`: ordered adjacent vertex-index pairs `(u, v)` (`u < v`) in `G.distinctVertices`.
- `vcToSetCover`: polynomial-time reduction `VertexCover ≤_p SetCover`.

## Main results

- `vcToSetCover_mem_iff`: `vcToSetCover x ∈ SetCover ↔ x ∈ VertexCover`.
- `computableInPolyTime_vcToSetCover`: `vcToSetCover` is polynomial-time computable.
- `polyTimeReducible_VertexCover_SetCover`, `SetCover_npHard`, `SetCover_npComplete`.
-/

public section

namespace Papers.arxiv_2211_17199

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

/-- Ordered adjacent vertex index pairs `(u, v)` (`u < v`) of `G.distinctVertices`. -/
@[expose] def vcEdgePairs (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && G.adjBool (V.getD u 0) (V.getD v 0)).map fun v => (u, v)

/-- Polynomial-time reduction from `VertexCover` to `SetCover`: edges become ground elements
`u * n + v`, and each vertex `w < n` becomes the set of its incident edges. -/
@[expose] def vcToSetCover (x : VertexCoverInstance) : SetSystem × ℕ :=
  let G := x.graph
  let n := G.distinctVertices.length
  if decide (x.k ≤ n) then
    let E := vcEdgePairs G
    let ground := E.map fun p => p.1 * n + p.2
    let sets := (List.range n).map fun w =>
      (E.filter fun p => decide (p.1 = w) || decide (p.2 = w)).map fun p => p.1 * n + p.2
    (⟨ground, sets⟩, x.k)
  else
    (⟨[0], []⟩, 0)

private theorem mem_vcEdgePairs_iff (G : Graph) (u v : ℕ) :
    (u, v) ∈ vcEdgePairs G ↔
      u < G.distinctVertices.length ∧ v < G.distinctVertices.length ∧ u < v ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) := by
  simp only [vcEdgePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu', v', ⟨hv', huv, hadj⟩, rfl, rfl⟩; exact ⟨hu', hv', huv, hadj⟩
  · rintro ⟨hu, hv, huv, hadj⟩; exact ⟨u, hu, v, ⟨hv, huv, hadj⟩, rfl, rfl⟩

private theorem pair_code_inj {n u₁ v₁ u₂ v₂ : ℕ} (hv₁ : v₁ < n) (hv₂ : v₂ < n)
    (heq : u₁ * n + v₁ = u₂ * n + v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hn : 0 < n := Nat.zero_lt_of_lt hv₁
  have hdiv : (u₁ * n + v₁) / n = (u₂ * n + v₂) / n := congrArg (· / n) heq
  have hmod : (u₁ * n + v₁) % n = (u₂ * n + v₂) % n := congrArg (· % n) heq
  rw [Nat.mul_comm u₁ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hv₁, Nat.add_zero,
      Nat.mul_comm u₂ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hv₂, Nat.add_zero] at hdiv
  rw [Nat.mul_comm u₁ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv₁,
      Nat.mul_comm u₂ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv₂] at hmod
  exact ⟨hdiv, hmod⟩

/-- Correctness of `vcToSetCover`: `vcToSetCover x ∈ SetCover ↔ x ∈ VertexCover`. -/
theorem vcToSetCover_mem_iff (x : VertexCoverInstance) :
    vcToSetCover x ∈ SetCover ↔ x ∈ VertexCover := by
  classical
  unfold vcToSetCover
  dsimp only
  set G := x.graph
  set V := G.distinctVertices
  set n := V.length
  by_cases hkn : x.k ≤ n
  · simp only [hkn, decide_true, ↓reduceIte, mem_SetCover_iff, SetSystem.IsCover,
      mem_VertexCover_iff_exists_card_le]
    have hVlen : G.vertices.toFinset.card = n := G.length_distinctVertices.symm
    constructor
    · rintro ⟨C, hcov, hcard⟩
      refine ⟨hVlen.symm ▸ hkn, C.image fun w => V.getD w.val 0, ?_, ?_,
        Finset.card_image_le.trans hcard⟩
      · intro v hv
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hv
        have hw : w.val < n := by simpa only [List.length_map, List.length_range] using w.isLt
        rw [List.getD_eq_getElem _ _ hw]
        exact Graph.mem_distinctVertices.1 (List.getElem_mem hw)
      · intro a ha b hb hadj
        obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 ha)
        obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 hb)
        have huv : u ≠ v := fun h => hadj.ne (by subst h; rfl)
        have hcode_mem : ∀ (u' v' : ℕ) (hu' : u' < n) (hv' : v' < n), u' < v' →
            G.toSimpleGraph.Adj (V[u']'hu') (V[v']'hv') →
            V[u']'hu' ∈ C.image (fun w => V.getD w.val 0) ∨
              V[v']'hv' ∈ C.image (fun w => V.getD w.val 0) := by
          intro u' v' hu' hv' hlt h'
          have hep : (u', v') ∈ vcEdgePairs G := (mem_vcEdgePairs_iff G u' v').2
            ⟨hu', hv', hlt, by
              rw [List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv']; exact h'⟩
          have hg : u' * n + v' ∈ (vcEdgePairs G).map fun p => p.1 * n + p.2 :=
            List.mem_map.2 ⟨(u', v'), hep, rfl⟩
          obtain ⟨w, hwC, hwm⟩ := hcov (u' * n + v') hg
          have hwLt : w.val < n := by
            simpa only [List.length_map, List.length_range] using w.isLt
          change u' * n + v' ∈ ((List.range n).map fun w =>
            ((vcEdgePairs G).filter fun p => decide (p.1 = w) || decide (p.2 = w)).map
              fun p => p.1 * n + p.2)[w.val]'w.isLt at hwm
          simp only [List.getElem_map, List.getElem_range, List.mem_map, List.mem_filter,
            Bool.or_eq_true, decide_eq_true_eq] at hwm
          obtain ⟨⟨u₂, v₂⟩, ⟨hep₂, hinc⟩, heq⟩ := hwm
          have hv₂ : v₂ < n := ((mem_vcEdgePairs_iff G u₂ v₂).1 hep₂).2.1
          obtain ⟨rfl, rfl⟩ := pair_code_inj hv₂ hv' heq
          rcases hinc with rfl | rfl
          · exact Or.inl (Finset.mem_image.2 ⟨w, hwC, List.getD_eq_getElem _ _ hwLt⟩)
          · exact Or.inr (Finset.mem_image.2 ⟨w, hwC, List.getD_eq_getElem _ _ hwLt⟩)
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact hcode_mem u v hu hv hlt hadj
        · exact (hcode_mem v u hv hu hgt hadj.symm).symm
    · rintro ⟨_, S, hSV, hcov, hcard⟩
      let sets := (List.range n).map fun w =>
        ((vcEdgePairs G).filter fun p => decide (p.1 = w) || decide (p.2 = w)).map
          fun p => p.1 * n + p.2
      let C : Finset (Fin sets.length) := univ.filter fun w => V.getD w.val 0 ∈ S
      refine ⟨C, ?_, ?_⟩
      · intro code hcode
        obtain ⟨⟨u, v⟩, hep, rfl⟩ := List.mem_map.1 hcode
        have he := (mem_vcEdgePairs_iff G u v).1 hep
        have huMem : V.getD u 0 ∈ G.vertices := by
          rw [List.getD_eq_getElem _ _ he.1]
          exact Graph.mem_distinctVertices.1 (List.getElem_mem he.1)
        have hvMem : V.getD v 0 ∈ G.vertices := by
          rw [List.getD_eq_getElem _ _ he.2.1]
          exact Graph.mem_distinctVertices.1 (List.getElem_mem he.2.1)
        have hsetsLen : sets.length = n := by simp [sets]
        rcases hcov _ huMem _ hvMem he.2.2.2 with huS | hvS
        · refine ⟨⟨u, hsetsLen.symm ▸ he.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, huS⟩, ?_⟩
          change u * n + v ∈ sets[u]'(hsetsLen.symm ▸ he.1)
          simp only [sets, List.getElem_map, List.getElem_range, List.mem_map, List.mem_filter,
            Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨(u, v), ⟨hep, Or.inl rfl⟩, rfl⟩
        · refine ⟨⟨v, hsetsLen.symm ▸ he.2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvS⟩, ?_⟩
          change u * n + v ∈ sets[v]'(hsetsLen.symm ▸ he.2.1)
          simp only [sets, List.getElem_map, List.getElem_range, List.mem_map, List.mem_filter,
            Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨(u, v), ⟨hep, Or.inr rfl⟩, rfl⟩
      · refine (Finset.card_le_card_of_injOn (fun w : Fin sets.length => V.getD w.val 0)
            (fun w hw => (Finset.mem_filter.1 hw).2) ?_).trans hcard
        intro w₁ _ w₂ _ heq
        dsimp only at heq
        have h1 : w₁.val < n := by
          simpa only [sets, List.length_map, List.length_range] using w₁.isLt
        have h2 : w₂.val < n := by
          simpa only [sets, List.length_map, List.length_range] using w₂.isLt
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
        exact Fin.ext ((G.nodup_distinctVertices.getElem_inj_iff).1 heq)
  · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte, mem_SetCover_iff,
      SetSystem.IsCover, mem_VertexCover_iff_exists_card_le]
    constructor
    · rintro ⟨C, hcov, _⟩
      obtain ⟨w, _, _⟩ := hcov 0 (by simp)
      exact Fin.elim0 w
    · rintro ⟨hle, _⟩
      rw [← G.length_distinctVertices] at hle
      exact absurd hle hkn

private theorem computableInPolyTime_vcEdgePairs :
    ComputableInPolyTime vcEdgePairs encGraph (encList (encPair encUnary encUnary)) := by
  have hV : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1.distinctVertices)
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) := by fun_prop
  have ha : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
  have hb : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
  have hpred : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ =>
        decide (p.1.2 < p.2) &&
          p.1.1.adjBool (p.1.1.distinctVertices.getD p.1.2 0)
            (p.1.1.distinctVertices.getD p.2 0))
      (encPair (encPair encGraph encUnary) encUnary) encBool :=
    bool_and' (unary_lt.comp (ha.prod hb))
      (Graph.computableInPolyTime_adjBool_comp (by fun_prop)
        (listGetDWithInput hV ha 0) (listGetDWithInput hV hb 0))
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ => (List.range p.1.distinctVertices.length).filter fun v =>
        decide (p.2 < v) &&
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD v 0))
      (encPair encGraph encUnary) (encList encUnary) :=
    filterWithInput (by fun_prop) hpred
  have hpair : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => (p.1.2, p.2))
      (encPair (encPair encGraph encUnary) encUnary) (encPair encUnary encUnary) := by fun_prop
  have hid : ComputableInPolyTime (fun p : Graph × ℕ => p)
      (encPair encGraph encUnary) (encPair encGraph encUnary) := by fun_prop
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((List.range p.1.distinctVertices.length).filter fun v =>
          decide (p.2 < v) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD v 0)).map
          fun v => (p.2, v))
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) :=
    mapWith hpair hid hfilt
  unfold vcEdgePairs
  exact flatMapWithInput (by fun_prop) hinner

/-- `vcToSetCover` is polynomial-time computable on a multi-tape Turing machine. -/
theorem computableInPolyTime_vcToSetCover :
    ComputableInPolyTime vcToSetCover encVertexCoverInstance encSetCover := by
  have hn : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  have hE : ComputableInPolyTime (fun x : VertexCoverInstance => vcEdgePairs x.graph)
      encVertexCoverInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_vcEdgePairs.comp (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide (x.k ≤ x.graph.distinctVertices.length))
      encVertexCoverInstance encBool :=
    binary_le' (by fun_prop) (unary_to_binary.comp hn)
  have hcode : ComputableInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => q.2.1 * q.1 + q.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hground : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (vcEdgePairs x.graph).map fun p => p.1 * x.graph.distinctVertices.length + p.2)
      encVertexCoverInstance (encList encNat) :=
    mapWith hcode hn hE
  have hfiltW : ComputableInPolyTime
      (fun q : VertexCoverInstance × ℕ =>
        (vcEdgePairs q.1.graph).filter fun p => decide (p.1 = q.2) || decide (p.2 = q.2))
      (encPair encVertexCoverInstance encUnary) (encList (encPair encUnary encUnary)) :=
    filterWithInput (hE.comp (by fun_prop)) (by fun_prop)
  have hsetW : ComputableInPolyTime
      (fun q : VertexCoverInstance × ℕ =>
        ((vcEdgePairs q.1.graph).filter fun p => decide (p.1 = q.2) || decide (p.2 = q.2)).map
          fun p => p.1 * q.1.graph.distinctVertices.length + p.2)
      (encPair encVertexCoverInstance encUnary) (encList encNat) :=
    mapWith hcode (hn.comp (by fun_prop)) hfiltW
  have hid : ComputableInPolyTime (fun x : VertexCoverInstance => x)
      encVertexCoverInstance encVertexCoverInstance := by fun_prop
  have hsets : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (List.range x.graph.distinctVertices.length).map fun w =>
          ((vcEdgePairs x.graph).filter fun p => decide (p.1 = w) || decide (p.2 = w)).map
            fun p => p.1 * x.graph.distinctVertices.length + p.2)
      encVertexCoverInstance encNatSetList :=
    mapWith hsetW hid (ComputableInPolyTime.range.comp hn)
  have hsys : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        SetSystem.mk
          ((vcEdgePairs x.graph).map fun p => p.1 * x.graph.distinctVertices.length + p.2)
          ((List.range x.graph.distinctVertices.length).map fun w =>
            ((vcEdgePairs x.graph).filter fun p => decide (p.1 = w) || decide (p.2 = w)).map
              fun p => p.1 * x.graph.distinctVertices.length + p.2))
      encVertexCoverInstance encSetSystem :=
    computableInPolyTime_setSystemMk hground hsets
  have hyes : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (SetSystem.mk
          ((vcEdgePairs x.graph).map fun p => p.1 * x.graph.distinctVertices.length + p.2)
          ((List.range x.graph.distinctVertices.length).map fun w =>
            ((vcEdgePairs x.graph).filter fun p => decide (p.1 = w) || decide (p.2 = w)).map
              fun p => p.1 * x.graph.distinctVertices.length + p.2), x.k))
      encVertexCoverInstance encSetCover :=
    hsys.prod (by fun_prop)
  have hall := ComputableInPolyTime.ite hcond hyes (const (⟨[0], []⟩, 0))
  have hfn : vcToSetCover = fun x : VertexCoverInstance =>
      if decide (x.k ≤ x.graph.distinctVertices.length) = true then
        (SetSystem.mk
          ((vcEdgePairs x.graph).map fun p => p.1 * x.graph.distinctVertices.length + p.2)
          ((List.range x.graph.distinctVertices.length).map fun w =>
            ((vcEdgePairs x.graph).filter fun p => decide (p.1 = w) || decide (p.2 = w)).map
              fun p => p.1 * x.graph.distinctVertices.length + p.2), x.k)
      else (⟨[0], []⟩, 0) := by
    funext x; rfl
  rw [hfn]; exact hall

/-- `VertexCover` polynomial-time reduces to `SetCover`. -/
theorem polyTimeReducible_VertexCover_SetCover :
    PolyTimeReducible encVertexCoverInstance encSetCover VertexCover SetCover :=
  ⟨vcToSetCover, computableInPolyTime_vcToSetCover, fun x => (vcToSetCover_mem_iff x).symm⟩

/-- Minimum Set Cover (`Cslib.Complexity.SetCover`) is unconditionally NP-hard. -/
theorem SetCover_npHard : NPHard encSetCover SetCover :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_SetCover

/-- Minimum Set Cover (`Cslib.Complexity.SetCover`) is unconditionally NP-complete. -/
theorem SetCover_npComplete : NPComplete encSetCover SetCover :=
  ⟨SetCover_mem_NP, SetCover_npHard⟩

end Papers.arxiv_2211_17199
