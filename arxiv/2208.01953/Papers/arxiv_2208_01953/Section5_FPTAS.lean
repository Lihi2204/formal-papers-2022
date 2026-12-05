module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2208_01953.Defs
public import Papers.arxiv_2208_01953.GraphPolyTime
public import Papers.arxiv_2208_01953.Section2_Reductions
public import Papers.arxiv_2208_01953.Section5_Reductions

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Bitwise
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Section 5: FPT-AS Parameterized by Vertex Cover (Theorem 4)

Formalizes **Theorem 4** (`thmintro:mmfvsvcapx`, `main.tex:252-257, 893-1065`) of `arXiv:2208.01953`
unconditionally under standard Lean axioms (independently of the refuted Lemma 1 / Theorem 1):

* `fptasGivenVC`, `fptasMaxMinFVS`: single-loop bitmask FPT-AS parameterized by `vc(G)` combining
  the additive `opt(G) - vc(G)` greedy-shrink guarantee (`main.tex:1038`) with exact enumeration
  whenever `|I₂| ≤ M * vc(G)`.
* `fptasMaxMinFVS_spec`: minimal FVS guarantee, `Nodup`, additive bound `opt(G) ≤ |S| + vc(G)`,
  and multiplicative bound `(M - 1) * opt(G) ≤ M * |S|`.
* `computableInTimeO_fptasMaxMinFVS`, `theorem_4_fptas_mmfvs_vc`: uniform-degree
  $O(2^{4\mathsf{vc}(G)/\epsilon} \cdot (|\mathrm{enc}(G)| + 1)^c)$ runtime and $(1-\epsilon)$
  approximation ratio for all $\epsilon > 0$.

## Main definitions

* `Papers.arxiv_2208_01953.fptasGivenVC`, `Papers.arxiv_2208_01953.fptasMaxMinFVS`: FPT-AS
  algorithms for **Max Min FVS** parameterized by vertex cover number.

## Main results

* `Papers.arxiv_2208_01953.fptasMaxMinFVS_spec`: structural and approximation guarantees.
* `Papers.arxiv_2208_01953.computableInTimeO_fptasMaxMinFVS`: runtime certificate.
* `Papers.arxiv_2208_01953.theorem_4_fptas_mmfvs_vc`: Theorem 4 (`main.tex:252-257`).
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Single-loop bitmask FPT-AS parameterized by vertex cover (Theorem 4) -/

section FPTASAlgorithm

/-- State of the single-loop FPT-AS search: `((((G, C), M), mask), best)`. -/
private abbrev FPTASState : Type := (((Graph × List ℕ) × ℕ) × ℕ) × List ℕ

private abbrev encFPTASIn : ((Graph × List ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encGraph (encList encNat)) encUnary

private abbrev encFPTASState : FPTASState ↪ List Bool :=
  encPair (encPair encFPTASIn encNat) (encList encNat)

/-- One candidate evaluation of the FPT-AS loop at bitmask `mask`. -/
private def fptasCand (G : Graph) (C : List ℕ) (M mask : ℕ) (best : List ℕ) : List ℕ :=
  let C_in := maskSubset C mask 0
  let C_out := maskSubsetCompl C mask 0
  if isAcyclicBool G C_out then
    let I2 := highDegIndep G C C_out
    let cand1 := greedyShrinkFVS G (C_in ++ I2)
    let best1 := if best.length < cand1.length then cand1 else best
    if I2.length ≤ C.length * M then
      let J := maskSubset I2 mask C.length
      let cand2 := C_in ++ J
      if isMinimalFVSBool G cand2 && decide (best1.length < cand2.length) then cand2 else best1
    else best1
  else best

private def fptasStep (s : FPTASState) : FPTASState :=
  ((s.1.1, s.1.2 + 1), fptasCand s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2 s.2)

/-- Given a graph `G`, a vertex cover `C`, and accuracy parameter `M`, iterate over all
`2 ^ (|C| * (M + 1))` bitmasks to compute a minimal feedback vertex set. -/
def fptasGivenVC (p : (Graph × List ℕ) × ℕ) : List ℕ :=
  let G := p.1.1
  let C := p.1.2
  let M := p.2
  let initBest := greedyShrinkFVS G G.distinctVertices
  (fptasStep^[2 ^ (C.length * (M + 1))] (((p, 0), initBest))).2

/-- Executable FPT-AS for **Max Min FVS** parameterized by vertex cover number with integer
precision parameter `M ≥ 1` (achieving ratio `1 - 1 / M` in time
`O(2 ^ (vc(G) * (M + 1)) * poly(|G|))`). -/
def fptasMaxMinFVS (M : ℕ) (G : Graph) : List ℕ :=
  fptasGivenVC ((G, findMinVertexCover G), M)

private lemma fptasCand_subset_and_len (G : Graph) (C : List ℕ) (M mask : ℕ) (best : List ℕ)
    (hbestV : ∀ v ∈ best, v ∈ C ∨ v ∈ G.vertices)
    (hbestLen : best.length ≤ C.length + G.distinctVertices.length) :
    (∀ v ∈ fptasCand G C M mask best, v ∈ C ∨ v ∈ G.vertices) ∧
    (fptasCand G C M mask best).length ≤ C.length + G.distinctVertices.length := by
  set C_in := maskSubset C mask 0
  set C_out := maskSubsetCompl C mask 0
  set I2 := highDegIndep G C C_out
  set cand1 := greedyShrinkFVS G (C_in ++ I2)
  set best1 := if best.length < cand1.length then cand1 else best
  set J := maskSubset I2 mask C.length
  set cand2 := C_in ++ J
  have hCin_sub : C_in.Sublist C := maskSubset_sublist C mask 0
  have hI2_sub : I2.Sublist G.distinctVertices := highDegIndep_sublist G C C_out
  have hcand1_ok : (∀ v ∈ cand1, v ∈ C ∨ v ∈ G.vertices) ∧
      cand1.length ≤ C.length + G.distinctVertices.length := by
    refine ⟨fun v hv => ?_, ?_⟩
    · rcases List.mem_append.mp (mem_of_mem_greedyShrinkFVS hv) with h1 | h2
      · exact Or.inl (hCin_sub.subset h1)
      · exact Or.inr (Graph.mem_distinctVertices.mp (hI2_sub.subset h2))
    · calc cand1.length ≤ (dedupNat (C_in ++ I2)).length := (greedyShrinkFVS_sublist G _).length_le
        _ = (C_in ++ I2).toFinset.card := length_dedupNat _
        _ ≤ (C_in ++ I2).length := List.toFinset_card_le _
        _ = C_in.length + I2.length := List.length_append
        _ ≤ C.length + G.distinctVertices.length :=
            Nat.add_le_add hCin_sub.length_le hI2_sub.length_le
  have hbest1_ok : (∀ v ∈ best1, v ∈ C ∨ v ∈ G.vertices) ∧
      best1.length ≤ C.length + G.distinctVertices.length := by
    dsimp only [best1]; split_ifs
    · exact hcand1_ok
    · exact ⟨hbestV, hbestLen⟩
  have hcand2_ok : (∀ v ∈ cand2, v ∈ C ∨ v ∈ G.vertices) ∧
      cand2.length ≤ C.length + G.distinctVertices.length := by
    have hJ_sub : J.Sublist G.distinctVertices := (maskSubset_sublist _ _ _).trans hI2_sub
    refine ⟨fun v hv => ?_, ?_⟩
    · rcases List.mem_append.mp hv with h1 | h2
      · exact Or.inl (hCin_sub.subset h1)
      · exact Or.inr (Graph.mem_distinctVertices.mp (hJ_sub.subset h2))
    · rw [List.length_append]
      exact Nat.add_le_add hCin_sub.length_le hJ_sub.length_le
  have hEq : fptasCand G C M mask best =
      if isAcyclicBool G C_out then
        if I2.length ≤ C.length * M then
          if isMinimalFVSBool G cand2 && decide (best1.length < cand2.length) then cand2 else best1
        else best1
      else best := rfl
  rw [hEq]
  split_ifs
  · exact hcand2_ok
  · exact hbest1_ok
  · exact hbest1_ok
  · exact ⟨hbestV, hbestLen⟩

private lemma fptasStep_iter_basic (p : (Graph × List ℕ) × ℕ) (k : ℕ) :
    let init := ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices)
    (fptasStep^[k] init).1 = (p, k) ∧
    (∀ v ∈ (fptasStep^[k] init).2, v ∈ p.1.2 ∨ v ∈ p.1.1.vertices) ∧
    (fptasStep^[k] init).2.length ≤ p.1.2.length + p.1.1.distinctVertices.length := by
  induction k with
  | zero =>
    refine ⟨rfl,
      fun v hv => Or.inr (Graph.mem_distinctVertices.mp (mem_of_mem_greedyShrinkFVS hv)), ?_⟩
    calc (greedyShrinkFVS p.1.1 p.1.1.distinctVertices).length
        ≤ (dedupNat p.1.1.distinctVertices).length := (greedyShrinkFVS_sublist _ _).length_le
      _ = p.1.1.distinctVertices.toFinset.card := length_dedupNat _
      _ ≤ p.1.1.distinctVertices.length := List.toFinset_card_le _
      _ ≤ p.1.2.length + p.1.1.distinctVertices.length := Nat.le_add_left _ _
  | succ k ih =>
    obtain ⟨hfst, hsub, hlen⟩ := ih
    dsimp only
    rw [Function.iterate_succ_apply']
    set st := fptasStep^[k] ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices)
    have hstep_fst : (fptasStep st).1 = (p, k + 1) := by
      simp [fptasStep, hfst]
    have hcand := fptasCand_subset_and_len p.1.1 p.1.2 p.2 k st.2 hsub hlen
    have hst1 : st.1 = (p, k) := hfst
    have hstep_snd : (fptasStep st).2 = fptasCand p.1.1 p.1.2 p.2 k st.2 := by
      simp [fptasStep, hst1]
    exact ⟨hstep_fst, hstep_snd ▸ hcand.1, hstep_snd ▸ hcand.2⟩

private lemma fptasCand_valid_and_mono {G : Graph} {C : List ℕ}
    (hC_nd : C.Nodup) (hCV : ∀ v ∈ C, v ∈ G.vertices)
    (hC_vc : G.induced.IsVertexCover {v : {u // u ∈ G.vertices} | v.1 ∈ C})
    (M mask : ℕ) {best : List ℕ}
    (hbest_min : IsMinimalFVSList G best) (hbest_nd : best.Nodup) :
    IsMinimalFVSList G (fptasCand G C M mask best) ∧
    (fptasCand G C M mask best).Nodup ∧
    best.length ≤ (fptasCand G C M mask best).length ∧
    (isAcyclicBool G (maskSubsetCompl C mask 0) = true →
      let C_in := maskSubset C mask 0
      let C_out := maskSubsetCompl C mask 0
      let I2 := highDegIndep G C C_out
      (greedyShrinkFVS G (C_in ++ I2)).length ≤ (fptasCand G C M mask best).length ∧
      (I2.length ≤ C.length * M →
        let cand2 := C_in ++ maskSubset I2 mask C.length
        isMinimalFVSBool G cand2 = true →
        cand2.length ≤ (fptasCand G C M mask best).length)) := by
  set C_in := maskSubset C mask 0
  set C_out := maskSubsetCompl C mask 0
  set I2 := highDegIndep G C C_out
  set cand1 := greedyShrinkFVS G (C_in ++ I2)
  set best1 := if best.length < cand1.length then cand1 else best
  set J := maskSubset I2 mask C.length
  set cand2 := C_in ++ J
  have hCin_sub : C_in.Sublist C := maskSubset_sublist C mask 0
  have hCout_sub : C_out.Sublist C := maskSubsetCompl_sublist C mask 0
  have hCin_nd : C_in.Nodup := hC_nd.sublist hCin_sub
  have hCout_nd : C_out.Nodup := hC_nd.sublist hCout_sub
  have hI2_nd : I2.Nodup := highDegIndep_nodup G C C_out
  have hJ_sub : J.Sublist I2 := maskSubset_sublist I2 mask C.length
  have hJ_nd : J.Nodup := hI2_nd.sublist hJ_sub
  have hcand2_nd : cand2.Nodup := by
    refine hCin_nd.append hJ_nd fun v hv1 hv2 => ?_
    have hvC : v ∈ C := hCin_sub.subset hv1
    have hvI2 : v ∈ I2 := hJ_sub.subset hv2
    exact (mem_highDegIndep_iff.mp hvI2).2.1 hvC
  cases hacyc : isAcyclicBool G C_out
  · have hEq : fptasCand G C M mask best = best := by
      unfold fptasCand; simp [C_out, hacyc]
    rw [hEq]
    exact ⟨hbest_min, hbest_nd, le_rfl, fun h => nomatch h⟩
  · -- `G[C_out]` is acyclic, so `C_in ++ I2` is an FVS of `G.induced`.
    have hcand1_min : IsMinimalFVSList G cand1 := by
      refine greedyShrinkFVS_isMinimalFVSList G ?_ ?_
      · intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hCV v (hCin_sub.subset h1)
        · exact (mem_highDegIndep_iff.mp h2).1
      · rw [SimpleGraph.isFeedbackVertexSet_iff]
        have hCout_acyc :
            (G.induced.induce {v : {u // u ∈ G.vertices} | v.1 ∈ C_out}).IsAcyclic := by
          have h1 := (isAcyclicBool_eq_true_iff G C_out).mp hacyc
          let emb : (G.induced.induce {v : {u // u ∈ G.vertices} | v.1 ∈ C_out}) ↪g
              (G.toSimpleGraph.induce {v | v ∈ C_out}) :=
            { toFun := fun v => ⟨v.1.1, v.2⟩
              inj' := fun _ _ h =>
                Subtype.ext (Subtype.ext (congrArg (fun x : {v // v ∈ C_out} => x.1) h))
              map_rel_iff' := Iff.rfl }
          exact h1.embedding emb
        let B : Finset {u // u ∈ G.vertices} :=
          Finset.univ.filter fun u => u.1 ∉ C ∧ u.1 ∉ I2
        have hcompl_sub : ({v : {u // u ∈ G.vertices} | v.1 ∈ C_in ++ I2})ᶜ ⊆
            {v : {u // u ∈ G.vertices} | v.1 ∈ C_out} ∪ (B : Set _) := by
          intro v hv
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, List.mem_append, not_or] at hv
          by_cases hvC : v.1 ∈ C
          · left
            exact (mem_maskSubset_or_compl mask 0 v.1 hvC).resolve_left hv.1
          · right
            simp [B, hvC, hv.2]
        have hunion_acyc :
            (G.induced.induce
              ({v : {u // u ∈ G.vertices} | v.1 ∈ C_out} ∪ (B : Set _))).IsAcyclic := by
          refine isAcyclic_induce_union_indep_deg_le_one hCout_acyc ?_ ?_
          · intro u hu v hv huv
            have huC : u.1 ∉ C := (Finset.mem_filter.mp hu).2.1
            have hvC : v.1 ∉ C := (Finset.mem_filter.mp hv).2.1
            rcases hC_vc huv with h | h
            · exact huC h
            · exact hvC h
          · intro u hu x hx y hy hux huy
            have hu' := (Finset.mem_filter.mp hu).2
            have hlt2 : (C_out.filter fun c => G.adjBool u.1 c).length < 2 := by
              by_contra hge
              push Not at hge
              exact hu'.2 (mem_highDegIndep_iff.mpr ⟨u.2, hu'.1, hge⟩)
            by_contra hne
            have hval_ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
            have hpair : ({x.1, y.1} : Finset ℕ) ⊆
                (C_out.filter fun c => G.adjBool u.1 c).toFinset := by
              intro c hc
              rw [List.mem_toFinset, List.mem_filter]
              rcases Finset.mem_insert.mp hc with rfl | hc'
              · exact ⟨hx, (G.adjBool_eq_true_iff u.1 x.1).mpr hux⟩
              · rw [Finset.mem_singleton.mp hc']
                exact ⟨hy, (G.adjBool_eq_true_iff u.1 y.1).mpr huy⟩
            have hcard := Finset.card_le_card hpair
            rw [Finset.card_pair hval_ne] at hcard
            have hle := hcard.trans (List.toFinset_card_le _)
            omega
        exact hunion_acyc.embedding (G.induced.induceHomOfLE hcompl_sub)
    have hcand1_nd : cand1.Nodup := greedyShrinkFVS_nodup G _
    have hbest1_min : IsMinimalFVSList G best1 := by
      dsimp only [best1]; split_ifs <;> assumption
    have hbest1_nd : best1.Nodup := by
      dsimp only [best1]; split_ifs <;> assumption
    have hbest_le_best1 : best.length ≤ best1.length := by
      dsimp only [best1]; split_ifs <;> omega
    have hcand1_le_best1 : cand1.length ≤ best1.length := by
      dsimp only [best1]; split_ifs <;> omega
    have hEq : fptasCand G C M mask best =
        if I2.length ≤ C.length * M then
          if isMinimalFVSBool G cand2 && decide (best1.length < cand2.length) then cand2 else best1
        else best1 := by
      unfold fptasCand
      simp only [C_in, C_out, I2, cand1, best1, J, cand2, hacyc, ↓reduceIte]
    rw [hEq]
    split_ifs with hle hcond
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨(isMinimalFVSBool_eq_true_iff G cand2).mp hcond.1, hcand2_nd, by omega, fun _ =>
        ⟨by change cand1.length ≤ cand2.length; omega, fun _ _ => le_rfl⟩⟩
    · refine ⟨hbest1_min, hbest1_nd, hbest_le_best1,
        fun _ => ⟨hcand1_le_best1, fun _ hmin => ?_⟩⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcond
      exact le_of_not_gt (hcond hmin)
    · exact ⟨hbest1_min, hbest1_nd, hbest_le_best1,
        fun _ => ⟨hcand1_le_best1, fun h => (hle h).elim⟩⟩

private lemma fptasStep_iter_spec {G : Graph} {C : List ℕ}
    (hC_nd : C.Nodup) (hCV : ∀ v ∈ C, v ∈ G.vertices)
    (hC_vc : G.induced.IsVertexCover {v : {u // u ∈ G.vertices} | v.1 ∈ C})
    (M k : ℕ) :
    let init := (((G, C), M), 0)
    let st := fptasStep^[k] (init, greedyShrinkFVS G G.distinctVertices)
    IsMinimalFVSList G st.2 ∧ st.2.Nodup ∧
    ∀ mask < k,
      isAcyclicBool G (maskSubsetCompl C mask 0) = true →
      let C_in := maskSubset C mask 0
      let C_out := maskSubsetCompl C mask 0
      let I2 := highDegIndep G C C_out
      (greedyShrinkFVS G (C_in ++ I2)).length ≤ st.2.length ∧
      (I2.length ≤ C.length * M →
        let cand2 := C_in ++ maskSubset I2 mask C.length
        isMinimalFVSBool G cand2 = true →
        cand2.length ≤ st.2.length) := by
  induction k with
  | zero =>
    refine ⟨?_, greedyShrinkFVS_nodup G G.distinctVertices, fun _ h => by omega⟩
    refine greedyShrinkFVS_isMinimalFVSList G (fun v hv => Graph.mem_distinctVertices.mp hv) ?_
    rw [SimpleGraph.isFeedbackVertexSet_iff]
    apply SimpleGraph.IsAcyclic.of_card_le_two
    have hemp : ({v : {u // u ∈ G.vertices} | v.1 ∈ G.distinctVertices})ᶜ = ∅ := by
      ext v; simp [Graph.mem_distinctVertices, v.2]
    rw [hemp]
    simp
  | succ k ih =>
    obtain ⟨hmin, hnd, hall⟩ := ih
    dsimp only
    rw [Function.iterate_succ_apply']
    set st := fptasStep^[k] ((((G, C), M), 0), greedyShrinkFVS G G.distinctVertices)
    have hfst : st.1 = (((G, C), M), k) := (fptasStep_iter_basic ((G, C), M) k).1
    have hstep : (fptasStep st).2 = fptasCand G C M k st.2 := by
      simp [fptasStep, hfst]
    rw [hstep]
    obtain ⟨hmin', hnd', hmono, hcur⟩ :=
      fptasCand_valid_and_mono hC_nd hCV hC_vc M k hmin hnd
    refine ⟨hmin', hnd', fun mask hmask hacyc => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmask with hlt | rfl
    · obtain ⟨h1, h2⟩ := hall mask hlt hacyc
      exact ⟨h1.trans hmono, fun hle hc => (h2 hle hc).trans hmono⟩
    · exact hcur hacyc

/-- Core correctness theorem for `fptasMaxMinFVS M G`:
1. Output is a duplicate-free minimal feedback vertex set of `G.induced`.
2. Additive guarantee (`main.tex:1038`): `graphOptFVS G ≤ (fptasMaxMinFVS M G).length + vc(G)`.
3. Multiplicative guarantee (for `M ≥ 1`):
   `(M - 1) * graphOptFVS G ≤ M * (fptasMaxMinFVS M G).length`. -/
theorem fptasMaxMinFVS_spec (M : ℕ) (G : Graph) :
    IsMinimalFVSList G (fptasMaxMinFVS M G) ∧
    (fptasMaxMinFVS M G).Nodup ∧
    graphOptFVS G ≤ (fptasMaxMinFVS M G).length + G.vertexCoverNum ∧
    (1 ≤ M → (M - 1) * graphOptFVS G ≤ M * (fptasMaxMinFVS M G).length) := by
  set C := findMinVertexCover G
  obtain ⟨hC_nd, hCV, hC_vc, hC_len⟩ := findMinVertexCover_spec G
  change C.length = G.vertexCoverNum at hC_len
  obtain ⟨hmin, hnd, hall⟩ :=
    fptasStep_iter_spec hC_nd hCV hC_vc M (2 ^ (C.length * (M + 1)))
  have hout : fptasMaxMinFVS M G =
      (fptasStep^[2 ^ (C.length * (M + 1))]
        ((((G, C), M), 0), greedyShrinkFVS G G.distinctVertices)).2 := rfl
  rw [hout]
  obtain ⟨Sopt, hSopt, hSopt_card⟩ := optFVS_exists G.induced
  have hopt_eq : graphOptFVS G = Sopt.card := by
    refine le_antisymm ?_ ?_
    · obtain ⟨T, hT, hTcard⟩ := mem_MaxMinFVS_iff.mp
        ((mem_MaxMinFVS_iff_le_graphOptFVS (x := ⟨G, graphOptFVS G⟩)).mpr le_rfl)
      exact hTcard.trans (hSopt_card ▸ card_le_optFVS hT)
    · exact (mem_MaxMinFVS_iff_le_graphOptFVS (x := ⟨G, Sopt.card⟩)).mp
        (mem_MaxMinFVS_iff.mpr ⟨Sopt, hSopt, le_rfl⟩)
  classical
  let fC : ℕ → Bool := fun j =>
    if hj : j < C.length then decide ((⟨C[j], hCV _ (List.getElem_mem hj)⟩ :
      {u // u ∈ G.vertices}) ∈ Sopt)
    else false
  obtain ⟨m1, hm1_lt, hm1_bits⟩ := exists_nat_testBit_eq C.length fC
  have hCin_eq : ∀ mask, (∀ j < C.length, mask.testBit j = fC j) →
      (∀ v, v ∈ maskSubset C mask 0 ↔
        ∃ hv : v ∈ G.vertices, (⟨v, hv⟩ : {u // u ∈ G.vertices}) ∈ Sopt ∧ v ∈ C) ∧
      (∀ v, v ∈ maskSubsetCompl C mask 0 ↔
        ∃ hv : v ∈ G.vertices,
          (⟨v, hv⟩ : {u // u ∈ G.vertices}) ∉ Sopt ∧ v ∈ C) := by
    intro mask hbits
    constructor
    · intro v
      rw [mem_maskSubset_iff mask 0 v]
      constructor
      · rintro ⟨j, hj, rfl, htb⟩
        rw [zero_add, hbits j hj] at htb
        simp only [fC, hj, ↓reduceDIte, decide_eq_true_eq] at htb
        exact ⟨hCV _ (List.getElem_mem hj), htb, List.getElem_mem hj⟩
      · rintro ⟨hv, hvS, hvC⟩
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hvC
        refine ⟨j, hj, hget, ?_⟩
        rw [zero_add, hbits j hj]
        simp only [fC, hj, ↓reduceDIte, decide_eq_true_eq]
        have heq : (⟨C[j], hCV _ (List.getElem_mem hj)⟩ : {u // u ∈ G.vertices}) = ⟨v, hv⟩ :=
          Subtype.ext hget
        exact heq ▸ hvS
    · intro v
      rw [mem_maskSubsetCompl_iff mask 0 v]
      constructor
      · rintro ⟨j, hj, rfl, htb⟩
        rw [zero_add, hbits j hj] at htb
        simp only [fC, hj, ↓reduceDIte, decide_eq_false_iff_not] at htb
        exact ⟨hCV _ (List.getElem_mem hj), htb, List.getElem_mem hj⟩
      · rintro ⟨hv, hvS, hvC⟩
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hvC
        refine ⟨j, hj, hget, ?_⟩
        rw [zero_add, hbits j hj]
        simp only [fC, hj, ↓reduceDIte, decide_eq_false_iff_not]
        intro hmem
        have heq : (⟨v, hv⟩ : {u // u ∈ G.vertices}) = ⟨C[j], hCV _ (List.getElem_mem hj)⟩ :=
          Subtype.ext hget.symm
        exact hvS (heq ▸ hmem)
  set C_in := maskSubset C m1 0
  set C_out := maskSubsetCompl C m1 0
  set I2 := highDegIndep G C C_out
  have hCin_m1 := (hCin_eq m1 hm1_bits).1
  have hCout_m1 := (hCin_eq m1 hm1_bits).2
  have hCout_acyc : isAcyclicBool G C_out = true := by
    rw [isAcyclicBool_eq_true_iff]
    let emb : (G.toSimpleGraph.induce {v | v ∈ C_out}) ↪g
        (G.induced.induce (Sopt : Set {u // u ∈ G.vertices})ᶜ) :=
      { toFun := fun v =>
          let h := (hCout_m1 v.1).mp v.2
          ⟨⟨v.1, h.1⟩, h.2.1⟩
        inj' := fun a b h => Subtype.ext (congrArg (fun x => x.1.1) h)
        map_rel_iff' := Iff.rfl }
    exact (SimpleGraph.isFeedbackVertexSet_iff.mp
      (isMinimalFeedbackVertexSet_iff.mp hSopt).1).embedding emb
  have hSopt_sub_I2 : ∀ v : {u // u ∈ G.vertices}, v ∈ Sopt → v.1 ∉ C → v.1 ∈ I2 := by
    intro v hvS hvC
    rw [mem_highDegIndep_iff]
    refine ⟨v.2, hvC, ?_⟩
    by_contra hlt2
    push Not at hlt2
    have hnotS : v ∉ (Sopt : Set {u // u ∈ G.vertices}) := by
      refine reduction_emmfvs_4_repaired (G := G.induced)
        (C := {u : {w // w ∈ G.vertices} | u.1 ∈ C})
        (C_in := {u : {w // w ∈ G.vertices} | u.1 ∈ C_in})
        (C_out := {u : {w // w ∈ G.vertices} | u.1 ∈ C_out})
        hC_vc ?_ hSopt ?_ hvC ?_
      · ext u
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (h | h)
          · exact (maskSubset_sublist C m1 0).subset h
          · exact (maskSubsetCompl_sublist C m1 0).subset h
        · exact mem_maskSubset_or_compl m1 0 u.1
      · ext u
        simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq]
        change (u ∈ Sopt ∧ u.1 ∈ C) ↔ u.1 ∈ maskSubset C m1 0
        rw [hCin_m1]
        exact ⟨fun ⟨hS, hC⟩ => ⟨u.2, hS, hC⟩, fun ⟨_, hS, hC⟩ => ⟨hS, hC⟩⟩
      · intro x hx y hy hvx hvy
        by_contra hne
        have hval_ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
        have hpair : ({x.1, y.1} : Finset ℕ) ⊆
            (C_out.filter fun c => G.adjBool v.1 c).toFinset := by
          intro c hc
          rw [List.mem_toFinset, List.mem_filter]
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact ⟨hx, (G.adjBool_eq_true_iff v.1 x.1).mpr hvx⟩
          · rw [Finset.mem_singleton.mp hc']
            exact ⟨hy, (G.adjBool_eq_true_iff v.1 y.1).mpr hvy⟩
        have hcard := Finset.card_le_card hpair
        rw [Finset.card_pair hval_ne] at hcard
        have hle := hcard.trans (List.toFinset_card_le _)
        omega
    exact hnotS hvS
  have hopt_le_sum : Sopt.card ≤ C_in.length + I2.length := by
    have hsub : Sopt.image Subtype.val ⊆ (C_in ++ I2).toFinset := by
      intro w hw
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hw
      rw [List.mem_toFinset, List.mem_append]
      by_cases hvC : v.1 ∈ C
      · exact Or.inl ((hCin_m1 v.1).mpr ⟨v.2, hvS, hvC⟩)
      · exact Or.inr (hSopt_sub_I2 v hvS hvC)
    calc Sopt.card = (Sopt.image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (C_in ++ I2).toFinset.card := Finset.card_le_card hsub
      _ ≤ (C_in ++ I2).length := List.toFinset_card_le _
      _ = C_in.length + I2.length := List.length_append
  set cand1 := greedyShrinkFVS G (C_in ++ I2)
  have hcand1_add : C_in.length + I2.length ≤ cand1.length + C.length := by
    have hCin_nd : C_in.Nodup := hC_nd.sublist (maskSubset_sublist C m1 0)
    have hI2_nd : I2.Nodup := highDegIndep_nodup G C C_out
    have hcand1_min : IsMinimalFVSList G cand1 := by
      refine greedyShrinkFVS_isMinimalFVSList G ?_ ?_
      · intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hCV v ((maskSubset_sublist C m1 0).subset h1)
        · exact (mem_highDegIndep_iff.mp h2).1
      · rw [SimpleGraph.isFeedbackVertexSet_iff]
        have hCout_acyc' :
            (G.induced.induce {v : {u // u ∈ G.vertices} | v.1 ∈ C_out}).IsAcyclic := by
          have h1 := (isAcyclicBool_eq_true_iff G C_out).mp hCout_acyc
          exact h1.embedding ⟨⟨fun v => ⟨v.1.1, v.2⟩,
            fun _ _ h =>
              Subtype.ext (Subtype.ext (congrArg (fun x : {v // v ∈ C_out} => x.1) h))⟩, Iff.rfl⟩
        let B : Finset {u // u ∈ G.vertices} :=
          Finset.univ.filter fun u => u.1 ∉ C ∧ u.1 ∉ I2
        have hcompl_sub : ({v : {u // u ∈ G.vertices} | v.1 ∈ C_in ++ I2})ᶜ ⊆
            {v : {u // u ∈ G.vertices} | v.1 ∈ C_out} ∪ (B : Set _) := by
          intro v hv
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, List.mem_append, not_or] at hv
          by_cases hvC : v.1 ∈ C
          · exact Or.inl ((mem_maskSubset_or_compl m1 0 v.1 hvC).resolve_left hv.1)
          · exact Or.inr (by simp [B, hvC, hv.2])
        refine (isAcyclic_induce_union_indep_deg_le_one hCout_acyc' ?_ ?_).embedding
          (G.induced.induceHomOfLE hcompl_sub)
        · intro u hu v hv huv
          rcases hC_vc huv with h | h
          · exact (Finset.mem_filter.mp hu).2.1 h
          · exact (Finset.mem_filter.mp hv).2.1 h
        · intro u hu x hx y hy hux huy
          have hu' := (Finset.mem_filter.mp hu).2
          have hlt2 : (C_out.filter fun c => G.adjBool u.1 c).length < 2 := by
            by_contra hge; push Not at hge
            exact hu'.2 (mem_highDegIndep_iff.mpr ⟨u.2, hu'.1, hge⟩)
          by_contra hne
          have hpair : ({x.1, y.1} : Finset ℕ) ⊆
              (C_out.filter fun c => G.adjBool u.1 c).toFinset := by
            intro c hc
            rw [List.mem_toFinset, List.mem_filter]
            rcases Finset.mem_insert.mp hc with rfl | hc'
            · exact ⟨hx, (G.adjBool_eq_true_iff u.1 x.1).mpr hux⟩
            · rw [Finset.mem_singleton.mp hc']
              exact ⟨hy, (G.adjBool_eq_true_iff u.1 y.1).mpr huy⟩
          have hcard := Finset.card_le_card hpair
          rw [Finset.card_pair (fun h => hne (Subtype.ext h))] at hcard
          have := hcard.trans (List.toFinset_card_le _)
          omega
    let C_out_fin : Finset {u // u ∈ G.vertices} := Finset.univ.filter fun u => u.1 ∈ C_out
    let Z_I : Finset {u // u ∈ G.vertices} :=
      Finset.univ.filter fun u => u.1 ∈ I2 ∧ u.1 ∉ cand1
    have hdisj_CZ : Disjoint C_out_fin Z_I := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 : u.1 ∈ C_out := (Finset.mem_filter.mp hu1).2
      have h2 : u.1 ∈ I2 := (Finset.mem_filter.mp hu2).2.1
      exact (mem_highDegIndep_iff.mp h2).2.1 ((maskSubsetCompl_sublist C m1 0).subset h1)
    have hsub_compl : ((C_out_fin ∪ Z_I : Finset {u // u ∈ G.vertices}) : Set _) ⊆
        ({v : {u // u ∈ G.vertices} | v.1 ∈ cand1})ᶜ := by
      intro u hu hmem
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h1 | h2
      · have hu_out : u.1 ∈ C_out := (Finset.mem_filter.mp h1).2
        have hu_CI : u.1 ∈ C_in ++ I2 := mem_of_mem_greedyShrinkFVS hmem
        rcases List.mem_append.mp hu_CI with hCin | hI2
        · exact maskSubset_disjoint_compl hC_nd m1 0 u.1 hCin hu_out
        · exact (mem_highDegIndep_iff.mp hI2).2.1 ((maskSubsetCompl_sublist C m1 0).subset hu_out)
      · exact (Finset.mem_filter.mp h2).2.2 hmem
    have hCZ_acyc :
        (G.induced.induce ((C_out_fin ∪ Z_I : Finset _) : Set _)).IsAcyclic :=
      (SimpleGraph.isFeedbackVertexSet_iff.mp
        (isMinimalFeedbackVertexSet_iff.mp (isMinimalFVSList_iff.mp hcand1_min).2).1).embedding
        (G.induced.induceHomOfLE hsub_compl)
    have hZI_le_Cout : Z_I.card ≤ C_out_fin.card := by
      refine card_indep_deg_ge_two_le_acyclic hdisj_CZ hCZ_acyc fun z hz => ?_
      have hz_I2 : z.1 ∈ I2 := (Finset.mem_filter.mp hz).2.1
      have hdeg2 : 2 ≤ (C_out.filter fun c => G.adjBool z.1 c).length :=
        (mem_highDegIndep_iff.mp hz_I2).2.2
      have hflt_nd : (C_out.filter fun c => G.adjBool z.1 c).Nodup :=
        (hC_nd.sublist (maskSubsetCompl_sublist C m1 0)).filter _
      have hbij : (C_out.filter fun c => G.adjBool z.1 c).toFinset.card =
          (C_out_fin.filter fun c => G.induced.Adj z c).card := by
        refine Finset.card_bij
          (fun c hc => ⟨c, hCV c ((maskSubsetCompl_sublist C m1 0).subset
            (List.mem_filter.mp (List.mem_toFinset.mp hc)).1)⟩) ?_ ?_ ?_
        · intro c hc
          have hc' := List.mem_filter.mp (List.mem_toFinset.mp hc)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'.1⟩,
            (G.adjBool_eq_true_iff z.1 c).mp hc'.2⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro c hc
          have hc' := Finset.mem_filter.mp hc
          exact ⟨c.1, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hc'.1).2, (G.adjBool_eq_true_iff z.1 c.1).mpr hc'.2⟩),
            Subtype.ext rfl⟩
      rw [← hbij, List.toFinset_card_of_nodup hflt_nd]
      exact hdeg2
    have hCout_card : C_out_fin.card = C_out.length := by
      rw [← List.toFinset_card_of_nodup (hC_nd.sublist (maskSubsetCompl_sublist C m1 0))]
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro c hc
        have hc' := List.mem_toFinset.mp hc
        exact ⟨⟨c, hCV c ((maskSubsetCompl_sublist C m1 0).subset hc')⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩, rfl⟩
    have hZI_eq : Z_I.card = (I2.filter fun u => !decide (u ∈ cand1)).length := by
      have hnd_f : (I2.filter fun u => !decide (u ∈ cand1)).Nodup := hI2_nd.filter _
      rw [← List.toFinset_card_of_nodup hnd_f]
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu
        have hu' := (Finset.mem_filter.mp hu).2
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hu'.1, by simp [hu'.2]⟩)
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro u hu
        have hu' := List.mem_filter.mp (List.mem_toFinset.mp hu)
        exact ⟨⟨u, (mem_highDegIndep_iff.mp hu'.1).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.1, by simpa using hu'.2⟩, rfl⟩
    have hI2_split : I2.length ≤
      cand1.length + (I2.filter fun u => !decide (u ∈ cand1)).length := by
      have h1 : I2.length = (I2.filter fun u => decide (u ∈ cand1)).length +
          (I2.filter fun u => !decide (u ∈ cand1)).length := by
        simpa [List.countP_eq_length_filter] using
          (List.length_eq_countP_add_countP (l := I2) (fun u => decide (u ∈ cand1)))
      have h2 : (I2.filter fun u => decide (u ∈ cand1)).length ≤ cand1.length := by
        have hsub : (I2.filter fun u => decide (u ∈ cand1)).toFinset ⊆ cand1.toFinset := by
          intro x hx; rw [List.mem_toFinset] at hx ⊢
          exact of_decide_eq_true (List.mem_filter.mp hx).2
        rw [← List.toFinset_card_of_nodup (hI2_nd.filter _),
          ← List.toFinset_card_of_nodup (greedyShrinkFVS_nodup G _)]
        exact Finset.card_le_card hsub
      omega
    have hC_split : C_in.length + C_out.length = C.length := by
      have hsub_u : C_in.toFinset ∪ C_out.toFinset = C.toFinset := by
        ext v; simp only [Finset.mem_union, List.mem_toFinset]
        exact ⟨fun h => h.elim (fun h1 => (maskSubset_sublist C m1 0).subset h1)
          (fun h2 => (maskSubsetCompl_sublist C m1 0).subset h2), mem_maskSubset_or_compl m1 0 v⟩
      have hdisj_u : Disjoint C_in.toFinset C_out.toFinset := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact maskSubset_disjoint_compl hC_nd m1 0 v
          (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
      rw [← List.toFinset_card_of_nodup hCin_nd,
        ← List.toFinset_card_of_nodup (hC_nd.sublist (maskSubsetCompl_sublist C m1 0)),
        ← Finset.card_union_of_disjoint hdisj_u, hsub_u, List.toFinset_card_of_nodup hC_nd]
    omega
  have hm1_lt_bound : m1 < 2 ^ (C.length * (M + 1)) :=
    lt_of_lt_of_le hm1_lt
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.succ_pos M)))
  have hcand1_le_out : cand1.length ≤
      (fptasStep^[2 ^ (C.length * (M + 1))]
        ((((G, C), M), 0), greedyShrinkFVS G G.distinctVertices)).2.length :=
    (hall m1 hm1_lt_bound hCout_acyc).1
  have hadd : graphOptFVS G ≤
      (fptasStep^[2 ^ (C.length * (M + 1))]
        ((((G, C), M), 0), greedyShrinkFVS G G.distinctVertices)).2.length +
      G.vertexCoverNum := by
    rw [hopt_eq, ← hC_len]; omega
  refine ⟨hmin, hnd, hadd, fun hM1 => ?_⟩
  by_cases hI2_le : I2.length ≤ C.length * M
  · -- Exact optimum hit by Candidate 2!
    let fI : ℕ → Bool := fun j =>
      if hj : j < I2.length then
        decide ((⟨I2[j], (mem_highDegIndep_iff.mp (List.getElem_mem hj)).1⟩ :
          {u // u ∈ G.vertices}) ∈ Sopt)
      else false
    obtain ⟨m2, hm2_lt, hm2_bits⟩ := exists_nat_testBit_eq I2.length fI
    let mask := m1 + 2 ^ C.length * m2
    have hmask_lt : mask < 2 ^ (C.length * (M + 1)) := by
      have h1 : mask < 2 ^ (C.length + I2.length) := by
        rw [pow_add]
        have : m1 + 2 ^ C.length * m2 < 2 ^ C.length + 2 ^ C.length * m2 := by omega
        have h2 : 2 ^ C.length + 2 ^ C.length * m2 = 2 ^ C.length * (m2 + 1) := by ring
        have h3 : 2 ^ C.length * (m2 + 1) ≤ 2 ^ C.length * 2 ^ I2.length :=
          Nat.mul_le_mul_left _ hm2_lt
        omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    have hmask_C : ∀ j < C.length, mask.testBit j = fC j := fun j hj => by
      rw [testBit_add_mul_two_pow_lt hj, hm1_bits j hj]
    have hmask_Cin : maskSubset C mask 0 = C_in :=
      maskSubset_eq_of_testBit_eq fun j hj => by rw [zero_add, hmask_C j hj, hm1_bits j hj]
    have hmask_Cout : maskSubsetCompl C mask 0 = C_out :=
      maskSubsetCompl_eq_of_testBit_eq fun j hj => by rw [zero_add, hmask_C j hj, hm1_bits j hj]
    set J := maskSubset I2 mask C.length
    have hJ_mem : ∀ v, v ∈ J ↔
        ∃ hv : v ∈ G.vertices,
          (⟨v, hv⟩ : {u // u ∈ G.vertices}) ∈ Sopt ∧ v ∈ I2 := by
      intro v
      rw [mem_maskSubset_iff mask C.length v]
      constructor
      · rintro ⟨j, hj, rfl, htb⟩
        rw [testBit_add_mul_two_pow_ge hm1_lt, hm2_bits j hj] at htb
        simp only [fI, hj, ↓reduceDIte, decide_eq_true_eq] at htb
        exact ⟨(mem_highDegIndep_iff.mp (List.getElem_mem hj)).1, htb, List.getElem_mem hj⟩
      · rintro ⟨hv, hvS, hvI2⟩
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hvI2
        refine ⟨j, hj, hget, ?_⟩
        rw [testBit_add_mul_two_pow_ge hm1_lt, hm2_bits j hj]
        simp only [fI, hj, ↓reduceDIte, decide_eq_true_eq]
        have heq : (⟨I2[j], (mem_highDegIndep_iff.mp (List.getElem_mem hj)).1⟩ :
            {u // u ∈ G.vertices}) = ⟨v, hv⟩ := Subtype.ext hget
        exact heq ▸ hvS
    have hcand2_set :
        {v : {u // u ∈ G.vertices} | v.1 ∈ C_in ++ J} = (Sopt : Set _) := by
      ext v
      simp only [Set.mem_ofPred_eq, List.mem_append, Finset.mem_coe, hJ_mem]
      change (v.1 ∈ maskSubset C m1 0 ∨ _) ↔ _
      rw [hCin_m1]
      constructor
      · rintro (⟨_, hS, _⟩ | ⟨_, hS, _⟩) <;> exact hS
      · intro hvS
        by_cases hvC : v.1 ∈ C
        · exact Or.inl ⟨v.2, hvS, hvC⟩
        · exact Or.inr ⟨v.2, hvS, hSopt_sub_I2 v hvS hvC⟩
    have hcand2_min : isMinimalFVSBool G (C_in ++ J) = true := by
      rw [isMinimalFVSBool_eq_true_iff, isMinimalFVSList_iff, hcand2_set]
      refine ⟨fun v hv => ?_, hSopt⟩
      rcases List.mem_append.mp hv with h1 | h2
      · exact hCV v ((maskSubset_sublist C m1 0).subset h1)
      · exact (hJ_mem v).mp h2 |>.1
    have hcand2_nd : (C_in ++ J).Nodup := by
      refine (hC_nd.sublist (maskSubset_sublist C m1 0)).append
        ((highDegIndep_nodup G C C_out).sublist (maskSubset_sublist I2 mask C.length))
        fun v hv1 hv2 => (mem_highDegIndep_iff.mp ((maskSubset_sublist I2 mask C.length).subset
          hv2)).2.1 ((maskSubset_sublist C m1 0).subset hv1)
    have hcand2_len : (C_in ++ J).length = Sopt.card := by
      rw [← List.toFinset_card_of_nodup hcand2_nd]
      refine Finset.card_bij (fun v hv => ⟨v, by
        rcases List.mem_append.mp (List.mem_toFinset.mp hv) with h1 | h2
        · exact hCV v ((maskSubset_sublist C m1 0).subset h1)
        · exact ((hJ_mem v).mp h2).1⟩) ?_ ?_ ?_
      · intro v hv
        have hv' := List.mem_toFinset.mp hv
        have hvG : v ∈ G.vertices := by
          rcases List.mem_append.mp hv' with h1 | h2
          · exact hCV v ((maskSubset_sublist C m1 0).subset h1)
          · exact ((hJ_mem v).mp h2).1
        have : (⟨v, hvG⟩ : {u // u ∈ G.vertices}) ∈
            {w : {u // u ∈ G.vertices} | w.1 ∈ C_in ++ J} := hv'
        rwa [hcand2_set, Finset.mem_coe] at this
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro v hv
        have : v ∈ {w : {u // u ∈ G.vertices} | w.1 ∈ C_in ++ J} := by
          rw [hcand2_set]; exact hv
        exact ⟨v.1, List.mem_toFinset.mpr this, Subtype.ext rfl⟩
    have hhit := (hall mask hmask_lt (by rwa [hmask_Cout])).2 (by rwa [hmask_Cout])
    rw [hmask_Cin, hmask_Cout] at hhit
    have hle_out : Sopt.card ≤
        (fptasStep^[2 ^ (C.length * (M + 1))]
          ((((G, C), M), 0), greedyShrinkFVS G G.distinctVertices)).2.length :=
      hcand2_len ▸ hhit hcand2_min
    rw [hopt_eq]
    have : (M - 1) * Sopt.card ≤ M * Sopt.card := Nat.mul_le_mul_right _ (by omega)
    exact this.trans (Nat.mul_le_mul_left M hle_out)
  · -- Large `I2`: `|I2| > C.length * M`, so `X := |C_in| + |I2| ≥ max(opt, M * |C|)`!
    push Not at hI2_le
    rw [hopt_eq]
    set X := C_in.length + I2.length
    have hX_ge_MC : C.length * M ≤ X := by omega
    have hstep1 : M * X ≤ M * (fptasStep^[2 ^ (C.length * (M + 1))]
        ((((G, C), M), 0), greedyShrinkFVS G G.distinctVertices)).2.length + M * C.length := by
      have : X ≤ (fptasStep^[2 ^ (C.length * (M + 1))]
          ((((G, C), M), 0), greedyShrinkFVS G G.distinctVertices)).2.length + C.length := by omega
      exact (Nat.mul_le_mul_left M this).trans_eq (Nat.mul_add M _ C.length)
    have hMX_eq : M * X = (M - 1) * X + X := by
      have : M = (M - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have hopt_mul : (M - 1) * Sopt.card ≤ (M - 1) * X := Nat.mul_le_mul_left _ hopt_le_sum
    have hMC_comm : M * C.length = C.length * M := Nat.mul_comm _ _
    omega

/-! ### Running time of `fptasMaxMinFVS` and proof of Theorem 4 -/

private theorem computableInPolyTime_fptasStep :
    ComputableInPolyTime fptasStep encFPTASState encFPTASState := by
  have hG : ComputableInPolyTime (fun s : FPTASState => s.1.1.1.1) encFPTASState encGraph := by
    fun_prop
  have hC : ComputableInPolyTime (fun s : FPTASState => s.1.1.1.2)
      encFPTASState (encList encNat) := by fun_prop
  have hM : ComputableInPolyTime (fun s : FPTASState => s.1.1.2) encFPTASState encUnary := by
    fun_prop
  have hmask : ComputableInPolyTime (fun s : FPTASState => s.1.2) encFPTASState encNat := by
    fun_prop
  have hbest : ComputableInPolyTime (fun s : FPTASState => s.2)
      encFPTASState (encList encNat) := by fun_prop
  have hCin : ComputableInPolyTime (fun s : FPTASState => maskSubset s.1.1.1.2 s.1.2 0)
      encFPTASState (encList encNat) :=
    computableInPolyTime_maskSubset.comp ((hC.prod hmask).prod (const 0))
  have hCout : ComputableInPolyTime (fun s : FPTASState => maskSubsetCompl s.1.1.1.2 s.1.2 0)
      encFPTASState (encList encNat) :=
    computableInPolyTime_maskSubsetCompl.comp ((hC.prod hmask).prod (const 0))
  have hacyc : ComputableInPolyTime
      (fun s : FPTASState => isAcyclicBool s.1.1.1.1 (maskSubsetCompl s.1.1.1.2 s.1.2 0))
      encFPTASState encBool :=
    computableInPolyTime_isAcyclicBool.comp (hG.prod hCout)
  have hI2 : ComputableInPolyTime
      (fun s : FPTASState =>
        highDegIndep s.1.1.1.1 s.1.1.1.2 (maskSubsetCompl s.1.1.1.2 s.1.2 0))
      encFPTASState (encList encNat) :=
    computableInPolyTime_highDegIndep.comp ((hG.prod hC).prod hCout)
  have hcand1 : ComputableInPolyTime
      (fun s : FPTASState =>
        greedyShrinkFVS s.1.1.1.1
          (maskSubset s.1.1.1.2 s.1.2 0 ++
            highDegIndep s.1.1.1.1 s.1.1.1.2 (maskSubsetCompl s.1.1.1.2 s.1.2 0)))
      encFPTASState (encList encNat) :=
    computableInPolyTime_greedyShrinkFVS.comp (hG.prod (listAppend' hCin hI2))
  have hbest1 : ComputableInPolyTime
      (fun s : FPTASState =>
        let c1 := greedyShrinkFVS s.1.1.1.1
          (maskSubset s.1.1.1.2 s.1.2 0 ++
            highDegIndep s.1.1.1.1 s.1.1.1.2 (maskSubsetCompl s.1.1.1.2 s.1.2 0))
        if s.2.length < c1.length then c1 else s.2)
      encFPTASState (encList encNat) :=
    (ite' (unary_lt.comp (((length_list encNat).comp hbest).prod
      ((length_list encNat).comp hcand1)))
      hcand1 hbest).of_enc_eq fun _ => congrArg (encList encNat) (by simp)
  have hClen : ComputableInPolyTime (fun s : FPTASState => s.1.1.1.2.length)
      encFPTASState encUnary := (length_list encNat).comp hC
  have hle : ComputableInPolyTime
      (fun s : FPTASState =>
        decide ((highDegIndep s.1.1.1.1 s.1.1.1.2 (maskSubsetCompl s.1.1.1.2 s.1.2 0)).length ≤
          s.1.1.1.2.length * s.1.1.2))
      encFPTASState encBool :=
    unary_le.comp (((length_list encNat).comp hI2).prod (unary_mul.comp (hClen.prod hM)))
  have hJ : ComputableInPolyTime
      (fun s : FPTASState =>
        maskSubset (highDegIndep s.1.1.1.1 s.1.1.1.2 (maskSubsetCompl s.1.1.1.2 s.1.2 0))
          s.1.2 s.1.1.1.2.length)
      encFPTASState (encList encNat) :=
    computableInPolyTime_maskSubset.comp ((hI2.prod hmask).prod hClen)
  have hcand2 : ComputableInPolyTime
      (fun s : FPTASState =>
        maskSubset s.1.1.1.2 s.1.2 0 ++
          maskSubset (highDegIndep s.1.1.1.1 s.1.1.1.2 (maskSubsetCompl s.1.1.1.2 s.1.2 0))
            s.1.2 s.1.1.1.2.length)
      encFPTASState (encList encNat) := listAppend' hCin hJ
  have hcond2 : ComputableInPolyTime
      (fun s : FPTASState =>
        let c1 := greedyShrinkFVS s.1.1.1.1
          (maskSubset s.1.1.1.2 s.1.2 0 ++
            highDegIndep s.1.1.1.1 s.1.1.1.2 (maskSubsetCompl s.1.1.1.2 s.1.2 0))
        let b1 := if s.2.length < c1.length then c1 else s.2
        let c2 := maskSubset s.1.1.1.2 s.1.2 0 ++
          maskSubset (highDegIndep s.1.1.1.1 s.1.1.1.2 (maskSubsetCompl s.1.1.1.2 s.1.2 0))
            s.1.2 s.1.1.1.2.length
        isMinimalFVSBool s.1.1.1.1 c2 && decide (b1.length < c2.length))
      encFPTASState encBool :=
    bool_and' (computableInPolyTime_isMinimalFVSBool.comp (hG.prod hcand2))
      (unary_lt.comp (((length_list encNat).comp hbest1).prod ((length_list encNat).comp hcand2)))
  have hnext : ComputableInPolyTime
      (fun s : FPTASState => fptasCand s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2 s.2)
      encFPTASState (encList encNat) :=
    (ite' hacyc (ite' hle (ite' hcond2 hcand2 hbest1) hbest1) hbest).of_enc_eq fun s =>
      congrArg (encList encNat) (by unfold fptasCand; simp)
  have hfst : ComputableInPolyTime (fun s : FPTASState => (s.1.1, s.1.2 + 1))
      encFPTASState (encPair encFPTASIn encNat) := by
    exact ((fst encFPTASIn encNat).comp (fst _ _)).prod (binary_add.comp (hmask.prod (const 1)))
  exact (hfst.prod hnext).of_enc_eq fun _ => rfl

private lemma length_encList_of_mem_C_or_V {G : Graph} {C l : List ℕ}
    (hmem : ∀ v ∈ l, v ∈ C ∨ v ∈ G.vertices) :
    (encList encNat l).length ≤
      (2 * ((encList encNat C).length + (encGraph G).length) + 2) * l.length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a as ih =>
    have ha : (encNat a).length ≤ (encList encNat C).length + (encGraph G).length := by
      rcases hmem a List.mem_cons_self with hC | hV
      · exact (length_le_encList_of_mem encNat hC).trans (Nat.le_add_right _ _)
      · have h1 := length_le_encList_of_mem encNat hV
        have h2 : (encList encNat G.vertices).length ≤ (encGraph G).length := by
          rw [encGraph_apply, length_encPair]; dsimp only; omega
        omega
    have htail := ih (fun v hv => hmem v (List.mem_cons_of_mem a hv))
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

private theorem computableInO_fptasGivenVC :
    ∃ d : ℕ, ComputableInO fptasGivenVC encFPTASIn (encList encNat)
      (fun p => 2 ^ (p.1.2.length * (p.2 + 1)) * ((encFPTASIn p).length + 1) ^ d)
      (fun p => 2 ^ (p.1.2.length * (p.2 + 1)) * ((encFPTASIn p).length + 1) ^ d) := by
  obtain ⟨ds, _, hstep⟩ := computableInPolyTime_fptasStep.exists_degree
  obtain ⟨dn, _, hn⟩ := (show ComputableInPolyTime
    (fun p : (Graph × List ℕ) × ℕ => 2 ^ (p.1.2.length * (p.2 + 1))) encFPTASIn encNat by
      have hClen : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.length)
          encFPTASIn encUnary := (length_list encNat).comp ((snd _ _).comp (fst _ _))
      have hM1 : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2 + 1)
          encFPTASIn encUnary := unary_add.comp ((snd _ _).prod (const 1))
      exact binary_two_pow.comp (unary_mul.comp (hClen.prod hM1))).exists_degree
  obtain ⟨di, _, hi⟩ := (show ComputableInPolyTime
    (fun p : (Graph × List ℕ) × ℕ => ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))
    encFPTASIn encFPTASState by
      have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1)
          encFPTASIn encGraph := (fst _ _).comp (fst _ _)
      have hinit : ComputableInPolyTime
          (fun p : (Graph × List ℕ) × ℕ => greedyShrinkFVS p.1.1 p.1.1.distinctVertices)
          encFPTASIn (encList encNat) :=
        computableInPolyTime_greedyShrinkFVS.comp
          (hG.prod (Graph.computableInPolyTime_distinctVertices.comp hG))
      exact (id'.prod (const 0)).prod hinit).exists_degree
  obtain ⟨da, _, ha⟩ := (show ComputableInPolyTime (fun s : FPTASState => s.2)
    encFPTASState (encList encNat) by fun_prop).exists_degree
  let B : ((Graph × List ℕ) × ℕ) → ℕ := fun p =>
    2 * (2 * (encFPTASIn p).length + (p.1.2.length * (p.2 + 1) + 1) + 2) +
    (2 * ((encList encNat p.1.2).length + (encGraph p.1.1).length) + 2) *
      (p.1.2.length + p.1.1.distinctVertices.length) + 2
  have hstate : ∀ p (k : ℕ), k ≤ 2 ^ (p.1.2.length * (p.2 + 1)) →
      (encFPTASState (fptasStep^[k] ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))).length
        ≤ B p := by
    intro p k hk
    obtain ⟨hfst, hsub, hlen⟩ := fptasStep_iter_basic p k
    have hk_len : (encNat k).length ≤ p.1.2.length * (p.2 + 1) + 1 :=
      (length_encNat_mono hk).trans_eq (length_encNat_two_pow _)
    have hbest_len : (encList encNat (fptasStep^[k]
        ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices)).2).length ≤
        (2 * ((encList encNat p.1.2).length + (encGraph p.1.1).length) + 2) *
          (p.1.2.length + p.1.1.distinctVertices.length) :=
      (length_encList_of_mem_C_or_V hsub).trans (Nat.mul_le_mul_left _ hlen)
    rw [encFPTASState, length_encPair, hfst, length_encPair]
    dsimp only [B]
    omega
  have hround : ∀ p (k : ℕ), k ≤ 2 ^ (p.1.2.length * (p.2 + 1)) →
      ((encFPTASState (fptasStep^[k]
        ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))).length + 1) ^ ds ≤
      (B p + 1) ^ ds := fun p k hk =>
    Nat.pow_le_pow_left (Nat.add_le_add_right (hstate p k hk) 1) ds
  have hit := ha.inO.comp (ComputableInO.iterate hn.inO hi.inO hstep.inO hround hround hstate)
  have hBpoly : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encFPTASIn p).length) B := by
    have hG : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encFPTASIn p).length)
        (fun p => (encGraph p.1.1).length) :=
      ((fst encGraph (encList encNat)).comp (fst _ _)).polyBounded_length
    have hC : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encFPTASIn p).length)
        (fun p => (encList encNat p.1.2).length) :=
      ((snd encGraph (encList encNat)).comp (fst _ _)).polyBounded_length
    have hClen : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encFPTASIn p).length)
        (fun p => p.1.2.length) :=
      ((length_list encNat).comp ((snd _ _).comp (fst _ _))).polyBounded
    have hM : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encFPTASIn p).length)
        (fun p => p.2) := (snd (encPair encGraph (encList encNat)) encUnary).polyBounded
    have hV : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encFPTASIn p).length)
        (fun p => p.1.1.distinctVertices.length) :=
      ((length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp ((fst _ _).comp (fst _ _)))).polyBounded
    dsimp only [B]
    growth_poly
  have hpoly : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encFPTASIn p).length)
      (fun p => ((encFPTASIn p).length + 1) ^ dn + ((encFPTASIn p).length + 1) ^ di +
        (B p + 1) ^ da +
        2 * ((B p + 1) ^ ds + B p + (p.1.2.length * (p.2 + 1) + 2) ^ 2)) := by
    have hClen : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encFPTASIn p).length)
        (fun p => p.1.2.length) :=
      ((length_list encNat).comp ((snd _ _).comp (fst _ _))).polyBounded
    have hM : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encFPTASIn p).length)
        (fun p => p.2) := (snd (encPair encGraph (encList encNat)) encUnary).polyBounded
    growth_poly
  obtain ⟨Cp, E, hCp⟩ := hpoly.exists_le
  refine ⟨E, (hit.of_enc_eq (g := fptasGivenVC) (encC := encList encNat) fun _ => rfl).mono
    (Cp + 1) (fun p => ?_) (fun p => ?_)⟩
  · have hP := hCp p
    have hst_end := hstate p (2 ^ (p.1.2.length * (p.2 + 1))) le_rfl
    have ha_end : ((encFPTASState (fptasStep^[2 ^ (p.1.2.length * (p.2 + 1))]
        ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))).length + 1) ^ da ≤
        (B p + 1) ^ da := Nat.pow_le_pow_left (Nat.add_le_add_right hst_end 1) da
    have hlen_n : (encNat (2 ^ (p.1.2.length * (p.2 + 1)))).length + 1 ≤
        p.1.2.length * (p.2 + 1) + 2 := by
      rw [length_encNat_two_pow]
    have hsq : ((encNat (2 ^ (p.1.2.length * (p.2 + 1)))).length + 1) ^ 2 ≤
        (p.1.2.length * (p.2 + 1) + 2) ^ 2 := Nat.pow_le_pow_left hlen_n 2
    have h2pos : 1 ≤ 2 ^ (p.1.2.length * (p.2 + 1)) := Nat.one_le_two_pow
    have hstep_cnt : 2 ^ (p.1.2.length * (p.2 + 1)) + 1 ≤
        2 * 2 ^ (p.1.2.length * (p.2 + 1)) := by omega
    have h1 : ((encFPTASIn p).length + 1) ^ dn + ((encFPTASIn p).length + 1) ^ di +
        ((encFPTASState (fptasStep^[2 ^ (p.1.2.length * (p.2 + 1))]
          ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))).length + 1) ^ da ≤
        2 ^ (p.1.2.length * (p.2 + 1)) *
          (((encFPTASIn p).length + 1) ^ dn + ((encFPTASIn p).length + 1) ^ di +
            (B p + 1) ^ da) :=
      (by omega : _ ≤ _).trans (Nat.le_mul_of_pos_left _ h2pos)
    have h2 : (2 ^ (p.1.2.length * (p.2 + 1)) + 1) *
        ((B p + 1) ^ ds + B p + ((encNat (2 ^ (p.1.2.length * (p.2 + 1)))).length + 1) ^ 2) ≤
        2 ^ (p.1.2.length * (p.2 + 1)) *
          (2 * ((B p + 1) ^ ds + B p + (p.1.2.length * (p.2 + 1) + 2) ^ 2)) := by
      have hm := Nat.mul_le_mul hstep_cnt
        (Nat.add_le_add_left hsq ((B p + 1) ^ ds + B p))
      exact hm.trans_eq (by ring)
    have hcomb := Nat.add_le_add h1 h2
    rw [← Nat.mul_add] at hcomb
    have hbound : ((encFPTASIn p).length + 1) ^ dn + ((encFPTASIn p).length + 1) ^ di +
        (2 ^ (p.1.2.length * (p.2 + 1)) + 1) *
          ((B p + 1) ^ ds + B p + ((encNat (2 ^ (p.1.2.length * (p.2 + 1)))).length + 1) ^ 2) +
        ((encFPTASState (fptasStep^[2 ^ (p.1.2.length * (p.2 + 1))]
          ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))).length + 1) ^ da ≤
        Cp * (2 ^ (p.1.2.length * (p.2 + 1)) * ((encFPTASIn p).length + 1) ^ E) := by
      have hrearr : ((encFPTASIn p).length + 1) ^ dn + ((encFPTASIn p).length + 1) ^ di +
          (2 ^ (p.1.2.length * (p.2 + 1)) + 1) *
            ((B p + 1) ^ ds + B p + ((encNat (2 ^ (p.1.2.length * (p.2 + 1)))).length + 1) ^ 2) +
          ((encFPTASState (fptasStep^[2 ^ (p.1.2.length * (p.2 + 1))]
            ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))).length + 1) ^ da =
          ((encFPTASIn p).length + 1) ^ dn + ((encFPTASIn p).length + 1) ^ di +
          ((encFPTASState (fptasStep^[2 ^ (p.1.2.length * (p.2 + 1))]
            ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))).length + 1) ^ da +
          (2 ^ (p.1.2.length * (p.2 + 1)) + 1) *
            ((B p + 1) ^ ds + B p + ((encNat (2 ^ (p.1.2.length * (p.2 + 1)))).length + 1) ^ 2) :=
        by omega
      rw [hrearr]
      exact (hcomb.trans (Nat.mul_le_mul_left _ hP)).trans_eq (by ring)
    have hCp1 : Cp * (2 ^ (p.1.2.length * (p.2 + 1)) * ((encFPTASIn p).length + 1) ^ E) ≤
        (Cp + 1) * (2 ^ (p.1.2.length * (p.2 + 1)) * ((encFPTASIn p).length + 1) ^ E + 1) :=
      (Nat.mul_le_mul_right _ (Nat.le_succ Cp)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    exact hbound.trans hCp1
  · have hP := hCp p
    have hst_end := hstate p (2 ^ (p.1.2.length * (p.2 + 1))) le_rfl
    have ha_end : ((encFPTASState (fptasStep^[2 ^ (p.1.2.length * (p.2 + 1))]
        ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))).length + 1) ^ da ≤
        (B p + 1) ^ da := Nat.pow_le_pow_left (Nat.add_le_add_right hst_end 1) da
    have hlen_n : (encNat (2 ^ (p.1.2.length * (p.2 + 1)))).length ≤
        (p.1.2.length * (p.2 + 1) + 2) ^ 2 := by
      rw [length_encNat_two_pow]
      nlinarith
    have h2pos : 1 ≤ 2 ^ (p.1.2.length * (p.2 + 1)) := Nat.one_le_two_pow
    have hsp : ((encFPTASIn p).length + 1) ^ dn + ((encFPTASIn p).length + 1) ^ di +
        (B p + 1) ^ ds + B p + (encNat (2 ^ (p.1.2.length * (p.2 + 1)))).length +
        ((encFPTASState (fptasStep^[2 ^ (p.1.2.length * (p.2 + 1))]
          ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))).length + 1) ^ da ≤
        ((encFPTASIn p).length + 1) ^ dn + ((encFPTASIn p).length + 1) ^ di + (B p + 1) ^ da +
          2 * ((B p + 1) ^ ds + B p + (p.1.2.length * (p.2 + 1) + 2) ^ 2) := by omega
    have hbound : ((encFPTASIn p).length + 1) ^ dn + ((encFPTASIn p).length + 1) ^ di +
        (B p + 1) ^ ds + B p + (encNat (2 ^ (p.1.2.length * (p.2 + 1)))).length +
        ((encFPTASState (fptasStep^[2 ^ (p.1.2.length * (p.2 + 1))]
          ((p, 0), greedyShrinkFVS p.1.1 p.1.1.distinctVertices))).length + 1) ^ da ≤
        Cp * (2 ^ (p.1.2.length * (p.2 + 1)) * ((encFPTASIn p).length + 1) ^ E) := by
      calc _ ≤ Cp * ((encFPTASIn p).length + 1) ^ E := hsp.trans hP
        _ ≤ 2 ^ (p.1.2.length * (p.2 + 1)) * (Cp * ((encFPTASIn p).length + 1) ^ E) :=
            Nat.le_mul_of_pos_left _ h2pos
        _ = Cp * (2 ^ (p.1.2.length * (p.2 + 1)) * ((encFPTASIn p).length + 1) ^ E) := by ring
    exact hbound.trans
      ((Nat.mul_le_mul_right _ (Nat.le_succ Cp)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))

/-- Uniform-degree FPT runtime certificate for `fptasMaxMinFVS M`: there exists a single constant
`c : ℕ` independent of `M` such that `fptasMaxMinFVS M` runs in time
`O(2 ^ (vc(G) * (M + 1)) * (|enc(G)| + 1) ^ c)`. -/
theorem computableInTimeO_fptasMaxMinFVS :
    ∃ c : ℕ, ∀ M : ℕ,
      ComputableInTimeO (fptasMaxMinFVS M) encGraph (encList encNat)
        (fun G => (2 : ℝ) ^ ((G.vertexCoverNum * (M + 1) : ℕ) : ℝ) *
          ((encGraph G).length + 1) ^ c) := by
  obtain ⟨E, hvc_time⟩ := computableInTimeO_findMinVertexCover
  obtain ⟨t_vc, C_vc, hvc_inO, hvc_bound⟩ := hvc_time.exists_computableInO
  obtain ⟨df, hf_inO⟩ := computableInO_fptasGivenVC
  obtain ⟨d_id, _, hid⟩ := (ComputableInPolyTime.id' (encIn := encGraph)).exists_degree
  obtain ⟨Cv, Dv, hv_poly⟩ :=
    ((length_list encNat).comp Graph.computableInPolyTime_distinctVertices).polyBounded.exists_le
  let c : ℕ := max (max E (max d_id 1)) ((Dv + 1) * df)
  refine ⟨c, fun M => ?_⟩
  have hprep : ComputableInO (fun G : Graph => ((G, findMinVertexCover G), M))
      encGraph encFPTASIn
      (fun G => ((encGraph G).length + 1) ^ d_id + t_vc G + (encGraph G).length)
      (fun G => ((encGraph G).length + 1) ^ d_id + t_vc G + (encGraph G).length) :=
    (hid.inO.prod hvc_inO).prod (ComputableInO.const M)
  have hcomp := hf_inO.comp hprep
  let K : ℕ := 4 * Cv + M + 12
  let Mtot : ℕ := 2 + 2 * C_vc + K ^ df
  refine (ComputableInTimeO.of_computableInO (f := fptasMaxMinFVS M)
    (T := fun G => (Mtot : ℝ) * ((2 : ℝ) ^ ((G.vertexCoverNum * (M + 1) : ℕ) : ℝ) *
      ((encGraph G).length + 1) ^ c)) hcomp fun G => ?_).mono Mtot
    (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)) (fun _ => by positivity)
  set C := findMinVertexCover G
  obtain ⟨_, hCV, _, hClen⟩ := findMinVertexCover_spec G
  change C.length = G.vertexCoverNum at hClen
  have hvc_le_V : G.vertexCoverNum ≤ G.distinctVertices.length := by
    have hmem := Graph.vertexCoverNum_mem_VertexCover G
    have hle := (mem_VertexCover_iff_exists_card_le.mp hmem).1
    rwa [← Graph.length_distinctVertices] at hle
  have hClen_enc : (encList encNat C).length ≤
      (2 * (encGraph G).length + 2) * G.distinctVertices.length := by
    have hstep : ∀ l : List ℕ, (∀ v ∈ l, v ∈ G.vertices) →
        (encList encNat l).length ≤ (2 * (encGraph G).length + 2) * l.length := by
      intro l
      induction l with
      | nil => intro _; simp [encList_nil]
      | cons a as ih =>
        intro hmem
        have ha : (encNat a).length ≤ (encGraph G).length := by
          calc (encNat a).length ≤ (encList encNat G.vertices).length :=
                length_le_encList_of_mem encNat (hmem a List.mem_cons_self)
            _ ≤ (encGraph G).length := by rw [encGraph_apply, length_encPair]; dsimp only; omega
        have htail := ih (fun v hv => hmem v (List.mem_cons_of_mem a hv))
        simp only [encList_cons, List.length_append, length_frame, List.length_cons]
        nlinarith
    exact (hstep C hCV).trans (Nat.mul_le_mul_left _ (by omega))
  have hV_le : G.distinctVertices.length ≤ Cv * ((encGraph G).length + 1) ^ Dv := hv_poly G
  have hCenc_poly :
      (encList encNat C).length ≤ 2 * Cv * ((encGraph G).length + 1) ^ (Dv + 1) := by
    calc (encList encNat C).length
        ≤ 2 * ((encGraph G).length + 1) * G.distinctVertices.length := by omega
      _ ≤ 2 * ((encGraph G).length + 1) * (Cv * ((encGraph G).length + 1) ^ Dv) :=
          Nat.mul_le_mul_left _ hV_le
      _ = 2 * Cv * ((encGraph G).length + 1) ^ (Dv + 1) := by rw [pow_succ']; ring
  have hposDv1 : 1 ≤ ((encGraph G).length + 1) ^ (Dv + 1) :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlin_Dv1 : (encGraph G).length + 1 ≤ ((encGraph G).length + 1) ^ (Dv + 1) := by
    calc (encGraph G).length + 1 = ((encGraph G).length + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((encGraph G).length + 1) ^ (Dv + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le Dv))
  have hIn_len : (encFPTASIn ((G, C), M)).length + 1 ≤
      K * ((encGraph G).length + 1) ^ (Dv + 1) := by
    rw [encFPTASIn, length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate, K]
    nlinarith
  have hIn_pow : ((encFPTASIn ((G, C), M)).length + 1) ^ df ≤
      K ^ df * ((encGraph G).length + 1) ^ c := by
    calc ((encFPTASIn ((G, C), M)).length + 1) ^ df
        ≤ (K * ((encGraph G).length + 1) ^ (Dv + 1)) ^ df := Nat.pow_le_pow_left hIn_len df
      _ = K ^ df * (((encGraph G).length + 1) ^ (Dv + 1)) ^ df := Nat.mul_pow _ _ df
      _ = K ^ df * ((encGraph G).length + 1) ^ ((Dv + 1) * df) := by rw [← pow_mul]
      _ ≤ K ^ df * ((encGraph G).length + 1) ^ c :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  have ht_vc_nat : t_vc G ≤
    C_vc * (2 ^ G.vertexCoverNum * ((encGraph G).length + 1) ^ E) + C_vc := by
    have hr := hvc_bound G
    rw [Real.rpow_natCast] at hr
    exact_mod_cast hr
  have h2vc_le : 2 ^ G.vertexCoverNum ≤ 2 ^ (G.vertexCoverNum * (M + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
  have hpowE : ((encGraph G).length + 1) ^ E ≤ ((encGraph G).length + 1) ^ c :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hpowId : ((encGraph G).length + 1) ^ d_id ≤ ((encGraph G).length + 1) ^ c :=
    Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
  have hpow1 : (encGraph G).length ≤ ((encGraph G).length + 1) ^ c := by
    calc (encGraph G).length ≤ ((encGraph G).length + 1) ^ 1 := by simp
      _ ≤ ((encGraph G).length + 1) ^ c :=
          Nat.pow_le_pow_right (Nat.succ_pos _)
            (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
  set B := 2 ^ (G.vertexCoverNum * (M + 1)) * ((encGraph G).length + 1) ^ c
  have hB_pos : 1 ≤ B :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _))
  have h2pos : 1 ≤ 2 ^ (G.vertexCoverNum * (M + 1)) := Nat.one_le_two_pow
  have hterm1 : ((encGraph G).length + 1) ^ d_id ≤ B :=
    hpowId.trans (Nat.le_mul_of_pos_left _ h2pos)
  have hterm2 : (encGraph G).length ≤ B :=
    hpow1.trans (Nat.le_mul_of_pos_left _ h2pos)
  have hterm3 : t_vc G ≤ (2 * C_vc) * B := by
    have hmul1 : 2 ^ G.vertexCoverNum * ((encGraph G).length + 1) ^ E ≤ B :=
      Nat.mul_le_mul h2vc_le hpowE
    calc t_vc G ≤ C_vc * B + C_vc :=
          ht_vc_nat.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C_vc hmul1) C_vc)
      _ ≤ C_vc * B + C_vc * B := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hB_pos) _
      _ = (2 * C_vc) * B := by ring
  have hterm4 : 2 ^ (C.length * (M + 1)) * ((encFPTASIn ((G, C), M)).length + 1) ^ df ≤
      K ^ df * B := by
    rw [hClen]
    have hmul := Nat.mul_le_mul_left (2 ^ (G.vertexCoverNum * (M + 1))) hIn_pow
    exact hmul.trans_eq (by dsimp only [B]; ring)
  have hnat_tot :
      ((encGraph G).length + 1) ^ d_id + t_vc G + (encGraph G).length +
        2 ^ (C.length * (M + 1)) * ((encFPTASIn ((G, C), M)).length + 1) ^ df ≤ Mtot * B := by
    have hsum : Mtot * B = B + B + (2 * C_vc) * B + K ^ df * B := by dsimp only [Mtot]; ring
    rw [hsum]
    omega
  have hcast : ((Mtot * B : ℕ) : ℝ) =
      (Mtot : ℝ) * ((2 : ℝ) ^ ((G.vertexCoverNum * (M + 1) : ℕ) : ℝ) *
        ((encGraph G).length + 1) ^ c) := by
    dsimp only [B]
    rw [Real.rpow_natCast]
    push_cast
    ring
  exact (Nat.cast_le.mpr hnat_tot).trans_eq hcast

/-- **Theorem 4 (`thmintro:mmfvsvcapx`, `main.tex:252-257`)**: for every fixed `ε > 0`, there is an
algorithm for **Max Min FVS** running in time `O(2 ^ (4 * vc(G) / ε) * (|enc(G)| + 1) ^ c)` (with
uniform polynomial exponent `c` independent of `ε`) that returns a duplicate-free minimal feedback
vertex set of size at least `(1 - ε) * opt(G)`. -/
theorem theorem_4_fptas_mmfvs_vc :
    ∃ c : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ alg : Graph → List ℕ,
        ComputableInTimeO alg encGraph (encList encNat)
          (fun G => (2 : ℝ) ^ (4 * (G.vertexCoverNum : ℝ) / ε) *
            ((encGraph G).length + 1) ^ c) ∧
        ∀ G : Graph,
          IsMinimalFVSList G (alg G) ∧
          (alg G).Nodup ∧
          (1 - ε) * (graphOptFVS G : ℝ) ≤ ((alg G).length : ℝ) := by
  obtain ⟨c_fpt, hfpt⟩ := computableInTimeO_fptasMaxMinFVS
  have hgreedy_pt :
      ComputableInPolyTime (fun G : Graph => greedyShrinkFVS G G.distinctVertices)
        encGraph (encList encNat) :=
    computableInPolyTime_greedyShrinkFVS.comp (id'.prod Graph.computableInPolyTime_distinctVertices)
  obtain ⟨d_g, _, hg_deg⟩ := hgreedy_pt.exists_degree
  refine ⟨max c_fpt d_g, fun ε hε => ?_⟩
  by_cases hε1 : 1 ≤ ε
  · refine ⟨fun G => greedyShrinkFVS G G.distinctVertices, ?_, fun G => ?_⟩
    · refine (ComputableInTimeO.of_computableInO hg_deg.inO
        (T := fun G => ((encGraph G).length + 1 : ℝ) ^ d_g) fun G => by
          exact_mod_cast le_rfl).mono 1 (fun G => ?_) (fun _ => by positivity)
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * (G.vertexCoverNum : ℝ) / ε) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hpow_le : ((encGraph G).length + 1 : ℝ) ^ d_g ≤
          ((encGraph G).length + 1 : ℝ) ^ max c_fpt d_g :=
        pow_le_pow_right₀ (by linarith) (le_max_right _ _)
      have hpow_nn : (0 : ℝ) ≤ ((encGraph G).length + 1 : ℝ) ^ max c_fpt d_g := by positivity
      nlinarith
    · refine ⟨greedyShrinkFVS_isMinimalFVSList G
        (fun v hv => Graph.mem_distinctVertices.mp hv) ?_,
        greedyShrinkFVS_nodup G G.distinctVertices, ?_⟩
      · rw [SimpleGraph.isFeedbackVertexSet_iff]
        apply SimpleGraph.IsAcyclic.of_card_le_two
        have hemp : ({v : {u // u ∈ G.vertices} | v.1 ∈ G.distinctVertices})ᶜ = ∅ := by
          ext v; simp [Graph.mem_distinctVertices, v.2]
        rw [hemp]
        simp
      · have hneg : (1 - ε) * (graphOptFVS G : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
        exact hneg.trans (Nat.cast_nonneg _)
  · push Not at hε1
    let M : ℕ := Nat.ceil (1 / ε)
    have hM_ge_inv : 1 / ε ≤ (M : ℝ) := Nat.le_ceil (1 / ε)
    have hM_ge1 : 1 ≤ M := by
      have h1 : (1 : ℝ) < (M : ℝ) :=
        lt_of_lt_of_le (by rw [lt_div_iff₀ hε]; linarith) hM_ge_inv
      exact_mod_cast h1.le
    have hM_lt : (M : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM1_le : (M + 1 : ℝ) ≤ 4 / ε := by
      have h1 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
      have : 4 / ε = 1 / ε + 3 * (1 / ε) := by ring
      linarith
    refine ⟨fptasMaxMinFVS M, ?_, fun G => ?_⟩
    · refine (hfpt M).mono 1 (fun G => ?_) (fun _ => by positivity)
      have hexp :
          ((G.vertexCoverNum * (M + 1) : ℕ) : ℝ) ≤ 4 * (G.vertexCoverNum : ℝ) / ε := by
        push_cast
        have hmul : (G.vertexCoverNum : ℝ) * ((M : ℝ) + 1) ≤
            (G.vertexCoverNum : ℝ) * (4 / ε) :=
          mul_le_mul_of_nonneg_left hM1_le (Nat.cast_nonneg _)
        have hrew : (G.vertexCoverNum : ℝ) * (4 / ε) = 4 * (G.vertexCoverNum : ℝ) / ε := by ring
        linarith
      have h2le : (2 : ℝ) ^ ((G.vertexCoverNum * (M + 1) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (4 * (G.vertexCoverNum : ℝ) / ε) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      have hpow_le : ((encGraph G).length + 1 : ℝ) ^ c_fpt ≤
          ((encGraph G).length + 1 : ℝ) ^ max c_fpt d_g :=
        pow_le_pow_right₀ (by linarith) (le_max_left _ _)
      have hmul := mul_le_mul h2le hpow_le (by positivity) (by positivity)
      linarith
    · obtain ⟨hmin, hnd, _, hmul⟩ := fptasMaxMinFVS_spec M G
      refine ⟨hmin, hnd, ?_⟩
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hcast : ((M - 1 : ℕ) : ℝ) * (graphOptFVS G : ℝ) ≤
          (M : ℝ) * ((fptasMaxMinFVS M G).length : ℝ) := by
        exact_mod_cast hmul hM_ge1
      rw [Nat.cast_sub hM_ge1, Nat.cast_one] at hcast
      have hMε : (1 - ε) * (M : ℝ) ≤ (M : ℝ) - 1 := by
        have h1 : (1 : ℝ) ≤ ε * (M : ℝ) := by
          have h := (div_le_iff₀ hε).mp hM_ge_inv
          linarith
        nlinarith
      have hprod : (1 - ε) * (M : ℝ) * (graphOptFVS G : ℝ) ≤
          (M : ℝ) * ((fptasMaxMinFVS M G).length : ℝ) :=
        (mul_le_mul_of_nonneg_right hMε (Nat.cast_nonneg _)).trans hcast
      have hmul_pos : (M : ℝ) * ((1 - ε) * (graphOptFVS G : ℝ)) ≤
          (M : ℝ) * ((fptasMaxMinFVS M G).length : ℝ) := by linarith
      exact le_of_mul_le_mul_left hmul_pos hM_pos

end FPTASAlgorithm

end Papers.arxiv_2208_01953
