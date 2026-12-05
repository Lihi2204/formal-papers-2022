module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.FringePattern
public import Papers.arxiv_2204_07676.Defs

import Mathlib.Data.Fintype.Prod

/-!
# Graph-Theoretic Fringe Pattern Constructions and Occurrence Bridges

Constructs concrete `FringePattern` objects in `PhylogeneticTree` for every height-`1`,
height-`2`, and overlapping height-`3` fringe pattern appearing in Fuchs–Liu–Yu (2024), proves
that `h.toPhylogeneticNetwork.fringeOccurrenceCount F` equals the corresponding forward-history
count on `ForwardHistory n`, and deduces orientation-flip invariance for every pattern count.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree

/-! ### 1. Concrete `FringePattern` Constructions (Heights 1, 2, and Overlapping Height 3) -/

/-- Height-`1` cherry pattern: a single branching event whose two outgoing
lineages are open leaves. -/
@[expose] def cherryPattern : FringePattern 2 := .branch .singleLineage 0

/-- Height-`1` trident pattern: a single reticulation event whose three
outgoing lineages are open leaves. -/
@[expose] def tridentPattern : FringePattern 3 := .reticDisj .singleLineage .singleLineage 0 0

/-- Height-`2` degenerate pattern `(a-i)` (Figure 3(a-i)). -/
@[expose] def patternA1 : FringePattern 3 := .branch cherryPattern 0

/-- Height-`2` degenerate pattern `(a-ii)` (Figure 3(a-ii)). -/
@[expose] def patternA2 : FringePattern 3 := .reticConn cherryPattern 0 1 (by decide)

/-- Height-`2` sporadic pattern `(b-i)` (Figure 3(b-i)). -/
@[expose] def patternB1 : FringePattern 4 := .reticDisj cherryPattern .singleLineage 0 0

/-- Height-`2` sporadic pattern `(b-ii)` (Figure 3(b-ii)). -/
@[expose] def patternB2 : FringePattern 4 := .branch tridentPattern 0

/-- Height-`2` sporadic pattern `(b-iii)` (Figure 3(b-iii)). -/
@[expose] def patternB3 : FringePattern 4 := .branch tridentPattern 2

/-- Height-`2` sporadic pattern `(b-iv)` (Figure 3(b-iv), Figure 4(a)). -/
@[expose] def patternB4 : FringePattern 4 := .reticConn tridentPattern 0 2 (by decide)

/-- Height-`2` sporadic pattern `(b-v)` (Figure 3(b-v)). -/
@[expose] def patternB5 : FringePattern 4 := .reticConn tridentPattern 0 1 (by decide)

/-- Height-`2` frequent pattern `(c-i)` (Figure 3(c-i)). -/
@[expose] def patternC1 : FringePattern 5 := .reticDisj tridentPattern .singleLineage 0 0

/-- Height-`2` frequent pattern `(c-ii)` (Figure 3(c-ii)). -/
@[expose] def patternC2 : FringePattern 5 := .reticDisj tridentPattern .singleLineage 2 0

/-- Height-`3` overlapping pattern for `(b-i)` (Figure 5(a)). -/
@[expose] def overlapB1Pattern : FringePattern 5 := .reticDisj cherryPattern cherryPattern 0 0

/-- Height-`3` overlapping pattern for `(c-i)` (Figure 6(a)). -/
@[expose] def overlapC1Pattern : FringePattern 7 :=
  .reticDisj tridentPattern tridentPattern 0 0

/-- Height-`3` overlapping pattern for `(c-ii)` (analogous to Figure 6(a) on middle lineages). -/
@[expose] def overlapC2Pattern : FringePattern 7 :=
  .reticDisj tridentPattern tridentPattern 2 2

/-! ### 2. Structural Vertex and Edge API on `h.toPhylogeneticNetwork` -/

section ForwardDAGHelpers

open ForwardHistory

private lemma srcRaw_eq_some_iff {n : ℕ} {l : Lineage} {u : RawVertex n} :
    srcRaw n l = some u ↔
      match u with
      | .branchNode e => l = (e.val, .b0) ∨ l = (e.val, .b1)
      | .reticLeft e => l = (e.val, .o0)
      | .reticRight e => l = (e.val, .o1)
      | .reticMid e => l = (e.val, .mid)
      | .root | .leaf _ => False := by
  rcases l with ⟨k, s⟩
  cases u with
  | root | leaf _ =>
    simp only [iff_false]; unfold srcRaw; split_ifs
    · cases s <;> simp
    · simp
  | branchNode e =>
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h <;> simp [srcRaw]⟩
    unfold srcRaw at h; split_ifs at h with hk
    cases s <;> simp only [Option.some.injEq, RawVertex.branchNode.injEq, reduceCtorEq] at h
    · exact Or.inl (Prod.ext (congrArg Fin.val h) rfl)
    · exact Or.inr (Prod.ext (congrArg Fin.val h) rfl)
  | reticLeft e =>
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h; simp [srcRaw]⟩
    unfold srcRaw at h; split_ifs at h with hk
    cases s <;> simp only [Option.some.injEq, RawVertex.reticLeft.injEq, reduceCtorEq] at h
    exact Prod.ext (congrArg Fin.val h) rfl
  | reticRight e =>
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h; simp [srcRaw]⟩
    unfold srcRaw at h; split_ifs at h with hk
    cases s <;> simp only [Option.some.injEq, RawVertex.reticRight.injEq, reduceCtorEq] at h
    exact Prod.ext (congrArg Fin.val h) rfl
  | reticMid e =>
    refine ⟨fun h ↦ ?_, fun h ↦ by cases h; simp [srcRaw]⟩
    unfold srcRaw at h; split_ifs at h with hk
    cases s <;> simp only [Option.some.injEq, RawVertex.reticMid.injEq, reduceCtorEq] at h
    exact Prod.ext (congrArg Fin.val h) rfl

private lemma rawEdge_from_iff {n : ℕ} (h : ForwardHistory n) (u v : ForwardVertex h) :
    h.rawEdge u.1 v.1 ↔
      match u.1 with
      | .root => v.1 = .branchNode ⟨0, by have := h.two_le; omega⟩
      | .leaf _ => False
      | .branchNode e => h.consumes (e.val, .b0) v ∨ h.consumes (e.val, .b1) v
      | .reticLeft e => v.1 = .reticMid e ∨ h.consumes (e.val, .o0) v
      | .reticRight e => v.1 = .reticMid e ∨ h.consumes (e.val, .o1) v
      | .reticMid e => h.consumes (e.val, .mid) v := by
  rcases u with ⟨ur, hur⟩; rcases v with ⟨vr, _⟩
  cases ur with
  | root =>
    cases vr with
    | root | reticMid _ => simp [rawEdge]
    | leaf _ => simp [rawEdge, srcRaw_eq_some_iff]
    | branchNode e =>
      dsimp [rawEdge]
      cases hev : h.events e with
      | initBranch => simp [Fin.ext_iff, (h.events_eq_initBranch_iff e).mp hev]
      | branch _ | retic _ _ =>
        have hne : e.val ≠ 0 := fun h0 ↦ by
          have := (h.events_eq_initBranch_iff e).mpr h0; rw [hev] at this; cases this
        simp [srcRaw_eq_some_iff, Fin.ext_iff, hne]
    | reticLeft e | reticRight e => dsimp [rawEdge]; cases h.events e <;> simp [srcRaw_eq_some_iff]
  | leaf _ =>
    cases vr with
    | root | reticMid _ => simp [rawEdge]
    | leaf _ => simp [rawEdge, srcRaw_eq_some_iff]
    | branchNode e | reticLeft e | reticRight e =>
      dsimp [rawEdge]; cases h.events e <;> simp [srcRaw_eq_some_iff]
  | branchNode e | reticMid e =>
    cases vr with
    | root | reticMid _ => simp [rawEdge, consumes]
    | leaf _ => simp [rawEdge, consumes, srcRaw_eq_some_iff]
    | branchNode e' | reticLeft e' | reticRight e' =>
      dsimp [rawEdge, consumes]; cases h.events e' <;> simp [srcRaw_eq_some_iff]
  | reticLeft e =>
    cases vr with
    | root => simp [rawEdge, consumes]
    | leaf _ => simp [rawEdge, consumes, srcRaw_eq_some_iff]
    | branchNode e' | reticLeft e' | reticRight e' =>
      dsimp [rawEdge, consumes]; cases h.events e' <;> simp [srcRaw_eq_some_iff]
    | reticMid e' =>
      simp only [rawEdge, consumes, RawVertex.reticLeft.injEq, reduceCtorEq, or_false,
        RawVertex.reticMid.injEq]
      exact ⟨fun ⟨_, h'⟩ ↦ h'.symm, fun h' ↦ ⟨h' ▸ hur, h'.symm⟩⟩
  | reticRight e =>
    cases vr with
    | root => simp [rawEdge, consumes]
    | leaf _ => simp [rawEdge, consumes, srcRaw_eq_some_iff]
    | branchNode e' | reticLeft e' | reticRight e' =>
      dsimp [rawEdge, consumes]; cases h.events e' <;> simp [srcRaw_eq_some_iff]
    | reticMid e' =>
      simp only [rawEdge, consumes, RawVertex.reticRight.injEq, reduceCtorEq, false_or,
        RawVertex.reticMid.injEq, or_false]
      exact ⟨fun ⟨_, h'⟩ ↦ h'.symm, fun h' ↦ ⟨h' ▸ hur, h'.symm⟩⟩

private lemma exists_adj_out_of_ne_leaf {n : ℕ} (h : ForwardHistory n) (v : ForwardVertex h)
    (hne : ∀ i : Fin n, v.1 ≠ .leaf i) : ∃ w : ForwardVertex h, h.rawEdge v.1 w.1 := by
  rcases v with ⟨vr, hvr⟩
  cases vr with
  | leaf i => exact (hne i rfl).elim
  | root =>
    have h0 : 0 < n - 1 := by have := h.two_le; omega
    let w : ForwardVertex h :=
      ⟨.branchNode ⟨0, h0⟩, by simp [isValidVertex, (h.events_eq_initBranch_iff ⟨0, h0⟩).mpr rfl]⟩
    exact ⟨w, (rawEdge_from_iff h ⟨.root, hvr⟩ w).mpr rfl⟩
  | branchNode e =>
    obtain ⟨w, hw, _⟩ := h.lineage_unique_consumer e .b0
      (EventRecord.validSlot_of_isBranch hvr (Or.inl rfl))
    exact ⟨w, (rawEdge_from_iff h ⟨.branchNode e, hvr⟩ w).mpr (Or.inl hw)⟩
  | reticLeft e =>
    exact ⟨⟨.reticMid e, hvr⟩, (rawEdge_from_iff h ⟨.reticLeft e, hvr⟩ ⟨.reticMid e, hvr⟩).mpr
      (Or.inl rfl)⟩
  | reticRight e =>
    exact ⟨⟨.reticMid e, hvr⟩, (rawEdge_from_iff h ⟨.reticRight e, hvr⟩ ⟨.reticMid e, hvr⟩).mpr
      (Or.inl rfl)⟩
  | reticMid e =>
    obtain ⟨w, hw, _⟩ := h.lineage_unique_consumer e .mid
      (EventRecord.validSlot_of_isRetic hvr (Or.inr (Or.inl rfl)))
    exact ⟨w, (rawEdge_from_iff h ⟨.reticMid e, hvr⟩ w).mpr hw⟩

private lemma isLeaf_toPhylogeneticNetwork_iff {n : ℕ} (h : ForwardHistory n)
    (v : ForwardVertex h) :
    h.toPhylogeneticNetwork.IsLeaf v ↔ ∃ i : Fin n, v.1 = .leaf i := by
  rw [PhylogeneticNetwork.isLeaf_iff]
  constructor
  · rintro ⟨_, hout⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨w, hw⟩ := exists_adj_out_of_ne_leaf h v hnot
    have hpos : 0 < h.toPhylogeneticNetwork.digraph.outDegree v := by
      rw [h.toPhylogeneticNetwork.digraph.outDegree_eq_card_filter, Finset.card_pos]
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h.toPhylogeneticNetwork_adj v w).mpr hw⟩⟩
    omega
  · rintro ⟨i, hi⟩
    have hout0 : h.toPhylogeneticNetwork.digraph.outDegree v = 0 := by
      rw [h.toPhylogeneticNetwork.digraph.outDegree_eq_card_filter, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro w _
      rw [h.toPhylogeneticNetwork_adj, rawEdge_from_iff]
      simp [hi]
    rcases h.toPhylogeneticNetwork.deg_dichotomy v with
        ⟨_, h1⟩ | hleaf | ⟨_, h2⟩ | ⟨_, h1⟩ <;> first | exact hleaf | omega

theorem isReticNode_toPhylogeneticNetwork_iff {n : ℕ} (h : ForwardHistory n)
    (v : ForwardVertex h) :
    h.toPhylogeneticNetwork.IsReticNode v ↔ ∃ e : Fin (n - 1), v.1 = .reticMid e := by
  rw [PhylogeneticNetwork.isReticNode_iff]
  constructor
  · rintro ⟨hin, _⟩
    have hlt : 1 < (Finset.univ.filter fun u : ForwardVertex h ↦
        h.toPhylogeneticNetwork.digraph.Adj u v).card := by
      rw [← h.toPhylogeneticNetwork.digraph.inDegree_eq_card_filter]; omega
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.toPhylogeneticNetwork_adj] at hu1 hu2
    rcases v with ⟨vr, hvr⟩
    cases vr with
    | reticMid e => exact ⟨e, rfl⟩
    | root => simp [rawEdge] at hu1
    | leaf i =>
      dsimp only [rawEdge] at hu1 hu2
      exfalso; apply hne; ext
      cases hsrc : srcRaw n (h.extLineages i) <;> simp_all
    | branchNode e =>
      dsimp only [rawEdge] at hu1 hu2
      exfalso; apply hne; ext
      cases hev : h.events e <;> simp_all
    | reticLeft e | reticRight e =>
      dsimp only [rawEdge] at hu1 hu2
      exfalso; apply hne; ext
      cases hev : h.events e <;> simp_all
  · rintro ⟨e, he⟩
    have hvr : h.isValidVertex (.reticMid e) = true := he ▸ v.2
    let uL : ForwardVertex h := ⟨.reticLeft e, hvr⟩
    let uR : ForwardVertex h := ⟨.reticRight e, hvr⟩
    have hne : uL ≠ uR := fun hc ↦ by cases congrArg Subtype.val hc
    have h2 : 2 ≤ h.toPhylogeneticNetwork.digraph.inDegree v := by
      rw [h.toPhylogeneticNetwork.digraph.inDegree_eq_card_filter]
      have hsub : {uL, uR} ⊆ Finset.univ.filter (fun u : ForwardVertex h ↦
          h.toPhylogeneticNetwork.digraph.Adj u v) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (h.toPhylogeneticNetwork_adj u v).mpr ?_⟩
        rcases hu with rfl | rfl <;> rw [rawEdge_from_iff] <;> exact Or.inl he
      exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
    rcases h.toPhylogeneticNetwork.deg_dichotomy v with
        ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | hret <;> first | exact hret | omega

theorem isTreeNode_toPhylogeneticNetwork_iff {n : ℕ} (h : ForwardHistory n)
    (v : ForwardVertex h) :
    h.toPhylogeneticNetwork.IsTreeNode v ↔
      (∃ e : Fin (n - 1), v.1 = .branchNode e) ∨
        (∃ e : Fin (n - 1), v.1 = .reticLeft e) ∨
        (∃ e : Fin (n - 1), v.1 = .reticRight e) := by
  have hnot_root : ∀ {w : ForwardVertex h}, w.1 ≠ .root →
      ¬ (h.toPhylogeneticNetwork.digraph.inDegree w = 0 ∧
         h.toPhylogeneticNetwork.digraph.outDegree w = 1) := @fun w hne hd ↦
    hne (congrArg Subtype.val ((h.toPhylogeneticNetwork.root_unique w hd).trans
      h.toPhylogeneticNetwork_root))
  constructor
  · intro ht
    have hnl : ¬ h.toPhylogeneticNetwork.IsLeaf v := fun hl ↦ by
      rw [PhylogeneticNetwork.isLeaf_iff] at hl
      rw [PhylogeneticNetwork.isTreeNode_iff] at ht
      omega
    have hnr : ¬ h.toPhylogeneticNetwork.IsReticNode v := fun hr ↦ by
      rw [PhylogeneticNetwork.isReticNode_iff] at hr
      rw [PhylogeneticNetwork.isTreeNode_iff] at ht
      omega
    have hnroot : v.1 ≠ .root := fun hr ↦ by
      have h0 : h.toPhylogeneticNetwork.digraph.inDegree v = 0 := by
        have hveq : v = h.toPhylogeneticNetwork.root := Subtype.ext (hr.trans (congrArg Subtype.val
          h.toPhylogeneticNetwork_root).symm)
        rw [hveq]; exact h.toPhylogeneticNetwork.root_deg.1
      rw [PhylogeneticNetwork.isTreeNode_iff] at ht; omega
    rcases v with ⟨vr, _⟩
    cases vr with
    | root => exact absurd rfl hnroot
    | leaf i => exact absurd ((isLeaf_toPhylogeneticNetwork_iff h ⟨.leaf i, _⟩).mpr ⟨i, rfl⟩) hnl
    | reticMid e =>
      exact absurd ((isReticNode_toPhylogeneticNetwork_iff h ⟨.reticMid e, _⟩).mpr ⟨e, rfl⟩) hnr
    | branchNode e => exact Or.inl ⟨e, rfl⟩
    | reticLeft e => exact Or.inr (Or.inl ⟨e, rfl⟩)
    | reticRight e => exact Or.inr (Or.inr ⟨e, rfl⟩)
  · intro hcases
    have hne_root : v.1 ≠ .root := by
      rcases hcases with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ <;> simp [he]
    have hnl : ¬ h.toPhylogeneticNetwork.IsLeaf v := by
      rw [isLeaf_toPhylogeneticNetwork_iff]; rintro ⟨i, hi⟩
      rcases hcases with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ <;> simp [hi] at he
    have hnr : ¬ h.toPhylogeneticNetwork.IsReticNode v := by
      rw [isReticNode_toPhylogeneticNetwork_iff]; rintro ⟨e', he'⟩
      rcases hcases with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ <;> simp [he'] at he
    rcases h.toPhylogeneticNetwork.deg_dichotomy v with hd | hl | ht | hr
    · exact absurd hd (hnot_root hne_root)
    · exact absurd ((PhylogeneticNetwork.isLeaf_iff _ _).mpr hl) hnl
    · exact (PhylogeneticNetwork.isTreeNode_iff _ _).mpr ht
    · exact absurd ((PhylogeneticNetwork.isReticNode_iff _ _).mpr hr) hnr

theorem isLeaf_toPhylogeneticNetwork_iff' {n : ℕ} (h : ForwardHistory n)
    (v : ForwardVertex h) :
    h.toPhylogeneticNetwork.IsLeaf v ↔ ∃ i : Fin n, v.1 = .leaf i :=
  isLeaf_toPhylogeneticNetwork_iff h v

theorem isLeaf_not_isReticNode {n : ℕ} (h : ForwardHistory n) {w : ForwardVertex h}
    (hl : h.toPhylogeneticNetwork.IsLeaf w) : ¬ h.toPhylogeneticNetwork.IsReticNode w := by
  intro hr
  rw [PhylogeneticNetwork.isLeaf_iff] at hl
  rw [PhylogeneticNetwork.isReticNode_iff] at hr
  omega

theorem isTreeNode_not_isReticNode {n : ℕ} (h : ForwardHistory n) {w : ForwardVertex h}
    (ht : h.toPhylogeneticNetwork.IsTreeNode w) : ¬ h.toPhylogeneticNetwork.IsReticNode w := by
  intro hr
  rw [PhylogeneticNetwork.isTreeNode_iff] at ht
  rw [PhylogeneticNetwork.isReticNode_iff] at hr
  omega

theorem ne_reticMid_of_not_isReticNode {n : ℕ} (h : ForwardHistory n) {w : ForwardVertex h}
    (hnr : ¬ h.toPhylogeneticNetwork.IsReticNode w) (e : Fin (n - 1))
    (he : h.isValidVertex (.reticMid e) = true) : w ≠ ⟨.reticMid e, he⟩ := fun hc ↦
  hnr ((isReticNode_toPhylogeneticNetwork_iff h w).mpr ⟨e, congrArg Subtype.val hc⟩)

theorem parent_of_reticMid {n : ℕ} (h : ForwardHistory n) {u : ForwardVertex h}
    {e : Fin (n - 1)} (he : h.isValidVertex (.reticMid e) = true)
    (hu : h.toPhylogeneticNetwork.IsTreeNode u)
    (hadj : h.toPhylogeneticNetwork.digraph.Adj u ⟨.reticMid e, he⟩) :
    u = ⟨.reticLeft e, he⟩ ∨ u = ⟨.reticRight e, he⟩ := by
  rw [h.toPhylogeneticNetwork_adj, rawEdge_from_iff] at hadj
  rcases (isTreeNode_toPhylogeneticNetwork_iff h u).mp hu with ⟨e', he'⟩ | ⟨e', he'⟩ | ⟨e', he'⟩
  · exfalso; rcases u with ⟨ur, hur⟩; dsimp at he'; subst he'
    dsimp only at hadj
    rcases hadj with hc | hc <;> exact h.not_consumes_reticMid _ e he hc
  · rcases u with ⟨ur, hur⟩; dsimp at he'; subst he'; dsimp only at hadj
    rcases hadj with hEq | hc
    · cases hEq; exact Or.inl rfl
    · exact (h.not_consumes_reticMid _ e he hc).elim
  · rcases u with ⟨ur, hur⟩; dsimp at he'; subst he'; dsimp only at hadj
    rcases hadj with hEq | hc
    · cases hEq; exact Or.inr rfl
    · exact (h.not_consumes_reticMid _ e he hc).elim

theorem reticMid_parents_of_adj {n : ℕ} (h : ForwardHistory n) {uL uR uM : ForwardVertex h}
    (hM : h.toPhylogeneticNetwork.IsReticNode uM)
    (hL : h.toPhylogeneticNetwork.IsTreeNode uL) (hR : h.toPhylogeneticNetwork.IsTreeNode uR)
    (hne : uL ≠ uR)
    (hadjL : h.toPhylogeneticNetwork.digraph.Adj uL uM)
    (hadjR : h.toPhylogeneticNetwork.digraph.Adj uR uM) :
    ∃ (e : Fin (n - 1)) (he : h.isValidVertex (.reticMid e) = true),
      uM = ⟨.reticMid e, he⟩ ∧
        ((uL = ⟨.reticLeft e, he⟩ ∧ uR = ⟨.reticRight e, he⟩) ∨
         (uL = ⟨.reticRight e, he⟩ ∧ uR = ⟨.reticLeft e, he⟩)) := by
  obtain ⟨e, heM⟩ := (isReticNode_toPhylogeneticNetwork_iff h uM).mp hM
  have he : h.isValidVertex (.reticMid e) = true := heM ▸ uM.2
  have huMeq : uM = ⟨.reticMid e, he⟩ := Subtype.ext heM
  rw [huMeq] at hadjL hadjR
  rcases parent_of_reticMid h he hL hadjL with rfl | rfl <;>
    rcases parent_of_reticMid h he hR hadjR with hEq | hEq
  · exact (hne hEq.symm).elim
  · exact ⟨e, he, huMeq, Or.inl ⟨rfl, hEq⟩⟩
  · exact ⟨e, he, huMeq, Or.inr ⟨rfl, hEq⟩⟩
  · exact (hne hEq.symm).elim

theorem adj_branchNode_of_consumes {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : h.isValidVertex (.branchNode e) = true) {v : ForwardVertex h}
    (hc : h.consumes (e.val, .b0) v ∨ h.consumes (e.val, .b1) v) :
    h.toPhylogeneticNetwork.digraph.Adj ⟨.branchNode e, he⟩ v :=
  (h.toPhylogeneticNetwork_adj _ _).mpr ((rawEdge_from_iff h ⟨.branchNode e, he⟩ v).mpr hc)

theorem adj_reticLeft_of_consumes {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : h.isValidVertex (.reticLeft e) = true) {v : ForwardVertex h}
    (hc : h.consumes (e.val, .o0) v) :
    h.toPhylogeneticNetwork.digraph.Adj ⟨.reticLeft e, he⟩ v :=
  (h.toPhylogeneticNetwork_adj _ _).mpr
    ((rawEdge_from_iff h ⟨.reticLeft e, he⟩ v).mpr (Or.inr hc))

theorem adj_reticRight_of_consumes {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : h.isValidVertex (.reticRight e) = true) {v : ForwardVertex h}
    (hc : h.consumes (e.val, .o1) v) :
    h.toPhylogeneticNetwork.digraph.Adj ⟨.reticRight e, he⟩ v :=
  (h.toPhylogeneticNetwork_adj _ _).mpr
    ((rawEdge_from_iff h ⟨.reticRight e, he⟩ v).mpr (Or.inr hc))

theorem adj_reticMid_of_consumes {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : h.isValidVertex (.reticMid e) = true) {v : ForwardVertex h}
    (hc : h.consumes (e.val, .mid) v) :
    h.toPhylogeneticNetwork.digraph.Adj ⟨.reticMid e, he⟩ v :=
  (h.toPhylogeneticNetwork_adj _ _).mpr ((rawEdge_from_iff h ⟨.reticMid e, he⟩ v).mpr hc)

theorem adj_reticLeft_reticMid {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : h.isValidVertex (.reticMid e) = true) :
    h.toPhylogeneticNetwork.digraph.Adj ⟨.reticLeft e, he⟩ ⟨.reticMid e, he⟩ :=
  (h.toPhylogeneticNetwork_adj _ _).mpr
    ((rawEdge_from_iff h ⟨.reticLeft e, he⟩ ⟨.reticMid e, he⟩).mpr (Or.inl rfl))

theorem adj_reticRight_reticMid {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : h.isValidVertex (.reticMid e) = true) :
    h.toPhylogeneticNetwork.digraph.Adj ⟨.reticRight e, he⟩ ⟨.reticMid e, he⟩ :=
  (h.toPhylogeneticNetwork_adj _ _).mpr
    ((rawEdge_from_iff h ⟨.reticRight e, he⟩ ⟨.reticMid e, he⟩).mpr (Or.inl rfl))

theorem adj_reticLeft_of_ne {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : h.isValidVertex (.reticLeft e) = true) {w : ForwardVertex h}
    (hadj : h.toPhylogeneticNetwork.digraph.Adj ⟨.reticLeft e, he⟩ w)
    (hne : w ≠ ⟨.reticMid e, he⟩) : h.consumes (e.val, .o0) w := by
  rw [h.toPhylogeneticNetwork_adj, rawEdge_from_iff] at hadj
  exact hadj.resolve_left (fun hw ↦ hne (Subtype.ext hw))

theorem adj_reticRight_of_ne {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : h.isValidVertex (.reticRight e) = true) {w : ForwardVertex h}
    (hadj : h.toPhylogeneticNetwork.digraph.Adj ⟨.reticRight e, he⟩ w)
    (hne : w ≠ ⟨.reticMid e, he⟩) : h.consumes (e.val, .o1) w := by
  rw [h.toPhylogeneticNetwork_adj, rawEdge_from_iff] at hadj
  exact hadj.resolve_left (fun hw ↦ hne (Subtype.ext hw))

theorem adj_reticMid_consumes {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : h.isValidVertex (.reticMid e) = true) {w : ForwardVertex h}
    (hadj : h.toPhylogeneticNetwork.digraph.Adj ⟨.reticMid e, he⟩ w) :
    h.consumes (e.val, .mid) w := by
  rw [h.toPhylogeneticNetwork_adj, rawEdge_from_iff] at hadj
  exact hadj

theorem branchNode_of_two_nonRetic_children {n : ℕ} (h : ForwardHistory n)
    {u w1 w2 : ForwardVertex h} (hu : h.toPhylogeneticNetwork.IsTreeNode u)
    (hne : w1 ≠ w2)
    (h1 : h.toPhylogeneticNetwork.digraph.Adj u w1)
    (h2 : h.toPhylogeneticNetwork.digraph.Adj u w2)
    (hr1 : ¬ h.toPhylogeneticNetwork.IsReticNode w1)
    (hr2 : ¬ h.toPhylogeneticNetwork.IsReticNode w2) :
    ∃ (e : Fin (n - 1)) (he : h.isValidVertex (.branchNode e) = true),
      u = ⟨.branchNode e, he⟩ := by
  rw [h.toPhylogeneticNetwork_adj, rawEdge_from_iff] at h1 h2
  rcases (isTreeNode_toPhylogeneticNetwork_iff h u).mp hu with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · rcases u with ⟨ur, hur⟩; dsimp at he; subst he; exact ⟨e, hur, rfl⟩
  · exfalso
    have hn1 : w1.1 ≠ .reticMid e := fun hm ↦
      hr1 ((isReticNode_toPhylogeneticNetwork_iff h w1).mpr ⟨e, hm⟩)
    have hn2 : w2.1 ≠ .reticMid e := fun hm ↦
      hr2 ((isReticNode_toPhylogeneticNetwork_iff h w2).mpr ⟨e, hm⟩)
    rcases u with ⟨ur, hur⟩; dsimp at he; subst he; dsimp only at h1 h2
    obtain ⟨w, _, huniq⟩ := h.lineage_unique_consumer e .o0
      (EventRecord.validSlot_of_isRetic hur (Or.inl rfl))
    exact hne ((huniq w1 (h1.resolve_left hn1)).trans (huniq w2 (h2.resolve_left hn2)).symm)
  · exfalso
    have hn1 : w1.1 ≠ .reticMid e := fun hm ↦
      hr1 ((isReticNode_toPhylogeneticNetwork_iff h w1).mpr ⟨e, hm⟩)
    have hn2 : w2.1 ≠ .reticMid e := fun hm ↦
      hr2 ((isReticNode_toPhylogeneticNetwork_iff h w2).mpr ⟨e, hm⟩)
    rcases u with ⟨ur, hur⟩; dsimp at he; subst he; dsimp only at h1 h2
    obtain ⟨w, _, huniq⟩ := h.lineage_unique_consumer e .o1
      (EventRecord.validSlot_of_isRetic hur (Or.inr (Or.inr rfl)))
    exact hne ((huniq w1 (h1.resolve_left hn1)).trans (huniq w2 (h2.resolve_left hn2)).symm)

theorem branchNode_two_distinct_consumes {n : ℕ} (h : ForwardHistory n)
    {e : Fin (n - 1)} (he : h.isValidVertex (.branchNode e) = true) {w0 w1 : ForwardVertex h}
    (hne : w0 ≠ w1)
    (h0 : h.toPhylogeneticNetwork.digraph.Adj ⟨.branchNode e, he⟩ w0)
    (h1 : h.toPhylogeneticNetwork.digraph.Adj ⟨.branchNode e, he⟩ w1) :
    (h.consumes (e.val, .b0) w0 ∧ h.consumes (e.val, .b1) w1) ∨
      (h.consumes (e.val, .b1) w0 ∧ h.consumes (e.val, .b0) w1) := by
  rw [h.toPhylogeneticNetwork_adj, rawEdge_from_iff] at h0 h1
  obtain ⟨_, _, huniq0⟩ := h.lineage_unique_consumer e .b0
    (EventRecord.validSlot_of_isBranch he (Or.inl rfl))
  obtain ⟨_, _, huniq1⟩ := h.lineage_unique_consumer e .b1
    (EventRecord.validSlot_of_isBranch he (Or.inr rfl))
  rcases h0 with c0 | c0 <;> rcases h1 with c1 | c1
  · exact (hne ((huniq0 w0 c0).trans (huniq0 w1 c1).symm)).elim
  · exact Or.inl ⟨c0, c1⟩
  · exact Or.inr ⟨c0, c1⟩
  · exact (hne ((huniq1 w0 c0).trans (huniq1 w1 c1).symm)).elim

theorem consumes_fst_lt {n : ℕ} (h : ForwardHistory n) {l : Lineage} {v : ForwardVertex h}
    (hc : h.consumes l v) : l.1 < n - 1 := by
  rcases v with ⟨vr, _⟩
  cases vr with
  | root | reticMid _ => exact False.elim hc
  | leaf i => exact hc ▸ h.extLineages_fst_lt i
  | branchNode e =>
    have hm : l ∈ (h.events e).parents := by
      have h' : h.events e = .branch l := hc
      rw [h']; exact List.mem_singleton.mpr rfl
    exact Nat.lt_trans (h.event_parent_lt e hm) e.isLt
  | reticLeft e =>
    rcases hc with ⟨p2, hc⟩
    have hm : l ∈ (h.events e).parents := by
      rw [hc]; exact List.mem_cons_self
    exact Nat.lt_trans (h.event_parent_lt e hm) e.isLt
  | reticRight e =>
    rcases hc with ⟨p1, hc⟩
    have hm : l ∈ (h.events e).parents := by
      rw [hc]; exact List.mem_cons_of_mem p1 List.mem_cons_self
    exact Nat.lt_trans (h.event_parent_lt e hm) e.isLt

theorem consumes_leaf_ext {n : ℕ} (h : ForwardHistory n) {l : Lineage}
    {w : ForwardVertex h} (hc : h.consumes l w)
    (hl : h.toPhylogeneticNetwork.IsLeaf w) :
    ∃ hi : isExt h l = true, w = ⟨.leaf (extIndexOf h l hi), rfl⟩ := by
  obtain ⟨i, hi⟩ := (isLeaf_toPhylogeneticNetwork_iff h w).mp hl
  rcases w with ⟨wr, hwr⟩; dsimp at hi; subst hi
  have hli : h.extLineages i = l := hc
  have hext : isExt h l = true := (isExt_eq_true_iff h l).mpr ⟨i, hli⟩
  exact ⟨hext, Subtype.ext (congrArg RawVertex.leaf ((extIndexOf_eq_iff h l hext i).mpr hli).symm)⟩

theorem leaf_extIndexOf_ne {n : ℕ} (h : ForwardHistory n) {l1 l2 : Lineage}
    (h1 : isExt h l1 = true) (h2 : isExt h l2 = true) (hne : l1 ≠ l2) :
    (⟨.leaf (extIndexOf h l1 h1), rfl⟩ : ForwardVertex h) ≠
      ⟨.leaf (extIndexOf h l2 h2), rfl⟩ := by
  intro hEq; apply hne
  have hidx : extIndexOf h l1 h1 = extIndexOf h l2 h2 :=
    RawVertex.leaf.inj (congrArg Subtype.val hEq)
  calc l1 = h.extLineages (extIndexOf h l1 h1) := (extLineages_extIndexOf h l1 h1).symm
    _ = h.extLineages (extIndexOf h l2 h2) := congrArg h.extLineages hidx
    _ = l2 := extLineages_extIndexOf h l2 h2

theorem consumes_of_treeNode_adj_nonRetic {n : ℕ} (h : ForwardHistory n)
    {u v : ForwardVertex h} (hu : h.toPhylogeneticNetwork.IsTreeNode u)
    (hadj : h.toPhylogeneticNetwork.digraph.Adj u v)
    (hnr : ¬ h.toPhylogeneticNetwork.IsReticNode v) :
    (∃ (eu : Fin (n - 1)) (heu : h.isValidVertex (.branchNode eu) = true),
      u = ⟨.branchNode eu, heu⟩ ∧ (h.consumes (eu.val, .b0) v ∨ h.consumes (eu.val, .b1) v)) ∨
    (∃ (eu : Fin (n - 1)) (heu : h.isValidVertex (.reticLeft eu) = true),
      u = ⟨.reticLeft eu, heu⟩ ∧ h.consumes (eu.val, .o0) v) ∨
    (∃ (eu : Fin (n - 1)) (heu : h.isValidVertex (.reticRight eu) = true),
      u = ⟨.reticRight eu, heu⟩ ∧ h.consumes (eu.val, .o1) v) := by
  rw [h.toPhylogeneticNetwork_adj, rawEdge_from_iff] at hadj
  rcases (isTreeNode_toPhylogeneticNetwork_iff h u).mp hu with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · rcases u with ⟨ur, hur⟩; dsimp at he; subst he; exact Or.inl ⟨e, hur, rfl, hadj⟩
  · rcases u with ⟨ur, hur⟩; dsimp at he; subst he
    exact Or.inr (Or.inl ⟨e, hur, rfl,
      hadj.resolve_left (fun hm ↦ hnr ((isReticNode_toPhylogeneticNetwork_iff h v).mpr ⟨e, hm⟩))⟩)
  · rcases u with ⟨ur, hur⟩; dsimp at he; subst he
    exact Or.inr (Or.inr ⟨e, hur, rfl,
      hadj.resolve_left (fun hm ↦ hnr ((isReticNode_toPhylogeneticNetwork_iff h v).mpr ⟨e, hm⟩))⟩)

theorem isCherry_of_branchNode_two_leaves {n : ℕ} (h : ForwardHistory n)
    {e : Fin (n - 1)} (he : h.isValidVertex (.branchNode e) = true) {w0 w1 : ForwardVertex h}
    (hne : w0 ≠ w1)
    (h0 : h.toPhylogeneticNetwork.digraph.Adj ⟨.branchNode e, he⟩ w0)
    (h1 : h.toPhylogeneticNetwork.digraph.Adj ⟨.branchNode e, he⟩ w1)
    (hl0 : h.toPhylogeneticNetwork.IsLeaf w0) (hl1 : h.toPhylogeneticNetwork.IsLeaf w1) :
    ∃ hc : isCherry h e = true,
      (w0 = ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hc).2.1), rfl⟩ ∧
       w1 = ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hc).2.2), rfl⟩) ∨
      (w0 = ⟨.leaf (extIndexOf h (e.val, .b1) ((isCherry_eq_true_iff h e).mp hc).2.2), rfl⟩ ∧
       w1 = ⟨.leaf (extIndexOf h (e.val, .b0) ((isCherry_eq_true_iff h e).mp hc).2.1), rfl⟩) := by
  rcases branchNode_two_distinct_consumes h he hne h0 h1 with ⟨c0, c1⟩ | ⟨c0, c1⟩
  · obtain ⟨hb0, hw0⟩ := consumes_leaf_ext h c0 hl0
    obtain ⟨hb1, hw1⟩ := consumes_leaf_ext h c1 hl1
    exact ⟨(isCherry_eq_true_iff h e).mpr ⟨he, hb0, hb1⟩, Or.inl ⟨hw0, hw1⟩⟩
  · obtain ⟨hb1, hw0⟩ := consumes_leaf_ext h c0 hl0
    obtain ⟨hb0, hw1⟩ := consumes_leaf_ext h c1 hl1
    exact ⟨(isCherry_eq_true_iff h e).mpr ⟨he, hb0, hb1⟩, Or.inr ⟨hw0, hw1⟩⟩

theorem isTrident_of_reticMid_three_leaves {n : ℕ} (h : ForwardHistory n)
    {e : Fin (n - 1)} (he : h.isValidVertex (.reticMid e) = true)
    {w0 wm w1 : ForwardVertex h}
    (h0 : h.toPhylogeneticNetwork.digraph.Adj ⟨.reticLeft e, he⟩ w0)
    (hm : h.toPhylogeneticNetwork.digraph.Adj ⟨.reticMid e, he⟩ wm)
    (h1 : h.toPhylogeneticNetwork.digraph.Adj ⟨.reticRight e, he⟩ w1)
    (hl0 : h.toPhylogeneticNetwork.IsLeaf w0)
    (hlm : h.toPhylogeneticNetwork.IsLeaf wm)
    (hl1 : h.toPhylogeneticNetwork.IsLeaf w1) :
    ∃ ht : isTrident h e = true,
      w0 = ⟨.leaf (extIndexOf h (e.val, .o0) ((isTrident_eq_true_iff h e).mp ht).2.1), rfl⟩ ∧
      wm = ⟨.leaf (extIndexOf h (e.val, .mid) ((isTrident_eq_true_iff h e).mp ht).2.2.1), rfl⟩ ∧
      w1 = ⟨.leaf (extIndexOf h (e.val, .o1) ((isTrident_eq_true_iff h e).mp ht).2.2.2), rfl⟩ := by
  have c0 := adj_reticLeft_of_ne h he h0
    (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h hl0) e he)
  have cm := adj_reticMid_consumes h he hm
  have c1 := adj_reticRight_of_ne h he h1
    (ne_reticMid_of_not_isReticNode h (isLeaf_not_isReticNode h hl1) e he)
  obtain ⟨ho0, hw0⟩ := consumes_leaf_ext h c0 hl0
  obtain ⟨hmid, hwm⟩ := consumes_leaf_ext h cm hlm
  obtain ⟨ho1, hw1⟩ := consumes_leaf_ext h c1 hl1
  exact ⟨(isTrident_eq_true_iff h e).mpr ⟨he, ho0, hmid, ho1⟩, hw0, hwm, hw1⟩

private lemma outSlots_initBranch : EventRecord.initBranch.outSlots = [.b0, .b1] := rfl
private lemma outSlots_branch (p : Lineage) : (EventRecord.branch p).outSlots = [.b0, .b1] := rfl
private lemma outSlots_retic (p1 p2 : Lineage) :
    (EventRecord.retic p1 p2).outSlots = [.o0, .mid, .o1] := rfl

theorem restExt_branch_other {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hb : (h.events e).isBranch = true) {s : LineageSlot}
    (hs : s ∈ (h.events e).outSlots) (hre : restExt h e [s] = true) :
    (s = .b0 ∧ isExt h (e.val, .b1) = true) ∨ (s = .b1 ∧ isExt h (e.val, .b0) = true) := by
  rw [restExt_eq_true_iff] at hre
  cases hev : h.events e <;> rw [hev] at hb hs
  · rw [outSlots_initBranch] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact Or.inl ⟨rfl, hre .b1 (by rw [hev, outSlots_initBranch]; decide) (by decide)⟩
    · exact Or.inr ⟨rfl, hre .b0 (by rw [hev, outSlots_initBranch]; decide) (by decide)⟩
  · rw [outSlots_branch] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact Or.inl ⟨rfl, hre .b1 (by rw [hev, outSlots_branch]; decide) (by decide)⟩
    · exact Or.inr ⟨rfl, hre .b0 (by rw [hev, outSlots_branch]; decide) (by decide)⟩
  · simp at hb

theorem restExt_retic_o0_iff {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hr : (h.events e).isRetic = true) :
    restExt h e [.o0] = true ↔ isExt h (e.val, .mid) = true ∧ isExt h (e.val, .o1) = true := by
  rw [restExt_eq_true_iff]
  cases hev : h.events e <;> rw [hev] at hr
  · simp at hr
  · simp at hr
  · rw [outSlots_retic]; simp

theorem restExt_retic_o1_iff {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hr : (h.events e).isRetic = true) :
    restExt h e [.o1] = true ↔ isExt h (e.val, .mid) = true ∧ isExt h (e.val, .o0) = true := by
  rw [restExt_eq_true_iff]
  cases hev : h.events e <;> rw [hev] at hr
  · simp at hr
  · simp at hr
  · rw [outSlots_retic]; simp [and_comm]

theorem restExt_retic_mid_iff {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hr : (h.events e).isRetic = true) :
    restExt h e [.mid] = true ↔ isExt h (e.val, .o0) = true ∧ isExt h (e.val, .o1) = true := by
  rw [restExt_eq_true_iff]
  cases hev : h.events e <;> rw [hev] at hr
  · simp at hr
  · simp at hr
  · rw [outSlots_retic]; simp

theorem restExt_branch_b0_iff {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hb : (h.events e).isBranch = true) :
    restExt h e [.b0] = true ↔ isExt h (e.val, .b1) = true := by
  rw [restExt_eq_true_iff]
  cases hev : h.events e <;> rw [hev] at hb
  · rw [outSlots_initBranch]; simp
  · rw [outSlots_branch]; simp
  · simp at hb

theorem restExt_branch_b1_iff {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hb : (h.events e).isBranch = true) :
    restExt h e [.b1] = true ↔ isExt h (e.val, .b0) = true := by
  rw [restExt_eq_true_iff]
  cases hev : h.events e <;> rw [hev] at hb
  · rw [outSlots_initBranch]; simp
  · rw [outSlots_branch]; simp
  · simp at hb

theorem restExt_retic_two_iff {n : ℕ} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hr : (h.events e).isRetic = true) (s1 s2 t : LineageSlot)
    (hs1 : s1 ∈ [LineageSlot.o0, .mid, .o1]) (hs2 : s2 ∈ [LineageSlot.o0, .mid, .o1])
    (ht : t ∈ [LineageSlot.o0, .mid, .o1]) (h12 : s1 ≠ s2) (h1t : s1 ≠ t) (h2t : s2 ≠ t) :
    restExt h e [s1, s2] = true ↔ isExt h (e.val, t) = true := by
  rw [restExt_eq_true_iff]
  cases hev : h.events e <;> rw [hev] at hr
  · simp at hr
  · simp at hr
  · rw [outSlots_retic]; cases s1 <;> cases s2 <;> cases t <;> simp_all

end ForwardDAGHelpers

/-! ### 3. Exact Occurrence Bijections: Height 1 and Degenerate Height 2 (`(a-i)`, `(a-ii)`) -/

section OccurrencesPart1

open ForwardHistory

private lemma cherry_vset_mem_eq {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : isCherry h e = true) :
    let hc := (isCherry_eq_true_iff h e).mp he
    h.toPhylogeneticNetwork.IsFringeOccurrence cherryPattern
      {⟨.branchNode e, hc.1⟩,
       ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩,
       ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩} := by
  intro hc
  let v0 : ForwardVertex h := ⟨.branchNode e, hc.1⟩
  let l0 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩
  let l1 : ForwardVertex h := ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩
  let φ : cherryPattern.Vertex → ForwardVertex h
    | .inl (.inr ()) => v0 | .inr 0 => l0 | .inr 1 => l1
  have hl01 : l0 ≠ l1 := leaf_extIndexOf_ne h hc.2.1 hc.2.2 (by simp)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases x with u | i <;> rcases y with w | j
    · rcases u with u | ⟨⟩
      · exact nomatch u
      · rcases w with w | ⟨⟩
        · exact nomatch w
        · rfl
    · rcases u with u | ⟨⟩
      · exact nomatch u
      · fin_cases j <;> cases congrArg Subtype.val hxy
    · rcases w with w | ⟨⟩
      · exact nomatch w
      · fin_cases i <;> cases congrArg Subtype.val hxy
    · fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hxy hl01 | exact absurd hxy.symm hl01
  · ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with (u | ⟨⟩) | i
      · exact nomatch u
      · exact Or.inl rfl
      · fin_cases i <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl)
      · exact ⟨.inl (.inr ()), rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
  · intro u
    rcases u with u | ⟨⟩
    · exact nomatch u
    · change if false then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isTreeNode_toPhylogeneticNetwork_iff h v0).mpr (Or.inl ⟨e, rfl⟩)
  · intro i; fin_cases i
    · exact (isLeaf_toPhylogeneticNetwork_iff h l0).mpr ⟨_, rfl⟩
    · exact (isLeaf_toPhylogeneticNetwork_iff h l1).mpr ⟨_, rfl⟩
  · intro u w huw
    rcases u with (u | ⟨⟩) | i
    · exact nomatch u
    · rcases w with (w | ⟨⟩) | j
      · exact nomatch w
      · cases huw
      · rw [h.toPhylogeneticNetwork_adj, rawEdge_from_iff]
        fin_cases j <;> simp [φ, v0, l0, l1, consumes]
    · cases huw

/-- Graph-theoretic occurrence count of `cherryPattern` in `h.toPhylogeneticNetwork` equals
`cherryCount h`. -/
theorem fringeOccurrenceCount_cherryPattern {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.fringeOccurrenceCount cherryPattern = cherryCount h := by
  rw [PhylogeneticNetwork.fringeOccurrenceCount_def, cherryCount_def]
  let S_e := Finset.univ.filter fun e : Fin (n - 1) ↦ isCherry h e = true
  have hcard : (∑ e : Fin (n - 1), if isCherry h e then 1 else 0) = S_e.card := by simp [S_e]
  rw [hcard]; symm
  let f (e : Fin (n - 1)) (he : e ∈ S_e) : Finset (ForwardVertex h) :=
    let hc := (isCherry_eq_true_iff h e).mp (Finset.mem_filter.mp he).2
    {⟨.branchNode e, hc.1⟩,
     ⟨.leaf (extIndexOf h (e.val, .b0) hc.2.1), rfl⟩,
     ⟨.leaf (extIndexOf h (e.val, .b1) hc.2.2), rfl⟩}
  refine Finset.card_bij f ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact cherry_vset_mem_eq h (Finset.mem_filter.mp he).2
  · intro e1 he1 e2 he2 hEq
    have hmem : ⟨.branchNode e1, ((isCherry_eq_true_iff h e1).mp (Finset.mem_filter.mp he1).2).1⟩ ∈
        f e2 he2 := by rw [← hEq]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      RawVertex.branchNode.injEq, reduceCtorEq, or_false] at hmem
    exact hmem
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      PhylogeneticNetwork.isFringeOccurrence_iff] at hS
    obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ := hS
    let u0 := φ (.inl (.inr ()))
    let w0 := φ (.inr 0)
    let w1 := φ (.inr 1)
    have hu_tree : h.toPhylogeneticNetwork.IsTreeNode u0 := by
      have ht := hint (.inr ())
      rw [show cherryPattern.isReticInternal (.inr ()) = false from rfl] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at ht
      exact ht
    have hne01 : w0 ≠ w1 := fun hc ↦ by cases hinj hc
    have hw0_leaf : h.toPhylogeneticNetwork.IsLeaf w0 := hleaf 0
    have hw1_leaf : h.toPhylogeneticNetwork.IsLeaf w1 := hleaf 1
    have hnr0 : ¬ h.toPhylogeneticNetwork.IsReticNode w0 := isLeaf_not_isReticNode h hw0_leaf
    have hnr1 : ¬ h.toPhylogeneticNetwork.IsReticNode w1 := isLeaf_not_isReticNode h hw1_leaf
    have hadj0 : h.toPhylogeneticNetwork.digraph.Adj u0 w0 := hadj _ _ (by decide)
    have hadj1 : h.toPhylogeneticNetwork.digraph.Adj u0 w1 := hadj _ _ (by decide)
    obtain ⟨e, he, hueq⟩ :=
      branchNode_of_two_nonRetic_children h hu_tree hne01 hadj0 hadj1 hnr0 hnr1
    rw [hueq] at hadj0 hadj1
    obtain ⟨hch, ⟨hw0eq, hw1eq⟩ | ⟨hw0eq, hw1eq⟩⟩ :=
      isCherry_of_branchNode_two_leaves h he hne01 hadj0 hadj1 hw0_leaf hw1_leaf
    · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩, ?_⟩
      rw [← himg]; ext z
      simp only [f, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨.inl (.inr ()), hueq⟩
        · exact ⟨.inr 0, hw0eq⟩
        · exact ⟨.inr 1, hw1eq⟩
      · rintro ⟨x, rfl⟩
        rcases x with (u | ⟨⟩) | i
        · exact nomatch u
        · exact Or.inl hueq
        · fin_cases i <;> [exact Or.inr (Or.inl hw0eq); exact Or.inr (Or.inr hw1eq)]
    · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩, ?_⟩
      rw [← himg]; ext z
      simp only [f, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨.inl (.inr ()), hueq⟩
        · exact ⟨.inr 1, hw1eq⟩
        · exact ⟨.inr 0, hw0eq⟩
      · rintro ⟨x, rfl⟩
        rcases x with (u | ⟨⟩) | i
        · exact nomatch u
        · exact Or.inl hueq
        · fin_cases i <;> [exact Or.inr (Or.inr hw0eq); exact Or.inr (Or.inl hw1eq)]

end OccurrencesPart1

end Papers.arxiv_2204_07676
