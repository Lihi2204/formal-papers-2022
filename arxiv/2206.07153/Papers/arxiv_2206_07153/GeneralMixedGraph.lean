module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Exoo, "A Mixed Graph Achieving A
   Moore-like Bound", arXiv:2206.07153, https://arxiv.org/abs/2206.07153. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MixedGraph.MixedCage
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

import Mathlib.Order.Lattice.Nat

/-!
# General Mixed Graphs Allowing `1`-Cycles and `2`-Cycles

This module formalizes general finite mixed graphs (`GeneralMixedGraph V`) in the sense of
Section 1 (`note.tex`, lines 56–79) of Geoffrey Exoo, *"A Mixed Graph Achieving a Moore-like Bound"*
(`arXiv:2206.07153v1`), explicitly accommodating `1`-cycles (loops) and `2`-cycles (parallel
edges, edge-arc pairs, and opposing arcs).

We define undirected edge degree (`GeneralMixedGraph.edgeDegree`), outgoing and incoming arc
degrees (`GeneralMixedGraph.outArcDegree`, `GeneralMixedGraph.inArcDegree`), mixed regularity
(`GeneralMixedGraph.IsMixedRegular`), mixed cycles (`GeneralMixedGraph.IsCycle`), extended and
natural-number mixed girths (`GeneralMixedGraph.mixedEgirth`, `GeneralMixedGraph.mixedGirth`),
$(z, r, g)$-graphs (`GeneralMixedGraph.IsMixedRegularOfGirth`), order existence
(`GeneralMixedGraph.ExistsMixedRegularGirthOfOrder`), mixed cages (`GeneralMixedGraph.IsMixedCage`),
and the minimum mixed-cage order (`GeneralMixedGraph.mixedCageOrder`).

We also construct the canonical embedding `GeneralMixedGraph.ofMixedGraph` from `PaperLib`'s
simple loopless `MixedGraph` carrier and the inverse correspondence `GeneralMixedGraph.toMixedGraph`
for `z = 1` and girth at least `3`, proving that the two mixed-cage order functions coincide
identically whenever `3 ≤ g` and `z = 1`.
-/

public section

open Finset Function TauCeti

namespace Papers.arxiv_2206_07153

/-! ### 1. General Mixed Graphs and Degrees -/

/-- A general mixed graph on a vertex type `V`, recording multiplicities of undirected edges
(including undirected loops `s(v, v)`) and directed arcs (including directed loops `v → v`). -/
@[ext]
structure GeneralMixedGraph (V : Type*) where
  /-- Multiplicity of undirected edges joining an unordered pair `{u, v}`. -/
  edgeMult : Sym2 V → ℕ
  /-- Multiplicity of directed arcs from `u` to `v`. -/
  arcMult : V → V → ℕ

attribute [nolint defsWithUnderscore] GeneralMixedGraph.edgeMult GeneralMixedGraph.arcMult

namespace GeneralMixedGraph

section Degrees

variable {V : Type*}

/-- Undirected degree of vertex `v` in `G` (counting each loop twice and non-loop edges once). -/
@[expose, nolint defsWithUnderscore] def edgeDegree [Fintype V] (G : GeneralMixedGraph V)
    (v : V) : ℕ :=
  G.edgeMult s(v, v) + ∑ w : V, G.edgeMult s(v, w)

/-- Definitional unfolding of `GeneralMixedGraph.edgeDegree`. -/
lemma edgeDegree_def [Fintype V] (G : GeneralMixedGraph V) (v : V) :
    G.edgeDegree v = G.edgeMult s(v, v) + ∑ w : V, G.edgeMult s(v, w) := rfl

/-- Outgoing arc degree of vertex `v` in `G`. -/
@[expose, nolint defsWithUnderscore] def outArcDegree [Fintype V] (G : GeneralMixedGraph V)
    (v : V) : ℕ :=
  ∑ w : V, G.arcMult v w

/-- Definitional unfolding of `GeneralMixedGraph.outArcDegree`. -/
lemma outArcDegree_def [Fintype V] (G : GeneralMixedGraph V) (v : V) :
    G.outArcDegree v = ∑ w : V, G.arcMult v w := rfl

/-- Incoming arc degree of vertex `v` in `G`. -/
@[expose, nolint defsWithUnderscore] def inArcDegree [Fintype V] (G : GeneralMixedGraph V)
    (v : V) : ℕ :=
  ∑ u : V, G.arcMult u v

/-- Definitional unfolding of `GeneralMixedGraph.inArcDegree`. -/
lemma inArcDegree_def [Fintype V] (G : GeneralMixedGraph V) (v : V) :
    G.inArcDegree v = ∑ u : V, G.arcMult u v := rfl

/-- Directed handshaking identity for `GeneralMixedGraph`. -/
theorem sum_outArcDegree_eq_sum_inArcDegree [Fintype V] (G : GeneralMixedGraph V) :
    ∑ v : V, G.outArcDegree v = ∑ v : V, G.inArcDegree v := by
  simp only [outArcDegree_def, inArcDegree_def]
  exact Finset.sum_comm (f := fun v w ↦ G.arcMult v w)

/-- A finite general mixed graph `G` is `(z, r)`-mixed regular if every vertex has incoming arc
degree `z`, outgoing arc degree `z`, and undirected degree `r`. -/
@[nolint defsWithUnderscore] def IsMixedRegular [Fintype V] (G : GeneralMixedGraph V)
    (z r : ℕ) : Prop :=
  ∀ v : V, G.inArcDegree v = z ∧ G.outArcDegree v = z ∧ G.edgeDegree v = r

/-- Characterization of `GeneralMixedGraph.IsMixedRegular`. -/
theorem isMixedRegular_iff [Fintype V] {G : GeneralMixedGraph V} {z r : ℕ} :
    G.IsMixedRegular z r ↔
      ∀ v : V, G.inArcDegree v = z ∧ G.outArcDegree v = z ∧ G.edgeDegree v = r := .rfl

end Degrees

/-! ### 2. Mixed Walks, Cycles (Including `1`-Cycles and `2`-Cycles), and Girth -/

section CyclesAndGirth

variable {V : Type*}

/-- A single traversal step from `u` to `v` in a general mixed graph `G`: either an indexed
undirected edge between `u` and `v`, or an indexed directed arc from `u` to `v`. -/
inductive Step (G : GeneralMixedGraph V) (u v : V) : Type
  | edge (idx : Fin (G.edgeMult s(u, v)))
  | arc (idx : Fin (G.arcMult u v))

/-- Unique identifier of an edge or arc traversed by a `Step`, distinguishing distinct parallel
edges, parallel arcs, edge/arc pairs, and opposing arcs. -/
@[expose, nolint defsWithUnderscore] def stepId {G : GeneralMixedGraph V} :
    (Σ x y, G.Step x y) → (Sym2 V × ℕ) ⊕ (V × V × ℕ)
  | ⟨x, y, .edge idx⟩ => .inl (s(x, y), idx.val)
  | ⟨x, y, .arc idx⟩ => .inr (x, y, idx.val)

/-- Identifier of an edge traversal step. -/
@[simp] theorem stepId_edge {G : GeneralMixedGraph V} (x y : V) (idx : Fin (G.edgeMult s(x, y))) :
    stepId (⟨x, y, .edge idx⟩ : Σ u v, G.Step u v) = .inl (s(x, y), idx.val) := rfl

/-- Identifier of an arc traversal step. -/
@[simp] theorem stepId_arc {G : GeneralMixedGraph V} (x y : V) (idx : Fin (G.arcMult x y)) :
    stepId (⟨x, y, .arc idx⟩ : Σ u v, G.Step u v) = .inr (x, y, idx.val) := rfl

/-- A cycle in a general mixed graph `G` based at `v`: a closed walk `c` of positive length with
no repeated intermediate vertices (`c.IsCycle`) and no repeated edges or arcs
(`(c.arrows.map stepId).Nodup`). This accommodates `1`-cycles (loops) and `2`-cycles. -/
@[nolint defsWithUnderscore] def IsCycle (G : GeneralMixedGraph V) {v : V}
    (c : ArrowWalk G.Step v v) : Prop :=
  c.IsCycle ∧ (c.arrows.map stepId).Nodup

/-- Characterization of `GeneralMixedGraph.IsCycle`. -/
theorem isCycle_iff {G : GeneralMixedGraph V} {v : V} {c : ArrowWalk G.Step v v} :
    G.IsCycle c ↔ c.IsCycle ∧ (c.arrows.map stepId).Nodup := .rfl

/-- Every cycle in `G` has positive length. -/
theorem IsCycle.pos_length {G : GeneralMixedGraph V} {v : V} {c : ArrowWalk G.Step v v}
    (hc : G.IsCycle c) : 0 < c.length :=
  ((ArrowWalk.isCycle_def c).mp hc.1).1

/-- Extended mixed girth of a general mixed graph `G` (`⊤` when `G` has no cycles). -/
@[nolint defsWithUnderscore] noncomputable def mixedEgirth (G : GeneralMixedGraph V) : ℕ∞ :=
  ⨅ (v : V) (c : ArrowWalk G.Step v v) (_ : G.IsCycle c), (c.length : ℕ∞)

/-- Natural-number mixed girth of `G` (`0` when `G` has no cycles). -/
@[nolint defsWithUnderscore] noncomputable def mixedGirth (G : GeneralMixedGraph V) : ℕ :=
  G.mixedEgirth.toNat

/-- Definitional unfolding of `GeneralMixedGraph.mixedGirth`. -/
lemma mixedGirth_eq_toNat (G : GeneralMixedGraph V) :
    G.mixedGirth = G.mixedEgirth.toNat := by rfl

/-- Lower-bound characterization of `G.mixedEgirth`. -/
theorem le_mixedEgirth_iff {G : GeneralMixedGraph V} {n : ℕ∞} :
    n ≤ G.mixedEgirth ↔ ∀ (v : V) (c : ArrowWalk G.Step v v), G.IsCycle c → n ≤ c.length := by
  simp only [mixedEgirth, le_iInf_iff]

/-- Every cycle in `G` has length at least `G.mixedEgirth`. -/
theorem IsCycle.mixedEgirth_le_length {G : GeneralMixedGraph V} {v : V}
    {c : ArrowWalk G.Step v v} (hc : G.IsCycle c) : G.mixedEgirth ≤ c.length :=
  le_mixedEgirth_iff.mp le_rfl v c hc

/-- Universal lower bound `1 ≤ G.mixedEgirth`. -/
theorem one_le_mixedEgirth (G : GeneralMixedGraph V) : 1 ≤ G.mixedEgirth :=
  (G.le_mixedEgirth_iff).mpr fun _ _ hc ↦ Nat.cast_le.mpr hc.pos_length

/-- For nonzero `g`, `G.mixedGirth = g` is equivalent to `G.mixedEgirth = g`. -/
theorem mixedGirth_eq_iff_mixedEgirth_eq {G : GeneralMixedGraph V} {g : ℕ} (hg : g ≠ 0) :
    G.mixedGirth = g ↔ G.mixedEgirth = g := by
  constructor
  · intro h
    have hne : G.mixedEgirth ≠ ⊤ := by
      intro htop
      rw [mixedGirth_eq_toNat, htop] at h
      exact hg h.symm
    cases hval : G.mixedEgirth with
    | top => exact (hne hval).elim
    | coe k =>
      have hk : k = g := by
        rw [mixedGirth_eq_toNat, hval] at h
        exact h
      simp [hk]
  · intro h
    rw [mixedGirth_eq_toNat, h]
    rfl

private lemma map_fst_arrows {Q : V → V → Type*} {s t : V} (p : ArrowWalk Q s t) :
    p.arrows.map (fun a ↦ a.1) = p.vertices.dropLast := by
  induction p with
  | nil => simp [ArrowWalk.arrows_nil]
  | @cons x y q e ih =>
    rw [ArrowWalk.arrows_cons, List.map_append, List.map_singleton, ih,
      ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    exact @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s x q

private lemma arrows_getElem_snd_fst {Q : V → V → Type*} {s t : V} (p : ArrowWalk Q s t)
    (i : ℕ) (hi : i < p.arrows.length) (hv : i + 1 < p.vertices.length) :
    (p.arrows[i]'hi).2.1 = p.vertices[i + 1]'hv := by
  have hmap := ArrowWalk.map_target_arrows p
  have h1 : (p.arrows.map (fun a ↦ a.2.1))[i]'(by simpa using hi) =
      (p.vertices.tail)[i]'(by rw [← hmap]; simpa using hi) := by simp_rw [hmap]
  simpa [List.getElem_tail] using h1

private lemma arrows_getElem_fst {Q : V → V → Type*} {s t : V} (p : ArrowWalk Q s t)
    (i : ℕ) (hi : i < p.arrows.length) (hv : i < p.vertices.length) :
    (p.arrows[i]'hi).1 = p.vertices[i]'hv := by
  have hmap := map_fst_arrows p
  have h1 : (p.arrows.map (fun a ↦ a.1))[i]'(by simpa using hi) =
      (p.vertices.dropLast)[i]'(by rw [← hmap]; simpa using hi) := by simp_rw [hmap]
  simpa [List.getElem_dropLast] using h1

private lemma isCycle_of_three_le_length {G : GeneralMixedGraph V} {v : V}
    {c : ArrowWalk G.Step v v} (hc : c.IsCycle) (hlen : 3 ≤ c.length) : G.IsCycle c := by
  refine ⟨hc, ?_⟩
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [List.getElem_map] at hij
  have harlen : c.arrows.length = c.length := ArrowWalk.length_arrows c
  have hcl_qp : (@Quiver.Path.vertices V ⟨G.Step⟩ v v c).length = c.length + 1 :=
    @Quiver.Path.vertices_length V ⟨G.Step⟩ v v c
  have hcl : c.vertices.length = c.length + 1 := hcl_qp
  have hi : i.val < c.arrows.length := by simpa using i.isLt
  have hj : j.val < c.arrows.length := by simpa using j.isLt
  have hiv : i.val < c.length := by omega
  have hjv : j.val < c.length := by omega
  have htail_nodup : c.vertices.tail.Nodup := ((ArrowWalk.isCycle_def c).mp hc).2
  have htarget_nodup : (c.arrows.map fun a ↦ a.2.1).Nodup := by
    rw [ArrowWalk.map_target_arrows]
    exact htail_nodup
  have hinj_target := List.nodup_iff_injective_getElem.mp htarget_nodup
  rcases hci : c.arrows[i.val]'hi with ⟨x₁, y₁, s₁⟩
  rcases hcj : c.arrows[j.val]'hj with ⟨x₂, y₂, s₂⟩
  rw [hci, hcj] at hij
  cases s₁ with
  | arc idx₁ =>
    cases s₂ with
    | arc idx₂ =>
      simp only [stepId, Sum.inr.injEq, Prod.mk.injEq] at hij
      have heq_y : (c.arrows.map fun a ↦ a.2.1)[i.val]'(by simpa using hi) =
          (c.arrows.map fun a ↦ a.2.1)[j.val]'(by simpa using hj) := by
        simp only [List.getElem_map]
        rw [hci, hcj]
        exact hij.2.1
      have hidx := @hinj_target ⟨i.val, by simpa using hi⟩ ⟨j.val, by simpa using hj⟩ heq_y
      exact Fin.ext (@congrArg (Fin (c.arrows.map fun a ↦ a.2.1).length) ℕ _ _ Fin.val hidx)
    | edge idx₂ =>
      simp [stepId] at hij
  | edge idx₁ =>
    cases s₂ with
    | arc idx₂ => simp [stepId] at hij
    | edge idx₂ =>
      simp only [stepId, Sum.inl.injEq, Prod.mk.injEq] at hij
      rcases Sym2.eq_iff.mp hij.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heq_y : (c.arrows.map fun a ↦ a.2.1)[i.val]'(by simpa using hi) =
            (c.arrows.map fun a ↦ a.2.1)[j.val]'(by simpa using hj) := by
          simp only [List.getElem_map]
          rw [hci, hcj]
          exact h2
        have hidx := @hinj_target ⟨i.val, by simpa using hi⟩ ⟨j.val, by simpa using hj⟩ heq_y
        exact Fin.ext (@congrArg (Fin (c.arrows.map fun a ↦ a.2.1).length) ℕ _ _ Fin.val hidx)
      · have h0 : c.vertices[0]'(by rw [ArrowWalk.vertices, hcl_qp]; omega) = v :=
          @Quiver.Path.getElem_vertices_zero V ⟨G.Step⟩ v v c
        have hlast : c.vertices[c.length]'(by omega) = v := by
          have hgl := @Quiver.Path.vertices_getLast V ⟨G.Step⟩ v v c
            (@Quiver.Path.vertices_ne_nil V ⟨G.Step⟩ v v c)
          rw [List.getLast_eq_getElem] at hgl
          convert hgl using 2
          omega
        have htail_len : c.vertices.tail.length = c.length := by rw [List.length_tail, hcl]; omega
        have hget_tail : ∀ (k : ℕ) (hk : k < c.length),
            c.vertices.tail[k]'(by omega) = c.vertices[k + 1]'(by omega) := fun k _ ↦ by
          rw [List.getElem_tail]
        have hcyc_eq : ∀ (k : ℕ) (hk : k ≤ c.length),
            c.vertices[k]'(by omega) =
              c.vertices.tail[if k = 0 then c.length - 1 else k - 1]'(by
                split_ifs <;> omega) := by
          intro k hk
          split_ifs with hk0
          · subst hk0
            rw [hget_tail (c.length - 1) (by omega)]
            have : c.length - 1 + 1 = c.length := by omega
            simp only [this]
            exact h0.trans hlast.symm
          · rw [hget_tail (k - 1) (by omega)]
            congr 1; omega
        have h1' : c.vertices[i.val]'(by omega) = c.vertices[j.val + 1]'(by omega) := by
          rw [← arrows_getElem_fst c i.val hi (by omega),
            ← arrows_getElem_snd_fst c j.val hj (by omega), hci, hcj]
          exact h1
        have h2' : c.vertices[i.val + 1]'(by omega) = c.vertices[j.val]'(by omega) := by
          rw [← arrows_getElem_snd_fst c i.val hi (by omega),
            ← arrows_getElem_fst c j.val hj (by omega), hci, hcj]
          exact h2
        rw [hcyc_eq i.val (by omega), ← hget_tail j.val hjv] at h1'
        rw [← hget_tail i.val hiv, hcyc_eq j.val (by omega)] at h2'
        have hinj := List.nodup_iff_injective_getElem.mp htail_nodup
        let idxI : Fin c.vertices.tail.length :=
          ⟨if i.val = 0 then c.length - 1 else i.val - 1, by split_ifs <;> omega⟩
        let idxJ : Fin c.vertices.tail.length :=
          ⟨if j.val = 0 then c.length - 1 else j.val - 1, by split_ifs <;> omega⟩
        have hidx1 : idxI.val = j.val :=
          congrArg Fin.val (@hinj idxI ⟨j.val, by omega⟩ h1')
        have hidx2 : i.val = idxJ.val :=
          congrArg Fin.val (@hinj ⟨i.val, by omega⟩ idxJ h2')
        simp only [idxI, idxJ] at hidx1 hidx2
        exfalso
        split_ifs at hidx1 hidx2 <;> omega

/-- If `G` has `mixedEgirth ≥ 2` and every vertex has `outArcDegree v = 1`, then
`2 ≤ Fintype.card V` whenever `V` is nonempty. -/
theorem two_le_card_of_one_out_two_egirth [Fintype V] [Nonempty V]
    {G : GeneralMixedGraph V} (hout : ∀ v : V, G.outArcDegree v = 1)
    (heg : (2 : ℕ∞) ≤ G.mixedEgirth) : 2 ≤ Fintype.card V := by
  by_contra hlt
  have hle1 : Fintype.card V ≤ 1 := by omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsub : ∀ w : V, w = v₀ := fun w ↦ by
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    exact Subsingleton.elim w v₀
  have h1 : G.arcMult v₀ v₀ = 1 := by
    have hsum := hout v₀
    rw [outArcDegree_def] at hsum
    have huniv : (Finset.univ : Finset V) = {v₀} := by
      ext w
      simp [hsub w]
    rw [huniv, Finset.sum_singleton] at hsum
    exact hsum
  let c : ArrowWalk G.Step v₀ v₀ := (ArrowWalk.nil v₀).cons (.arc ⟨0, by omega⟩)
  have hc : G.IsCycle c := by
    refine ⟨(ArrowWalk.isCycle_def c).mpr ⟨by simp [c, ArrowWalk.length], ?_⟩, ?_⟩
    · simp [c]
    · simp [c, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
  have hle := hc.mixedEgirth_le_length
  have hc1 : (c.length : ℕ∞) = 1 := by simp [c, ArrowWalk.length]
  have hcontr : (2 : ℕ∞) ≤ 1 := heg.trans (hc1 ▸ hle)
  have h21 : (2 : ℕ) ≤ 1 := by exact_mod_cast hcontr
  omega

end CyclesAndGirth

/-! ### 3. General `(z, r, g)`-Mixed Graphs and Minimum Cage Order -/

section MixedCages

variable {V W : Type*}

/-- A finite general mixed graph `G` is a `[z, r; g]`-mixed graph if it is `(z, r)`-mixed
regular and has mixed girth `g`. -/
@[nolint defsWithUnderscore] def IsMixedRegularOfGirth [Fintype V] (G : GeneralMixedGraph V)
    (z r g : ℕ) : Prop :=
  G.IsMixedRegular z r ∧ G.mixedGirth = g

/-- Characterization of `GeneralMixedGraph.IsMixedRegularOfGirth`. -/
theorem isMixedRegularOfGirth_iff [Fintype V] {G : GeneralMixedGraph V} {z r g : ℕ} :
    G.IsMixedRegularOfGirth z r g ↔ G.IsMixedRegular z r ∧ G.mixedGirth = g := .rfl

/-- Pullback of a `GeneralMixedGraph` along an equivalence `e : V ≃ W`. -/
private def comapEquiv (G : GeneralMixedGraph W) (e : V ≃ W) : GeneralMixedGraph V where
  edgeMult p := G.edgeMult (p.map e)
  arcMult u v := G.arcMult (e u) (e v)

private lemma edgeDegree_comapEquiv [Fintype V] [Fintype W] (G : GeneralMixedGraph W)
    (e : V ≃ W) (v : V) : (comapEquiv G e).edgeDegree v = G.edgeDegree (e v) := by
  simp only [edgeDegree_def, comapEquiv, Sym2.map_mk]
  congr 1
  exact Fintype.sum_equiv e _ (fun w ↦ G.edgeMult s(e v, w)) fun x ↦ by simp

private lemma outArcDegree_comapEquiv [Fintype V] [Fintype W] (G : GeneralMixedGraph W)
    (e : V ≃ W) (v : V) : (comapEquiv G e).outArcDegree v = G.outArcDegree (e v) := by
  simp only [outArcDegree_def, comapEquiv]
  exact Fintype.sum_equiv e _ (fun w ↦ G.arcMult (e v) w) fun _ ↦ rfl

private lemma inArcDegree_comapEquiv [Fintype V] [Fintype W] (G : GeneralMixedGraph W)
    (e : V ≃ W) (v : V) : (comapEquiv G e).inArcDegree v = G.inArcDegree (e v) := by
  simp only [inArcDegree_def, comapEquiv]
  exact Fintype.sum_equiv e _ (fun u ↦ G.arcMult u (e v)) fun _ ↦ rfl

private def mapStepEquiv (G : GeneralMixedGraph W) (e : V ≃ W) {u v : V}
    (s : (comapEquiv G e).Step u v) : G.Step (e u) (e v) :=
  match s with
  | .edge idx => .edge ⟨idx.val, by
      have h := idx.isLt
      simp only [comapEquiv, Sym2.map_mk] at h
      exact h⟩
  | .arc idx => .arc ⟨idx.val, idx.isLt⟩

private def invMapStepEquiv (G : GeneralMixedGraph W) (e : V ≃ W) {u v : W}
    (s : G.Step u v) : (comapEquiv G e).Step (e.symm u) (e.symm v) :=
  match s with
  | .edge idx => .edge ⟨idx.val, by simp [comapEquiv, Sym2.map_mk]⟩
  | .arc idx => .arc ⟨idx.val, by simp [comapEquiv]⟩

private def mapWalkEquiv (G : GeneralMixedGraph W) (e : V ≃ W) :
    ∀ {u v : V}, ArrowWalk (comapEquiv G e).Step u v → ArrowWalk G.Step (e u) (e v)
  | _, _, .nil u => .nil (e u)
  | _, _, .cons p s => (mapWalkEquiv G e p).cons (mapStepEquiv G e s)

private lemma length_mapWalkEquiv (G : GeneralMixedGraph W) (e : V ≃ W) {u v : V}
    (p : ArrowWalk (comapEquiv G e).Step u v) :
    (mapWalkEquiv G e p).length = p.length := by
  induction p with
  | nil =>
    rw [mapWalkEquiv]
    exact (@Quiver.Path.length_nil W ⟨G.Step⟩ (e u)).trans
      (@Quiver.Path.length_nil V ⟨(comapEquiv G e).Step⟩ u).symm
  | cons q s ih =>
    rw [mapWalkEquiv, ← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append,
      List.length_singleton, ArrowWalk.length_arrows, ih]
    symm
    rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append,
      List.length_singleton, ArrowWalk.length_arrows]

private lemma vertices_mapWalkEquiv (G : GeneralMixedGraph W) (e : V ≃ W) {u v : V}
    (p : ArrowWalk (comapEquiv G e).Step u v) :
    (mapWalkEquiv G e p).vertices = p.vertices.map e := by
  induction p with
  | nil => simp [mapWalkEquiv]
  | cons q s ih =>
    rw [mapWalkEquiv, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
      List.concat_eq_append, List.map_append, List.map_singleton, ih]

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y hxy
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [Sym2.map_mk, Sym2.eq_iff] at hxy ⊢
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨hf h1, hf h2⟩
  · exact .inr ⟨hf h1, hf h2⟩

private lemma map_stepId_mapWalkEquiv (G : GeneralMixedGraph W) (e : V ≃ W) {u v : V}
    (p : ArrowWalk (comapEquiv G e).Step u v) :
    (mapWalkEquiv G e p).arrows.map stepId =
      (p.arrows.map stepId).map
        (Sum.map (Prod.map (Sym2.map e) id) (Prod.map e (Prod.map e id))) := by
  induction p with
  | nil => simp [mapWalkEquiv, ArrowWalk.arrows_nil]
  | @cons x y q s ih =>
    rw [mapWalkEquiv, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, List.map_append,
      List.map_append, List.map_append, List.map_singleton, List.map_singleton, List.map_singleton,
      ih]
    congr 1
    cases s <;> simp [mapStepEquiv, stepId]

private lemma isCycle_mapWalkEquiv (G : GeneralMixedGraph W) (e : V ≃ W) {v : V}
    {c : ArrowWalk (comapEquiv G e).Step v v} (hc : (comapEquiv G e).IsCycle c) :
    G.IsCycle (mapWalkEquiv G e c) := by
  refine ⟨(ArrowWalk.isCycle_def _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [length_mapWalkEquiv]
    exact hc.pos_length
  · rw [vertices_mapWalkEquiv, ← List.map_tail]
    exact (((ArrowWalk.isCycle_def c).mp hc.1).2).map e.injective
  · rw [map_stepId_mapWalkEquiv]
    refine hc.2.map ?_
    rintro (⟨sx, nx⟩ | ⟨ax, bx, nx⟩) (⟨sy, ny⟩ | ⟨ay, by_, ny⟩) hxy
    · simp only [Sum.map_inl, Prod.map_apply, id_eq, Sum.inl.injEq, Prod.mk.injEq] at hxy
      exact congrArg Sum.inl (Prod.ext (sym2_map_injective e.injective hxy.1) hxy.2)
    · simp at hxy
    · simp at hxy
    · simp only [Sum.map_inr, Prod.map_apply, id_eq, Sum.inr.injEq, Prod.mk.injEq] at hxy
      exact congrArg Sum.inr (Prod.ext (e.injective hxy.1) (Prod.ext (e.injective hxy.2.1) hxy.2.2))

private def invMapWalkEquiv (G : GeneralMixedGraph W) (e : V ≃ W) :
    ∀ {u v : W}, ArrowWalk G.Step u v → ArrowWalk (comapEquiv G e).Step (e.symm u) (e.symm v)
  | _, _, .nil u => .nil (e.symm u)
  | _, _, .cons p s => (invMapWalkEquiv G e p).cons (invMapStepEquiv G e s)

private lemma length_invMapWalkEquiv (G : GeneralMixedGraph W) (e : V ≃ W) {u v : W}
    (p : ArrowWalk G.Step u v) :
    (invMapWalkEquiv G e p).length = p.length := by
  induction p with
  | nil =>
    rw [invMapWalkEquiv]
    exact (@Quiver.Path.length_nil V ⟨(comapEquiv G e).Step⟩ (e.symm u)).trans
      (@Quiver.Path.length_nil W ⟨G.Step⟩ u).symm
  | cons q s ih =>
    rw [invMapWalkEquiv, ← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append,
      List.length_singleton, ArrowWalk.length_arrows, ih]
    symm
    rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append,
      List.length_singleton, ArrowWalk.length_arrows]

private lemma vertices_invMapWalkEquiv (G : GeneralMixedGraph W) (e : V ≃ W) {u v : W}
    (p : ArrowWalk G.Step u v) :
    (invMapWalkEquiv G e p).vertices = p.vertices.map e.symm := by
  induction p with
  | nil => simp [invMapWalkEquiv]
  | cons q s ih =>
    rw [invMapWalkEquiv, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
      List.concat_eq_append, List.map_append, List.map_singleton, ih]

private lemma map_stepId_invMapWalkEquiv (G : GeneralMixedGraph W) (e : V ≃ W) {u v : W}
    (p : ArrowWalk G.Step u v) :
    (invMapWalkEquiv G e p).arrows.map stepId =
      (p.arrows.map stepId).map
        (Sum.map (Prod.map (Sym2.map e.symm) id) (Prod.map e.symm (Prod.map e.symm id))) := by
  induction p with
  | nil => simp [invMapWalkEquiv, ArrowWalk.arrows_nil]
  | @cons x y q s ih =>
    rw [invMapWalkEquiv, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, List.map_append,
      List.map_append, List.map_append, List.map_singleton, List.map_singleton, List.map_singleton,
      ih]
    congr 1
    cases s <;> simp [invMapStepEquiv, stepId]

private lemma isCycle_invMapWalkEquiv (G : GeneralMixedGraph W) (e : V ≃ W) {v : W}
    {c : ArrowWalk G.Step v v} (hc : G.IsCycle c) :
    (comapEquiv G e).IsCycle (invMapWalkEquiv G e c) := by
  refine ⟨(ArrowWalk.isCycle_def _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [length_invMapWalkEquiv]
    exact hc.pos_length
  · rw [vertices_invMapWalkEquiv, ← List.map_tail]
    exact (((ArrowWalk.isCycle_def c).mp hc.1).2).map e.symm.injective
  · rw [map_stepId_invMapWalkEquiv]
    refine hc.2.map ?_
    rintro (⟨sx, nx⟩ | ⟨ax, bx, nx⟩) (⟨sy, ny⟩ | ⟨ay, by_, ny⟩) hxy
    · simp only [Sum.map_inl, Prod.map_apply, id_eq, Sum.inl.injEq, Prod.mk.injEq] at hxy
      exact congrArg Sum.inl (Prod.ext (sym2_map_injective e.symm.injective hxy.1) hxy.2)
    · simp at hxy
    · simp at hxy
    · simp only [Sum.map_inr, Prod.map_apply, id_eq, Sum.inr.injEq, Prod.mk.injEq] at hxy
      exact congrArg Sum.inr
        (Prod.ext (e.symm.injective hxy.1) (Prod.ext (e.symm.injective hxy.2.1) hxy.2.2))

private lemma mixedEgirth_comapEquiv (G : GeneralMixedGraph W) (e : V ≃ W) :
    (comapEquiv G e).mixedEgirth = G.mixedEgirth := by
  refine le_antisymm ?_ ?_
  · rw [le_mixedEgirth_iff]
    intro w c hc
    have hle := (isCycle_invMapWalkEquiv G e hc).mixedEgirth_le_length
    rwa [length_invMapWalkEquiv] at hle
  · rw [le_mixedEgirth_iff]
    intro v c hc
    have hle := (isCycle_mapWalkEquiv G e hc).mixedEgirth_le_length
    rwa [length_mapWalkEquiv] at hle

private lemma isMixedRegularOfGirth_comapEquiv [Fintype V] [Fintype W] (G : GeneralMixedGraph W)
    (e : V ≃ W) {z r g : ℕ} (h : G.IsMixedRegularOfGirth z r g) :
    (comapEquiv G e).IsMixedRegularOfGirth z r g := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [inArcDegree_comapEquiv, outArcDegree_comapEquiv, edgeDegree_comapEquiv]
    exact h.1 (e v)
  · rw [mixedGirth_eq_toNat, mixedEgirth_comapEquiv, ← mixedGirth_eq_toNat]
    exact h.2

/-- Existence of a `[z, r; g]`-general mixed graph on `Fin n` with `0 < n`. -/
@[nolint defsWithUnderscore] def ExistsMixedRegularGirthOfOrder (z r g n : ℕ) : Prop :=
  0 < n ∧ ∃ G : GeneralMixedGraph (Fin n), G.IsMixedRegularOfGirth z r g

/-- Characterization of `GeneralMixedGraph.ExistsMixedRegularGirthOfOrder`. -/
theorem existsMixedRegularGirthOfOrder_iff {z r g n : ℕ} :
    ExistsMixedRegularGirthOfOrder z r g n ↔
      0 < n ∧ ∃ G : GeneralMixedGraph (Fin n), G.IsMixedRegularOfGirth z r g := .rfl

/-- Transfer `G.IsMixedRegularOfGirth z r g` on any nonempty finite `V` to
`ExistsMixedRegularGirthOfOrder z r g (Fintype.card V)`. -/
theorem ExistsMixedRegularGirthOfOrder.of_fintype {V : Type*} [Fintype V] [Nonempty V]
    {G : GeneralMixedGraph V} {z r g : ℕ} (h : G.IsMixedRegularOfGirth z r g) :
    ExistsMixedRegularGirthOfOrder z r g (Fintype.card V) := by
  classical
  refine ⟨Fintype.card_pos, ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  exact ⟨comapEquiv G e.symm, isMixedRegularOfGirth_comapEquiv G e.symm h⟩

/-- A nonempty finite general mixed graph `G` is a `[z, r; g]`-mixed cage if it is a
`[z, r; g]`-mixed graph of minimum possible order. -/
@[nolint defsWithUnderscore] def IsMixedCage [Fintype V] (G : GeneralMixedGraph V)
    (z r g : ℕ) : Prop :=
  Nonempty V ∧ G.IsMixedRegularOfGirth z r g ∧
    ∀ ⦃n : ℕ⦄, ExistsMixedRegularGirthOfOrder z r g n → Fintype.card V ≤ n

/-- Minimum order of a `[z, r; g]`-general mixed graph (`0` if none exists). -/
@[nolint defsWithUnderscore] noncomputable def mixedCageOrder (z r g : ℕ) : ℕ :=
  sInf {n : ℕ | ExistsMixedRegularGirthOfOrder z r g n}

/-- Any order `n` admitting a `[z, r; g]`-general mixed graph satisfies
`mixedCageOrder z r g ≤ n`. -/
theorem mixedCageOrder_le {z r g n : ℕ} (h : ExistsMixedRegularGirthOfOrder z r g n) :
    mixedCageOrder z r g ≤ n :=
  Nat.sInf_le h

/-- Any nonempty finite `[z, r; g]`-general mixed graph satisfies
`mixedCageOrder z r g ≤ Fintype.card V`. -/
theorem mixedCageOrder_le_card {V : Type*} [Fintype V] [Nonempty V]
    {G : GeneralMixedGraph V} {z r g : ℕ} (h : G.IsMixedRegularOfGirth z r g) :
    mixedCageOrder z r g ≤ Fintype.card V :=
  mixedCageOrder_le (ExistsMixedRegularGirthOfOrder.of_fintype h)

/-- Lower-bound characterization of `mixedCageOrder z r g` when a witness exists. -/
theorem le_mixedCageOrder_iff {z r g m : ℕ} (h : ∃ n, ExistsMixedRegularGirthOfOrder z r g n) :
    m ≤ mixedCageOrder z r g ↔ ∀ n, ExistsMixedRegularGirthOfOrder z r g n → m ≤ n := by
  have hne : ({n : ℕ | ExistsMixedRegularGirthOfOrder z r g n}).Nonempty := h
  exact ⟨fun hm _ hn ↦ hm.trans (mixedCageOrder_le hn), fun hm ↦ hm _ (Nat.sInf_mem hne)⟩

/-- Characterization of `GeneralMixedGraph.IsMixedCage` in terms of `mixedCageOrder`. -/
theorem isMixedCage_iff_card_eq_mixedCageOrder {V : Type*} [Fintype V]
    {G : GeneralMixedGraph V} {z r g : ℕ} :
    G.IsMixedCage z r g ↔
      Nonempty V ∧ G.IsMixedRegularOfGirth z r g ∧ Fintype.card V = mixedCageOrder z r g := by
  constructor
  · rintro ⟨hne, hG, hmin⟩
    refine ⟨hne, hG, le_antisymm ?_ (mixedCageOrder_le_card hG)⟩
    exact (le_mixedCageOrder_iff ⟨Fintype.card V, ExistsMixedRegularGirthOfOrder.of_fintype hG⟩).mpr
      fun _ hn ↦ hmin hn
  · rintro ⟨hne, hG, hcard⟩
    exact ⟨hne, hG, fun _ hn ↦ hcard ▸ mixedCageOrder_le hn⟩

end MixedCages

/-! ### 4. Bijection with `PaperLib.MixedGraph` for `z = 1` and `3 ≤ g` -/

section SimpleBridge

variable {V : Type*}

/-- Embed a simple loopless `MixedGraph V` as a `GeneralMixedGraph V`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ofMixedGraph (X : MixedGraph V) :
    GeneralMixedGraph V where
  edgeMult e := by classical exact if e ∈ X.digon.edgeSet then 1 else 0
  arcMult u v := by classical exact if X.arc u v then 1 else 0

/-- Undirected degree in `ofMixedGraph X` equals `X.digonDegree`. -/
theorem edgeDegree_ofMixedGraph [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] (v : V) :
    (ofMixedGraph X).edgeDegree v = X.digonDegree v := by
  classical
  rw [edgeDegree_def, MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hself : s(v, v) ∉ X.digon.edgeSet := by
    simp only [SimpleGraph.mem_edgeSet]
    exact X.digon.loopless.irrefl v
  have h0 : (ofMixedGraph X).edgeMult s(v, v) = 0 := by
    simp [ofMixedGraph, hself]
  rw [h0, zero_add]
  have hterm : ∀ w : V,
      (ofMixedGraph X).edgeMult s(v, w) =
        if w ∈ X.digon.neighborFinset v then 1 else 0 := fun w ↦ by
    simp [ofMixedGraph, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_edgeSet]
  simp_rw [hterm, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Outgoing arc degree in `ofMixedGraph X` equals `X.outArcDegree`. -/
theorem outArcDegree_ofMixedGraph [Fintype V] (X : MixedGraph V)
    [DecidableRel X.arc] (v : V) :
    (ofMixedGraph X).outArcDegree v = X.outArcDegree v := by
  classical
  rw [outArcDegree_def, MixedGraph.outArcDegree_def]
  have hterm : ∀ w : V,
      (ofMixedGraph X).arcMult v w = if X.arc v w then 1 else 0 := fun w ↦ by
    simp [ofMixedGraph]
  simp_rw [hterm, Finset.sum_boole, Nat.cast_id]

/-- Incoming arc degree in `ofMixedGraph X` equals `X.inArcDegree`. -/
theorem inArcDegree_ofMixedGraph [Fintype V] (X : MixedGraph V)
    [DecidableRel X.arc] (v : V) :
    (ofMixedGraph X).inArcDegree v = X.inArcDegree v := by
  classical
  rw [inArcDegree_def, MixedGraph.inArcDegree_def]
  have hterm : ∀ u : V,
      (ofMixedGraph X).arcMult u v = if X.arc u v then 1 else 0 := fun u ↦ by
    simp [ofMixedGraph]
  simp_rw [hterm, Finset.sum_boole, Nat.cast_id]

/-- Regularity correspondence between `ofMixedGraph X` and `X`. -/
theorem isMixedRegular_ofMixedGraph_iff [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (z r : ℕ) :
    (ofMixedGraph X).IsMixedRegular z r ↔ X.IsMixedRegular z r := by
  simp only [isMixedRegular_iff, MixedGraph.isMixedRegular_iff,
    inArcDegree_ofMixedGraph, outArcDegree_ofMixedGraph, edgeDegree_ofMixedGraph]

private lemma toDigraph_adj_of_step {X : MixedGraph V} {u v : V}
    (s : (ofMixedGraph X).Step u v) : X.toDigraph.Adj u v := by
  classical
  cases s with
  | edge idx =>
    have hlt : 0 < (ofMixedGraph X).edgeMult s(u, v) := lt_of_le_of_lt (Nat.zero_le _) idx.isLt
    simp only [ofMixedGraph] at hlt
    split_ifs at hlt with hmem
    · exact (X.toDigraph_adj u v).mpr (.inl ((SimpleGraph.mem_edgeSet _).mp hmem))
    · omega
  | arc idx =>
    have hlt : 0 < (ofMixedGraph X).arcMult u v := lt_of_le_of_lt (Nat.zero_le _) idx.isLt
    simp only [ofMixedGraph] at hlt
    split_ifs at hlt with harc
    · exact (X.toDigraph_adj u v).mpr (.inr harc)
    · omega

private def mapOfMixedStep {X : MixedGraph V} {u v : V} (s : (ofMixedGraph X).Step u v) :
    X.toDigraph.AdjHom u v :=
  ⟨toDigraph_adj_of_step s⟩

private def mapOfMixedWalk {X : MixedGraph V} :
    ∀ {u v : V}, ArrowWalk (ofMixedGraph X).Step u v → ArrowWalk X.toDigraph.AdjHom u v
  | _, _, .nil u => .nil u
  | _, _, .cons p s => (mapOfMixedWalk p).cons (mapOfMixedStep s)

private lemma length_mapOfMixedWalk {X : MixedGraph V} {u v : V}
    (p : ArrowWalk (ofMixedGraph X).Step u v) :
    (mapOfMixedWalk p).length = p.length := by
  induction p with
  | nil =>
    rw [mapOfMixedWalk]
    exact (@Quiver.Path.length_nil V ⟨X.toDigraph.AdjHom⟩ u).trans
      (@Quiver.Path.length_nil V ⟨(ofMixedGraph X).Step⟩ u).symm
  | cons q s ih =>
    rw [mapOfMixedWalk, ← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append,
      List.length_singleton, ArrowWalk.length_arrows, ih]
    symm
    rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append,
      List.length_singleton, ArrowWalk.length_arrows]

private lemma vertices_mapOfMixedWalk {X : MixedGraph V} {u v : V}
    (p : ArrowWalk (ofMixedGraph X).Step u v) :
    (mapOfMixedWalk p).vertices = p.vertices := by
  induction p with
  | nil => simp [mapOfMixedWalk]
  | cons q s ih =>
    rw [mapOfMixedWalk, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, ih]

private lemma absurd_of_stepId_ne_of_ofMixedGraph {X : MixedGraph V} {u v : V}
    (s₁ : (ofMixedGraph X).Step v u) (s₂ : (ofMixedGraph X).Step u v)
    (hne : stepId ⟨v, u, s₁⟩ ≠ stepId ⟨u, v, s₂⟩) : False := by
  classical
  cases s₁ with
  | edge idx₁ =>
    cases s₂ with
    | edge idx₂ =>
      have h1 : idx₁.val = 0 := by
        have hle : (ofMixedGraph X).edgeMult s(v, u) ≤ 1 := by
          simp only [ofMixedGraph]; split_ifs <;> omega
        omega
      have h2 : idx₂.val = 0 := by
        have hle : (ofMixedGraph X).edgeMult s(u, v) ≤ 1 := by
          simp only [ofMixedGraph]; split_ifs <;> omega
        omega
      exact hne (by simp [stepId, Sym2.eq_swap, h1, h2])
    | arc idx₂ =>
      have hdig : X.digon.Adj v u := by
        have hlt : 0 < (ofMixedGraph X).edgeMult s(v, u) := lt_of_le_of_lt (Nat.zero_le _) idx₁.isLt
        simp only [ofMixedGraph] at hlt
        split_ifs at hlt with hmem
        · exact (SimpleGraph.mem_edgeSet _).mp hmem
        · omega
      have harc : X.arc u v := by
        have hlt : 0 < (ofMixedGraph X).arcMult u v := lt_of_le_of_lt (Nat.zero_le _) idx₂.isLt
        simp only [ofMixedGraph] at hlt
        split_ifs at hlt with ha
        · exact ha
        · omega
      exact X.disjoint_digon_arc hdig.symm harc
  | arc idx₁ =>
    cases s₂ with
    | edge idx₂ =>
      have harc : X.arc v u := by
        have hlt : 0 < (ofMixedGraph X).arcMult v u := lt_of_le_of_lt (Nat.zero_le _) idx₁.isLt
        simp only [ofMixedGraph] at hlt
        split_ifs at hlt with ha
        · exact ha
        · omega
      have hdig : X.digon.Adj u v := by
        have hlt : 0 < (ofMixedGraph X).edgeMult s(u, v) := lt_of_le_of_lt (Nat.zero_le _) idx₂.isLt
        simp only [ofMixedGraph] at hlt
        split_ifs at hlt with hmem
        · exact (SimpleGraph.mem_edgeSet _).mp hmem
        · omega
      exact X.disjoint_digon_arc hdig.symm harc
    | arc idx₂ =>
      have ha₁ : X.arc v u := by
        have hlt : 0 < (ofMixedGraph X).arcMult v u := lt_of_le_of_lt (Nat.zero_le _) idx₁.isLt
        simp only [ofMixedGraph] at hlt
        split_ifs at hlt with ha
        · exact ha
        · omega
      have ha₂ : X.arc u v := by
        have hlt : 0 < (ofMixedGraph X).arcMult u v := lt_of_le_of_lt (Nat.zero_le _) idx₂.isLt
        simp only [ofMixedGraph] at hlt
        split_ifs at hlt with ha
        · exact ha
        · omega
      exact X.arc_asymm ha₁ ha₂

private lemma isMixedCycle_mapOfMixedWalk {X : MixedGraph V} {v : V}
    {c : ArrowWalk (ofMixedGraph X).Step v v} (hc : (ofMixedGraph X).IsCycle c) :
    X.IsMixedCycle (mapOfMixedWalk c) := by
  rw [MixedGraph.isMixedCycle_iff_isCycle_and_three_le_length]
  have hc' : (mapOfMixedWalk c).IsCycle := by
    rw [ArrowWalk.isCycle_def, length_mapOfMixedWalk, vertices_mapOfMixedWalk]
    exact (ArrowWalk.isCycle_def c).mp hc.1
  refine ⟨hc', ?_⟩
  have h2 : 2 ≤ c.length := by
    have hpos := hc.pos_length
    by_contra hlt
    have hc1 : c.length = 1 := by omega
    cases c with
    | nil => simp [ArrowWalk.length] at hc1
    | @cons u _ q s =>
      cases q with
      | nil => exact X.isLoopless_toDigraph v (toDigraph_adj_of_step s)
      | cons _ _ =>
        change _ + 1 + 1 = 1 at hc1
        omega
  by_contra hlt3
  have hlen_c : c.length = 2 := by
    rw [length_mapOfMixedWalk] at hlt3
    omega
  cases c with
  | nil => simp [ArrowWalk.length] at hlen_c
  | @cons u _ q s₂ =>
    cases q with
    | nil => simp [ArrowWalk.length] at hlen_c
    | @cons w _ r s₁ =>
      cases r with
      | nil =>
        have hnodup : [stepId ⟨v, u, s₁⟩, stepId ⟨u, v, s₂⟩].Nodup := by
          simpa [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] using hc.2
        have hne : stepId ⟨v, u, s₁⟩ ≠ stepId ⟨u, v, s₂⟩ := by simpa using hnodup
        exact absurd_of_stepId_ne_of_ofMixedGraph s₁ s₂ hne
      | cons _ _ =>
        change _ + 1 + 1 + 1 = 2 at hlen_c
        omega

private noncomputable def liftToOfMixedStep {X : MixedGraph V} {u v : V}
    (e : X.toDigraph.AdjHom u v) : (ofMixedGraph X).Step u v := by
  classical
  exact if hd : X.digon.Adj u v then
    .edge ⟨0, by simp [ofMixedGraph, hd]⟩
  else
    .arc ⟨0, by
      have ha : X.arc u v := ((X.toDigraph_adj u v).mp e.down).resolve_left hd
      simp [ofMixedGraph, ha]⟩

private noncomputable def liftToOfMixedWalk {X : MixedGraph V} :
    ∀ {u v : V}, ArrowWalk X.toDigraph.AdjHom u v → ArrowWalk (ofMixedGraph X).Step u v
  | _, _, .nil u => .nil u
  | _, _, .cons p e => (liftToOfMixedWalk p).cons (liftToOfMixedStep e)

private lemma length_liftToOfMixedWalk {X : MixedGraph V} {u v : V}
    (p : ArrowWalk X.toDigraph.AdjHom u v) :
    (liftToOfMixedWalk p).length = p.length := by
  induction p with
  | nil =>
    rw [liftToOfMixedWalk]
    exact (@Quiver.Path.length_nil V ⟨(ofMixedGraph X).Step⟩ u).trans
      (@Quiver.Path.length_nil V ⟨X.toDigraph.AdjHom⟩ u).symm
  | cons q e ih =>
    rw [liftToOfMixedWalk, ← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append,
      List.length_singleton, ArrowWalk.length_arrows, ih]
    symm
    rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_cons, List.length_append,
      List.length_singleton, ArrowWalk.length_arrows]

private lemma vertices_liftToOfMixedWalk {X : MixedGraph V} {u v : V}
    (p : ArrowWalk X.toDigraph.AdjHom u v) :
    (liftToOfMixedWalk p).vertices = p.vertices := by
  induction p with
  | nil => simp [liftToOfMixedWalk]
  | cons q e ih =>
    rw [liftToOfMixedWalk, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, ih]

private lemma isCycle_liftToOfMixedWalk {X : MixedGraph V} {v : V}
    {c : ArrowWalk X.toDigraph.AdjHom v v} (hc : X.IsMixedCycle c) :
    (ofMixedGraph X).IsCycle (liftToOfMixedWalk c) := by
  have hc' : (liftToOfMixedWalk c).IsCycle := by
    rw [ArrowWalk.isCycle_def, length_liftToOfMixedWalk, vertices_liftToOfMixedWalk]
    exact (ArrowWalk.isCycle_def c).mp hc.1
  have hlen : 3 ≤ (liftToOfMixedWalk c).length := by
    rw [length_liftToOfMixedWalk]
    exact hc.three_le_length
  exact isCycle_of_three_le_length hc' hlen

/-- Extended mixed girth of `ofMixedGraph X` equals `X.mixedEgirth`. -/
theorem mixedEgirth_ofMixedGraph (X : MixedGraph V) :
    (ofMixedGraph X).mixedEgirth = X.mixedEgirth := by
  refine le_antisymm ?_ ?_
  · rw [MixedGraph.le_mixedEgirth_iff]
    intro v c hc
    have hle := (isCycle_liftToOfMixedWalk hc).mixedEgirth_le_length
    rwa [length_liftToOfMixedWalk] at hle
  · rw [le_mixedEgirth_iff]
    intro v c hc
    have hle := (isMixedCycle_mapOfMixedWalk hc).mixedEgirth_le_length
    rwa [length_mapOfMixedWalk] at hle

/-- Natural-number mixed girth of `ofMixedGraph X` equals `X.mixedGirth`. -/
theorem mixedGirth_ofMixedGraph (X : MixedGraph V) :
    (ofMixedGraph X).mixedGirth = X.mixedGirth := by
  rw [mixedGirth_eq_toNat, MixedGraph.mixedGirth_def, mixedEgirth_ofMixedGraph]

/-- `(z, r, g)`-regularity-and-girth correspondence between `ofMixedGraph X` and `X`. -/
theorem isMixedRegularOfGirth_ofMixedGraph_iff [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (z r g : ℕ) :
    (ofMixedGraph X).IsMixedRegularOfGirth z r g ↔ X.IsMixedRegularOfGirth z r g := by
  rw [isMixedRegularOfGirth_iff, MixedGraph.isMixedRegularOfGirth_iff,
    isMixedRegular_ofMixedGraph_iff, mixedGirth_ofMixedGraph]

private lemma edgeMult_self_eq_zero_of_two_le {G : GeneralMixedGraph V}
    (heg : (2 : ℕ∞) ≤ G.mixedEgirth) (v : V) : G.edgeMult s(v, v) = 0 := by
  by_contra hne
  have hpos : 0 < G.edgeMult s(v, v) := Nat.pos_of_ne_zero hne
  let c : ArrowWalk G.Step v v := (ArrowWalk.nil v).cons (.edge ⟨0, hpos⟩)
  have hc : G.IsCycle c := by
    refine ⟨(ArrowWalk.isCycle_def c).mpr ⟨by simp [c, ArrowWalk.length], ?_⟩, ?_⟩
    · simp [c]
    · simp [c, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
  have hle := heg.trans hc.mixedEgirth_le_length
  have hc1 : (c.length : ℕ∞) = 1 := by simp [c, ArrowWalk.length]
  rw [hc1] at hle
  have h21 : (2 : ℕ) ≤ 1 := by exact_mod_cast hle
  omega

private lemma arcMult_self_eq_zero_of_two_le {G : GeneralMixedGraph V}
    (heg : (2 : ℕ∞) ≤ G.mixedEgirth) (v : V) : G.arcMult v v = 0 := by
  by_contra hne
  have hpos : 0 < G.arcMult v v := Nat.pos_of_ne_zero hne
  let c : ArrowWalk G.Step v v := (ArrowWalk.nil v).cons (.arc ⟨0, hpos⟩)
  have hc : G.IsCycle c := by
    refine ⟨(ArrowWalk.isCycle_def c).mpr ⟨by simp [c, ArrowWalk.length], ?_⟩, ?_⟩
    · simp [c]
    · simp [c, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
  have hle := heg.trans hc.mixedEgirth_le_length
  have hc1 : (c.length : ℕ∞) = 1 := by simp [c, ArrowWalk.length]
  rw [hc1] at hle
  have h21 : (2 : ℕ) ≤ 1 := by exact_mod_cast hle
  omega

private lemma not_two_cycle_of_three_le {G : GeneralMixedGraph V}
    (heg : (3 : ℕ∞) ≤ G.mixedEgirth) {u v : V} (huv : u ≠ v)
    (s₁ : G.Step u v) (s₂ : G.Step v u)
    (hne : stepId ⟨u, v, s₁⟩ ≠ stepId ⟨v, u, s₂⟩) : False := by
  let c : ArrowWalk G.Step u u := ((ArrowWalk.nil u).cons s₁).cons s₂
  have hc : G.IsCycle c := by
    refine ⟨(ArrowWalk.isCycle_def c).mpr ⟨by simp [c, ArrowWalk.length], ?_⟩, ?_⟩
    · simpa [c, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil] using Ne.symm huv
    · simpa [c, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] using hne
  have hle := heg.trans hc.mixedEgirth_le_length
  have hc2 : (c.length : ℕ∞) = 2 := by simp [c, ArrowWalk.length]
  rw [hc2] at hle
  have h32 : (3 : ℕ) ≤ 2 := by exact_mod_cast hle
  omega

private lemma edgeMult_le_one_of_three_le {G : GeneralMixedGraph V}
    (heg : (3 : ℕ∞) ≤ G.mixedEgirth) (u v : V) : G.edgeMult s(u, v) ≤ 1 := by
  by_cases huv : u = v
  · subst huv
    have h0 := edgeMult_self_eq_zero_of_two_le (le_trans (by decide) heg) u
    omega
  · by_contra hgt
    have h2 : 2 ≤ G.edgeMult s(u, v) := by omega
    exact not_two_cycle_of_three_le heg huv (.edge ⟨0, by omega⟩)
      (.edge ⟨1, by rw [Sym2.eq_swap]; omega⟩) (by simp [stepId])

private lemma arcMult_le_one_of_outArcDegree_eq_one [Fintype V] {G : GeneralMixedGraph V}
    (hout : ∀ v : V, G.outArcDegree v = 1) (u v : V) : G.arcMult u v ≤ 1 := by
  have hle : G.arcMult u v ≤ ∑ w : V, G.arcMult u w :=
    Finset.single_le_sum (fun w _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  rw [← outArcDegree_def, hout u] at hle
  exact hle

private lemma not_edge_and_arc_of_three_le {G : GeneralMixedGraph V}
    (heg : (3 : ℕ∞) ≤ G.mixedEgirth) {u v : V}
    (he : 1 ≤ G.edgeMult s(u, v)) (ha : 1 ≤ G.arcMult u v) : False := by
  have huv : u ≠ v := by
    intro h
    subst h
    have h0 := arcMult_self_eq_zero_of_two_le (le_trans (by decide) heg) u
    omega
  exact not_two_cycle_of_three_le heg huv (.arc ⟨0, by omega⟩)
    (.edge ⟨0, by rw [Sym2.eq_swap]; omega⟩) (by simp [stepId])

private lemma not_arc_asymm_of_three_le {G : GeneralMixedGraph V}
    (heg : (3 : ℕ∞) ≤ G.mixedEgirth) {u v : V}
    (ha₁ : 1 ≤ G.arcMult u v) (ha₂ : 1 ≤ G.arcMult v u) : False := by
  have huv : u ≠ v := by
    intro h
    subst h
    have h0 := arcMult_self_eq_zero_of_two_le (le_trans (by decide) heg) u
    omega
  exact not_two_cycle_of_three_le heg huv (.arc ⟨0, by omega⟩) (.arc ⟨0, by omega⟩)
    (by simp [stepId, huv])

/-- Convert a `GeneralMixedGraph V` with out-degree `1` and girth at least `3` into a simple
loopless `PaperLib.MixedGraph V`. -/
@[nolint defsWithUnderscore] noncomputable def toMixedGraph {G : GeneralMixedGraph V}
    (heg : (3 : ℕ∞) ≤ G.mixedEgirth) :
    MixedGraph V where
  digon :=
    { Adj := fun u v ↦ 1 ≤ G.edgeMult s(u, v)
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun v hv ↦ by
        have h0 := edgeMult_self_eq_zero_of_two_le (le_trans (by decide) heg) v
        omega⟩ }
  arc u v := 1 ≤ G.arcMult u v
  arc_asymm _ _ h1 h2 := not_arc_asymm_of_three_le heg h1 h2
  disjoint_digon_arc _ _ hd ha := not_edge_and_arc_of_three_le heg hd ha

/-- Round-trip identity `ofMixedGraph (toMixedGraph heg) = G` when `∀ v, G.outArcDegree v = 1` and
`3 ≤ G.mixedEgirth`. -/
theorem ofMixedGraph_toMixedGraph [Fintype V] {G : GeneralMixedGraph V}
    (hout : ∀ v : V, G.outArcDegree v = 1) (heg : (3 : ℕ∞) ≤ G.mixedEgirth) :
    ofMixedGraph (toMixedGraph heg) = G := by
  classical
  apply GeneralMixedGraph.ext
  · funext e
    induction e using Sym2.ind with
    | _ u v =>
      have hle := edgeMult_le_one_of_three_le heg u v
      have hmem : s(u, v) ∈ (toMixedGraph heg).digon.edgeSet ↔ 1 ≤ G.edgeMult s(u, v) := .rfl
      simp only [ofMixedGraph, hmem]
      split_ifs with h1 <;> omega
  · funext u v
    have hle := arcMult_le_one_of_outArcDegree_eq_one hout u v
    by_cases h1 : 1 ≤ G.arcMult u v <;>
      simp only [ofMixedGraph, toMixedGraph, h1, ↓reduceIte] <;> omega

/-- For `3 ≤ g` and `z = 1`, order existence in `GeneralMixedGraph` coincides identically with
`PaperLib`'s `MixedGraph.ExistsMixedRegularGirthOfOrder 1 r g n`. -/
theorem existsMixedRegularGirthOfOrder_one_iff_simple {r g n : ℕ} (hg : 3 ≤ g) :
    ExistsMixedRegularGirthOfOrder 1 r g n ↔
      MixedGraph.ExistsMixedRegularGirthOfOrder 1 r g n := by
  classical
  constructor
  · rintro ⟨hpos, G, hreg, hmg⟩
    have heg : (3 : ℕ∞) ≤ G.mixedEgirth := by
      have heq := (mixedGirth_eq_iff_mixedEgirth_eq (by omega)).mp hmg
      rw [heq]
      exact Nat.cast_le.mpr hg
    have hout : ∀ v, G.outArcDegree v = 1 := fun v ↦ (hreg v).2.1
    let X := toMixedGraph heg
    have hX : X.IsMixedRegularOfGirth 1 r g := by
      rw [← isMixedRegularOfGirth_ofMixedGraph_iff X 1 r g,
        ofMixedGraph_toMixedGraph hout heg]
      exact ⟨hreg, hmg⟩
    exact MixedGraph.existsMixedRegularGirthOfOrder_iff.mpr
      ⟨hpos, X, inferInstance, inferInstance, hX⟩
  · rintro h
    obtain ⟨hpos, X, _, _, hX⟩ := MixedGraph.existsMixedRegularGirthOfOrder_iff.mp h
    exact ⟨hpos, ofMixedGraph X,
      (isMixedRegularOfGirth_ofMixedGraph_iff X 1 r g).mpr hX⟩

/-- For `3 ≤ g`, the general mixed-cage order `mixedCageOrder 1 r g` coincides identically with
`PaperLib`'s `MixedGraph.mixedCageOrder 1 r g`. -/
theorem mixedCageOrder_one_eq_simple {r g : ℕ} (hg : 3 ≤ g) :
    mixedCageOrder 1 r g = MixedGraph.mixedCageOrder 1 r g := by
  rw [mixedCageOrder, MixedGraph.mixedCageOrder_def]
  congr 1
  ext n
  exact existsMixedRegularGirthOfOrder_one_iff_simple hg

end SimpleBridge

end GeneralMixedGraph

end Papers.arxiv_2206_07153
