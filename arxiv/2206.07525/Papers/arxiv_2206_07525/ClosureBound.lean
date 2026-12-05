module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2206_07525.Invariants

import Mathlib.Tactic.Abel

/-!
# Bounding Chromatic Number with a $C_4$-Closure

Under standard Lean axioms, this module formalizes Section 3 ("Bounding Chromatic Number with a
$C_4$ Closure") of Maya Sankar, *Homotopy and the Homomorphism Threshold of Odd Cycles*
(`arXiv:2206.07525v1`), building on `Papers.«arxiv-2206.07525».Invariants`.

Given a graph homomorphism `φ : G →g H` from a discretely simply connected, non-bipartite simple
graph `G` into an arbitrary simple graph `H` (without finiteness or decidability assumptions on the
vertex types), we prove that `H` contains an edge `f` lying on an odd cycle of length at most
`s = min { |φ(V(C))| : C an odd cycle of G }` such that
`G.chromaticNumber ≤ max 4 (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber`.

The argument proceeds in three stages:
1. Eulerian multigraph decomposition on `Multiset (Sym2 W)` and strong induction on edge-multiset
   cardinality yield an edge `e ∈ F` whose image `φ(e)` lies on an odd cycle supported on `φ(F)`
   and for which some `phiClosure φ e`-intersection invariant evaluates to `1` on `F`.
2. When `G.edgeSet` is partitioned into two `φ`-stable sets `A` and `B` such that the edge-induced
   subgraph `G_A` is connected and non-bipartite, every `B`-walk between vertices of `G_A` has even
   length and `φ`-identifies its endpoints, allowing any `φ`-fiber-constant proper `r`-coloring of
   `G_A` to extend to a proper `r`-coloring of `G`.
3. Combining the bipartiteness of `G \ A` for `A = phiClosure φ e` with a dichotomy on whether
   `G_A` is bipartite yields the $C_4$-closure chromatic number bound.

## Main declarations

* Cycle support and Eulerian multigraph decomposition: `ncard_support_of_isCycle`,
  `ncard_image_support_eq_card_toFinset_image`, `exists_isCycle_odd_submultiset`,
  `support_subset_image_of_edges_subset_map`, `exists_odd_closedWalk_of_even_multidegree`,
  `exists_odd_isCycle_of_even_multidegree`.
* Odd-cycle edge selection with nontrivial `phiClosure` invariant:
  `exists_edge_odd_cycle_and_phiClosure_inv`,
  `exists_edge_odd_cycle_and_phiClosure_inv_univ`,
  `exists_edge_odd_cycle_and_phiClosure_inv_of_odd_walk`.
* Coloring extension across a `φ`-stable partition: `map_mem_edgeVertices`,
  `edgeInducedMapHom`, `edgeInducedMapHom_apply`, `edgeInducedMapHom_coe`,
  `even_length_and_map_eq_of_edges_mem_compl`,
  `exists_coloring_extension_of_isPhiStable_partition`,
  `chromaticNumber_le_inter_of_isPhiStable_compl`,
  `chromaticNumber_le_of_isPhiStable_partition`,
  `chromaticNumber_le_fromEdgeSet_of_isPhiStable_partition`.
* Main $C_4$-closure chromatic bound: `colorable_mul_of_le_sup`,
  `colorable_four_of_isBipartite_partition`,
  `colorable_four_of_isBipartite_edgeInduced_and_deleteEdges`,
  `chromaticNumber_edgeInducedSubgraph_c4Closure_eq`,
  `exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure_of_odd`,
  `exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure_of_isCycle`,
  `exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure`.

## Source correspondence

* `main.tex`, Section 3 ("Bounding Chromatic Number with a $C_4$
  Closure", lines 414–505):
  * `\label{lem:edge-on-short-odd}` (lines 433–453): `exists_odd_closedWalk_of_even_multidegree`,
    `exists_odd_isCycle_of_even_multidegree`, `exists_edge_odd_cycle_and_phiClosure_inv`,
    `exists_edge_odd_cycle_and_phiClosure_inv_univ`,
    `exists_edge_odd_cycle_and_phiClosure_inv_of_odd_walk`.
  * `\label{lem:extend-coloring}` (lines 456–490): `even_length_and_map_eq_of_edges_mem_compl`,
    `exists_coloring_extension_of_isPhiStable_partition`,
    `chromaticNumber_le_of_isPhiStable_partition`,
    `chromaticNumber_le_fromEdgeSet_of_isPhiStable_partition`.
  * `\label{keylem1}` (lines 418–425, 492–504):
    `colorable_four_of_isBipartite_edgeInduced_and_deleteEdges`,
    `exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure_of_odd`,
    `exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure_of_isCycle`,
    `exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure`.
-/

@[expose] public section

namespace Papers.arxiv_2206_07525

open SimpleGraph

/-! ### 1. Parity, Cycle Support Cardinality, and Odd-Cycle Submultiset Extraction -/

section CycleExtraction

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private lemma natCast_zmod_two_eq_zero_iff {n : ℕ} : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma natCast_zmod_two_eq_one_iff {n : ℕ} : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← natCast_zmod_two_eq_zero_iff]
  rcases zmod_two_eq_zero_or_one (n : ZMod 2) with h | h <;> simp [h]

/-- The set of vertices visited by a simple cycle `D` has `Set.ncard` equal to `D.length`. -/
lemma ncard_support_of_isCycle {w₀ : W} {D : H.Walk w₀ w₀} (hD : D.IsCycle) :
    Set.ncard {w | w ∈ D.support} = D.length := by
  rcases D with _ | @⟨_, w₁, _, h₀₁, Q⟩
  · exact absurd rfl hD.ne_nil
  · have hnodup : Q.support.Nodup := by simpa using hD.support_nodup
    have hset : {w | w ∈ (Walk.cons h₀₁ Q).support} = {w | w ∈ Q.support} := by
      ext w
      simp only [Set.mem_ofPred_eq, Walk.support_cons, List.mem_cons]
      exact ⟨fun h ↦ h.elim (· ▸ Q.end_mem_support) id, Or.inr⟩
    classical
    rw [hset, ← List.coe_toFinset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hnodup, Walk.length_support, Walk.length_cons]

/-- Under decidable equality on vertices, `Set.ncard` of the image of a walk's support agrees with
the `Finset.card` of `P.support.toFinset.image φ`. -/
lemma ncard_image_support_eq_card_toFinset_image [DecidableEq V] [DecidableEq W]
    (φ : V → W) {u v : V} (P : G.Walk u v) :
    Set.ncard (φ '' {x | x ∈ P.support}) = (P.support.toFinset.image φ).card := by
  rw [← Set.ncard_coe_finset (P.support.toFinset.image φ), Finset.coe_image, List.coe_toFinset]

private lemma isCycle_of_odd_of_nodup_tail {u : W} {P : H.Walk u u}
    (hodd : Odd P.length) (hnodup : P.support.tail.Nodup) : P.IsCycle := by
  cases P with
  | nil => simp at hodd
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := Walk.IsPath.mk' (by simpa using hnodup)
    rw [Walk.cons_isCycle_iff]
    refine ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact H.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hodd
        exact Nat.not_odd_iff.mpr rfl hodd
      | @cons _ z _ h₃ q'' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact H.ne_of_adj h₁ hux
          · have hnodup' : (Walk.cons h₃ q'').support.Nodup := by
              have h := hqpath.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at h
              exact h.2
            rw [Walk.support_cons, List.nodup_cons] at hnodup'
            exact hnodup'.1 (huy ▸ q''.end_mem_support)
        · have hx_in : x ∈ (Walk.cons h₃ q'').support :=
            Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem'
          have h := hqpath.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at h
          exact h.1 hx_in

private lemma exists_closed_subwalk_of_not_nodup {a b : W} (q : H.Walk a b)
    (hnodup : ¬ q.support.Nodup) :
    ∃ (z : W) (q₁ : H.Walk a z) (q₂ : H.Walk z z) (q₃ : H.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · exact ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, by simp⟩
    · have hrnot : ¬ r.support.Nodup := fun hr ↦ hnodup ⟨hxr, hr⟩
      obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih hrnot
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

/-- Every odd closed walk `P` in `H` contains an odd simple cycle `D` whose length, vertex support,
and edge multiset are bounded by those of `P`. -/
theorem exists_isCycle_odd_submultiset {u : W} {P : H.Walk u u} (hodd : Odd P.length) :
    ∃ (w₀ : W) (D : H.Walk w₀ w₀),
      D.IsCycle ∧ Odd D.length ∧ D.length ≤ P.length ∧
      (∀ x ∈ D.support, x ∈ P.support) ∧ edgeMultiset D ≤ edgeMultiset P := by
  suffices ∀ n, ∀ {u : W} (P : H.Walk u u), P.length = n → Odd P.length →
      ∃ (w₀ : W) (D : H.Walk w₀ w₀),
        D.IsCycle ∧ Odd D.length ∧ D.length ≤ P.length ∧
        (∀ x ∈ D.support, x ∈ P.support) ∧ edgeMultiset D ≤ edgeMultiset P from
    this P.length P rfl hodd
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u P hlen hodd
    by_cases hnodup : P.support.tail.Nodup
    · exact ⟨u, P, isCycle_of_odd_of_nodup_tail hodd hnodup, hodd, le_rfl,
        fun _ hx ↦ hx, le_rfl⟩
    · cases P with
      | nil => simp at hodd
      | @cons _ x _ h₁ q =>
        have hqnot : ¬ q.support.Nodup := by simpa using hnodup
        obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_of_not_nodup q hqnot
        let P' : H.Walk u u := Walk.cons h₁ (q₁.append q₃)
        have hm_eq : edgeMultiset (Walk.cons h₁ (q₁.append (q₂.append q₃))) =
            edgeMultiset P' + edgeMultiset q₂ := by
          have hc : ∀ (e : Sym2 W) (m : Multiset (Sym2 W)), e ::ₘ m = {e} + m := fun _ _ ↦ rfl
          simp only [P', edgeMultiset_cons, edgeMultiset_append, hc]
          abel
        have hsum : P'.length + q₂.length = n := by
          subst hlen
          simp only [P', Walk.length_cons, Walk.length_append]
          omega
        have hP'pos : 0 < P'.length := by simp [P']
        have hodd_or : Odd P'.length ∨ Odd q₂.length := by
          by_contra! hneven
          exact (Nat.not_even_iff_odd.mpr (hlen ▸ hodd)) (hsum ▸ hneven.1.add hneven.2)
        rcases hodd_or with hoddP' | hoddq₂
        · obtain ⟨w₀, D, hD, hDodd, hDle, hDsupp, hDm⟩ :=
            ih P'.length (by omega) P' rfl hoddP'
          refine ⟨w₀, D, hD, hDodd, hDle.trans (by omega), fun y hy ↦ ?_, ?_⟩
          · have hy' := hDsupp y hy
            simp only [P', Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff] at hy' ⊢
            tauto
          · rw [hm_eq]
            exact hDm.trans (Multiset.le_add_right _ _)
        · obtain ⟨w₀, D, hD, hDodd, hDle, hDsupp, hDm⟩ :=
            ih q₂.length (by omega) q₂ rfl hoddq₂
          refine ⟨w₀, D, hD, hDodd, hDle.trans (by omega), fun y hy ↦ ?_, ?_⟩
          · have hy' := hDsupp y hy
            simp only [Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff]
            tauto
          · rw [hm_eq, add_comm]
            exact hDm.trans (Multiset.le_add_right _ _)

private lemma eq_start_or_exists_mem_edges {a b : W} (Q : H.Walk a b) {w : W}
    (hw : w ∈ Q.support) : w = a ∨ ∃ f ∈ Q.edges, w ∈ f := by
  induction Q with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact Or.inl hw
  | @cons x y c h R ih =>
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwr
    · exact Or.inl rfl
    · rcases ih hwr with rfl | ⟨f, hf, hwf⟩
      · exact Or.inr ⟨s(x, w), by simp, Sym2.mem_mk_right x w⟩
      · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hwf⟩

/-- If every edge of a positive-length walk `D` in `H` belongs to the `φ`-image of the edges of a
walk `C` in `G`, then every vertex visited by `D` belongs to `φ '' {v | v ∈ C.support}`. -/
lemma support_subset_image_of_edges_subset_map (φ : G →g H) {v₁ v₂ : V} (C : G.Walk v₁ v₂)
    {w₁ w₂ : W} {D : H.Walk w₁ w₂} (hlen : 0 < D.length)
    (hedges : ∀ f ∈ D.edges, f ∈ (edgeMultiset C).map (Sym2.map φ)) :
    {w | w ∈ D.support} ⊆ φ '' {v | v ∈ C.support} := by
  intro w hw
  have hex_edge : ∃ f ∈ D.edges, w ∈ f := by
    cases D with
    | nil => simp at hlen
    | @cons a b c h R =>
      rcases eq_start_or_exists_mem_edges (Walk.cons h R) hw with rfl | hex
      · exact ⟨s(w, b), by simp, Sym2.mem_mk_left w b⟩
      · exact hex
  obtain ⟨f, hfD, hwf⟩ := hex_edge
  obtain ⟨e, heC, rfl⟩ := Multiset.mem_map.mp (hedges f hfD)
  rw [mem_edgeMultiset] at heC
  induction e using Sym2.ind with
  | _ x y =>
    change w ∈ s(φ x, φ y) at hwf
    rw [Sym2.mem_iff] at hwf
    rcases hwf with rfl | rfl
    · exact ⟨x, Walk.fst_mem_support_of_mem_edges C heC, rfl⟩
    · exact ⟨y, Walk.snd_mem_support_of_mem_edges C heC, rfl⟩

end CycleExtraction

/-! ### 2. Eulerian Multigraph Decomposition and Nontrivial $\phi$-Closure Invariants -/

section ShortOddCycleEdge

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Mod-2 multiplicity-counted vertex incidence count in an edge multiset on `W`. -/
private noncomputable def incMod2 (M : Multiset (Sym2 W)) (u : W) : ZMod 2 :=
  ((multisetInter M {f : Sym2 W | u ∈ f}).card : ZMod 2)

private lemma incMod2_zero (u : W) : incMod2 (0 : Multiset (Sym2 W)) u = 0 := by
  simp [incMod2]

private lemma incMod2_add (M₁ M₂ : Multiset (Sym2 W)) (u : W) :
    incMod2 (M₁ + M₂) u = incMod2 M₁ u + incMod2 M₂ u := by
  simp [incMod2, Nat.cast_add]

private lemma incMod2_cons (f : Sym2 W) (M : Multiset (Sym2 W)) (u : W) :
    incMod2 (f ::ₘ M) u = incMod2 {f} u + incMod2 M u := by
  change incMod2 ({f} + M) u = incMod2 {f} u + incMod2 M u
  exact incMod2_add {f} M u

private lemma incMod2_singleton_of_ne {a b : W} (hab : a ≠ b) (u : W) :
    incMod2 {s(a, b)} u =
      by classical exact (if u = a then 1 else 0) + (if u = b then 1 else 0) := by
  classical
  simp only [incMod2, multisetInter_singleton, Set.mem_ofPred_eq, Sym2.mem_iff]
  by_cases hua : u = a
  · subst hua
    simp [hab]
  · by_cases hub : u = b
    · subst hub
      simp [hua]
    · simp [hua, hub]

private lemma incMod2_edgeMultiset {x y : W} (P : H.Walk x y) (u : W) :
    incMod2 (edgeMultiset P) u =
      by classical exact (if u = x then 1 else 0) + (if u = y then 1 else 0) := by
  classical
  induction P with
  | nil =>
    rw [edgeMultiset_nil, incMod2_zero, CharTwo.add_self_eq_zero]
  | @cons a b c h Q ih =>
    rw [edgeMultiset_cons, incMod2_cons, incMod2_singleton_of_ne h.ne u, ih]
    set ia : ZMod 2 := if u = a then 1 else 0
    set ib : ZMod 2 := if u = b then 1 else 0
    set ic : ZMod 2 := if u = c then 1 else 0
    calc (ia + ib) + (ib + ic)
      _ = ia + (ib + ib) + ic := by abel
      _ = ia + ic := by rw [CharTwo.add_self_eq_zero, add_zero]

private lemma incMod2_edgeMultiset_closed {x : W} (Q : H.Walk x x) (u : W) :
    incMod2 (edgeMultiset Q) u = 0 := by
  classical
  rw [incMod2_edgeMultiset Q u, CharTwo.add_self_eq_zero]

private lemma exists_mem_of_incMod2_eq_one {M : Multiset (Sym2 W)} {u : W}
    (h : incMod2 M u = 1) : ∃ f ∈ M, u ∈ f := by
  have hcard : (multisetInter M {f : Sym2 W | u ∈ f}).card ≠ 0 := by
    intro h0
    rw [incMod2, h0, Nat.cast_zero] at h
    exact zero_ne_one h
  obtain ⟨f, hf⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hcard)
  rw [mem_multisetInter] at hf
  exact ⟨f, hf.1, hf.2⟩

private lemma card_multisetInter_map_eq_phiIncidentSet (φ : G →g H) {A : Set (Sym2 V)}
    {F : Multiset (Sym2 V)} (hFA : ∀ e ∈ F, e ∈ A) (u : W) :
    (multisetInter (F.map (Sym2.map φ)) {f : Sym2 W | u ∈ f}).card =
      (multisetInter F (phiIncidentSet φ A u)).card := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons e F' ih =>
    classical
    have heA : e ∈ A := hFA e (Multiset.mem_cons_self e F')
    have hF' : ∀ e' ∈ F', e' ∈ A := fun e' he' ↦ hFA e' (Multiset.mem_cons_of_mem he')
    rw [Multiset.map_cons, multisetInter_cons, multisetInter_cons]
    have hmem : e ∈ phiIncidentSet φ A u ↔ u ∈ Sym2.map φ e := by
      rw [mem_phiIncidentSet_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨heA, h⟩⟩
    by_cases hu : u ∈ Sym2.map φ e
    · have he_inc : e ∈ phiIncidentSet φ A u := hmem.mpr hu
      simp [hu, he_inc, ih hF']
    · have he_inc : e ∉ phiIncidentSet φ A u := mt hmem.mp hu
      simp [hu, he_inc, ih hF']

private lemma intersectionInvAt_eq_incMod2_map (φ : G →g H) {A : Set (Sym2 V)}
    {F : Multiset (Sym2 V)} (hFA : ∀ e ∈ F, e ∈ A) (u : W) :
    intersectionInvAt φ A u F = incMod2 (F.map (Sym2.map φ)) u := by
  rw [intersectionInvAt_def, intersectionInv_def, incMod2,
    card_multisetInter_map_eq_phiIncidentSet φ hFA u]

private lemma exists_walk_to_start_of_incMod2 {M₀ : Multiset (Sym2 W)}
    (hM₀_edges : ∀ f ∈ M₀, f ∈ H.edgeSet) {u₀ u₁ : W}
    (hparity : ∀ u : W, incMod2 M₀ u =
      by classical exact (if u = u₀ then 1 else 0) + (if u = u₁ then 1 else 0)) :
    ∃ (P : H.Walk u₁ u₀) (K : Multiset (Sym2 W)), M₀ = edgeMultiset P + K := by
  suffices ∀ n, ∀ (z : W) (P : H.Walk u₁ z) (K : Multiset (Sym2 W)),
      K.card = n → M₀ = edgeMultiset P + K →
      ∃ (P' : H.Walk u₁ u₀) (K' : Multiset (Sym2 W)), M₀ = edgeMultiset P' + K' from
    this M₀.card u₁ .nil M₀ rfl (by simp)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z P K hcard hdecomp
    by_cases hzu₀ : z = u₀
    · subst hzu₀
      exact ⟨P, K, hdecomp⟩
    · have hKz : incMod2 K z = 1 := by
        classical
        have hm := congrArg (fun N ↦ incMod2 N z) hdecomp
        rw [hparity z, incMod2_add, incMod2_edgeMultiset P z] at hm
        simp only [hzu₀, ↓reduceIte, zero_add] at hm
        set iz : ZMod 2 := if z = u₁ then 1 else 0
        have hcancel : iz + ((iz + 1) + incMod2 K z) = 0 := by
          rw [← hm, CharTwo.add_self_eq_zero]
        have hstep : 1 + incMod2 K z = 0 := by
          calc 1 + incMod2 K z
            _ = (iz + iz) + (1 + incMod2 K z) := by rw [CharTwo.add_self_eq_zero, zero_add]
            _ = iz + ((iz + 1) + incMod2 K z) := by abel
            _ = 0 := hcancel
        rcases zmod_two_eq_zero_or_one (incMod2 K z) with h0 | h1
        · rw [h0, add_zero] at hstep
          exact absurd hstep one_ne_zero
        · exact h1
      obtain ⟨f, hfK, hzf⟩ := exists_mem_of_incMod2_eq_one hKz
      have hfM₀ : f ∈ M₀ := by
        rw [hdecomp]
        exact Multiset.mem_add.mpr (Or.inr hfK)
      have hfH : f ∈ H.edgeSet := hM₀_edges f hfM₀
      obtain ⟨K₁, rfl⟩ := Multiset.exists_cons_of_mem hfK
      have hex_next : ∃ (z' : W) (hz' : H.Adj z z'), f = s(z, z') := by
        induction f using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := hfH
          simp only [Sym2.mem_iff] at hzf
          rcases hzf with rfl | rfl
          · exact ⟨b, hab, rfl⟩
          · exact ⟨a, hab.symm, Sym2.eq_swap⟩
      obtain ⟨z', hz', rfl⟩ := hex_next
      let P₁ : H.Walk u₁ z' := P.append (Walk.cons hz' .nil)
      have hdecomp₁ : M₀ = edgeMultiset P₁ + K₁ := by
        have hc : ∀ (f : Sym2 W) (m : Multiset (Sym2 W)), f ::ₘ m = {f} + m := fun _ _ ↦ rfl
        rw [hdecomp]
        simp only [P₁, edgeMultiset_append, edgeMultiset_cons, edgeMultiset_nil, hc]
        abel
      have hlt : K₁.card < n := by
        rw [← hcard, Multiset.card_cons]
        omega
      exact ih K₁.card hlt z' P₁ K₁ rfl hdecomp₁

/-- Eulerian multigraph odd closed walk existence: every odd-cardinality multiset `M` of edges of
`H` with even multiplicity-counted incidence at every vertex contains the edge multiset of an odd
closed walk `P` of `H`. -/
theorem exists_odd_closedWalk_of_even_multidegree {M : Multiset (Sym2 W)}
    (hM : ∀ f ∈ M, f ∈ H.edgeSet) (hodd : Odd M.card)
    (heven : ∀ u : W, Even (multisetInter M {f : Sym2 W | u ∈ f}).card) :
    ∃ (w₀ : W) (P : H.Walk w₀ w₀), Odd P.length ∧ edgeMultiset P ≤ M := by
  suffices ∀ n, ∀ (M : Multiset (Sym2 W)), M.card = n →
      (∀ f ∈ M, f ∈ H.edgeSet) → Odd M.card →
      (∀ u : W, incMod2 M u = 0) →
      ∃ (w₀ : W) (P : H.Walk w₀ w₀) (K : Multiset (Sym2 W)),
        Odd P.length ∧ M = edgeMultiset P + K by
    obtain ⟨w₀, P, K, hPodd, rfl⟩ :=
      this M.card M rfl hM hodd (fun u ↦ natCast_zmod_two_eq_zero_iff.mpr (heven u))
    exact ⟨w₀, P, hPodd, Multiset.le_add_right _ _⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hcard hM hodd hinc
    have hMpos : 0 < M.card := Odd.pos hodd
    obtain ⟨f₀, hf₀M⟩ := Multiset.card_pos_iff_exists_mem.mp hMpos
    have hf₀H : f₀ ∈ H.edgeSet := hM f₀ hf₀M
    obtain ⟨M₀, rfl⟩ := Multiset.exists_cons_of_mem hf₀M
    induction f₀ using Sym2.ind with
    | _ u₀ u₁ =>
      have h₀₁ : H.Adj u₀ u₁ := hf₀H
      have hM₀_edges : ∀ f ∈ M₀, f ∈ H.edgeSet :=
        fun f hf ↦ hM f (Multiset.mem_cons_of_mem hf)
      have hM₀_parity : ∀ u : W, incMod2 M₀ u =
          by classical exact (if u = u₀ then 1 else 0) + (if u = u₁ then 1 else 0) := by
        intro u
        classical
        have h0 := hinc u
        rw [incMod2_cons, incMod2_singleton_of_ne h₀₁.ne u] at h0
        calc incMod2 M₀ u
          _ = (((if u = u₀ then (1 : ZMod 2) else 0) + (if u = u₁ then 1 else 0)) +
                ((if u = u₀ then 1 else 0) + (if u = u₁ then 1 else 0))) + incMod2 M₀ u := by
              rw [CharTwo.add_self_eq_zero, zero_add]
          _ = ((if u = u₀ then 1 else 0) + (if u = u₁ then 1 else 0)) +
                (((if u = u₀ then 1 else 0) + (if u = u₁ then 1 else 0)) + incMod2 M₀ u) := by
              abel
          _ = (if u = u₀ then 1 else 0) + (if u = u₁ then 1 else 0) := by rw [h0, add_zero]
      obtain ⟨P₀, K, hM₀_eq⟩ := exists_walk_to_start_of_incMod2 hM₀_edges hM₀_parity
      let Q : H.Walk u₀ u₀ := Walk.cons h₀₁ P₀
      have hM_eq : s(u₀, u₁) ::ₘ M₀ = edgeMultiset Q + K := by
        rw [hM₀_eq]
        simp [Q, Multiset.cons_add]
      by_cases hQodd : Odd Q.length
      · exact ⟨u₀, Q, K, hQodd, hM_eq⟩
      · have hQeven : Even Q.length := Nat.not_odd_iff_even.mp hQodd
        have hKcard_sum : Q.length + K.card = n := by
          rw [← hcard, hM_eq, Multiset.card_add, card_edgeMultiset]
        have hKlt : K.card < n := by
          have hQpos : 0 < Q.length := by simp [Q]
          omega
        have hKodd : Odd K.card := by
          by_contra hKnot
          rw [Nat.not_odd_iff_even] at hKnot
          exact (Nat.not_even_iff_odd.mpr (hcard ▸ hodd)) (hKcard_sum ▸ hQeven.add hKnot)
        have hK_edges : ∀ f ∈ K, f ∈ H.edgeSet := by
          intro f hf
          apply hM f
          rw [hM_eq]
          exact Multiset.mem_add.mpr (Or.inr hf)
        have hK_inc : ∀ u : W, incMod2 K u = 0 := by
          intro u
          have hu := hinc u
          rw [hM_eq, incMod2_add, incMod2_edgeMultiset_closed Q u, zero_add] at hu
          exact hu
        obtain ⟨w₀, P', K', hP'odd, hK_eq⟩ := ih K.card hKlt K rfl hK_edges hKodd hK_inc
        refine ⟨w₀, P', edgeMultiset Q + K', hP'odd, ?_⟩
        rw [hM_eq, hK_eq]
        abel

/-- Every odd-cardinality multiset `M` of edges of `H` with even multiplicity-counted incidence at
every vertex contains all edges of an odd simple cycle `D` of `H` (including at least one edge
`f ∈ D.edges`). -/
theorem exists_odd_isCycle_of_even_multidegree {M : Multiset (Sym2 W)}
    (hM : ∀ f ∈ M, f ∈ H.edgeSet) (hodd : Odd M.card)
    (heven : ∀ u : W, Even (multisetInter M {f : Sym2 W | u ∈ f}).card) :
    ∃ (w₀ : W) (D : H.Walk w₀ w₀) (f : Sym2 W),
      D.IsCycle ∧ Odd D.length ∧ f ∈ D.edges ∧ edgeMultiset D ≤ M ∧
      ∀ f' ∈ D.edges, f' ∈ M := by
  obtain ⟨u, P, hPodd, hPM⟩ := exists_odd_closedWalk_of_even_multidegree hM hodd heven
  obtain ⟨w₀, D, hDcyc, hDodd, _, _, hDP⟩ := exists_isCycle_odd_submultiset hPodd
  have hDM : edgeMultiset D ≤ M := hDP.trans hPM
  have hex_f : ∃ f : Sym2 W, f ∈ D.edges := by
    rcases D with _ | @⟨_, w₁, _, h₀₁, _⟩
    · exact absurd rfl hDcyc.ne_nil
    · exact ⟨s(w₀, w₁), by simp⟩
  obtain ⟨f, hf⟩ := hex_f
  exact ⟨w₀, D, f, hDcyc, hDodd, hf, hDM,
    fun f' hf' ↦ Multiset.mem_of_le hDM (mem_edgeMultiset.mpr hf')⟩

private lemma phiClosure_inv_multisetInter_eq_zero (φ : G →g H) {e : Sym2 V} (heG : e ∈ G.edgeSet)
    {F : Multiset (Sym2 V)}
    (hIA : intersectionInv (phiClosure φ e) F = 0)
    (hIAu : ∀ u : W, intersectionInvAt φ (phiClosure φ e) u F = 0)
    {B : Set (Sym2 V)} {I : Multiset (Sym2 V) → ZMod 2}
    (hI : IsIntersectionInvariant φ B I) :
    I (multisetInter F (phiClosure φ e)) = 0 := by
  let A := phiClosure φ e
  have hB : IsPhiStable φ B := hI.1
  by_cases heB : e ∈ B
  · have hAB : A ⊆ B := hB.2 e heB
    rcases hI.2 with rfl | ⟨u, rfl⟩
    · rw [intersectionInv_multisetInter, Set.inter_eq_left.mpr hAB]
      exact hIA
    · have hinter : A ∩ phiIncidentSet φ B u = phiIncidentSet φ A u := by
        ext x
        simp only [Set.mem_inter_iff, mem_phiIncidentSet_iff]
        exact ⟨fun ⟨hxA, _, hxu⟩ ↦ ⟨hxA, hxu⟩, fun ⟨hxA, hxu⟩ ↦ ⟨hxA, hAB hxA, hxu⟩⟩
      rw [intersectionInvAt_def, intersectionInv_multisetInter, hinter, ← intersectionInvAt_def]
      exact hIAu u
  · have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      have hcl_eq : phiClosure φ x = A := phiClosure_eq_of_mem φ hxA
      have he_mem : e ∈ phiClosure φ x := hcl_eq ▸ self_mem_phiClosure φ heG
      exact heB (hB.2 x hxB he_mem)
    exact hI.map_eq_zero_of_disjoint hdisj F

/-- Given a homomorphism `φ : G →g H` and an edge multiset `F` in `G.edgeSet` with odd total size
(`intersectionInv G.edgeSet F = 1`) and even vertex-incidence counts over every vertex of `H`
(`∀ u, intersectionInvAt φ G.edgeSet u F = 0`), there exists an edge `e ∈ F` whose image `φ(e)`
lies on an odd simple cycle `D` in `H` using only edges from `F.map (Sym2.map φ)` and for which
some `phiClosure φ e`-intersection invariant evaluates to `1` on `F`. -/
theorem exists_edge_odd_cycle_and_phiClosure_inv (φ : G →g H) {F : Multiset (Sym2 V)}
    (hF : ∀ e ∈ F, e ∈ G.edgeSet)
    (hodd : intersectionInv G.edgeSet F = 1)
    (heven : ∀ u : W, intersectionInvAt φ G.edgeSet u F = 0) :
    ∃ e ∈ F,
      (∃ (w₀ : W) (D : H.Walk w₀ w₀),
        D.IsCycle ∧ Odd D.length ∧ Sym2.map φ e ∈ D.edges ∧
        ∀ f ∈ D.edges, f ∈ F.map (Sym2.map φ)) ∧
      (∃ I : Multiset (Sym2 V) → ZMod 2,
        IsIntersectionInvariant φ (phiClosure φ e) I ∧ I F = 1) := by
  suffices ∀ n, ∀ (F : Multiset (Sym2 V)), F.card = n →
      (∀ e ∈ F, e ∈ G.edgeSet) →
      intersectionInv G.edgeSet F = 1 →
      (∀ u : W, intersectionInvAt φ G.edgeSet u F = 0) →
      ∃ e ∈ F,
        (∃ (w₀ : W) (D : H.Walk w₀ w₀),
          D.IsCycle ∧ Odd D.length ∧ Sym2.map φ e ∈ D.edges ∧
          ∀ f ∈ D.edges, f ∈ F.map (Sym2.map φ)) ∧
        (∃ I : Multiset (Sym2 V) → ZMod 2,
          IsIntersectionInvariant φ (phiClosure φ e) I ∧ I F = 1) from
    this F.card F rfl hF hodd heven
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F hcard hF hodd heven
    have hF_odd_card : Odd F.card := by
      rw [intersectionInv_eq_card_of_subset hF] at hodd
      exact natCast_zmod_two_eq_one_iff.mp hodd
    let M : Multiset (Sym2 W) := F.map (Sym2.map φ)
    have hM_edges : ∀ f ∈ M, f ∈ H.edgeSet := by
      intro f hf
      obtain ⟨e, heF, rfl⟩ := Multiset.mem_map.mp hf
      exact φ.map_mem_edgeSet (hF e heF)
    have hM_odd : Odd M.card := by simpa [M] using hF_odd_card
    have hM_even : ∀ u : W, Even (multisetInter M {f : Sym2 W | u ∈ f}).card := by
      intro u
      rw [← natCast_zmod_two_eq_zero_iff]
      change incMod2 M u = 0
      rw [← intersectionInvAt_eq_incMod2_map φ hF u]
      exact heven u
    obtain ⟨w₀, D, f, hDcyc, hDodd, hfD, _, hfM_all⟩ :=
      exists_odd_isCycle_of_even_multidegree hM_edges hM_odd hM_even
    have hfM : f ∈ M := hfM_all f hfD
    obtain ⟨e, heF, he_map⟩ := Multiset.mem_map.mp hfM
    have heG : e ∈ G.edgeSet := hF e heF
    let A := phiClosure φ e
    by_cases hex : ∃ I : Multiset (Sym2 V) → ZMod 2, IsIntersectionInvariant φ A I ∧ I F = 1
    · exact ⟨e, heF, ⟨w₀, D, hDcyc, hDodd, he_map ▸ hfD, hfM_all⟩, hex⟩
    · have hA_stab : IsPhiStable φ A := isPhiStable_phiClosure φ e
      have hIA_zero : intersectionInv A F = 0 := by
        rcases zmod_two_eq_zero_or_one (intersectionInv A F) with h0 | h1
        · exact h0
        · exact False.elim (hex ⟨intersectionInv A, hA_stab.isIntersectionInvariant φ, h1⟩)
      have hIAu_zero : ∀ u : W, intersectionInvAt φ A u F = 0 := by
        intro u
        rcases zmod_two_eq_zero_or_one (intersectionInvAt φ A u F) with h0 | h1
        · exact h0
        · exact False.elim (hex ⟨intersectionInvAt φ A u,
            hA_stab.isIntersectionInvariantAt φ u, h1⟩)
      let F₁ := multisetInter F A
      let F₂ := multisetInter F Aᶜ
      have hF_split : F₁ + F₂ = F := multisetInter_add_compl F A
      have hF₁_zero : ∀ {B : Set (Sym2 V)} {I : Multiset (Sym2 V) → ZMod 2},
          IsIntersectionInvariant φ B I → I F₁ = 0 :=
        fun hI ↦ phiClosure_inv_multisetInter_eq_zero φ heG hIA_zero hIAu_zero hI
      have hI_eq : ∀ {B : Set (Sym2 V)} {I : Multiset (Sym2 V) → ZMod 2},
          IsIntersectionInvariant φ B I → I F₂ = I F := by
        intro B I hI
        calc I F₂
          _ = 0 + I F₂ := (zero_add _).symm
          _ = I F₁ + I F₂ := by rw [hF₁_zero hI]
          _ = I (F₁ + F₂) := (hI.map_add F₁ F₂).symm
          _ = I F := by rw [hF_split]
      have heF₁ : e ∈ F₁ := mem_multisetInter.mpr ⟨heF, self_mem_phiClosure φ heG⟩
      have hF₁_pos : 0 < F₁.card := Multiset.card_pos_iff_exists_mem.mpr ⟨e, heF₁⟩
      have hF₂_lt : F₂.card < n := by
        have hsum : F₁.card + F₂.card = n := by
          rw [← hcard, ← hF_split, Multiset.card_add]
        omega
      have hF₂_edges : ∀ e' ∈ F₂, e' ∈ G.edgeSet :=
        fun e' he' ↦ hF e' (mem_multisetInter.mp he').1
      have hG_stab : IsPhiStable φ G.edgeSet := isPhiStable_edgeSet φ
      have hF₂_odd : intersectionInv G.edgeSet F₂ = 1 := by
        rw [hI_eq (hG_stab.isIntersectionInvariant φ)]
        exact hodd
      have hF₂_even : ∀ u : W, intersectionInvAt φ G.edgeSet u F₂ = 0 := by
        intro u
        rw [hI_eq (hG_stab.isIntersectionInvariantAt φ u)]
        exact heven u
      obtain ⟨e', he'F₂, ⟨w₀', D', hD'cyc, hD'odd, he'D', hf'M₂⟩, ⟨I, hI, hIF₂⟩⟩ :=
        ih F₂.card hF₂_lt F₂ rfl hF₂_edges hF₂_odd hF₂_even
      refine ⟨e', (mem_multisetInter.mp he'F₂).1,
        ⟨w₀', D', hD'cyc, hD'odd, he'D', fun f' hf' ↦ ?_⟩,
        ⟨I, hI, (hI_eq hI).symm.trans hIF₂⟩⟩
      have hf'_in := hf'M₂ f' hf'
      rw [← hF_split, Multiset.map_add]
      exact Multiset.mem_add.mpr (Or.inr hf'_in)

/-- Variant of `exists_edge_odd_cycle_and_phiClosure_inv` phrased with `Set.univ` intersection
invariants on edge multisets supported in `G.edgeSet`. -/
theorem exists_edge_odd_cycle_and_phiClosure_inv_univ (φ : G →g H) {F : Multiset (Sym2 V)}
    (hF : ∀ e ∈ F, e ∈ G.edgeSet)
    (hodd : intersectionInv Set.univ F = 1)
    (heven : ∀ u : W, intersectionInvAt φ Set.univ u F = 0) :
    ∃ e ∈ F,
      (∃ (w₀ : W) (D : H.Walk w₀ w₀),
        D.IsCycle ∧ Odd D.length ∧ Sym2.map φ e ∈ D.edges ∧
        ∀ f ∈ D.edges, f ∈ F.map (Sym2.map φ)) ∧
      (∃ I : Multiset (Sym2 V) → ZMod 2,
        IsIntersectionInvariant φ (phiClosure φ e) I ∧ I F = 1) := by
  have hoddG : intersectionInv G.edgeSet F = 1 := by
    rw [intersectionInv_eq_card_of_subset hF,
      ← intersectionInv_eq_card_of_subset (fun _ _ ↦ Set.mem_univ _)]
    exact hodd
  have hevenG : ∀ u : W, intersectionInvAt φ G.edgeSet u F = 0 := by
    intro u
    rw [intersectionInvAt_eq_incMod2_map φ hF u,
      ← intersectionInvAt_eq_incMod2_map φ (fun _ _ ↦ Set.mem_univ _) u]
    exact heven u
  exact exists_edge_odd_cycle_and_phiClosure_inv φ hF hoddG hevenG

/-- Specialization of `exists_edge_odd_cycle_and_phiClosure_inv` to the edge multiset of an odd
closed walk `C` in `G`. -/
theorem exists_edge_odd_cycle_and_phiClosure_inv_of_odd_walk (φ : G →g H) {v₀ : V}
    {C : G.Walk v₀ v₀} (hCodd : Odd C.length) :
    ∃ e ∈ C.edges,
      (∃ (w₀ : W) (D : H.Walk w₀ w₀),
        D.IsCycle ∧ Odd D.length ∧ Sym2.map φ e ∈ D.edges ∧
        ∀ f ∈ D.edges, f ∈ (edgeMultiset C).map (Sym2.map φ)) ∧
      (∃ I : Multiset (Sym2 V) → ZMod 2,
        IsIntersectionInvariant φ (phiClosure φ e) I ∧ walkInv I C = 1) := by
  have hC_edges : ∀ e ∈ edgeMultiset C, e ∈ G.edgeSet :=
    fun _ he ↦ edgeMultiset_subset_edgeSet C he
  have hodd : intersectionInv G.edgeSet (edgeMultiset C) = 1 := by
    rw [intersectionInv_eq_card_of_subset hC_edges, card_edgeMultiset]
    exact natCast_zmod_two_eq_one_iff.mpr hCodd
  have heven : ∀ u : W, intersectionInvAt φ G.edgeSet u (edgeMultiset C) = 0 := by
    intro u
    rw [intersectionInvAt_eq_incMod2_map φ hC_edges u, ← edgeMultiset_map φ C]
    exact incMod2_edgeMultiset_closed (C.map φ) u
  obtain ⟨e, heF, hD, I, hI, hIC⟩ :=
    exists_edge_odd_cycle_and_phiClosure_inv φ hC_edges hodd heven
  exact ⟨e, mem_edgeMultiset.mp heF, hD, I, hI, by rwa [walkInv_def]⟩

end ShortOddCycleEdge

/-! ### 3. Extending Colorings Across a $\phi$-Stable Partition -/

section ExtendColoring

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every vertex of `EdgeVertices G A` maps under `φ` into
`EdgeVertices H (Sym2.map φ '' (A ∩ G.edgeSet))`. -/
lemma map_mem_edgeVertices (φ : G →g H) {A : Set (Sym2 V)} {v : V}
    (hv : v ∈ EdgeVertices G A) :
    φ v ∈ EdgeVertices H (Sym2.map φ '' (A ∩ G.edgeSet)) := by
  rw [mem_edgeVertices_iff] at hv ⊢
  obtain ⟨e, ⟨heA, heG⟩, hve⟩ := hv
  refine ⟨Sym2.map φ e, ⟨⟨e, ⟨heA, heG⟩, rfl⟩, φ.map_mem_edgeSet heG⟩, ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hve
    change φ v ∈ s(φ a, φ b)
    rw [Sym2.mem_iff]
    exact hve.elim (fun h ↦ Or.inl (congrArg φ h)) (fun h ↦ Or.inr (congrArg φ h))

/-- Canonical graph homomorphism from `edgeInducedSubgraph G A` to
`edgeInducedSubgraph H (Sym2.map φ '' (A ∩ G.edgeSet))` induced by `φ : G →g H`. -/
def edgeInducedMapHom (φ : G →g H) (A : Set (Sym2 V)) :
    edgeInducedSubgraph G A →g edgeInducedSubgraph H (Sym2.map φ '' (A ∩ G.edgeSet)) where
  toFun x := ⟨φ x.1, map_mem_edgeVertices φ x.2⟩
  map_rel' {x y} hadj := by
    rw [edgeInducedSubgraph_adj] at hadj ⊢
    exact ⟨φ.map_adj hadj.1, ⟨s(x.1, y.1), ⟨hadj.2, hadj.1⟩, rfl⟩⟩

lemma edgeInducedMapHom_apply (φ : G →g H) (A : Set (Sym2 V)) (x : EdgeVertices G A) :
    edgeInducedMapHom φ A x = ⟨φ x.1, map_mem_edgeVertices φ x.2⟩ := rfl

@[simp]
lemma edgeInducedMapHom_coe (φ : G →g H) (A : Set (Sym2 V)) (x : EdgeVertices G A) :
    (edgeInducedMapHom φ A x).1 = φ x.1 := rfl

private lemma walkInv_map_edgeInduced_eq_zero {φ : G →g H} {A B : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ B I)
    (hdisj : Disjoint A B) {x y : EdgeVertices G A} (Q : (edgeInducedSubgraph G A).Walk x y) :
    walkInv I (Q.map (edgeInducedSubgraphHom G A)) = 0 := by
  obtain ⟨B', hB'sub, rfl⟩ := hI.exists_set
  have hnot_mem : ∀ e ∈ edgeMultiset (Q.map (edgeInducedSubgraphHom G A)), e ∉ B' := by
    intro e he heB'
    rw [edgeMultiset_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
    rw [mem_edgeMultiset] at he₀
    have hadj : e₀ ∈ (edgeInducedSubgraph G A).edgeSet := Walk.edges_subset_edgeSet Q he₀
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : (edgeInducedSubgraph G A).Adj a b := hadj
      rw [edgeInducedSubgraph_adj] at hab
      exact Set.disjoint_left.mp hdisj hab.2 (hB'sub heB')
  rw [walkInv_def, intersectionInv_def, multisetInter_eq_zero hnot_mem, Multiset.card_zero,
    Nat.cast_zero]

/-- If `G` is simply connected, `A` and `B` are disjoint edge sets with `B` `φ`-stable, and
`edgeInducedSubgraph G A` is connected and non-bipartite, then every walk `P` in `G` with all edges
in `B` between vertices `v, v' ∈ EdgeVertices G A` has even length and satisfies `φ v = φ v'`. -/
theorem even_length_and_map_eq_of_edges_mem_compl (φ : G →g H) (hG : IsSimplyConnected G)
    {A B : Set (Sym2 V)} (hdisj : Disjoint A B) (hB : IsPhiStable φ B)
    (hAconn : (edgeInducedSubgraph G A).Connected)
    (hAnbip : ¬ (edgeInducedSubgraph G A).IsBipartite)
    {v v' : V} (hv : v ∈ EdgeVertices G A) (hv' : v' ∈ EdgeVertices G A)
    (P : G.Walk v v') (hPB : ∀ e ∈ P.edges, e ∈ B) :
    Even P.length ∧ φ v = φ v' := by
  have hex_cyc : ∃ (x₀ : EdgeVertices G A) (C₀ : (edgeInducedSubgraph G A).Walk x₀ x₀),
      C₀.IsCycle ∧ Odd C₀.length := by
    by_contra hno
    exact hAnbip (SimpleGraph.isBipartite_iff_not_exists_odd_isCycle.mpr hno)
  obtain ⟨x₀, C₀, _, hC₀odd⟩ := hex_cyc
  let C_G : G.Walk x₀.1 x₀.1 := C₀.map (edgeInducedSubgraphHom G A)
  have hCG_odd : Odd C_G.length := by
    change Odd (C₀.map (edgeInducedSubgraphHom G A)).length
    rw [C₀.length_map]
    exact hC₀odd
  obtain ⟨Q₁⟩ := hAconn.preconnected ⟨v', hv'⟩ x₀
  obtain ⟨Q₂⟩ := hAconn.preconnected x₀ ⟨v, hv⟩
  have hex_R : ∃ R : (edgeInducedSubgraph G A).Walk ⟨v', hv'⟩ ⟨v, hv⟩,
      Odd (P.length + R.length) := by
    by_cases hpar : Odd (P.length + (Q₁.append Q₂).length)
    · exact ⟨Q₁.append Q₂, hpar⟩
    · refine ⟨Q₁.append (C₀.append Q₂), ?_⟩
      have hev : Even (P.length + (Q₁.append Q₂).length) := Nat.not_odd_iff_even.mp hpar
      obtain ⟨k₁, hk₁⟩ := hev
      obtain ⟨k₂, hk₂⟩ := hC₀odd
      refine ⟨k₁ + k₂, ?_⟩
      simp only [Walk.length_append] at hk₁ ⊢
      omega
  obtain ⟨R, hPR_odd⟩ := hex_R
  let P' : G.Walk v' v := R.map (edgeInducedSubgraphHom G A)
  have hP'len : P'.length = R.length := R.length_map (edgeInducedSubgraphHom G A)
  let C' : G.Walk v v := P.append P'
  have hC'_odd : Odd C'.length := by
    change Odd (P.append P').length
    rw [Walk.length_append, hP'len]
    exact hPR_odd
  have hI_vanish : ∀ {I : Multiset (Sym2 V) → ZMod 2},
      IsIntersectionInvariant φ B I → walkInv I P = 0 := by
    intro I hI
    have hICG : walkInv I C_G = 0 := walkInv_map_edgeInduced_eq_zero hI hdisj C₀
    have hIC' : walkInv I C' = 0 :=
      (hG.walkInv_eq_of_odd hI hC'_odd hCG_odd).trans hICG
    have hIP' : walkInv I P' = 0 := walkInv_map_edgeInduced_eq_zero hI hdisj R
    rw [hI.walkInv_append P P', hIP', add_zero] at hIC'
    exact hIC'
  have hP_memB : ∀ e ∈ edgeMultiset P, e ∈ B :=
    fun _ he ↦ hPB _ (mem_edgeMultiset.mp he)
  have hPeven : Even P.length := by
    have h0 : walkInv (intersectionInv B) P = 0 :=
      hI_vanish (hB.isIntersectionInvariant φ)
    rw [walkInv_def, intersectionInv_eq_card_of_subset hP_memB, card_edgeMultiset] at h0
    exact natCast_zmod_two_eq_zero_iff.mp h0
  have hφ_eq : φ v = φ v' := by
    classical
    have h0 : walkInv (intersectionInvAt φ B (φ v)) P = 0 :=
      hI_vanish (hB.isIntersectionInvariantAt φ (φ v))
    rw [walkInv_def, intersectionInvAt_eq_incMod2_map φ hP_memB (φ v),
      ← edgeMultiset_map φ P, incMod2_edgeMultiset (P.map φ) (φ v)] at h0
    by_contra hne
    simp [hne] at h0
  exact ⟨hPeven, hφ_eq⟩

private lemma exists_walk_edges_mem_compl_aux {G : SimpleGraph V} {A B : Set (Sym2 V)}
    (hcov : G.edgeSet ⊆ A ∪ B) {v a₀ : V} (Q : G.Walk v a₀)
    (ha₀ : a₀ ∈ EdgeVertices G A) :
    ∃ (x : EdgeVertices G A) (P : G.Walk v x.1), ∀ e ∈ P.edges, e ∈ B := by
  induction Q with
  | nil => exact ⟨⟨_, ha₀⟩, .nil, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | @cons u w _ hadj R ih =>
    by_cases huA : u ∈ EdgeVertices G A
    · exact ⟨⟨u, huA⟩, .nil, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    · have he_notA : s(u, w) ∉ A :=
        fun heA ↦ huA (mem_edgeVertices_left hadj heA)
      have heB : s(u, w) ∈ B := by
        rcases @hcov s(u, w) hadj with heA | heB
        · exact False.elim (he_notA heA)
        · exact heB
      obtain ⟨x, P', hP'B⟩ := ih ha₀
      refine ⟨x, Walk.cons hadj P', fun e he ↦ ?_⟩
      rw [Walk.edges_cons, List.mem_cons] at he
      exact he.elim (· ▸ heB) (hP'B e)

private lemma exists_walk_edges_mem_compl {G : SimpleGraph V} {A B : Set (Sym2 V)}
    (hGconn : G.Connected) (hcov : G.edgeSet ⊆ A ∪ B)
    {a₀ : V} (ha₀ : a₀ ∈ EdgeVertices G A) (v : V) :
    ∃ (x : EdgeVertices G A) (P : G.Walk v x.1), ∀ e ∈ P.edges, e ∈ B := by
  obtain ⟨Q⟩ := hGconn.preconnected v a₀
  exact exists_walk_edges_mem_compl_aux hcov Q ha₀

/-- Under a `φ`-stable partition `G.edgeSet ⊆ A ∪ B` (`Disjoint A B`) on a simply connected graph
`G` where `edgeInducedSubgraph G A` is connected and non-bipartite, any proper `r`-coloring `γ₀`
of `edgeInducedSubgraph G A` that is constant on `φ`-fibers extends to a proper `r`-coloring of
`G`. -/
theorem exists_coloring_extension_of_isPhiStable_partition (φ : G →g H) (hG : IsSimplyConnected G)
    {A B : Set (Sym2 V)} (hdisj : Disjoint A B) (hcov : G.edgeSet ⊆ A ∪ B)
    (hB : IsPhiStable φ B)
    (hAconn : (edgeInducedSubgraph G A).Connected)
    (hAnbip : ¬ (edgeInducedSubgraph G A).IsBipartite)
    {r : ℕ} (γ₀ : (edgeInducedSubgraph G A).Coloring (Fin r))
    (hγ₀ : ∀ x y : EdgeVertices G A, φ x.1 = φ y.1 → γ₀ x = γ₀ y) :
    ∃ γ : G.Coloring (Fin r), ∀ x : EdgeVertices G A, γ x.1 = γ₀ x := by
  have hr_gt_two : 2 < r := by
    by_contra hle
    push Not at hle
    exact hAnbip (Colorable.mono hle ⟨γ₀⟩)
  have hFin_nt : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let altColor : Fin r → Fin r := fun c ↦ Classical.choose (exists_ne c)
  have halt_ne : ∀ c : Fin r, altColor c ≠ c :=
    fun c ↦ Classical.choose_spec (exists_ne c)
  obtain ⟨x₀⟩ := hAconn.nonempty
  have hex : ∀ v : V, ∃ (x : EdgeVertices G A) (P : G.Walk v x.1), ∀ e ∈ P.edges, e ∈ B :=
    exists_walk_edges_mem_compl hG.connected hcov x₀.2
  let chosenX : V → EdgeVertices G A := fun v ↦ Classical.choose (hex v)
  let chosenP : ∀ v : V, G.Walk v (chosenX v).1 :=
    fun v ↦ Classical.choose (Classical.choose_spec (hex v))
  have hchosenP : ∀ (v : V) (e : Sym2 V), e ∈ (chosenP v).edges → e ∈ B :=
    fun v ↦ Classical.choose_spec (Classical.choose_spec (hex v))
  let colorFn : V → Fin r :=
    fun v ↦ if (chosenP v).length % 2 = 0 then γ₀ (chosenX v) else altColor (γ₀ (chosenX v))
  have hcolor_indep : ∀ (v : V) (x : EdgeVertices G A) (P : G.Walk v x.1),
      (∀ e ∈ P.edges, e ∈ B) →
      colorFn v = if P.length % 2 = 0 then γ₀ x else altColor (γ₀ x) := by
    intro v x P hPB
    let W₀ : G.Walk (chosenX v).1 x.1 := (chosenP v).reverse.append P
    have hW₀B : ∀ e ∈ W₀.edges, e ∈ B := by
      intro e he
      simp only [W₀, Walk.edges_append, Walk.edges_reverse, List.mem_append,
        List.mem_reverse] at he
      exact he.elim (hchosenP v e) (hPB e)
    obtain ⟨heven, hφ⟩ :=
      even_length_and_map_eq_of_edges_mem_compl φ hG hdisj hB hAconn hAnbip
        (chosenX v).2 x.2 W₀ hW₀B
    have hlen_mod : (chosenP v).length % 2 = P.length % 2 := by
      simp only [W₀, Walk.length_append, Walk.length_reverse] at heven
      obtain ⟨k, hk⟩ := heven
      omega
    have hcol_eq : γ₀ (chosenX v) = γ₀ x := hγ₀ (chosenX v) x hφ
    dsimp only [colorFn]
    rw [hlen_mod, hcol_eq]
  have hext : ∀ x : EdgeVertices G A, colorFn x.1 = γ₀ x := by
    intro x
    simpa using hcolor_indep x.1 x .nil (fun _ h ↦ False.elim (List.not_mem_nil h))
  refine ⟨Coloring.mk colorFn ?_, hext⟩
  intro u v hadj
  rcases @hcov s(u, v) hadj with heA | heB
  · have huA : u ∈ EdgeVertices G A := mem_edgeVertices_left hadj heA
    have hvA : v ∈ EdgeVertices G A := mem_edgeVertices_right hadj heA
    rw [hext ⟨u, huA⟩, hext ⟨v, hvA⟩]
    exact γ₀.valid ⟨hadj, heA⟩
  · obtain ⟨x, P, hPB⟩ := hex v
    have hP'B : ∀ e ∈ (Walk.cons hadj P).edges, e ∈ B := by
      intro e he
      rw [Walk.edges_cons, List.mem_cons] at he
      exact he.elim (· ▸ heB) (hPB e)
    rw [hcolor_indep u x (Walk.cons hadj P) hP'B, hcolor_indep v x P hPB, Walk.length_cons]
    by_cases hpar : P.length % 2 = 0
    · have hpar' : (P.length + 1) % 2 ≠ 0 := by omega
      simp only [hpar, hpar', ↓reduceIte]
      exact halt_ne (γ₀ x)
    · have hpar' : (P.length + 1) % 2 = 0 := by omega
      simp only [hpar, hpar', ↓reduceIte]
      exact (halt_ne (γ₀ x)).symm

/-- If `G` is simply connected, `A` and `B` are disjoint edge sets covering `G.edgeSet` with `B`
`φ`-stable, and `edgeInducedSubgraph G A` is connected and non-bipartite, then `G.chromaticNumber`
is at most the chromatic number of `edgeInducedSubgraph H (Sym2.map φ '' (A ∩ G.edgeSet))`. -/
theorem chromaticNumber_le_inter_of_isPhiStable_compl (φ : G →g H) (hG : IsSimplyConnected G)
    {A B : Set (Sym2 V)} (hB : IsPhiStable φ B)
    (hdisj : Disjoint A B) (hcov : G.edgeSet ⊆ A ∪ B)
    (hAconn : (edgeInducedSubgraph G A).Connected)
    (hAnbip : ¬ (edgeInducedSubgraph G A).IsBipartite) :
    G.chromaticNumber ≤
      (edgeInducedSubgraph H (Sym2.map φ '' (A ∩ G.edgeSet))).chromaticNumber := by
  refine chromaticNumber_le_of_forall_imp fun r ⟨cH⟩ ↦ ?_
  let γ₀ : (edgeInducedSubgraph G A).Coloring (Fin r) := cH.comp (edgeInducedMapHom φ A)
  have hγ₀ : ∀ x y : EdgeVertices G A, φ x.1 = φ y.1 → γ₀ x = γ₀ y := by
    intro x y hφ
    have hsub : edgeInducedMapHom φ A x = edgeInducedMapHom φ A y := Subtype.ext hφ
    exact congrArg cH hsub
  obtain ⟨γ, _⟩ :=
    exists_coloring_extension_of_isPhiStable_partition φ hG hdisj hcov hB hAconn hAnbip γ₀ hγ₀
  exact ⟨γ⟩

/-- If `G` is simply connected, `A` and `B` are disjoint `φ`-stable edge sets covering `G.edgeSet`,
and `edgeInducedSubgraph G A` is connected and non-bipartite, then `G.chromaticNumber` is at most
the chromatic number of `edgeInducedSubgraph H (Sym2.map φ '' A)`. -/
theorem chromaticNumber_le_of_isPhiStable_partition (φ : G →g H) (hG : IsSimplyConnected G)
    {A B : Set (Sym2 V)} (hA : IsPhiStable φ A) (hB : IsPhiStable φ B)
    (hdisj : Disjoint A B) (hcov : G.edgeSet ⊆ A ∪ B)
    (hAconn : (edgeInducedSubgraph G A).Connected)
    (hAnbip : ¬ (edgeInducedSubgraph G A).IsBipartite) :
    G.chromaticNumber ≤ (edgeInducedSubgraph H (Sym2.map φ '' A)).chromaticNumber := by
  have hinter : A ∩ G.edgeSet = A := Set.inter_eq_left.mpr hA.subset_edgeSet
  rw [← hinter]
  exact chromaticNumber_le_inter_of_isPhiStable_compl φ hG hB hdisj hcov hAconn hAnbip

/-- Variant of `chromaticNumber_le_of_isPhiStable_partition` bounding `G.chromaticNumber` by the
chromatic number of `SimpleGraph.fromEdgeSet (Sym2.map φ '' A)`. -/
theorem chromaticNumber_le_fromEdgeSet_of_isPhiStable_partition (φ : G →g H)
    (hG : IsSimplyConnected G) {A B : Set (Sym2 V)} (hA : IsPhiStable φ A) (hB : IsPhiStable φ B)
    (hdisj : Disjoint A B) (hcov : G.edgeSet ⊆ A ∪ B)
    (hAconn : (edgeInducedSubgraph G A).Connected)
    (hAnbip : ¬ (edgeInducedSubgraph G A).IsBipartite) :
    G.chromaticNumber ≤ (SimpleGraph.fromEdgeSet (Sym2.map φ '' A)).chromaticNumber := by
  have hmap_inter : (Sym2.map φ '' A) ∩ H.edgeSet = Sym2.map φ '' A := by
    refine Set.inter_eq_left.mpr ?_
    rintro _ ⟨e, heA, rfl⟩
    exact φ.map_mem_edgeSet (hA.subset_edgeSet heA)
  calc G.chromaticNumber
    _ ≤ (edgeInducedSubgraph H (Sym2.map φ '' A)).chromaticNumber :=
        chromaticNumber_le_of_isPhiStable_partition φ hG hA hB hdisj hcov hAconn hAnbip
    _ ≤ (SimpleGraph.fromEdgeSet ((Sym2.map φ '' A) ∩ H.edgeSet)).chromaticNumber :=
        chromaticNumber_edgeInducedSubgraph_le H (Sym2.map φ '' A)
    _ = (SimpleGraph.fromEdgeSet (Sym2.map φ '' A)).chromaticNumber := by rw [hmap_inter]

end ExtendColoring

/-! ### 4. Bounding $\chi(G)$ by $\max(4, \chi([f]^\diamond_H))$ -/

section KeyLemma1

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `G ≤ G₁ ⊔ G₂` with `G₁` `m`-colorable and `G₂` `n`-colorable, then `G` is `(m * n)`-colorable
via product coloring. -/
theorem colorable_mul_of_le_sup {G₁ G₂ : SimpleGraph V} (hle : G ≤ G₁ ⊔ G₂)
    {m n : ℕ} (h₁ : G₁.Colorable m) (h₂ : G₂.Colorable n) :
    G.Colorable (m * n) := by
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  let cProd : G.Coloring (Fin m × Fin n) :=
    Coloring.mk (fun v ↦ (c₁ v, c₂ v)) fun {u w} hadj heq ↦ by
      rcases hle hadj with hadj₁ | hadj₂
      · exact c₁.valid hadj₁ (congrArg Prod.fst heq)
      · exact c₂.valid hadj₂ (congrArg Prod.snd heq)
  simpa using cProd.colorable

/-- If `A` and `B` are disjoint edge sets and both `G.deleteEdges B` and `G.deleteEdges A` are
bipartite, then `G` is `4`-colorable. -/
theorem colorable_four_of_isBipartite_partition {A B : Set (Sym2 V)}
    (hdisj : Disjoint A B)
    (h₁ : (G.deleteEdges B).IsBipartite) (h₂ : (G.deleteEdges A).IsBipartite) :
    G.Colorable 4 := by
  have hle : G ≤ G.deleteEdges B ⊔ G.deleteEdges A := by
    intro u v hadj
    rw [sup_adj, deleteEdges_adj, deleteEdges_adj]
    by_cases heA : s(u, v) ∈ A
    · exact Or.inl ⟨hadj, Set.disjoint_left.mp hdisj heA⟩
    · exact Or.inr ⟨hadj, heA⟩
  simpa using colorable_mul_of_le_sup hle h₁ h₂

/-- If both `edgeInducedSubgraph G A` and `G.deleteEdges A` are bipartite, then `G` is
`4`-colorable and `G.chromaticNumber ≤ 4`. -/
theorem colorable_four_of_isBipartite_edgeInduced_and_deleteEdges {A : Set (Sym2 V)}
    (hA : (edgeInducedSubgraph G A).IsBipartite)
    (hB : (G.deleteEdges A).IsBipartite) :
    G.Colorable 4 ∧ G.chromaticNumber ≤ 4 := by
  have hfrom : (SimpleGraph.fromEdgeSet (A ∩ G.edgeSet)).Colorable 2 :=
    (colorable_edgeInducedSubgraph_iff (Or.inr (by decide : 0 < 2))).mp hA
  have hle : G ≤ SimpleGraph.fromEdgeSet (A ∩ G.edgeSet) ⊔ G.deleteEdges A := by
    intro u v hadj
    rw [sup_adj, fromEdgeSet_adj, deleteEdges_adj]
    by_cases heA : s(u, v) ∈ A
    · exact Or.inl ⟨⟨heA, hadj⟩, hadj.ne⟩
    · exact Or.inr ⟨hadj, heA⟩
  have hcol4 : G.Colorable 4 := by
    simpa using colorable_mul_of_le_sup hle hfrom hB
  exact ⟨hcol4, hcol4.chromaticNumber_le⟩

/-- For every edge `f ∈ H.edgeSet`, the chromatic number of `edgeInducedSubgraph H (c4Closure H f)`
equals that of `SimpleGraph.fromEdgeSet (c4Closure H f)`. -/
theorem chromaticNumber_edgeInducedSubgraph_c4Closure_eq {f : Sym2 W} (hf : f ∈ H.edgeSet) :
    (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber =
      (SimpleGraph.fromEdgeSet (c4Closure H f)).chromaticNumber := by
  have hinter : c4Closure H f ∩ H.edgeSet = c4Closure H f :=
    Set.inter_eq_left.mpr (c4Closure_subset_edgeSet H f)
  have hne : (c4Closure H f ∩ H.edgeSet).Nonempty :=
    ⟨f, self_mem_c4Closure hf, hf⟩
  rw [chromaticNumber_edgeInducedSubgraph_eq hne, hinter]

/-- Direct odd-closed-walk form of the $C_4$-closure chromatic bound: given `φ : G →g H` with `G`
simply connected and an odd closed walk `C` in `G`, there exist an edge `f ∈ H.edgeSet` and an odd
simple cycle `D` in `H` containing `f` with vertex support contained in `φ '' {v | v ∈ C.support}`
(hence `D.length ≤ Set.ncard (φ '' {v | v ∈ C.support})`) and
`G.chromaticNumber ≤ max 4 (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber`. -/
theorem exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure_of_odd (φ : G →g H)
    (hG : IsSimplyConnected G) {v₀ : V} {C : G.Walk v₀ v₀} (hCodd : Odd C.length) :
    ∃ (f : Sym2 W) (w₀ : W) (D : H.Walk w₀ w₀),
      f ∈ H.edgeSet ∧ D.IsCycle ∧ Odd D.length ∧ f ∈ D.edges ∧
      {w | w ∈ D.support} ⊆ φ '' {v | v ∈ C.support} ∧
      D.length ≤ Set.ncard (φ '' {v | v ∈ C.support}) ∧
      G.chromaticNumber ≤ max 4 (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber := by
  obtain ⟨e, heC, ⟨w₀, D, hDcyc, hDodd, hfD, hDedges⟩, ⟨I, hI, hIC⟩⟩ :=
    exists_edge_odd_cycle_and_phiClosure_inv_of_odd_walk φ hCodd
  have heG : e ∈ G.edgeSet := Walk.edges_subset_edgeSet C heC
  let f : Sym2 W := Sym2.map φ e
  have hfH : f ∈ H.edgeSet := φ.map_mem_edgeSet heG
  have hsupp : {w | w ∈ D.support} ⊆ φ '' {v | v ∈ C.support} :=
    support_subset_image_of_edges_subset_map φ C (Odd.pos hDodd) hDedges
  have hlen_le : D.length ≤ Set.ncard (φ '' {v | v ∈ C.support}) := by
    rw [← ncard_support_of_isCycle hDcyc]
    exact Set.ncard_le_ncard hsupp ((List.finite_toSet C.support).image φ)
  let A : Set (Sym2 V) := phiClosure φ e
  let B : Set (Sym2 V) := G.edgeSet \ A
  have hB_bip : (G.deleteEdges A).IsBipartite :=
    hG.isBipartite_deleteEdges_of_odd hI hCodd hIC
  have hchi : G.chromaticNumber ≤
      max 4 (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber := by
    by_cases hA_bip : (edgeInducedSubgraph G A).IsBipartite
    · have hle4 : G.chromaticNumber ≤ 4 :=
        (colorable_four_of_isBipartite_edgeInduced_and_deleteEdges hA_bip hB_bip).2
      exact hle4.trans (le_max_left _ _)
    · have hA_stab : IsPhiStable φ A := isPhiStable_phiClosure φ e
      have hB_stab : IsPhiStable φ B := hA_stab.sdiff_edgeSet
      have hdisj : Disjoint A B := disjoint_sdiff_self_right
      have hcov : G.edgeSet ⊆ A ∪ B :=
        (Set.union_sdiff_cancel hA_stab.subset_edgeSet).ge
      have hA_conn : (edgeInducedSubgraph G A).Connected :=
        connected_edgeInducedSubgraph_phiClosure φ heG
      have hle_im : G.chromaticNumber ≤
          (SimpleGraph.fromEdgeSet (Sym2.map φ '' A)).chromaticNumber :=
        chromaticNumber_le_fromEdgeSet_of_isPhiStable_partition φ hG hA_stab hB_stab
          hdisj hcov hA_conn hA_bip
      have hmono : SimpleGraph.fromEdgeSet (Sym2.map φ '' A) ≤
          SimpleGraph.fromEdgeSet (c4Closure H f) :=
        fromEdgeSet_mono (image_phiClosure_subset_c4Closure φ e)
      have hle_cl : G.chromaticNumber ≤
          (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber := by
        rw [chromaticNumber_edgeInducedSubgraph_c4Closure_eq hfH]
        exact hle_im.trans (chromaticNumber_mono _ hmono)
      exact hle_cl.trans (le_max_right _ _)
  exact ⟨f, w₀, D, hfH, hDcyc, hDodd, hfD, hsupp, hlen_le, hchi⟩

/-- Direct odd-cycle form of the $C_4$-closure chromatic bound: given `φ : G →g H` with `G` simply
connected and an odd simple cycle `C` in `G`, there exist an edge `f ∈ H.edgeSet` and an odd simple
cycle `D` in `H` containing `f` with vertex support contained in `φ '' {v | v ∈ C.support}` (hence
`D.length ≤ Set.ncard (φ '' {v | v ∈ C.support})`) and
`G.chromaticNumber ≤ max 4 (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber`. -/
theorem exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure_of_isCycle (φ : G →g H)
    (hG : IsSimplyConnected G) {v₀ : V} {C : G.Walk v₀ v₀} (hC : C.IsCycle ∧ Odd C.length) :
    ∃ (f : Sym2 W) (w₀ : W) (D : H.Walk w₀ w₀),
      f ∈ H.edgeSet ∧ D.IsCycle ∧ Odd D.length ∧ f ∈ D.edges ∧
      {w | w ∈ D.support} ⊆ φ '' {v | v ∈ C.support} ∧
      D.length ≤ Set.ncard (φ '' {v | v ∈ C.support}) ∧
      G.chromaticNumber ≤ max 4 (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber :=
  exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure_of_odd φ hG hC.2

/-- If `φ : G →g H` is a homomorphism from a simply connected, non-bipartite graph `G` into `H` and
`s = sInf { n | ∃ v₀ (C : G.Walk v₀ v₀), C.IsCycle ∧ Odd C.length ∧
Set.ncard (φ '' {v | v ∈ C.support}) = n }`, then there exist an edge `f ∈ H.edgeSet` and an odd
simple cycle `D` in `H` containing `f` of length at most `s` such that
`G.chromaticNumber ≤ max 4 (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber` (and equal to
`max 4 (SimpleGraph.fromEdgeSet (c4Closure H f)).chromaticNumber`). -/
theorem exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure (φ : G →g H)
    (hG : IsSimplyConnected G) (hnbip : ¬ G.IsBipartite) :
    let s := sInf {n : ℕ | ∃ (v₀ : V) (C : G.Walk v₀ v₀),
      C.IsCycle ∧ Odd C.length ∧ Set.ncard (φ '' {v | v ∈ C.support}) = n}
    ∃ (f : Sym2 W) (w₀ : W) (D : H.Walk w₀ w₀),
      f ∈ H.edgeSet ∧ D.IsCycle ∧ Odd D.length ∧ f ∈ D.edges ∧ D.length ≤ s ∧
      G.chromaticNumber ≤ max 4 (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber ∧
      (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber =
        (SimpleGraph.fromEdgeSet (c4Closure H f)).chromaticNumber := by
  intro s
  have hex_cyc : ∃ (v₀ : V) (C₀ : G.Walk v₀ v₀), C₀.IsCycle ∧ Odd C₀.length := by
    by_contra hno
    exact hnbip (SimpleGraph.isBipartite_iff_not_exists_odd_isCycle.mpr hno)
  obtain ⟨v₀, C₀, hC₀cyc, hC₀odd⟩ := hex_cyc
  have hne : {n : ℕ | ∃ (v : V) (C : G.Walk v v),
      C.IsCycle ∧ Odd C.length ∧ Set.ncard (φ '' {x | x ∈ C.support}) = n}.Nonempty :=
    ⟨Set.ncard (φ '' {x | x ∈ C₀.support}), v₀, C₀, hC₀cyc, hC₀odd, rfl⟩
  obtain ⟨v₁, C, hCcyc, hCodd, hCcard⟩ := Nat.sInf_mem hne
  obtain ⟨f, w₀, D, hfH, hDcyc, hDodd, hfD, _, hDlen, hchi⟩ :=
    exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure_of_isCycle φ hG ⟨hCcyc, hCodd⟩
  have hDle_s : D.length ≤ s := hDlen.trans_eq hCcard
  exact ⟨f, w₀, D, hfH, hDcyc, hDodd, hfD, hDle_s, hchi,
    chromaticNumber_edgeInducedSubgraph_c4Closure_eq hfH⟩

end KeyLemma1

end Papers.arxiv_2206_07525
