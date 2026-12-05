module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_03310.EdgeSwap

/-!
# Connected-Component Reduction for Minimal Conic Decompositions (Lemma 4.13)

Formalizes Lemma 4.13 of Cros, Amblard, Prieur, and Da Rocha, *Conic Frameworks Infinitesimal
Rigidity* (`arXiv:2207.03310v1`), reducing the number of connected components of $H$ in a minimally
rigid decomposition $(G, H)$ of a minimally rigid conic graph $C$ via bridge-cut chains and edge
swaps, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.03310».exists_isConicDecomposition_connected_pred`: Lemma 4.13.

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - Lemma 4.13 (`\label{lem: Induction decomposition}`, L784–799):
    `exists_isConicDecomposition_connected_pred` (note: the proof replaces the paper's backward
    re-use of preselected swaps by locating the deepest cut step where the non-bridge row escapes
    the span and recomputing the crossing swap edge cleanly; see `README.md#formalization-notes`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2207_03310

section GraphCutAndSwapHelpers

private lemma natCard_connectedComponent_eq_of_reachable_iff {V : Type*} {H₁ H₂ : SimpleGraph V}
    (hreach : ∀ a b : V, H₁.Reachable a b ↔ H₂.Reachable a b) :
    Nat.card H₁.ConnectedComponent = Nat.card H₂.ConnectedComponent := by
  let f : H₁.ConnectedComponent → H₂.ConnectedComponent :=
    Quot.lift (fun v ↦ H₂.connectedComponentMk v)
      fun a b h ↦ Quot.sound ((hreach a b).mp h)
  let g : H₂.ConnectedComponent → H₁.ConnectedComponent :=
    Quot.lift (fun v ↦ H₁.connectedComponentMk v)
      fun a b h ↦ Quot.sound ((hreach a b).mpr h)
  have hfg : Equiv H₁.ConnectedComponent H₂.ConnectedComponent :=
    { toFun := f
      invFun := g
      left_inv := fun c ↦ Quot.inductionOn c fun _ ↦ rfl
      right_inv := fun c ↦ Quot.inductionOn c fun _ ↦ rfl }
  exact Nat.card_congr hfg

private lemma reachable_deleteEdges_or_endpoint_of_walk {V : Type*} {K : SimpleGraph V}
    {u₀ v₀ x y : V} (p : K.Walk x y) :
    (K.deleteEdges {s(u₀, v₀)}).Reachable x y ∨
      (K.deleteEdges {s(u₀, v₀)}).Reachable x u₀ ∨
      (K.deleteEdges {s(u₀, v₀)}).Reachable x v₀ := by
  induction p with
  | nil => exact .inl (.refl _)
  | @cons a b c hab _ ih =>
    by_cases he : s(a, b) = s(u₀, v₀)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inl (.refl _))
      · exact .inr (.inr (.refl _))
    · have hadj : (K.deleteEdges {s(u₀, v₀)}).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hab, he⟩
      rcases ih with hbc | hbu | hbv
      · exact .inl (hadj.reachable.trans hbc)
      · exact .inr (.inl (hadj.reachable.trans hbu))
      · exact .inr (.inr (hadj.reachable.trans hbv))

private lemma not_isBridge_map_of_injective {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (φ : G₁ →g G₂) (hinj : Function.Injective φ) {a b : V}
    (hnb : ¬ G₁.IsBridge s(a, b)) : ¬ G₂.IsBridge s(φ a, φ b) := by
  rw [SimpleGraph.isBridge_iff, not_not, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
    at hnb ⊢
  obtain ⟨p, hp⟩ := hnb
  refine ⟨p.map φ, ?_⟩
  rw [SimpleGraph.Walk.edges_map, List.mem_map]
  rintro ⟨e, he, heq⟩
  apply hp
  induction e using Sym2.inductionOn with | _ x y =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hinj hx, hinj hy] at he; exact he
  · rw [hinj hx, hinj hy, Sym2.eq_swap] at he; exact he

private lemma not_isBridge_induce_of_subset {V : Type*} {H : SimpleGraph V}
    {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) {u v : V} (hu₁ : u ∈ U₁) (hv₁ : v ∈ U₁)
    (hnb : ¬ (H.induce (U₁ : Set V)).IsBridge s(⟨u, hu₁⟩, ⟨v, hv₁⟩)) :
    ¬ (H.induce (U₂ : Set V)).IsBridge s(⟨u, hsub hu₁⟩, ⟨v, hsub hv₁⟩) := by
  let φ : H.induce (U₁ : Set V) →g H.induce (U₂ : Set V) :=
    { toFun := fun a ↦ ⟨a.1, hsub a.2⟩
      map_rel' := id }
  have hinj : Function.Injective φ := fun a b h ↦
    Subtype.ext (congrArg (fun x : (U₂ : Set V) ↦ x.1) h)
  exact not_isBridge_map_of_injective φ hinj hnb

private lemma not_isBridge_of_induce {V : Type*} {H : SimpleGraph V} {U : Finset V}
    {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (hnb : ¬ (H.induce (U : Set V)).IsBridge s(⟨u, hu⟩, ⟨v, hv⟩)) :
    ¬ H.IsBridge s(u, v) := by
  let φ : H.induce (U : Set V) →g H :=
    { toFun := Subtype.val
      map_rel' := id }
  exact not_isBridge_map_of_injective φ Subtype.val_injective hnb

private lemma not_isAcyclic_induce_of_subset {V : Type*} {H : SimpleGraph V}
    {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂)
    (hnacyc : ¬ (H.induce (U₁ : Set V)).IsAcyclic) :
    ¬ (H.induce (U₂ : Set V)).IsAcyclic := by
  let φ : H.induce (U₁ : Set V) ↪g H.induce (U₂ : Set V) :=
    { toFun := fun a ↦ ⟨a.1, hsub a.2⟩
      inj' := fun a b h ↦ Subtype.ext (congrArg (fun x : (U₂ : Set V) ↦ x.1) h)
      map_rel_iff' := Iff.rfl }
  exact fun ha ↦ hnacyc (ha.embedding φ)

private lemma swapEdge_reachable_iff_of_not_isBridge {V : Type*} (H : SimpleGraph V)
    {uK vK w z : V} (hnb : ¬ H.IsBridge s(uK, vK)) (hdiag : ¬ s(w, z).IsDiag) (a b : V) :
    (swapEdge H s(uK, vK) s(w, z) hdiag).Reachable a b ↔
      H.Reachable a b ∨ (H.Reachable a w ∧ H.Reachable z b) ∨
        (H.Reachable a z ∧ H.Reachable w b) := by
  let Hdel := H.deleteEdges {s(uK, vK)}
  have hdel_iff : ∀ x y : V, Hdel.Reachable x y ↔ H.Reachable x y := fun x y ↦
    ⟨fun h ↦ h.mono (SimpleGraph.deleteEdges_le _),
      fun h ↦ h.reachable_deleteEdges_of_not_isBridge hnb⟩
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .inl (.refl _)
    | @cons x y t hxy _ ih =>
      have hstep : H.Reachable x y ∨ (H.Reachable x w ∧ H.Reachable z y) ∨
          (H.Reachable x z ∧ H.Reachable w y) := by
        rw [swapEdge_adj] at hxy
        rcases hxy with ⟨hxH, _⟩ | heq
        · exact .inl hxH.reachable
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inr (.inl ⟨.refl _, .refl _⟩)
          · exact .inr (.inr ⟨.refl _, .refl _⟩)
      rcases hstep with hxy' | ⟨hxw, hzy⟩ | ⟨hxz, hwy⟩ <;>
        rcases ih with hyt | ⟨hyw, hzt⟩ | ⟨hyz, hwt⟩
      · exact .inl (hxy'.trans hyt)
      · exact .inr (.inl ⟨hxy'.trans hyw, hzt⟩)
      · exact .inr (.inr ⟨hxy'.trans hyz, hwt⟩)
      · exact .inr (.inl ⟨hxw, hzy.trans hyt⟩)
      · exact .inr (.inl ⟨hxw, hzt⟩)
      · exact .inl (hxw.trans hwt)
      · exact .inr (.inr ⟨hxz, hwy.trans hyt⟩)
      · exact .inl (hxz.trans hzt)
      · exact .inr (.inr ⟨hxz, hwt⟩)
  · intro hor
    have hle : Hdel ≤ swapEdge H s(uK, vK) s(w, z) hdiag := fun x y h ↦ by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at h
      exact (swapEdge_adj _ _ _ _ _ _).mpr (.inl h)
    have hadj_wz : (swapEdge H s(uK, vK) s(w, z) hdiag).Adj w z :=
      (swapEdge_adj _ _ _ _ _ _).mpr (.inr rfl)
    rcases hor with hab | ⟨haw, hzb⟩ | ⟨haz, hwb⟩
    · exact ((hdel_iff a b).mpr hab).mono hle
    · exact (((hdel_iff a w).mpr haw).mono hle).trans
        (hadj_wz.reachable.trans (((hdel_iff z b).mpr hzb).mono hle))
    · exact (((hdel_iff a z).mpr haz).mono hle).trans
        (hadj_wz.symm.reachable.trans (((hdel_iff w b).mpr hwb).mono hle))

private lemma swapEdge_reachable_iff_of_not_isBridge_of_reachable {V : Type*} (H : SimpleGraph V)
    {uK vK w z : V} (hnb : ¬ H.IsBridge s(uK, vK)) (hreach : H.Reachable w z)
    (hdiag : ¬ s(w, z).IsDiag) (a b : V) :
    (swapEdge H s(uK, vK) s(w, z) hdiag).Reachable a b ↔ H.Reachable a b := by
  rw [swapEdge_reachable_iff_of_not_isBridge H hnb hdiag]
  refine ⟨fun h ↦ h.elim id (fun h' ↦ h'.elim
    (fun ⟨haw, hzb⟩ ↦ haw.trans (hreach.trans hzb))
    (fun ⟨haz, hwb⟩ ↦ haz.trans (hreach.symm.trans hwb))), .inl⟩

private lemma connected_swapEdge_induce_of_not_isBridge {V : Type*} (H : SimpleGraph V)
    (U : Finset V) {uK vK w z : V} (huK : uK ∈ U) (hvK : vK ∈ U) (hw : w ∈ U) (hz : z ∈ U)
    (hconn : (H.induce (U : Set V)).Connected)
    (hnb : ¬ (H.induce (U : Set V)).IsBridge s(⟨uK, huK⟩, ⟨vK, hvK⟩))
    (hdiag : ¬ s(w, z).IsDiag) :
    ((swapEdge H s(uK, vK) s(w, z) hdiag).induce (U : Set V)).Connected := by
  let H' := swapEdge H s(uK, vK) s(w, z) hdiag
  let hdiagU : ¬ s((⟨w, hw⟩ : U), ⟨z, hz⟩).IsDiag := fun h ↦
    hdiag (Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h)))
  have hind_eq : H'.induce (U : Set V) =
      swapEdge (H.induce (U : Set V)) s(⟨uK, huK⟩, ⟨vK, hvK⟩) s(⟨w, hw⟩, ⟨z, hz⟩) hdiagU := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [SimpleGraph.induce_adj, swapEdge_adj, H']
    refine or_congr (and_congr_right fun _ ↦ not_congr ?_) ?_ <;>
      simp only [Sym2.eq_iff, Subtype.mk.injEq]
  refine { preconnected := fun a b ↦ ?_, nonempty := hconn.nonempty }
  rw [hind_eq, swapEdge_reachable_iff_of_not_isBridge_of_reachable (H.induce (U : Set V)) hnb
    (hconn ⟨w, hw⟩ ⟨z, hz⟩) hdiagU]
  exact hconn a b

private lemma natCard_connectedComponent_swapEdge_merge {V : Type*} [Finite V]
    (H : SimpleGraph V) {uK vK w z : V} (hnb : ¬ H.IsBridge s(uK, vK))
    (hnr : ¬ H.Reachable w z) :
    let hdiag : ¬ s(w, z).IsDiag := mt Sym2.mk_isDiag_iff.mp (fun h ↦ hnr (h ▸ .refl w))
    Nat.card (swapEdge H s(uK, vK) s(w, z) hdiag).ConnectedComponent + 1 =
      Nat.card H.ConnectedComponent := by
  classical
  intro hdiag
  let H' := swapEdge H s(uK, vK) s(w, z) hdiag
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H'.ConnectedComponent := Fintype.ofFinite _
  let cw := H.connectedComponentMk w
  let cz := H.connectedComponentMk z
  have hcwz : cw ≠ cz := fun h ↦ hnr (SimpleGraph.ConnectedComponent.exact h)
  have hsound : ∀ a b : V, H'.connectedComponentMk a = H'.connectedComponentMk b ↔
      H.Reachable a b ∨ (H.Reachable a w ∧ H.Reachable z b) ∨
        (H.Reachable a z ∧ H.Reachable w b) := fun a b ↦ by
    rw [SimpleGraph.ConnectedComponent.eq, swapEdge_reachable_iff_of_not_isBridge H hnb hdiag]
  let f : {c : H.ConnectedComponent // c ≠ cz} → H'.ConnectedComponent :=
    fun c ↦ Quot.lift (fun v ↦ H'.connectedComponentMk v)
      (fun a b hab ↦ (hsound a b).mpr (.inl hab)) c.1
  have hinj : Function.Injective f := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    induction c₁ using Quot.ind with | _ a =>
    induction c₂ using Quot.ind with | _ b =>
    have hf_eq : H'.connectedComponentMk a = H'.connectedComponentMk b := heq
    rcases (hsound a b).mp hf_eq with hab | ⟨haw, hzb⟩ | ⟨haz, hwb⟩
    · exact Subtype.ext (Quot.sound hab)
    · exfalso; exact hc₂ (Quot.sound hzb).symm
    · exfalso; exact hc₁ (Quot.sound haz)
  have hsurj : Function.Surjective f := by
    intro d
    induction d using Quot.ind with | _ v =>
    by_cases hvz : H.connectedComponentMk v = cz
    · refine ⟨⟨cw, hcwz⟩, ?_⟩
      change H'.connectedComponentMk w = H'.connectedComponentMk v
      exact (hsound w v).mpr (.inr (.inl ⟨.refl _, SimpleGraph.ConnectedComponent.exact hvz.symm⟩))
    · exact ⟨⟨H.connectedComponentMk v, hvz⟩, rfl⟩
  have heqv : {c : H.ConnectedComponent // c ≠ cz} ≃ H'.ConnectedComponent :=
    Equiv.ofBijective f ⟨hinj, hsurj⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_congr heqv]
  have h1 : Fintype.card {c : H.ConnectedComponent // c = cz} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨cz, rfl⟩, fun c ↦ Subtype.ext c.2⟩
  have hcomp := Fintype.card_subtype_compl (fun c : H.ConnectedComponent ↦ c = cz)
  rw [h1] at hcomp
  change Fintype.card {c : H.ConnectedComponent // c ≠ cz} = Fintype.card H.ConnectedComponent - 1
    at hcomp
  have hpos : 1 ≤ Fintype.card H.ConnectedComponent := @Fintype.card_pos _ _ ⟨cz⟩
  omega

private lemma count_edge_parity_of_walk_of_unique_cut {V : Type*} {K : SimpleGraph V}
    (S : Set V) [DecidablePred (· ∈ S)] [DecidableEq (Sym2 V)]
    {ub vb : V} (hub : ub ∈ S) (hvb : vb ∉ S)
    (hcut : ∀ a b : V, a ∈ S → b ∉ S → K.Adj a b → s(a, b) = s(ub, vb))
    {x y : V} (p : K.Walk x y) :
    (p.edges.count s(ub, vb) + (if x ∈ S then 1 else 0)) % 2 = (if y ∈ S then 1 else 0) := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.edges_nil, List.count_nil, zero_add]; split_ifs <;> rfl
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.edges_cons]
    by_cases h_eq : s(a, b) = s(ub, vb)
    · have hc_eq : (s(a, b) :: q.edges).count s(ub, vb) = q.edges.count s(ub, vb) + 1 := by
        rw [List.count_cons, beq_iff_eq.mpr h_eq, ite_eq_left rfl]
      have hflip : (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) := by
        rcases Sym2.eq_iff.mp h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨hub, hvb⟩
        · exact .inr ⟨hvb, hub⟩
      rw [hc_eq]
      rcases hflip with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ite_eq_left ha]
        rw [ite_eq_right hb] at ih
        omega
      · rw [ite_eq_right ha]
        rw [ite_eq_left hb] at ih
        omega
    · have hc_eq : (s(a, b) :: q.edges).count s(ub, vb) = q.edges.count s(ub, vb) := by
        rw [List.count_cons, beq_false_of_ne h_eq, ite_eq_right Bool.false_ne_true, add_zero]
      have hsame : (a ∈ S ↔ b ∈ S) := by
        refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
        · by_contra hb; exact h_eq (hcut a b ha hb hab)
        · by_contra ha; exact h_eq (Sym2.eq_swap.trans (hcut b a hb ha hab.symm))
      rw [hc_eq]
      by_cases ha : a ∈ S
      · have hb : b ∈ S := hsame.mp ha
        rw [ite_eq_left ha]; rw [ite_eq_left hb] at ih; exact ih
      · have hb : b ∉ S := fun hb' ↦ ha (hsame.mpr hb')
        rw [ite_eq_right ha]; rw [ite_eq_right hb] at ih; exact ih

private lemma not_mem_edges_of_isTrail_of_unique_cut {V : Type*} {K : SimpleGraph V}
    (S : Set V) {ub vb : V} (hub : ub ∈ S) (hvb : vb ∉ S)
    (hcut : ∀ a b : V, a ∈ S → b ∉ S → K.Adj a b → s(a, b) = s(ub, vb))
    {x y : V} (hx : x ∉ S) (hy : y ∉ S) {p : K.Walk x y} (hp : p.IsTrail) :
    s(ub, vb) ∉ p.edges := by
  classical
  have hpar := count_edge_parity_of_walk_of_unique_cut S hub hvb hcut p
  rw [ite_eq_right hx, ite_eq_right hy, add_zero] at hpar
  have hle : p.edges.count s(ub, vb) ≤ 1 := List.nodup_iff_count_le_one.mp hp.edges_nodup _
  have h0 : p.edges.count s(ub, vb) = 0 := by omega
  exact List.count_eq_zero.mp h0

private lemma isBridge_of_unique_cut {V : Type*} {K : SimpleGraph V} (S : Set V)
    {ub vb : V} (hub_in : (ub ∈ S ∧ vb ∉ S) ∨ (vb ∈ S ∧ ub ∉ S))
    (hcut : ∀ a b : V, a ∈ S → b ∉ S → K.Adj a b → s(a, b) = s(ub, vb)) :
    K.IsBridge s(ub, vb) := by
  classical
  rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  rintro ⟨p, hp⟩
  have hdel_stay : ∀ {x y : V} (q : K.Walk x y), s(ub, vb) ∉ q.edges → (x ∈ S ↔ y ∈ S) := by
    intro x y q hq
    induction q with
    | nil => rfl
    | @cons a b c hab q' ih =>
      have hne : s(a, b) ≠ s(ub, vb) := fun heq ↦ hq (heq ▸ by simp)
      have hq' : s(ub, vb) ∉ q'.edges := fun hmem ↦ hq (by simp [hmem])
      have h1 : a ∈ S ↔ b ∈ S := by
        refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
        · by_contra hb; exact hne (hcut a b ha hb hab)
        · by_contra ha; exact hne (Sym2.eq_swap.trans (hcut b a hb ha hab.symm))
      exact h1.trans (ih hq')
  have hiff := hdel_stay p hp
  rcases hub_in with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact hv (hiff.mp hu)
  · exact hu (hiff.mpr hv)

private lemma mem_of_mem_span_of_sum_eq {V : Type*} [Finite V] {d : ℕ}
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsMinimallyRigidGraph d)
    {x : V → EuclideanSpace ℝ (Fin d)} (hx : EuclideanGeometry.IsGenericConfig x)
    (U : Finset V) {eIn : Sym2 V}
    (hmem_span : EuclideanGeometry.undirectedRigidityRow x eIn ∈
      Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
        {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U}))
    {c : G.edgeSet → ℝ}
    (hsum : EuclideanGeometry.undirectedRigidityRow x eIn =
      ∑ e : G.edgeSet, c e • EuclideanGeometry.undirectedRigidityRow x e.1)
    {eOut : G.edgeSet} (hc_ne : c eOut ≠ 0) :
    ∀ y ∈ eOut.1, y ∈ U := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hG_ind : G.IsRigidityIndep d := by
    by_cases hV : d ≤ Fintype.card V
    · exact (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_isRigidityIndep hV).mp hG |>.2
    · exact (SimpleGraph.isRigidGraph_iff_eq_top_of_card_le (by omega)).mp hG.isRigidGraph ▸
        (⊤ : SimpleGraph V).isRigidityIndep_of_card_le (by omega)
  have hli : LinearIndependent ℝ fun e : G.edgeSet ↦
      EuclideanGeometry.undirectedRigidityRow x e.1 :=
    ((G.rigidityMatroid_indep_iff_of_isGenericConfig hx).mp hG_ind).2
  have hspan_U :
      Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
        {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U}) =
        Submodule.span ℝ (Set.range fun e : {e : G.edgeSet // ∀ y ∈ e.1, y ∈ U} ↦
          EuclideanGeometry.undirectedRigidityRow x e.1.1) := by
    congr 1
    ext v
    constructor
    · rintro ⟨a, ⟨ha, hU⟩, rfl⟩
      exact ⟨⟨⟨a, ha⟩, hU⟩, rfl⟩
    · rintro ⟨⟨⟨a, ha⟩, hU⟩, rfl⟩
      exact ⟨a, ⟨ha, hU⟩, rfl⟩
  rw [hspan_U, Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span
  obtain ⟨φ, hφ⟩ := hmem_span
  let c' : G.edgeSet → ℝ := fun e ↦ if h : ∀ y ∈ e.1, y ∈ U then φ ⟨e, h⟩ else 0
  have hsum' : EuclideanGeometry.undirectedRigidityRow x eIn =
      ∑ e : G.edgeSet, c' e • EuclideanGeometry.undirectedRigidityRow x e.1 := by
    rw [← hφ, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hbij : ∑ i : {e : G.edgeSet // ∀ y ∈ e.1, y ∈ U},
          φ i • EuclideanGeometry.undirectedRigidityRow x i.1.1 =
        ∑ e ∈ Finset.univ.filter fun e : G.edgeSet ↦ ∀ y ∈ e.1, y ∈ U,
          c' e • EuclideanGeometry.undirectedRigidityRow x e.1 :=
      Finset.sum_bij (fun i _ ↦ i.1)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ by dsimp only [c']; rw [dite_eq_left i.2])
    rw [hbij]
    exact Finset.sum_subset
      (f := fun e : G.edgeSet ↦ c' e • EuclideanGeometry.undirectedRigidityRow x e.1)
      (Finset.filter_subset (fun e : G.edgeSet ↦ ∀ y ∈ e.1, y ∈ U) Finset.univ)
      fun e _ hnot ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        have hc0 : c' e = 0 := dite_eq_right hnot
        simp [hc0]
  have hdiff :
      ∑ e : G.edgeSet, (c e - c' e) • EuclideanGeometry.undirectedRigidityRow x e.1 = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hsum, ← hsum', sub_self]
  have heq_c := Fintype.linearIndependent_iff.mp (hli : LinearIndependent ℝ _) _ hdiff eOut
  by_contra hnot
  have hc'0 : c' eOut = 0 := dite_eq_right hnot
  exact hc_ne ((sub_eq_zero.mp heq_c).trans hc'0)

private lemma span_swapEdge_eq_span {V : Type*} {d : ℕ}
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {x : V → EuclideanSpace ℝ (Fin d)}
    {U U' : Finset V} (hUU' : U ⊆ U') {uK vK w z : V}
    (huK : uK ∈ U) (hvK : vK ∈ U) (hwz_G : G.Adj w z) (hdiag : ¬ s(uK, vK).IsDiag)
    {c : G.edgeSet → ℝ}
    (hsum : EuclideanGeometry.undirectedRigidityRow x s(uK, vK) =
      ∑ e : G.edgeSet, c e • EuclideanGeometry.undirectedRigidityRow x e.1)
    (hsupp : ∀ e : G.edgeSet, c e ≠ 0 → ∀ y ∈ e.1, y ∈ U)
    (hc_ne : c ⟨s(w, z), G.mem_edgeSet.mpr hwz_G⟩ ≠ 0) :
    Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
      {e ∈ (swapEdge G s(w, z) s(uK, vK) hdiag).edgeSet | ∀ y ∈ e, y ∈ U'}) =
    Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
      {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U'}) := by
  classical
  let G' := swapEdge G s(w, z) s(uK, vK) hdiag
  let S_G := Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
    {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U'})
  let S_G' := Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
    {e ∈ G'.edgeSet | ∀ y ∈ e, y ∈ U'})
  let e₀ : G.edgeSet := ⟨s(w, z), G.mem_edgeSet.mpr hwz_G⟩
  have huK_mem_SG : EuclideanGeometry.undirectedRigidityRow x s(uK, vK) ∈ S_G := by
    rw [hsum]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    by_cases hce : c e = 0
    · simp [hce]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨e.1, ⟨e.2, fun y hy ↦ hUU' (hsupp e hce y hy)⟩, rfl⟩)
  have huK_mem_SG' : EuclideanGeometry.undirectedRigidityRow x s(uK, vK) ∈ S_G' :=
    Submodule.subset_span ⟨s(uK, vK), ⟨(swapEdge_adj _ _ _ _ _ _).mpr (.inr rfl), fun y hy ↦ by
      rcases Sym2.mem_iff.mp hy with rfl | rfl <;> exact hUU' (by assumption)⟩, rfl⟩
  have hwz_mem_SG' : EuclideanGeometry.undirectedRigidityRow x s(w, z) ∈ S_G' := by
    have hsplit : EuclideanGeometry.undirectedRigidityRow x s(uK, vK) =
        c e₀ • EuclideanGeometry.undirectedRigidityRow x s(w, z) +
          ∑ e ∈ Finset.univ.erase e₀, c e • EuclideanGeometry.undirectedRigidityRow x e.1 := by
      rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)]
    have hrem : (∑ e ∈ Finset.univ.erase e₀,
        c e • EuclideanGeometry.undirectedRigidityRow x e.1) ∈ S_G' := by
      refine Submodule.sum_mem _ fun e he ↦ ?_
      have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
      have hne1 : e.1 ≠ s(w, z) := fun h ↦ hne (Subtype.ext h)
      by_cases hce : c e = 0
      · simp [hce]
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.1, ⟨?_, fun y hy ↦
          hUU' (hsupp e hce y hy)⟩, rfl⟩)
        rw [swapEdge_edgeSet]
        exact .inr ⟨e.2, hne1⟩
    have hscaled : c e₀ • EuclideanGeometry.undirectedRigidityRow x s(w, z) ∈ S_G' := by
      have heq : c e₀ • EuclideanGeometry.undirectedRigidityRow x s(w, z) =
          EuclideanGeometry.undirectedRigidityRow x s(uK, vK) -
            ∑ e ∈ Finset.univ.erase e₀, c e • EuclideanGeometry.undirectedRigidityRow x e.1 := by
        rw [hsplit, add_sub_cancel_right]
      rw [heq]
      exact Submodule.sub_mem _ huK_mem_SG' hrem
    have heq1 : EuclideanGeometry.undirectedRigidityRow x s(w, z) =
        (c e₀)⁻¹ • (c e₀ • EuclideanGeometry.undirectedRigidityRow x s(w, z)) := by
      rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    rw [heq1]
    exact Submodule.smul_mem _ _ hscaled
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨e, ⟨heG', heU'⟩, rfl⟩
    rw [swapEdge_edgeSet] at heG'
    rcases heG' with rfl | ⟨heG, _⟩
    · exact huK_mem_SG
    · exact Submodule.subset_span ⟨e, ⟨heG, heU'⟩, rfl⟩
  · rintro _ ⟨e, ⟨heG, heU'⟩, rfl⟩
    by_cases heq : e = s(w, z)
    · subst heq; exact hwz_mem_SG'
    · refine Submodule.subset_span ⟨e, ⟨?_, heU'⟩, rfl⟩
      rw [swapEdge_edgeSet]
      exact .inr ⟨heG, heq⟩

private lemma not_isBridge_after_swap {V : Type*} {H : SimpleGraph V}
    {Uprev Unext : Finset V} (hsub : Unext ⊆ Uprev)
    {ub vb uK vK w z : V} (hub : ub ∈ Uprev) (hvb : vb ∈ Uprev) (hadj_ubvb : H.Adj ub vb)
    (hub_in : (ub ∈ Unext ∧ vb ∉ Unext) ∨ (vb ∈ Unext ∧ ub ∉ Unext))
    (hcut : ∀ a b : V, a ∈ Unext → b ∈ Uprev → b ∉ Unext → H.Adj a b → s(a, b) = s(ub, vb))
    (huK : uK ∈ Unext) (hvK : vK ∈ Unext)
    (hw : w ∈ Unext) (hz : z ∈ Uprev) (hz_not : z ∉ Unext)
    (hwz_nH : ¬ H.Adj w z)
    (hconn_prev : (H.induce (Uprev : Set V)).Connected)
    (hconn_next : (H.induce (Unext : Set V)).Connected)
    (hnb_next : ¬ (H.induce (Unext : Set V)).IsBridge s(⟨uK, huK⟩, ⟨vK, hvK⟩)) :
    let hdiag : ¬ s(w, z).IsDiag := mt Sym2.mk_isDiag_iff.mp (fun h ↦ hz_not (h ▸ hw))
    ¬ ((swapEdge H s(uK, vK) s(w, z) hdiag).induce (Uprev : Set V)).IsBridge
        s(⟨ub, hub⟩, ⟨vb, hvb⟩) := by
  classical
  intro hdiag
  let H' := swapEdge H s(uK, vK) s(w, z) hdiag
  have hnb_prev : ¬ (H.induce (Uprev : Set V)).IsBridge s(⟨uK, hsub huK⟩, ⟨vK, hsub hvK⟩) :=
    not_isBridge_induce_of_subset hsub huK hvK hnb_next
  let Knext := (H.induce (Unext : Set V)).deleteEdges {s(⟨uK, huK⟩, ⟨vK, hvK⟩)}
  let Kprev := (H.induce (Uprev : Set V)).deleteEdges {s(⟨uK, hsub huK⟩, ⟨vK, hsub hvK⟩)}
  have hKnext_conn : Knext.Connected :=
    hconn_next.preconnected.connected_deleteEdges_of_not_isBridge hnb_next
  have hKprev_conn : Kprev.Connected :=
    hconn_prev.preconnected.connected_deleteEdges_of_not_isBridge hnb_prev
  let P' := (H'.induce (Uprev : Set V)).deleteEdges {s(⟨ub, hub⟩, ⟨vb, hvb⟩)}
  have hne_wz_ubvb : s(w, z) ≠ s(ub, vb) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hwz_nH hadj_ubvb
    · exact hwz_nH hadj_ubvb.symm
  have hP'_wz : P'.Adj ⟨w, hsub hw⟩ ⟨z, hz⟩ := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.induce_adj]
    refine ⟨(swapEdge_adj _ _ _ _ _ _).mpr (.inr rfl), fun heq ↦ hne_wz_ubvb ?_⟩
    simpa [Sym2.eq_iff, Subtype.mk.injEq] using heq
  let φ : Knext →g P' :=
    { toFun := fun a ↦ ⟨a.1, hsub a.2⟩
      map_rel' := by
        intro x y hxy
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.induce_adj] at hxy ⊢
        have hxy_not : s(x.1, y.1) ≠ s(uK, vK) := fun heq ↦ hxy.2 (by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
          · exact Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
        have hxy_cut : s(x.1, y.1) ≠ s(ub, vb) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases hub_in with ⟨_, hvb_out⟩ | ⟨_, hub_out⟩
          · exact hvb_out (h2 ▸ y.2)
          · exact hub_out (h1 ▸ x.2)
          · exact hvb_out (h1 ▸ x.2)
          · exact hub_out (h2 ▸ y.2)
        refine ⟨(swapEdge_adj _ _ _ _ _ _).mpr (.inl ⟨hxy.1, hxy_not⟩), fun heq ↦ hxy_cut ?_⟩
        simpa [Sym2.eq_iff, Subtype.mk.injEq] using heq }
  have hKnext_le : ∀ {a b : Unext}, Knext.Reachable a b →
      P'.Reachable ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ := by
    rintro a b ⟨p⟩
    exact ⟨p.map φ⟩
  let S : Set Uprev := {y | y.1 ∈ Unext}
  have hKprev_le_P' : ∀ {e : Sym2 Uprev}, e ∈ Kprev.edgeSet →
      e ≠ s(⟨ub, hub⟩, ⟨vb, hvb⟩) → e ∈ P'.edgeSet := by
    intro e he_mem hne_ub
    induction e using Sym2.inductionOn with | _ x y =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      SimpleGraph.induce_adj] at he_mem
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      SimpleGraph.induce_adj, swapEdge_adj]
    have hxy_not : s(x.1, y.1) ≠ s(uK, vK) := fun heq ↦ he_mem.2 (by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · exact Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
    exact ⟨.inl ⟨he_mem.1, hxy_not⟩, hne_ub⟩
  rw [SimpleGraph.isBridge_iff, not_not]
  change P'.Reachable ⟨ub, hub⟩ ⟨vb, hvb⟩
  rcases hub_in with ⟨hub_in', hvb_out⟩ | ⟨hvb_in', hub_out⟩
  · have hcutS : ∀ x y : Uprev, x ∈ S → y ∉ S → Kprev.Adj x y →
        s(x, y) = s(⟨ub, hub⟩, ⟨vb, hvb⟩) := by
      intro x y hx hy hxy
      have hxy' : s(x.1, y.1) = s(ub, vb) := hcut x.1 y.1 hx y.2 hy hxy.1
      rcases Sym2.eq_iff.mp hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · have hyU : y.1 ∈ Unext := h2 ▸ hub_in'
        exact (hy hyU).elim
    have h1 : P'.Reachable ⟨ub, hub⟩ ⟨w, hsub hw⟩ :=
      hKnext_le (hKnext_conn ⟨ub, hub_in'⟩ ⟨w, hw⟩)
    obtain ⟨p, hp⟩ := (hKprev_conn ⟨z, hz⟩ ⟨vb, hvb⟩).exists_isPath
    have hnot_e : s(⟨ub, hub⟩, ⟨vb, hvb⟩) ∉ p.edges :=
      not_mem_edges_of_isTrail_of_unique_cut S (ub := ⟨ub, hub⟩) (vb := ⟨vb, hvb⟩)
        hub_in' hvb_out hcutS hz_not hvb_out hp.isTrail
    have h2 : P'.Reachable ⟨z, hz⟩ ⟨vb, hvb⟩ :=
      ⟨p.transfer P' fun e he ↦ hKprev_le_P' (p.edges_subset_edgeSet he)
        (fun heq ↦ hnot_e (heq ▸ he))⟩
    exact h1.trans (hP'_wz.reachable.trans h2)
  · have hcutS : ∀ x y : Uprev, x ∈ S → y ∉ S → Kprev.Adj x y →
        s(x, y) = s(⟨vb, hvb⟩, ⟨ub, hub⟩) := by
      intro x y hx hy hxy
      have hxy' : s(x.1, y.1) = s(ub, vb) := hcut x.1 y.1 hx y.2 hy hxy.1
      rcases Sym2.eq_iff.mp hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hyU : y.1 ∈ Unext := h2 ▸ hvb_in'
        exact (hy hyU).elim
      · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
    obtain ⟨p, hp⟩ := (hKprev_conn ⟨ub, hub⟩ ⟨z, hz⟩).exists_isPath
    have hnot_e : s(⟨vb, hvb⟩, ⟨ub, hub⟩) ∉ p.edges :=
      not_mem_edges_of_isTrail_of_unique_cut S (ub := ⟨vb, hvb⟩) (vb := ⟨ub, hub⟩)
        hvb_in' hub_out hcutS hub_out hz_not hp.isTrail
    have h1 : P'.Reachable ⟨ub, hub⟩ ⟨z, hz⟩ :=
      ⟨p.transfer P' fun e he ↦ hKprev_le_P' (p.edges_subset_edgeSet he)
        (fun heq ↦ hnot_e ((heq.trans Sym2.eq_swap) ▸ he))⟩
    have h2 : P'.Reachable ⟨w, hsub hw⟩ ⟨vb, hvb⟩ :=
      hKnext_le (hKnext_conn ⟨w, hw⟩ ⟨vb, hvb_in'⟩)
    exact h1.trans (hP'_wz.symm.reachable.trans h2)

end GraphCutAndSwapHelpers

section Lemma413

private inductive CutChain {V : Type*} {d : ℕ} (H : SimpleGraph V)
    (x : V → EuclideanSpace ℝ (Fin d)) (G : SimpleGraph V) (U₀ : Finset V) :
    ℕ → Finset V → Prop
  | base (hU₀ : ∃ y₀ : V, ∀ y, y ∈ U₀ ↔ H.Reachable y₀ y)
      (hconn : (H.induce (U₀ : Set V)).Connected)
      (hnacyc : ¬ (H.induce (U₀ : Set V)).IsAcyclic) :
      CutChain H x G U₀ 0 U₀
  | step {k : ℕ} {Uprev Unext : Finset V} (prev : CutChain H x G U₀ k Uprev)
      (ub vb : V) (hub : ub ∈ Uprev) (hvb : vb ∈ Uprev)
      (hadj : H.Adj ub vb)
      (hbridge : (H.induce (Uprev : Set V)).IsBridge s(⟨ub, hub⟩, ⟨vb, hvb⟩))
      (hnot : EuclideanGeometry.undirectedRigidityRow x s(ub, vb) ∉
        Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
          {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ Uprev}))
      (hsub : Unext ⊆ Uprev)
      (hconn_next : (H.induce (Unext : Set V)).Connected)
      (hnacyc_next : ¬ (H.induce (Unext : Set V)).IsAcyclic)
      (hub_in : (ub ∈ Unext ∧ vb ∉ Unext) ∨ (vb ∈ Unext ∧ ub ∉ Unext))
      (hcut : ∀ a b : V, a ∈ Unext → b ∈ Uprev → b ∉ Unext → H.Adj a b → s(a, b) = s(ub, vb)) :
      CutChain H x G U₀ (k + 1) Unext

private lemma CutChain.mem_U₀ {V : Type*} {d : ℕ} {H : SimpleGraph V}
    {x : V → EuclideanSpace ℝ (Fin d)} {G : SimpleGraph V} {U₀ U : Finset V} {k : ℕ}
    (c : CutChain H x G U₀ k U) : U ⊆ U₀ := by
  induction c with
  | base => exact Finset.Subset.rfl
  | step _ _ _ _ _ _ _ _ hsub _ _ _ _ ih => exact hsub.trans ih

private lemma CutChain.connected {V : Type*} {d : ℕ} {H : SimpleGraph V}
    {x : V → EuclideanSpace ℝ (Fin d)} {G : SimpleGraph V} {U₀ U : Finset V} {k : ℕ}
    (c : CutChain H x G U₀ k U) : (H.induce (U : Set V)).Connected := by
  cases c with
  | base _ hconn _ => exact hconn
  | step _ _ _ _ _ _ _ _ _ hconn_next _ _ _ => exact hconn_next

private lemma CutChain.not_isAcyclic {V : Type*} {d : ℕ} {H : SimpleGraph V}
    {x : V → EuclideanSpace ℝ (Fin d)} {G : SimpleGraph V} {U₀ U : Finset V} {k : ℕ}
    (c : CutChain H x G U₀ k U) : ¬ (H.induce (U : Set V)).IsAcyclic := by
  cases c with
  | base _ _ hnacyc => exact hnacyc
  | step _ _ _ _ _ _ _ _ _ _ hnacyc_next _ _ => exact hnacyc_next

private lemma CutChain.exists_component {V : Type*} {d : ℕ} {H : SimpleGraph V}
    {x : V → EuclideanSpace ℝ (Fin d)} {G : SimpleGraph V} {U₀ U : Finset V} {k : ℕ}
    (c : CutChain H x G U₀ k U) : ∃ y₀ : V, ∀ y, y ∈ U₀ ↔ H.Reachable y₀ y := by
  induction c with
  | base hU₀ => exact hU₀
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

private lemma CutChain.liftSwap {V : Type*} {d : ℕ} {H G : SimpleGraph V}
    {x : V → EuclideanSpace ℝ (Fin d)} {U₀ U : Finset V} {k : ℕ}
    (chain : CutChain H x G U₀ k U) {Ulast : Finset V} (hlast : Ulast ⊆ U)
    {uK vK w z : V} (huK : uK ∈ Ulast) (hvK : vK ∈ Ulast) (hw : w ∈ Ulast) (hz : z ∈ Ulast)
    (hdiagG : ¬ s(uK, vK).IsDiag) (hdiagH : ¬ s(w, z).IsDiag)
    (hnb : ¬ (H.induce (Ulast : Set V)).IsBridge s(⟨uK, huK⟩, ⟨vK, hvK⟩))
    (hreach_H : ∀ a b : V, (swapEdge H s(uK, vK) s(w, z) hdiagH).Reachable a b ↔ H.Reachable a b)
    (hnacyc' : ¬ ((swapEdge H s(uK, vK) s(w, z) hdiagH).induce (Ulast : Set V)).IsAcyclic)
    (hspan_eq : ∀ U', Ulast ⊆ U' →
      Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
        {e ∈ (swapEdge G s(w, z) s(uK, vK) hdiagG).edgeSet | ∀ y ∈ e, y ∈ U'}) =
      Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
        {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U'})) :
    CutChain (swapEdge H s(uK, vK) s(w, z) hdiagH) x
      (swapEdge G s(w, z) s(uK, vK) hdiagG) U₀ k U := by
  let G' := swapEdge G s(w, z) s(uK, vK) hdiagG
  let H' := swapEdge H s(uK, vK) s(w, z) hdiagH
  induction chain with
  | base hU₀ hconn _ =>
    refine CutChain.base ?_ ?_ (not_isAcyclic_induce_of_subset hlast hnacyc')
    · obtain ⟨y₀, hy₀⟩ := hU₀
      exact ⟨y₀, fun y ↦ (hy₀ y).trans (hreach_H y₀ y).symm⟩
    · exact connected_swapEdge_induce_of_not_isBridge H U₀ (hlast huK) (hlast hvK)
        (hlast hw) (hlast hz) hconn (not_isBridge_induce_of_subset hlast huK hvK hnb) hdiagH
  | @step m Uprev Unext prev ub vb hub hvb hadj _ hnot hsub hconn_next _ hub_in hcut ih =>
    have hprev_last : Ulast ⊆ Uprev := hlast.trans hsub
    have hne_ub_uK : s(ub, vb) ≠ s(uK, vK) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hub_in with ⟨_, hvb_out⟩ | ⟨_, hub_out⟩
      · exact hvb_out (hlast hvK)
      · exact hub_out (hlast huK)
      · exact hvb_out (hlast huK)
      · exact hub_out (hlast hvK)
    have hadj' : H'.Adj ub vb := (swapEdge_adj _ _ _ _ _ _).mpr (.inl ⟨hadj, hne_ub_uK⟩)
    have hcut' : ∀ a b : V, a ∈ Unext → b ∈ Uprev → b ∉ Unext →
        H'.Adj a b → s(a, b) = s(ub, vb) := by
      intro a b ha hb hb_out hab'
      rw [swapEdge_adj] at hab'
      rcases hab' with ⟨hab, _⟩ | heq
      · exact hcut a b ha hb hb_out hab
      · exfalso
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb_out (hlast hz)
        · exact hb_out (hlast hw)
    have hcutS : ∀ a b : Uprev, a ∈ ({y : Uprev | y.1 ∈ Unext} : Set Uprev) →
        b ∉ ({y : Uprev | y.1 ∈ Unext} : Set Uprev) →
        (H'.induce (Uprev : Set V)).Adj a b → s(a, b) = s(⟨ub, hub⟩, ⟨vb, hvb⟩) := by
      intro a b ha hb hab'
      have heq := hcut' a.1 b.1 ha b.2 hb hab'
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
      · exact Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
    have hbridge' : (H'.induce (Uprev : Set V)).IsBridge s(⟨ub, hub⟩, ⟨vb, hvb⟩) :=
      isBridge_of_unique_cut {y : Uprev | y.1 ∈ Unext} hub_in hcutS
    have hnot' : EuclideanGeometry.undirectedRigidityRow x s(ub, vb) ∉
        Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
          {e ∈ G'.edgeSet | ∀ y ∈ e, y ∈ Uprev}) := by
      rw [hspan_eq Uprev hprev_last]; exact hnot
    exact CutChain.step (ih hprev_last) ub vb hub hvb hadj' hbridge' hnot' hsub
      (connected_swapEdge_induce_of_not_isBridge H Unext (hlast huK) (hlast hvK) (hlast hw)
        (hlast hz) hconn_next (not_isBridge_induce_of_subset hlast huK hvK hnb) hdiagH)
      (not_isAcyclic_induce_of_subset hlast hnacyc') hub_in hcut'

private lemma CutChain.findTransition {V : Type*} {d : ℕ} {H G : SimpleGraph V}
    {x : V → EuclideanSpace ℝ (Fin d)} {U₀ : Finset V} :
    ∀ {k : ℕ} {U : Finset V}, CutChain H x G U₀ k U →
      ∀ (e : Sym2 V),
        EuclideanGeometry.undirectedRigidityRow x e ∈
          Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
            {f ∈ G.edgeSet | ∀ y ∈ f, y ∈ U₀}) →
        EuclideanGeometry.undirectedRigidityRow x e ∉
          Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
            {f ∈ G.edgeSet | ∀ y ∈ f, y ∈ U}) →
        ∃ (r : ℕ) (Uprev Unext : Finset V) (ub vb : V) (hub : ub ∈ Uprev) (hvb : vb ∈ Uprev),
          r < k ∧ CutChain H x G U₀ r Uprev ∧ H.Adj ub vb ∧
          (H.induce (Uprev : Set V)).IsBridge s(⟨ub, hub⟩, ⟨vb, hvb⟩) ∧
          EuclideanGeometry.undirectedRigidityRow x s(ub, vb) ∉
            Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
              {f ∈ G.edgeSet | ∀ y ∈ f, y ∈ Uprev}) ∧
          Unext ⊆ Uprev ∧ U ⊆ Unext ∧
          (H.induce (Unext : Set V)).Connected ∧
          ¬ (H.induce (Unext : Set V)).IsAcyclic ∧
          ((ub ∈ Unext ∧ vb ∉ Unext) ∨ (vb ∈ Unext ∧ ub ∉ Unext)) ∧
          (∀ a b : V, a ∈ Unext → b ∈ Uprev → b ∉ Unext → H.Adj a b → s(a, b) = s(ub, vb)) ∧
          EuclideanGeometry.undirectedRigidityRow x e ∈
            Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
              {f ∈ G.edgeSet | ∀ y ∈ f, y ∈ Uprev}) ∧
          EuclideanGeometry.undirectedRigidityRow x e ∉
            Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
              {f ∈ G.edgeSet | ∀ y ∈ f, y ∈ Unext})
  | _, _, .base _ _ _, e, he₀, heU => (heU he₀).elim
  | _, _, .step (k := m) (Uprev := Uprev) (Unext := Unext) prev ub vb hub hvb hadj hbridge hnot
      hsub hconn_next hnacyc_next hub_in hcut, e, he₀, heU => by
    by_cases hmem : EuclideanGeometry.undirectedRigidityRow x e ∈
        Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
          {f ∈ G.edgeSet | ∀ y ∈ f, y ∈ Uprev})
    · exact ⟨m, Uprev, Unext, ub, vb, hub, hvb, Nat.lt_succ_self m, prev, hadj, hbridge, hnot,
        hsub, Finset.Subset.rfl, hconn_next, hnacyc_next, hub_in, hcut, hmem, heU⟩
    · obtain ⟨r, Uprev', Unext', ub', vb', hub', hvb', hr, prev', hadj', hbridge', hnot',
          hsub', hU_sub', hconn', hnacyc', hub_in', hcut', he_in', he_not'⟩ :=
        CutChain.findTransition prev e he₀ hmem
      exact ⟨r, Uprev', Unext', ub', vb', hub', hvb', Nat.lt_succ_of_lt hr, prev', hadj',
        hbridge', hnot', hsub', hsub.trans hU_sub', hconn', hnacyc', hub_in', hcut', he_in',
        he_not'⟩

private lemma CutChain.solve {V : Type*} [Finite V] {d : ℕ}
    {C : ConicGraph V} {x : V → EuclideanSpace ℝ (Fin d)}
    (hx : EuclideanGeometry.IsGenericConfig x)
    (U₀ : Finset V) :
    ∀ (k : ℕ) {G H : SimpleGraph V} {U : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∈ U),
      IsConicDecomposition C G H →
      G.IsMinimallyRigidGraph d →
      CutChain H x G U₀ k U →
      H.Adj u v →
      ¬ (H.induce (U : Set V)).IsBridge s(⟨u, hu⟩, ⟨v, hv⟩) →
      EuclideanGeometry.undirectedRigidityRow x s(u, v) ∉
        Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
          {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U}) →
      ∃ G' H' : SimpleGraph V,
        IsConicDecomposition C G' H' ∧ G'.IsMinimallyRigidGraph d ∧
          Nat.card H'.ConnectedComponent + 1 = Nat.card H.ConnectedComponent := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G H U u v hu hv hdec hG chain huv hnb hnot_U
    by_cases hmem₀ : EuclideanGeometry.undirectedRigidityRow x s(u, v) ∈
        Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
          {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U₀})
    · obtain ⟨r, Uprev, Unext, ub, vb, hub, hvb, hr_lt, prev, hadj_ubvb, _, hnot_prev,
          hsub, hU_sub, hconn_next, _, hub_in, hcut, he_prev, he_next⟩ :=
        CutChain.findTransition chain s(u, v) hmem₀ hnot_U
      let _ : Fintype G.edgeSet := Subtype.fintype _
      have hu_next : u ∈ Unext := hU_sub hu
      have hv_next : v ∈ Unext := hU_sub hv
      obtain ⟨w, z, hwz, c, hw, hz_not, hnG, hsum, hc_ne⟩ :=
        exists_crossing_of_not_mem_span hG hx Unext hu_next hv_next huv.ne he_next
      have hsupp : ∀ e : G.edgeSet, c e ≠ 0 → ∀ y ∈ e.1, y ∈ Uprev :=
        fun _ hc0 y hy ↦ mem_of_mem_span_of_sum_eq hG hx Uprev he_prev hsum hc0 y hy
      have hz_prev : z ∈ Uprev :=
        hsupp ⟨s(w, z), G.mem_edgeSet.mpr hwz⟩ hc_ne z (by simp)
      have hw_prev : w ∈ Uprev := hsub hw
      have hu_prev : u ∈ Uprev := hsub hu_next
      have hv_prev : v ∈ Uprev := hsub hv_next
      have hwz_nH : ¬ H.Adj w z := by
        intro hHwz
        have heq := hcut w z hw hz_prev hz_not hHwz
        apply hnot_prev
        rw [← heq]
        exact Submodule.subset_span ⟨s(w, z), ⟨G.mem_edgeSet.mpr hwz, fun y hy ↦ by
          rcases Sym2.mem_iff.mp hy with rfl | rfl <;> assumption⟩, rfl⟩
      have hdiagG : ¬ s(u, v).IsDiag := mt Sym2.mk_isDiag_iff.mp huv.ne
      have hdiagH : ¬ s(w, z).IsDiag := mt Sym2.mk_isDiag_iff.mp hwz.ne
      let G' := swapEdge G s(w, z) s(u, v) hdiagG
      let H' := swapEdge H s(u, v) s(w, z) hdiagH
      have hdec' : IsConicDecomposition C G' H' :=
        isConicDecomposition_swapEdge hdec huv hnG hwz hwz_nH
      have hG' : G'.IsMinimallyRigidGraph d :=
        isMinimallyRigidGraph_swapEdge hG hx (G.mem_edgeSet.mpr hwz) (by simpa using hnG)
          hdiagG hsum hc_ne
      have hnb_next : ¬ (H.induce (Unext : Set V)).IsBridge s(⟨u, hu_next⟩, ⟨v, hv_next⟩) :=
        not_isBridge_induce_of_subset hU_sub hu hv hnb
      have hnb_prev : ¬ (H.induce (Uprev : Set V)).IsBridge s(⟨u, hu_prev⟩, ⟨v, hv_prev⟩) :=
        not_isBridge_induce_of_subset hsub hu_next hv_next hnb_next
      have hnb_H : ¬ H.IsBridge s(u, v) := not_isBridge_of_induce hu hv hnb
      have hreach_wz : H.Reachable w z := by
        obtain ⟨p⟩ := prev.connected ⟨w, hw_prev⟩ ⟨z, hz_prev⟩
        exact ⟨p.map ⟨Subtype.val, id⟩⟩
      have hreach_H : ∀ a b : V, H'.Reachable a b ↔ H.Reachable a b :=
        swapEdge_reachable_iff_of_not_isBridge_of_reachable H hnb_H hreach_wz hdiagH
      have hcomp_eq : Nat.card H'.ConnectedComponent = Nat.card H.ConnectedComponent :=
        natCard_connectedComponent_eq_of_reachable_iff hreach_H
      have hnb_ub' : ¬ (H'.induce (Uprev : Set V)).IsBridge s(⟨ub, hub⟩, ⟨vb, hvb⟩) :=
        not_isBridge_after_swap hsub hub hvb hadj_ubvb hub_in hcut hu_next hv_next hw hz_prev
          hz_not hwz_nH prev.connected hconn_next hnb_next
      have hne_ub_uv : s(ub, vb) ≠ s(u, v) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hub_in with ⟨_, hv_out⟩ | ⟨_, hu_out⟩
        · exact hv_out hv_next
        · exact hu_out hu_next
        · exact hv_out hu_next
        · exact hu_out hv_next
      have hadj_ub' : H'.Adj ub vb := (swapEdge_adj _ _ _ _ _ _).mpr (.inl ⟨hadj_ubvb, hne_ub_uv⟩)
      have hnacyc_prev' : ¬ (H'.induce (Uprev : Set V)).IsAcyclic := fun ha ↦
        hnb_ub' (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ha hadj_ub')
      have hspan_eq : ∀ U', Uprev ⊆ U' →
          Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
            {e ∈ G'.edgeSet | ∀ y ∈ e, y ∈ U'}) =
          Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
            {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U'}) :=
        fun U' hU' ↦ span_swapEdge_eq_span hU' hu_prev hv_prev hwz hdiagG hsum hsupp hc_ne
      have prev' : CutChain H' x G' U₀ r Uprev :=
        prev.liftSwap Finset.Subset.rfl hu_prev hv_prev hw_prev hz_prev hdiagG hdiagH
          hnb_prev hreach_H hnacyc_prev' hspan_eq
      have hnot_prev' : EuclideanGeometry.undirectedRigidityRow x s(ub, vb) ∉
          Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
            {e ∈ G'.edgeSet | ∀ y ∈ e, y ∈ Uprev}) := by
        rw [hspan_eq Uprev Finset.Subset.rfl]; exact hnot_prev
      obtain ⟨G'', H'', hdec'', hG'', hcard''⟩ :=
        ih r hr_lt hub hvb hdec' hG' prev' hadj_ub' hnb_ub' hnot_prev'
      exact ⟨G'', H'', hdec'', hG'', hcard''.trans hcomp_eq⟩
    · let _ : Fintype G.edgeSet := Subtype.fintype _
      have hu₀ : u ∈ U₀ := chain.mem_U₀ hu
      have hv₀ : v ∈ U₀ := chain.mem_U₀ hv
      obtain ⟨w, z, hwz, c, hw, hz_not, hnG, hsum, hc_ne⟩ :=
        exists_crossing_of_not_mem_span hG hx U₀ hu₀ hv₀ huv.ne hmem₀
      have hnr : ¬ H.Reachable w z := by
        intro hreach
        obtain ⟨y₀, hy₀⟩ := chain.exists_component
        exact hz_not ((hy₀ z).mpr (((hy₀ w).mp hw).trans hreach))
      have hwz_nH : ¬ H.Adj w z := fun h ↦ hnr h.reachable
      have hdiagG : ¬ s(u, v).IsDiag := mt Sym2.mk_isDiag_iff.mp huv.ne
      have hdiagH : ¬ s(w, z).IsDiag := mt Sym2.mk_isDiag_iff.mp hwz.ne
      let G' := swapEdge G s(w, z) s(u, v) hdiagG
      let H' := swapEdge H s(u, v) s(w, z) hdiagH
      have hdec' : IsConicDecomposition C G' H' :=
        isConicDecomposition_swapEdge hdec huv hnG hwz hwz_nH
      have hG' : G'.IsMinimallyRigidGraph d :=
        isMinimallyRigidGraph_swapEdge hG hx (G.mem_edgeSet.mpr hwz) (by simpa using hnG)
          hdiagG hsum hc_ne
      have hnb_H : ¬ H.IsBridge s(u, v) := not_isBridge_of_induce hu hv hnb
      exact ⟨G', H', hdec', hG', natCard_connectedComponent_swapEdge_merge H hnb_H hnr⟩

private lemma isBridge_induce_of_unique_cut {V : Type*} {H : SimpleGraph V}
    {U Usub : Finset V} (hsub : Usub ⊆ U) {ub vb : V} (hub : ub ∈ U) (hvb : vb ∈ U)
    (hub_in : (ub ∈ Usub ∧ vb ∉ Usub) ∨ (vb ∈ Usub ∧ ub ∉ Usub))
    (hcut : ∀ a b : V, a ∈ Usub → b ∈ U → b ∉ Usub → H.Adj a b → s(a, b) = s(ub, vb))
    {a b : Usub} (hbr : (H.induce (Usub : Set V)).IsBridge s(a, b)) :
    (H.induce (U : Set V)).IsBridge s(⟨a.1, hsub a.2⟩, ⟨b.1, hsub b.2⟩) := by
  classical
  let HU := H.induce (U : Set V)
  let HUsub := H.induce (Usub : Set V)
  let aU : U := ⟨a.1, hsub a.2⟩
  let bU : U := ⟨b.1, hsub b.2⟩
  let ubU : U := ⟨ub, hub⟩
  let vbU : U := ⟨vb, hvb⟩
  rw [SimpleGraph.isBridge_iff] at hbr
  rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  intro ⟨p, hp⟩
  let q := p.toPath
  have hq_edges : s(aU, bU) ∉ q.1.edges := fun hm ↦ hp (p.edges_toPath_subset_edges hm)
  let qHU : HU.Walk aU bU := q.1
  have hqHU_trail : qHU.IsTrail := q.2.isTrail
  let S : Set U := {y : U | y.1 ∉ Usub}
  have hno_ubvb : s(ubU, vbU) ∉ qHU.edges := by
    rcases hub_in with ⟨hub_s, hvb_out⟩ | ⟨hvb_s, hub_out⟩
    · have hcutS : ∀ x y : U, x ∈ S → y ∉ S → HU.Adj x y → s(x, y) = s(vbU, ubU) := by
        intro x y hx hy hxy
        have hy_in : y.1 ∈ Usub := not_not.mp hy
        have hxy' : s(y.1, x.1) = s(ub, vb) := hcut y.1 x.1 hy_in x.2 hx hxy.symm
        rcases Sym2.eq_iff.mp hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h2, Subtype.ext h1⟩)
        · exact (hvb_out (h1 ▸ hy_in)).elim
      have hn := not_mem_edges_of_isTrail_of_unique_cut S hvb_out (not_not.mpr hub_s) hcutS
        (not_not.mpr a.2) (not_not.mpr b.2) hqHU_trail
      rwa [Sym2.eq_swap] at hn
    · have hcutS : ∀ x y : U, x ∈ S → y ∉ S → HU.Adj x y → s(x, y) = s(ubU, vbU) := by
        intro x y hx hy hxy
        have hy_in : y.1 ∈ Usub := not_not.mp hy
        have hxy' : s(y.1, x.1) = s(ub, vb) := hcut y.1 x.1 hy_in x.2 hx hxy.symm
        rcases Sym2.eq_iff.mp hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hub_out (h1 ▸ hy_in)).elim
        · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h2, Subtype.ext h1⟩)
      exact not_mem_edges_of_isTrail_of_unique_cut S hub_out (not_not.mpr hvb_s) hcutS
        (not_not.mpr a.2) (not_not.mpr b.2) hqHU_trail
  have hstay : ∀ {x y : U} (w : HU.Walk x y), x.1 ∈ Usub →
      s(ubU, vbU) ∉ w.edges → ∀ z ∈ w.support, z.1 ∈ Usub := by
    intro x y w hx hw_not z hz
    induction w with
    | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hx
    | @cons p' q' r' hpq' _ ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      have hne_cut : s(p', q') ≠ s(ubU, vbU) := fun heq ↦ hw_not (heq ▸ by simp)
      have hq'_in : q'.1 ∈ Usub := by
        by_contra hq'_out
        have heq := hcut p'.1 q'.1 hx q'.2 hq'_out hpq'
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_cut (Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩))
        · exact hne_cut (Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
      rcases hz with rfl | hz'
      · exact hx
      · exact ih hq'_in (fun hm ↦ hw_not (by simp [hm])) hz'
  have hmem_all : ∀ z ∈ qHU.support, z.1 ∈ Usub := hstay qHU a.2 hno_ubvb
  have hq_edges_HU : s(aU, bU) ∉ qHU.edges := hq_edges
  have subReach : ∀ {x y : U} (w : HU.Walk x y)
      (hall_z : ∀ z ∈ w.support, z.1 ∈ Usub), s(aU, bU) ∉ w.edges →
      (HUsub.deleteEdges {s(a, b)}).Reachable
        ⟨x.1, hall_z x (SimpleGraph.Walk.start_mem_support w)⟩
        ⟨y.1, hall_z y (SimpleGraph.Walk.end_mem_support w)⟩ := by
    intro x y w hall_z hnot_ab
    induction w with
    | nil => exact .refl _
    | @cons p' q' r' hpq' w' ih =>
      have hp'_mem : p'.1 ∈ Usub := hall_z p' (SimpleGraph.Walk.start_mem_support _)
      have hq'_mem : q'.1 ∈ Usub :=
        hall_z q' (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w'))
      have hne_ab : s((⟨p'.1, hp'_mem⟩ : Usub), ⟨q'.1, hq'_mem⟩) ≠ s(a, b) := fun heq ↦ by
        apply hnot_ab; simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]; left
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext (congrArg (fun x : Usub ↦ x.1) h1).symm,
            Subtype.ext (congrArg (fun x : Usub ↦ x.1) h2).symm⟩)
        · exact Sym2.eq_iff.mpr (.inr ⟨Subtype.ext (congrArg (fun x : Usub ↦ x.1) h2).symm,
            Subtype.ext (congrArg (fun x : Usub ↦ x.1) h1).symm⟩)
      have hadj_del : (HUsub.deleteEdges {s(a, b)}).Adj ⟨p'.1, hp'_mem⟩ ⟨q'.1, hq'_mem⟩ :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hpq', hne_ab⟩
      exact hadj_del.reachable.trans (ih (fun z hz ↦ hall_z z (List.mem_cons_of_mem _ hz))
        (fun hm ↦ hnot_ab (by simp [hm])))
  exact hbr (subReach qHU hmem_all hq_edges_HU)

private lemma reachable_induce_of_walk_support {V : Type*} {H : SimpleGraph V}
    (U : Finset V) {x y : V} (p : H.Walk x y) (hall : ∀ z ∈ p.support, z ∈ U) :
    (H.induce (U : Set V)).Reachable ⟨x, hall x (SimpleGraph.Walk.start_mem_support p)⟩
      ⟨y, hall y (SimpleGraph.Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact .refl _
  | @cons a b c hab q ih =>
    have ha : a ∈ U := hall a (SimpleGraph.Walk.start_mem_support _)
    have hb : b ∈ U := hall b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q))
    have hadj : (H.induce (U : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact hadj.reachable.trans (ih (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)))

private lemma not_isAcyclic_or_of_bridge_split {V : Type*} {H : SimpleGraph V}
    {U U₁ U₂ : Finset V} (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (hu_in₁ : u ∈ U₁) (hv_out₁ : v ∉ U₁) (hv_in₂ : v ∈ U₂) (hu_out₂ : u ∉ U₂)
    (hbr : (H.induce (U : Set V)).IsBridge s(⟨u, hu⟩, ⟨v, hv⟩))
    (hcut₁ : ∀ a b : V, a ∈ U₁ → b ∈ U → b ∉ U₁ → H.Adj a b → s(a, b) = s(u, v))
    (hcut₂ : ∀ a b : V, a ∈ U₂ → b ∈ U → b ∉ U₂ → H.Adj a b → s(a, b) = s(u, v))
    (hmem₁ : ∀ y : V, y ∈ U₁ ↔ ∃ hy : y ∈ U,
      ((H.induce (U : Set V)).deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable ⟨u, hu⟩ ⟨y, hy⟩)
    (hmem₂ : ∀ y : V, y ∈ U₂ ↔ ∃ hy : y ∈ U,
      ((H.induce (U : Set V)).deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable ⟨v, hv⟩ ⟨y, hy⟩)
    (hcov : ∀ y : U,
      ((H.induce (U : Set V)).deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable y ⟨u, hu⟩ ∨
      ((H.induce (U : Set V)).deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable y ⟨v, hv⟩)
    (hnacyc : ¬ (H.induce (U : Set V)).IsAcyclic) :
    ¬ (H.induce (U₁ : Set V)).IsAcyclic ∨ ¬ (H.induce (U₂ : Set V)).IsAcyclic := by
  classical
  by_contra hboth
  push Not at hboth
  apply hnacyc
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  by_cases heq : s((⟨x, hx⟩ : U), ⟨y, hy⟩) = s(⟨u, hu⟩, ⟨v, hv⟩)
  · exact heq ▸ hbr
  · have hadjK : ((H.induce (U : Set V)).deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Adj
        ⟨x, hx⟩ ⟨y, hy⟩ :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hxy, heq⟩
    rcases hcov ⟨x, hx⟩ with hx₁ | hx₂
    · have hy₁ := hadjK.symm.reachable.trans hx₁
      have hxU₁ : x ∈ U₁ := (hmem₁ x).mpr ⟨hx, hx₁.symm⟩
      have hyU₁ : y ∈ U₁ := (hmem₁ y).mpr ⟨hy, hy₁.symm⟩
      have hbr₁ := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hboth.1
        (v := ⟨x, hxU₁⟩) (w := ⟨y, hyU₁⟩) hxy
      exact isBridge_induce_of_unique_cut hsub₁ hu hv (.inl ⟨hu_in₁, hv_out₁⟩) hcut₁
        (a := ⟨x, hxU₁⟩) (b := ⟨y, hyU₁⟩) hbr₁
    · have hy₂ := hadjK.symm.reachable.trans hx₂
      have hxU₂ : x ∈ U₂ := (hmem₂ x).mpr ⟨hx, hx₂.symm⟩
      have hyU₂ : y ∈ U₂ := (hmem₂ y).mpr ⟨hy, hy₂.symm⟩
      have hbr₂ := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hboth.2
        (v := ⟨x, hxU₂⟩) (w := ⟨y, hyU₂⟩) hxy
      exact isBridge_induce_of_unique_cut hsub₂ hu hv (.inr ⟨hv_in₂, hu_out₂⟩) hcut₂
        (a := ⟨x, hxU₂⟩) (b := ⟨y, hyU₂⟩) hbr₂

private lemma exists_cutChain_terminal {V : Type*} [Fintype V] {d : ℕ}
    {C : ConicGraph V} {x : V → EuclideanSpace ℝ (Fin d)}
    (hx : EuclideanGeometry.IsGenericConfig x) (hC : C.IsMinimallyRigidIn d)
    (U₀ : Finset V) :
    ∀ (n : ℕ) {k : ℕ} {G H : SimpleGraph V} {U : Finset V},
      U.card ≤ n → IsConicDecomposition C G H → G.IsMinimallyRigidGraph d →
      CutChain H x G U₀ k U →
      ∃ (k' : ℕ) (U' : Finset V) (u v : V) (hu : u ∈ U') (hv : v ∈ U'),
        CutChain H x G U₀ k' U' ∧ H.Adj u v ∧
        ¬ (H.induce (U' : Set V)).IsBridge s(⟨u, hu⟩, ⟨v, hv⟩) ∧
        EuclideanGeometry.undirectedRigidityRow x s(u, v) ∉
          Submodule.span ℝ (EuclideanGeometry.undirectedRigidityRow x ''
            {e ∈ G.edgeSet | ∀ y ∈ e, y ∈ U'}) := by
  classical
  intro n
  induction n with
  | zero =>
    intro k G H U hcard _ _ chain
    exfalso
    obtain ⟨⟨u, hu⟩⟩ := chain.connected.nonempty
    have hpos : 0 < U.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  | succ n ih =>
    intro k G H U hcard hdec hG chain
    have hC_ind : (ConicGraph.ofUnion G H).IsIndependentIn d := by
      rw [isConicDecomposition_iff.mp hdec]
      exact (ConicGraph.isMinimallyRigidIn_iff.mp hC).1
    obtain ⟨u, v, hu, hv, huv, hnot⟩ :=
      exists_not_mem_span_of_connected_not_acyclic hC_ind hx U chain.connected chain.not_isAcyclic
    by_cases hbr : (H.induce (U : Set V)).IsBridge s(⟨u, hu⟩, ⟨v, hv⟩)
    · let HU := H.induce (U : Set V)
      let K := HU.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}
      have hnot_reach : ¬ K.Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
        SimpleGraph.isBridge_iff.mp hbr
      have hcov : ∀ y : U, K.Reachable y ⟨u, hu⟩ ∨ K.Reachable y ⟨v, hv⟩ := by
        intro y
        obtain ⟨p⟩ := chain.connected y ⟨u, hu⟩
        rcases reachable_deleteEdges_or_endpoint_of_walk p with hyu | hyu' | hyv'
        · exact .inl hyu
        · exact .inl hyu'
        · exact .inr hyv'
      let U₁ : Finset V := U.filter fun y ↦ ∃ hy : y ∈ U, K.Reachable ⟨u, hu⟩ ⟨y, hy⟩
      let U₂ : Finset V := U.filter fun y ↦ ∃ hy : y ∈ U, K.Reachable ⟨v, hv⟩ ⟨y, hy⟩
      have hmem₁ : ∀ y : V, y ∈ U₁ ↔ ∃ hy : y ∈ U, K.Reachable ⟨u, hu⟩ ⟨y, hy⟩ := fun y ↦ by
        simp only [U₁, Finset.mem_filter]
        exact ⟨And.right, fun ⟨hy, hr⟩ ↦ ⟨hy, hy, hr⟩⟩
      have hmem₂ : ∀ y : V, y ∈ U₂ ↔ ∃ hy : y ∈ U, K.Reachable ⟨v, hv⟩ ⟨y, hy⟩ := fun y ↦ by
        simp only [U₂, Finset.mem_filter]
        exact ⟨And.right, fun ⟨hy, hr⟩ ↦ ⟨hy, hy, hr⟩⟩
      have hu_in₁ : u ∈ U₁ := (hmem₁ u).mpr ⟨hu, .refl _⟩
      have hv_out₁ : v ∉ U₁ := fun h ↦ hnot_reach ((hmem₁ v).mp h).2
      have hv_in₂ : v ∈ U₂ := (hmem₂ v).mpr ⟨hv, .refl _⟩
      have hu_out₂ : u ∉ U₂ := fun h ↦ hnot_reach ((hmem₂ u).mp h).2.symm
      have hsub₁ : U₁ ⊆ U := Finset.filter_subset _ U
      have hsub₂ : U₂ ⊆ U := Finset.filter_subset _ U
      have hcut₁ : ∀ a b : V, a ∈ U₁ → b ∈ U → b ∉ U₁ → H.Adj a b → s(a, b) = s(u, v) := by
        intro a b ha hb hb_out hab
        by_contra hne
        obtain ⟨haU, hra⟩ := (hmem₁ a).mp ha
        have hadjK : K.Adj ⟨a, haU⟩ ⟨b, hb⟩ := SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun heq ↦
          hne (by rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Sym2.eq_iff.mpr (.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
                  · exact Sym2.eq_iff.mpr
                      (.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩))⟩
        exact hb_out ((hmem₁ b).mpr ⟨hb, hra.trans hadjK.reachable⟩)
      have hcut₂ : ∀ a b : V, a ∈ U₂ → b ∈ U → b ∉ U₂ → H.Adj a b → s(a, b) = s(u, v) := by
        intro a b ha hb hb_out hab
        by_contra hne
        obtain ⟨haU, hra⟩ := (hmem₂ a).mp ha
        have hadjK : K.Adj ⟨a, haU⟩ ⟨b, hb⟩ := SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun heq ↦
          hne (by rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Sym2.eq_iff.mpr (.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
                  · exact Sym2.eq_iff.mpr
                      (.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩))⟩
        exact hb_out ((hmem₂ b).mpr ⟨hb, hra.trans hadjK.reachable⟩)
      have hconn₁ : (H.induce (U₁ : Set V)).Connected := by
        refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨u, hu_in₁⟩⟩ }
        obtain ⟨_, hra⟩ := (hmem₁ a.1).mp a.2
        obtain ⟨_, hrb⟩ := (hmem₁ b.1).mp b.2
        obtain ⟨p⟩ := hra.symm.trans hrb
        let ψ : K →g H := ⟨Subtype.val, fun h ↦ h.1⟩
        have hall : ∀ z ∈ (p.map ψ).support, z ∈ U₁ := by
          intro z hz
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          exact (hmem₁ w.1).mpr ⟨w.2, hra.trans ⟨p.takeUntil w hw⟩⟩
        exact reachable_induce_of_walk_support U₁ (p.map ψ) hall
      have hconn₂ : (H.induce (U₂ : Set V)).Connected := by
        refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨v, hv_in₂⟩⟩ }
        obtain ⟨_, hra⟩ := (hmem₂ a.1).mp a.2
        obtain ⟨_, hrb⟩ := (hmem₂ b.1).mp b.2
        obtain ⟨p⟩ := hra.symm.trans hrb
        let ψ : K →g H := ⟨Subtype.val, fun h ↦ h.1⟩
        have hall : ∀ z ∈ (p.map ψ).support, z ∈ U₂ := by
          intro z hz
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          exact (hmem₂ w.1).mpr ⟨w.2, hra.trans ⟨p.takeUntil w hw⟩⟩
        exact reachable_induce_of_walk_support U₂ (p.map ψ) hall
      have hnacyc_or : ¬ (H.induce (U₁ : Set V)).IsAcyclic ∨
          ¬ (H.induce (U₂ : Set V)).IsAcyclic :=
        not_isAcyclic_or_of_bridge_split hsub₁ hsub₂ hu hv hu_in₁ hv_out₁ hv_in₂ hu_out₂
          hbr hcut₁ hcut₂ hmem₁ hmem₂ hcov chain.not_isAcyclic
      rcases hnacyc_or with hn₁ | hn₂
      · have hlt : U₁.card < U.card :=
          Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub₁ |>.mpr ⟨v, hv, hv_out₁⟩)
        exact ih (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hcard)) hdec hG
          (CutChain.step chain u v hu hv huv hbr hnot hsub₁ hconn₁ hn₁
            (.inl ⟨hu_in₁, hv_out₁⟩) hcut₁)
      · have hlt : U₂.card < U.card :=
          Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub₂ |>.mpr ⟨u, hu, hu_out₂⟩)
        exact ih (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hcard)) hdec hG
          (CutChain.step chain u v hu hv huv hbr hnot hsub₂ hconn₂ hn₂
            (.inr ⟨hv_in₂, hu_out₂⟩) hcut₂)
    · exact ⟨k, U, u, v, hu, hv, chain, huv, hbr, hnot⟩

/-- Lemma 4.13 (`\label{lem: Induction decomposition}`, `article.tex` L784–799): if a conic graph
$C$ and Euclidean graph $G$ are both minimally rigid in $\mathbb{R}^d$ with $(G, H)$ a
decomposition of $C$ and $H$ having $k \ge 2$ connected components, then there exists another
decomposition $(G', H')$ of $C$ with $G'$ minimally rigid in $\mathbb{R}^d$ and $H'$ having $k - 1$
connected components. -/
theorem exists_isConicDecomposition_connected_pred {V : Type*} [Fintype V] {d : ℕ}
    {C : ConicGraph V} {G H : SimpleGraph V} (hdec : IsConicDecomposition C G H)
    (hC : C.IsMinimallyRigidIn d) (hG : G.IsMinimallyRigidGraph d)
    (hcomp : 2 ≤ Nat.card H.ConnectedComponent) :
    ∃ G' H' : SimpleGraph V,
      IsConicDecomposition C G' H' ∧ G'.IsMinimallyRigidGraph d ∧
        Nat.card H'.ConnectedComponent + 1 = Nat.card H.ConnectedComponent := by
  classical
  have hnonempty : Nonempty V := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : Nat.card H.ConnectedComponent = 0 := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
    omega
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcard_H : Nat.card H.edgeSet = Fintype.card V - 1 := by
    have h1 := hdec.edgeCount_eq
    have h2 := (ConicGraph.isMinimallyRigidIn_iff.mp hC).2
    have h3 := (isMinimallyRigidGraph_iff_isRigidityIndep_and_card_edgeSet G d).mp hG |>.2
    rw [conicMaxRank_of_pos hpos d] at h2
    omega
  have hnacyc_H : ¬ H.IsAcyclic := by
    intro hacyc
    have hsum := hacyc.ncard_edgeSet_add_card_connectedComponent
    have hnc : H.edgeSet.ncard = Fintype.card H.edgeSet := by
      rw [Set.ncard_eq_toFinset_card' H.edgeSet, Set.toFinset_card]
    rw [hnc] at hsum
    simp_rw [Nat.card_eq_fintype_card] at hsum hcard_H hcomp
    omega
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge] at hnacyc_H
  push Not at hnacyc_H
  obtain ⟨a, b, hab, hnb_H⟩ := hnacyc_H
  let U₀ : Finset V := Finset.univ.filter fun y ↦ H.Reachable a y
  have hmem_U₀ : ∀ y : V, y ∈ U₀ ↔ H.Reachable a y := fun y ↦ by
    simp [U₀]
  have hU₀ : ∃ y₀ : V, ∀ y, y ∈ U₀ ↔ H.Reachable y₀ y := ⟨a, hmem_U₀⟩
  have ha₀ : a ∈ U₀ := (hmem_U₀ a).mpr (.refl _)
  have hb₀ : b ∈ U₀ := (hmem_U₀ b).mpr hab.reachable
  have hconn₀ : (H.induce (U₀ : Set V)).Connected := by
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨a, ha₀⟩⟩ }
    obtain ⟨p⟩ := ((hmem_U₀ x.1).mp x.2).symm.trans ((hmem_U₀ y.1).mp y.2)
    exact reachable_induce_of_walk_support U₀ p fun z hz ↦
      (hmem_U₀ z).mpr (((hmem_U₀ x.1).mp x.2).trans ⟨p.takeUntil z hz⟩)
  have hnb₀ : ¬ (H.induce (U₀ : Set V)).IsBridge s(⟨a, ha₀⟩, ⟨b, hb₀⟩) := by
    rw [SimpleGraph.isBridge_iff, not_not]
    rw [SimpleGraph.isBridge_iff, not_not, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
      at hnb_H
    obtain ⟨p, hp⟩ := hnb_H
    have hreach_del : ∀ {x y : V} (q : H.Walk x y) (hqz : ∀ z ∈ q.support, z ∈ U₀),
        s(a, b) ∉ q.edges →
        ((H.induce (U₀ : Set V)).deleteEdges {s(⟨a, ha₀⟩, ⟨b, hb₀⟩)}).Reachable
          ⟨x, hqz x (SimpleGraph.Walk.start_mem_support q)⟩
          ⟨y, hqz y (SimpleGraph.Walk.end_mem_support q)⟩ := by
      intro x y q hqz hqe
      induction q with
      | nil => exact .refl _
      | @cons p' q' r' hpq' w' ih =>
        have hp' : p' ∈ U₀ := hqz p' (SimpleGraph.Walk.start_mem_support _)
        have hq' : q' ∈ U₀ :=
          hqz q' (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w'))
        have hne : s((⟨p', hp'⟩ : U₀), ⟨q', hq'⟩) ≠ s(⟨a, ha₀⟩, ⟨b, hb₀⟩) := fun heq ↦ by
          apply hqe
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
          left
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Sym2.eq_iff.mpr (.inl ⟨(congrArg Subtype.val h1).symm,
              (congrArg Subtype.val h2).symm⟩)
          · exact Sym2.eq_iff.mpr (.inr ⟨(congrArg Subtype.val h2).symm,
              (congrArg Subtype.val h1).symm⟩)
        have hadj_del : ((H.induce (U₀ : Set V)).deleteEdges
            {s(⟨a, ha₀⟩, ⟨b, hb₀⟩)}).Adj ⟨p', hp'⟩ ⟨q', hq'⟩ :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hpq', hne⟩
        exact hadj_del.reachable.trans (ih (fun z hz ↦ hqz z (List.mem_cons_of_mem _ hz))
          (fun hm ↦ hqe (by simp [hm])))
    exact hreach_del p (fun z hz ↦ (hmem_U₀ z).mpr ⟨p.takeUntil z hz⟩) hp
  have hnacyc₀ : ¬ (H.induce (U₀ : Set V)).IsAcyclic := fun ha ↦
    hnb₀ (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ha hab)
  obtain ⟨x, hx⟩ := EuclideanGeometry.exists_isGenericConfig V d
  obtain ⟨k, U, u, v, hu, hv, chain, huv, hnb, hnot⟩ :=
    exists_cutChain_terminal hx hC U₀ U₀.card le_rfl hdec hG
      (CutChain.base hU₀ hconn₀ hnacyc₀)
  exact CutChain.solve hx U₀ k hu hv hdec hG chain huv hnb hnot

end Lemma413

end Papers.arxiv_2207_03310
