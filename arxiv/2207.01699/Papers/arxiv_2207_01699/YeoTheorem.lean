module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Felipe
   Hernández-Lorenzana, Rocío Sánchez-López, "Cycles of length 3 and 4 in edge-colored complete
   graphs with restrictions in the color transitions", arXiv:2207.01699,
   https://arxiv.org/abs/2207.01699. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ProperWalk
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Yeo's Theorem on Properly Colored Cycles

This module formalizes Yeo's structural characterization of finite edge-colored simple graphs
without properly colored cycles under standard Lean axioms, using Tutte's perfect matching
theorem (`SimpleGraph.tutte`), Kotzig's unique-perfect-matching bridge theorem, and a
dart-port subdivision gadget extending the Grossman–Häggkvist alternating-cycle reduction to
arbitrary color palettes.

## Main declarations

- `Papers.«arxiv-2207.01699».kotzig_exists_bridge_of_unique_isPerfectMatching`: every finite
  nonempty simple graph with a unique perfect matching `M` contains an edge of `M` that is a
  bridge of the graph.
- `Papers.«arxiv-2207.01699».IsYeoVertex`: predicate stating that no connected component of
  `G - z` is joined to `z` by edges of more than one color.
- `Papers.«arxiv-2207.01699».yeo_exists_isYeoVertex` and
  `Papers.«arxiv-2207.01699».yeo_theorem`: every finite nonempty edge-colored simple graph with
  no properly colored cycle has a vertex `z` such that each connected component of `G - z` meets
  `z` in edges of at most one color.
- `Papers.«arxiv-2207.01699».yeo_witness_fin4_fin3`: explicit connected `4`-vertex witness using
  all `3` colors of `Fin 3` with no properly colored cycle and a unique Yeo vertex.

## Source correspondence

Corresponds to
`Cycles_of_length_3_and_4_in_edge-colored_complete_graphs.tex`:
- Theorem 1.1 (`\label{teo:Yeo}`, lines 76–78): `IsYeoVertex`, `yeo_exists_isYeoVertex`, and
  `yeo_theorem`.
-/

@[expose] public section

namespace Papers.arxiv_2207_01699

open SimpleGraph

/-! ### Section 1: Odd-Component Additivity and Finite Endomap Cycles -/

section OddComponentHelpers

private lemma fin_succ_mod_inj {r : ℕ} {i j : Fin r}
    (h : (i.1 + 1) % r = (j.1 + 1) % r) : i = j := by
  ext
  have hi := i.isLt; have hj := j.isLt
  by_cases hbi : i.1 + 1 < r <;> by_cases hbj : j.1 + 1 < r
  · rw [Nat.mod_eq_of_lt hbi, Nat.mod_eq_of_lt hbj] at h; omega
  · rw [Nat.mod_eq_of_lt hbi, show j.1 + 1 = r by omega, Nat.mod_self] at h; omega
  · rw [show i.1 + 1 = r by omega, Nat.mod_self, Nat.mod_eq_of_lt hbj] at h; omega
  · omega

private lemma oddComponents_ncard_eq_of_iso {α β : Type*}
    {F₁ : SimpleGraph α} {F₂ : SimpleGraph β} (φ : F₁ ≃g F₂) :
    F₁.oddComponents.ncard = F₂.oddComponents.ncard := by
  have hsupp : ∀ C : F₁.ConnectedComponent,
      (φ.connectedComponentEquiv C).supp.ncard = C.supp.ncard := fun C ↦ by
    rw [ConnectedComponent.ncard_supp, ConnectedComponent.ncard_supp]
    exact Nat.card_congr (C.isoEquivSupp φ).symm
  let e : F₁.oddComponents ≃ F₂.oddComponents :=
    { toFun := fun ⟨C, hC⟩ ↦ ⟨φ.connectedComponentEquiv C, by
        change Odd (φ.connectedComponentEquiv C).supp.ncard; rwa [hsupp]⟩
      invFun := fun ⟨D, hD⟩ ↦ ⟨φ.connectedComponentEquiv.symm D, by
        change Odd (φ.connectedComponentEquiv.symm D).supp.ncard
        have h := hsupp (φ.connectedComponentEquiv.symm D)
        rw [Equiv.apply_symm_apply] at h; rwa [← h]⟩
      left_inv := fun ⟨C, _⟩ ↦ Subtype.ext (φ.connectedComponentEquiv.left_inv C)
      right_inv := fun ⟨D, _⟩ ↦ Subtype.ext (φ.connectedComponentEquiv.right_inv D) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

private lemma reachable_sum_inl_iff {α β : Type*} {F₁ : SimpleGraph α} {F₂ : SimpleGraph β}
    {u v : α} : (F₁ ⊕g F₂).Reachable (.inl u) (.inl v) ↔ F₁.Reachable u v := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.map Embedding.sumInl.toHom⟩
  have haux : ∀ {x y : α ⊕ β} (q : (F₁ ⊕g F₂).Walk x y) (u' v' : α),
      x = .inl u' → y = .inl v' → F₁.Reachable u' v' := by
    intro x y q
    induction q with
    | nil => intro u' v' hx hy; cases hx.symm.trans hy; exact Reachable.rfl
    | @cons a b c hab q' ih =>
      intro u' v' ha hc; subst ha
      cases b with
      | inl b' => exact (show F₁.Adj u' b' by simpa using hab).reachable.trans (ih b' v' rfl hc)
      | inr b' => exact (not_adj_sum_inl_inr u' b' hab).elim
  exact haux p u v rfl rfl

private lemma reachable_sum_inr_iff {α β : Type*} {F₁ : SimpleGraph α} {F₂ : SimpleGraph β}
    {u v : β} : (F₁ ⊕g F₂).Reachable (.inr u) (.inr v) ↔ F₂.Reachable u v := by
  rw [← (Iso.sumComm (G := F₁) (H := F₂)).reachable_iff]; exact reachable_sum_inl_iff

private def sumConnectedComponentEquiv {α β : Type*} (F₁ : SimpleGraph α) (F₂ : SimpleGraph β) :
    F₁.ConnectedComponent ⊕ F₂.ConnectedComponent ≃ (F₁ ⊕g F₂).ConnectedComponent where
  toFun
    | .inl C => C.map Embedding.sumInl.toHom
    | .inr D => D.map Embedding.sumInr.toHom
  invFun K :=
    ConnectedComponent.lift
      (fun x : α ⊕ β ↦ match x with
        | .inl u => Sum.inl (F₁.connectedComponentMk u)
        | .inr v => Sum.inr (F₂.connectedComponentMk v))
      (by
        rintro (u₁ | v₁) (u₂ | v₂) p _
        · exact congrArg Sum.inl (ConnectedComponent.sound (reachable_sum_inl_iff.mp ⟨p⟩))
        · exact (not_reachable_sum_inl_inr u₁ v₂ ⟨p⟩).elim
        · exact (not_reachable_sum_inl_inr u₂ v₁ ⟨p.reverse⟩).elim
        · exact congrArg Sum.inr (ConnectedComponent.sound (reachable_sum_inr_iff.mp ⟨p⟩))) K
  left_inv := fun | .inl C => C.ind fun _ ↦ rfl | .inr D => D.ind fun _ ↦ rfl
  right_inv K := K.ind fun x ↦ by cases x <;> rfl

private lemma supp_ncard_sum_inl {α β : Type*}
    {F₁ : SimpleGraph α} {F₂ : SimpleGraph β} (C : F₁.ConnectedComponent) :
    (C.map (Embedding.sumInl (G := F₁) (H := F₂)).toHom).supp.ncard = C.supp.ncard := by
  have himg : (C.map (Embedding.sumInl (G := F₁) (H := F₂)).toHom).supp = Sum.inl '' C.supp := by
    refine C.ind fun u ↦ Set.ext fun x ↦ ?_
    cases x with
    | inl a =>
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.map_mk,
        RelEmbedding.coe_toRelHom, Embedding.sumInl_apply, ConnectedComponent.eq,
        reachable_sum_inl_iff, Set.mem_image, Sum.inl.injEq, exists_eq_right]
    | inr b =>
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.map_mk,
        RelEmbedding.coe_toRelHom, Embedding.sumInl_apply, ConnectedComponent.eq,
        Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      exact fun h ↦ not_reachable_sum_inl_inr u b h.symm
  rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma supp_ncard_sum_inr {α β : Type*}
    {F₁ : SimpleGraph α} {F₂ : SimpleGraph β} (D : F₂.ConnectedComponent) :
    (D.map (Embedding.sumInr (G := F₁) (H := F₂)).toHom).supp.ncard = D.supp.ncard := by
  have himg : (D.map (Embedding.sumInr (G := F₁) (H := F₂)).toHom).supp = Sum.inr '' D.supp := by
    refine D.ind fun v ↦ Set.ext fun x ↦ ?_
    cases x with
    | inl a =>
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.map_mk,
        RelEmbedding.coe_toRelHom, Embedding.sumInr_apply, ConnectedComponent.eq,
        Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      exact fun h ↦ not_reachable_sum_inl_inr a v h
    | inr b =>
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.map_mk,
        RelEmbedding.coe_toRelHom, Embedding.sumInr_apply, ConnectedComponent.eq,
        reachable_sum_inr_iff, Set.mem_image, Sum.inr.injEq, exists_eq_right]
  rw [himg, Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma oddComponents_ncard_sum {α β : Type*} [Finite α] [Finite β]
    (F₁ : SimpleGraph α) (F₂ : SimpleGraph β) :
    (F₁ ⊕g F₂).oddComponents.ncard = F₁.oddComponents.ncard + F₂.oddComponents.ncard := by
  let e := sumConnectedComponentEquiv F₁ F₂
  have hinl : ∀ C, (e (.inl C)).supp.ncard = C.supp.ncard := supp_ncard_sum_inl
  have hinr : ∀ D, (e (.inr D)).supp.ncard = D.supp.ncard := supp_ncard_sum_inr
  have heq : (F₁ ⊕g F₂).oddComponents =
      e '' ((Sum.inl '' F₁.oddComponents) ∪ (Sum.inr '' F₂.oddComponents)) := by
    ext K
    refine ⟨fun hK ↦ ⟨e.symm K, ?_, e.apply_symm_apply K⟩, ?_⟩
    · rcases hx : e.symm K with C | D
      · refine .inl ⟨C, ?_, rfl⟩
        change Odd C.supp.ncard
        rw [← hinl C, ← hx, e.apply_symm_apply]; exact hK
      · refine .inr ⟨D, ?_, rfl⟩
        change Odd D.supp.ncard
        rw [← hinr D, ← hx, e.apply_symm_apply]; exact hK
    · rintro ⟨x, (⟨C, hC, rfl⟩ | ⟨D, hD, rfl⟩), rfl⟩
      · change Odd (e (.inl C)).supp.ncard; rwa [hinl]
      · change Odd (e (.inr D)).supp.ncard; rwa [hinr]
  have hdisj : Disjoint (Sum.inl '' F₁.oddComponents : Set (F₁.ConnectedComponent ⊕ _))
      (Sum.inr '' F₂.oddComponents) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  rw [heq, Set.ncard_image_of_injective _ e.injective, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma oddComponents_ncard_clopen {α : Type*} [Finite α] (F : SimpleGraph α) (B : Set α)
    (hclopen : ∀ u ∈ B, ∀ v ∉ B, ¬ F.Adj u v) :
    F.oddComponents.ncard =
      (F.induce B).oddComponents.ncard + (F.induce Bᶜ).oddComponents.ncard := by
  classical
  cases nonempty_fintype α
  let φ : (F.induce B) ⊕g (F.induce Bᶜ) ≃g F :=
    { toEquiv := Equiv.Set.sumCompl B
      map_rel_iff' := by
        rintro (⟨u, hu⟩ | ⟨u, hu⟩) (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp
        · simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr, sum_adj,
            iff_false]; exact hclopen u hu v hv
        · simp only [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl, sum_adj,
            iff_false]; exact fun h ↦ hclopen v hv u hu h.symm
        · simp }
  rw [← oddComponents_ncard_eq_of_iso φ, oddComponents_ncard_sum]

private lemma oddComponents_ncard_of_connected {α : Type*} {F : SimpleGraph α}
    (hF : F.Connected) :
    F.oddComponents.ncard = if Odd (Nat.card α) then 1 else 0 := by
  obtain ⟨v₀⟩ := hF.nonempty
  have huniq : ∀ C : F.ConnectedComponent, C = F.connectedComponentMk v₀ :=
    fun C ↦ C.ind fun u ↦ ConnectedComponent.sound (hF.preconnected u v₀)
  have hsupp : (F.connectedComponentMk v₀).supp = Set.univ := by ext u; simp [hF.preconnected u v₀]
  have hcard : (F.connectedComponentMk v₀).supp.ncard = Nat.card α := by rw [hsupp, Set.ncard_univ]
  split_ifs with hodd
  · have heq : F.oddComponents = {F.connectedComponentMk v₀} := by
      ext C; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ huniq C, fun h ↦ h ▸ (hcard ▸ hodd)⟩
    rw [heq, Set.ncard_singleton]
  · have heq : F.oddComponents = ∅ := by
      ext C; rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, huniq C, hcard]; exact hodd
    rw [heq, Set.ncard_empty]

private lemma exists_cycle_of_endo_ne {ι : Type*} [Finite ι] [Nonempty ι] (σ : ι → ι)
    (hne : ∀ i, σ i ≠ i) :
    ∃ (r : ℕ) (hr : 2 ≤ r) (g : Fin r → ι),
      Function.Injective g ∧
      ∀ k : Fin r, σ (g k) = g ⟨(k.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
  classical
  cases nonempty_fintype ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, σ^[a] i₀ = σ^[a + d] i₀ := by
    obtain ⟨x, y, hxy, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card ι + 1) ↦ σ^[k.1] i₀) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hlt
    · exact ⟨y.1 - x.1, by omega, x.1, by rw [show x.1 + (y.1 - x.1) = y.1 by omega]; exact heq⟩
    · exact ⟨x.1 - y.1, by omega, y.1,
        by rw [show y.1 + (x.1 - y.1) = x.1 by omega]; exact heq.symm⟩
  let d := Nat.find hex
  obtain ⟨hd1, a, ha⟩ := Nat.find_spec hex
  change 1 ≤ d at hd1; change σ^[a] i₀ = σ^[a + d] i₀ at ha
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd_eq : d = 1 := by omega
    rw [hd_eq, Function.iterate_succ_apply'] at ha
    exact hne (σ^[a] i₀) ha.symm
  let g : Fin d → ι := fun k ↦ σ^[a + k.1] i₀
  refine ⟨d, hd2, g, ?_, ?_⟩
  · intro j k hjk
    by_contra hjk_ne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk_ne) with hlt | hlt
    · exact Nat.find_min hex (m := k.1 - j.1) (by omega)
        ⟨by omega, a + j.1, by rw [show a + j.1 + (k.1 - j.1) = a + k.1 by omega]; exact hjk⟩
    · exact Nat.find_min hex (m := j.1 - k.1) (by omega)
        ⟨by omega, a + k.1, by rw [show a + k.1 + (j.1 - k.1) = a + j.1 by omega]; exact hjk.symm⟩
  · intro k
    have hstep : σ (g k) = σ^[a + (k.1 + 1)] i₀ := by
      change σ (σ^[a + k.1] i₀) = σ^[a + k.1 + 1] i₀; rw [Function.iterate_succ_apply']
    by_cases hlt : k.1 + 1 < d
    · simp only [g, Nat.mod_eq_of_lt hlt, hstep]
    · have hk : k.1 + 1 = d := by omega
      simp only [g, hk, Nat.mod_self, Nat.add_zero]
      rw [← hk] at ha; exact hstep.trans ha.symm

end OddComponentHelpers

/-! ### Section 2: Kotzig's Unique Perfect Matching Bridge Theorem -/

section KotzigBridge

private lemma isBridge_of_unique_cut_edge {W : Type*} {H : SimpleGraph W} {A : Set W}
    {x s : W} (hx : x ∈ A) (hs : s ∉ A)
    (hcut : ∀ u ∈ A, ∀ v ∉ A, H.Adj u v → u = x ∧ v = s) :
    H.IsBridge s(x, s) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  have hstay : ∀ {u v : W} (q : (H.deleteEdges {s(x, s)}).Walk u v), u ∈ A → v ∈ A := by
    intro u v q
    induction q with
    | nil => exact id
    | @cons a b c hab q' ih =>
      intro ha; apply ih; by_contra hb
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
      obtain ⟨rfl, rfl⟩ := hcut a ha b hb hab.1
      exact hab.2 rfl
  exact hs (hstay p hx)

private lemma deleteVerts_oddComponents_step {W : Type*} [Finite W] (H : SimpleGraph W)
    {S : Set W} (K : ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent)
    {D : Set W} (hD : D ⊆ Subtype.val '' K.supp) :
    (((⊤ : H.Subgraph).deleteVerts (S ∪ D)).coe.oddComponents.ncard +
      (if Odd K.supp.ncard then 1 else 0)) =
      ((⊤ : H.Subgraph).deleteVerts S).coe.oddComponents.ncard +
        (H.induce ((Subtype.val '' K.supp) \ D)).oddComponents.ncard := by
  let GS := ((⊤ : H.Subgraph).deleteVerts S).coe
  let GSD := ((⊤ : H.Subgraph).deleteVerts (S ∪ D)).coe
  let A : Set W := Subtype.val '' K.supp
  have hA_sub : A ⊆ Set.univ \ S := by rintro _ ⟨⟨w, hw⟩, _, rfl⟩; exact hw
  have h1 := oddComponents_ncard_clopen GS K.supp
    (fun u hu v hv hadj ↦ hv ((K.mem_supp_congr_adj hadj).mp hu))
  have hconnK : (GS.induce K.supp).Connected := K.connected_toSimpleGraph
  have hcardK : Nat.card K.supp = K.supp.ncard := (ConnectedComponent.ncard_supp K).symm
  rw [oddComponents_ncard_of_connected hconnK, hcardK] at h1
  let B₂ : Set ((⊤ : H.Subgraph).deleteVerts (S ∪ D)).verts := {x | x.1 ∈ A}
  have hclopen2 : ∀ u ∈ B₂, ∀ v ∉ B₂, ¬ GSD.Adj u v := by
    rintro ⟨u, _, huSD⟩ huA ⟨v, _, hvSD⟩ hvA hadj
    have huS : u ∉ S := fun h ↦ huSD (.inl h)
    have hvS : v ∉ S := fun h ↦ hvSD (.inl h)
    have hadjGS : GS.Adj ⟨u, trivial, huS⟩ ⟨v, trivial, hvS⟩ :=
      Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
        ⟨trivial, huS, trivial, hvS, Subgraph.coe_adj_sub _ _ _ hadj⟩)
    obtain ⟨⟨u', _⟩, hu'K, hu'eq⟩ := huA
    change u' = u at hu'eq; subst hu'eq
    exact hvA ⟨⟨v, trivial, hvS⟩, (K.mem_supp_congr_adj hadjGS).mp hu'K, rfl⟩
  have h2 := oddComponents_ncard_clopen GSD B₂ hclopen2
  have hiso_left : GSD.induce B₂ ≃g H.induce (A \ D) :=
    { toEquiv :=
        { toFun := fun ⟨⟨w, _, hwSD⟩, hwA⟩ ↦ ⟨w, hwA, fun hwD ↦ hwSD (.inr hwD)⟩
          invFun := fun ⟨w, hwA, hwD⟩ ↦
            ⟨⟨w, trivial, fun hwSD ↦ hwSD.elim (hA_sub hwA).2 hwD⟩, hwA⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_rel_iff' := by
        rintro ⟨⟨u, _, huSD⟩, _⟩ ⟨⟨v, _, hvSD⟩, _⟩; simp [GSD, Subgraph.deleteVerts, huSD, hvSD] }
  have hiso_right : GSD.induce B₂ᶜ ≃g GS.induce K.suppᶜ :=
    { toEquiv :=
        { toFun := fun ⟨⟨w, _, hwSD⟩, hwA⟩ ↦
            ⟨⟨w, trivial, fun hwS ↦ hwSD (.inl hwS)⟩,
              fun hwK ↦ hwA ⟨⟨w, trivial, fun hwS ↦ hwSD (.inl hwS)⟩, hwK, rfl⟩⟩
          invFun := fun ⟨⟨w, _, hwS⟩, hwK⟩ ↦
            ⟨⟨w, trivial, fun hwSD ↦ hwSD.elim hwS (fun hwD ↦ by
              obtain ⟨⟨w', _⟩, hw'K, hweq⟩ := hD hwD
              change w' = w at hweq; subst hweq; exact hwK hw'K)⟩,
              by rintro ⟨⟨w', _⟩, hw'K, hweq⟩; change w' = w at hweq; subst hweq; exact hwK hw'K⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_rel_iff' := by
        rintro ⟨⟨u, _, huSD⟩, _⟩ ⟨⟨v, _, hvSD⟩, _⟩
        have huS : u ∉ S := fun h ↦ huSD (.inl h)
        have hvS : v ∉ S := fun h ↦ hvSD (.inl h)
        simp [GSD, GS, Subgraph.deleteVerts, huSD, hvSD, huS, hvS] }
  rw [oddComponents_ncard_eq_of_iso hiso_left, oddComponents_ncard_eq_of_iso hiso_right] at h2
  dsimp only [GS, GSD, A] at h1 h2; omega

private lemma glue_perfect_matching_over_barrier {W : Type*} (H : SimpleGraph W) (S : Set W)
    (π : ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent ≃ S)
    (z : (K : ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent) → K.supp)
    (hadj : ∀ K, H.Adj (z K).1.1 (π K).1)
    (Mloc : ∀ K, (H.induce ((Subtype.val '' K.supp) \ {(z K).1.1})).Subgraph)
    (hMloc : ∀ K, (Mloc K).IsPerfectMatching) :
    ∃ M' : H.Subgraph, M'.IsPerfectMatching ∧ ∀ K, M'.Adj (z K).1.1 (π K).1 := by
  let GS := ((⊤ : H.Subgraph).deleteVerts S).coe
  let U : GS.ConnectedComponent → Set W := fun K ↦ (Subtype.val '' K.supp) \ {(z K).1.1}
  have hz_not_S : ∀ K, (z K).1.1 ∉ S := fun K ↦ (z K).1.2.2
  have hU_not_S : ∀ {K w}, w ∈ U K → w ∉ S := by
    rintro K w ⟨⟨⟨w, _, hwS⟩, _, rfl⟩, _⟩; exact hwS
  have hK_eq_of_mem_supp : ∀ {K₁ K₂ : GS.ConnectedComponent} {w : W} (hw : w ∉ S),
      (⟨w, trivial, hw⟩ : ((⊤ : H.Subgraph).deleteVerts S).verts) ∈ K₁.supp →
      (⟨w, trivial, hw⟩ : ((⊤ : H.Subgraph).deleteVerts S).verts) ∈ K₂.supp → K₁ = K₂ :=
    fun _ h1 h2 ↦ ConnectedComponent.eq_of_common_vertex h1 h2
  have hK_of_val_img : ∀ {K : GS.ConnectedComponent} {w : W} (hw : w ∈ Subtype.val '' K.supp),
      (⟨w, trivial, by obtain ⟨x, _, rfl⟩ := hw; exact x.2.2⟩ :
        ((⊤ : H.Subgraph).deleteVerts S).verts) ∈ K.supp := by
    rintro K w ⟨⟨w, _, _⟩, hwK, rfl⟩; exact hwK
  let Adj' : W → W → Prop := fun u v ↦
    (∃ K, u = (z K).1.1 ∧ v = (π K).1) ∨ (∃ K, v = (z K).1.1 ∧ u = (π K).1) ∨
    (∃ (K : GS.ConnectedComponent) (hu : u ∈ U K) (hv : v ∈ U K), (Mloc K).Adj ⟨u, hu⟩ ⟨v, hv⟩)
  let M' : H.Subgraph :=
    { verts := Set.univ
      Adj := Adj'
      adj_sub := by
        rintro u v (⟨K, rfl, rfl⟩ | ⟨K, rfl, rfl⟩ | ⟨K, _, _, hm⟩)
        exacts [hadj K, (hadj K).symm, (Mloc K).adj_sub hm]
      edge_vert := fun _ ↦ trivial
      symm := ⟨by
        rintro u v (⟨K, rfl, rfl⟩ | ⟨K, rfl, rfl⟩ | ⟨K, hu, hv, hm⟩)
        exacts [.inr (.inl ⟨K, rfl, rfl⟩), .inl ⟨K, rfl, rfl⟩,
          .inr (.inr ⟨K, hv, hu, hm.symm⟩)]⟩ }
  refine ⟨M', Subgraph.isPerfectMatching_iff.mpr fun w ↦ ?_, fun K ↦ .inl ⟨K, rfl, rfl⟩⟩
  by_cases hwS : w ∈ S
  · let K := π.symm ⟨w, hwS⟩
    have hπK : (π K).1 = w := congrArg Subtype.val (π.apply_symm_apply ⟨w, hwS⟩)
    refine ⟨(z K).1.1, .inr (.inl ⟨K, rfl, hπK.symm⟩), ?_⟩
    rintro y (⟨K', h1, _⟩ | ⟨K', rfl, h2⟩ | ⟨K', hu, _, _⟩)
    · exact (hz_not_S K' (h1 ▸ hwS)).elim
    · rw [π.injective (Subtype.ext (h2.symm.trans hπK.symm))]
    · exact (hU_not_S hu hwS).elim
  · let w_vert : ((⊤ : H.Subgraph).deleteVerts S).verts := ⟨w, trivial, hwS⟩
    let K := GS.connectedComponentMk w_vert
    have hwK : w_vert ∈ K.supp := rfl
    by_cases hwz : w = (z K).1.1
    · refine ⟨(π K).1, .inl ⟨K, hwz, rfl⟩, ?_⟩
      rintro y (⟨K', h1, rfl⟩ | ⟨K', _, h2⟩ | ⟨K', hu, _, _⟩)
      · have hw_eq : w_vert = (z K').1 := Subtype.ext h1
        have hwK' : w_vert ∈ K'.supp := by rw [hw_eq]; exact (z K').2
        have hK' : K' = K := hK_eq_of_mem_supp hwS hwK' hwK
        rw [hK']
      · exact (hwS (h2 ▸ (π K').2)).elim
      · have hK' : K' = K := hK_eq_of_mem_supp hwS (hK_of_val_img hu.1) hwK
        subst hK'; exact (hu.2 hwz).elim
    · have hwU : w ∈ U K := ⟨⟨w_vert, hwK, rfl⟩, hwz⟩
      obtain ⟨⟨y, hyU⟩, hmy, huniq_y⟩ := (Subgraph.isPerfectMatching_iff.mp (hMloc K)) ⟨w, hwU⟩
      refine ⟨y, .inr (.inr ⟨K, hwU, hyU, hmy⟩), ?_⟩
      rintro y' (⟨K', h1, _⟩ | ⟨K', _, h2⟩ | ⟨K', hu', hv', hm'⟩)
      · have hw_eq : w_vert = (z K').1 := Subtype.ext h1
        have hwK' : w_vert ∈ K'.supp := by rw [hw_eq]; exact (z K').2
        have hK' : K' = K := hK_eq_of_mem_supp hwS hwK' hwK
        subst hK'; exact (hwz h1).elim
      · exact (hwS (h2 ▸ (π K').2)).elim
      · have hK' : K' = K := hK_eq_of_mem_supp hwS (hK_of_val_img hu'.1) hwK
        subst hK'; exact congrArg Subtype.val (huniq_y ⟨y', hv'⟩ hm')

private lemma exists_maximal_tutte_barrier
    {W : Type*} [Finite W] [Nonempty W] {H : SimpleGraph W} {M : H.Subgraph}
    (hM : M.IsPerfectMatching) :
    ∃ S : Set W,
      ((⊤ : H.Subgraph).deleteVerts S).coe.oddComponents.ncard = S.ncard ∧
      (∀ K : ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent, Odd K.supp.ncard) ∧
      Nonempty ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent ∧
      ∀ (K : ((⊤ : H.Subgraph).deleteVerts S).coe.ConnectedComponent) (y : K.supp),
        ∃ M_K : (H.induce ((Subtype.val '' K.supp) \ {y.1.1})).Subgraph,
          M_K.IsPerfectMatching := by
  classical
  cases nonempty_fintype W
  have hle_odd : ∀ T : Set W,
      ((⊤ : H.Subgraph).deleteVerts T).coe.oddComponents.ncard ≤ T.ncard := fun T ↦ by
    simpa [IsTutteViolator] using not_isTutteViolator_of_isPerfectMatching hM T
  have hempty : ((⊤ : H.Subgraph).deleteVerts (∅ : Set W)).coe.oddComponents.ncard = 0 := by
    have h0 := hle_odd ∅; rw [Set.ncard_empty] at h0; omega
  let barriers : Finset (Finset W) :=
    Finset.univ.filter fun T : Finset W ↦
      ((⊤ : H.Subgraph).deleteVerts (T : Set W)).coe.oddComponents.ncard = T.card
  have hbar_ne : barriers.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty, Finset.card_empty]; exact hempty⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := barriers.exists_max_image Finset.card hbar_ne
  let S : Set W := (S₀ : Set W)
  have hS_card : S.ncard = S₀.card := Set.ncard_coe_finset S₀
  have hS_eq : ((⊤ : H.Subgraph).deleteVerts S).coe.oddComponents.ncard = S.ncard := by
    rw [hS_card]; exact (Finset.mem_filter.mp hS₀_mem).2
  have hS_max : ∀ T : Set W,
      ((⊤ : H.Subgraph).deleteVerts T).coe.oddComponents.ncard = T.ncard → T.ncard ≤ S.ncard := by
    intro T hT
    have hmem : T.toFinset ∈ barriers := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Set.coe_toFinset, ← Set.ncard_eq_toFinset_card', hT]⟩
    rw [Set.ncard_eq_toFinset_card' T, hS_card]; exact hS₀_max T.toFinset hmem
  let GS := ((⊤ : H.Subgraph).deleteVerts S).coe
  have hall_odd : ∀ K : GS.ConnectedComponent, Odd K.supp.ncard := by
    intro K; by_contra hnot_odd
    obtain ⟨⟨y, _, hyS⟩, hyK⟩ := K.nonempty_supp
    have hyA : y ∈ Subtype.val '' K.supp := ⟨⟨y, trivial, hyS⟩, hyK, rfl⟩
    have hstep := deleteVerts_oddComponents_step H K (Set.singleton_subset_iff.mpr hyA)
    simp only [hnot_odd, ↓reduceIte, Nat.add_zero] at hstep
    have hcard_diff : ((Subtype.val '' K.supp) \ {y}).ncard = K.supp.ncard - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem hyA,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    have hK_pos : 0 < K.supp.ncard := (Set.ncard_pos (Set.toFinite _)).mpr K.nonempty_supp
    have hodd_diff : Odd (((Subtype.val '' K.supp) \ {y}).ncard) := by
      rw [hcard_diff]; rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have hodd_pos : 1 ≤ (H.induce ((Subtype.val '' K.supp) \ {y})).oddComponents.ncard :=
      ((odd_ncard_oddComponents _).mpr (by rwa [Nat.card_coe_set_eq])).pos
    have hSU_card : (S ∪ {y}).ncard = S.ncard + 1 := by
      rw [Set.union_singleton, Set.ncard_insert_of_notMem hyS]
    have hle1 := hle_odd (S ∪ {y})
    have hmax_bad := hS_max (S ∪ {y}) (by omega)
    omega
  have hGS_nonempty : Nonempty GS.ConnectedComponent := by
    obtain ⟨w₀⟩ := ‹Nonempty W›
    by_cases hw₀ : w₀ ∈ S
    · have hS_pos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨w₀, hw₀⟩
      exact ⟨(Set.nonempty_of_ncard_ne_zero (s := GS.oddComponents) (by dsimp [GS]; omega)).some⟩
    · exact ⟨GS.connectedComponentMk ⟨w₀, trivial, hw₀⟩⟩
  have hfactor_crit : ∀ (K : GS.ConnectedComponent) (y : K.supp),
      ∃ M_K : (H.induce ((Subtype.val '' K.supp) \ {y.1.1})).Subgraph, M_K.IsPerfectMatching := by
    intro K y
    let A : Set W := Subtype.val '' K.supp
    let Uy : Set W := A \ {y.1.1}
    have hyA : y.1.1 ∈ A := ⟨y.1, y.2, rfl⟩
    have hUy_even : Even (Nat.card Uy) := by
      rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hyA,
        Set.ncard_image_of_injective _ Subtype.val_injective]
      obtain ⟨m, hm⟩ := hall_odd K; exact ⟨m, by omega⟩
    by_contra hno_pm; push Not at hno_pm
    obtain ⟨T, hT_viol⟩ := exists_isTutteViolator (G := H.induce Uy) hno_pm hUy_even
    rw [IsTutteViolator] at hT_viol
    let T' : Set W := Subtype.val '' T
    let D : Set W := insert y.1.1 T'
    have hT'_sub : T' ⊆ Uy := by rintro _ ⟨⟨w, hw⟩, _, rfl⟩; exact hw
    have hD_sub : D ⊆ A := fun w hw ↦
      (Set.mem_insert_iff.mp hw).elim (fun h ↦ h ▸ hyA) fun hwT ↦ (hT'_sub hwT).1
    have hD_card : D.ncard = T.ncard + 1 := by
      rw [Set.ncard_insert_of_notMem (fun h ↦ (hT'_sub h).2 rfl),
        Set.ncard_image_of_injective _ Subtype.val_injective]
    have hiso_TD : ((⊤ : (H.induce Uy).Subgraph).deleteVerts T).coe ≃g H.induce (A \ D) :=
      { toEquiv :=
          { toFun := fun ⟨⟨w, hwA, hwy⟩, _, hwT⟩ ↦
              ⟨w, hwA, fun hwD ↦ (Set.mem_insert_iff.mp hwD).elim hwy fun ⟨⟨w', _⟩, hw'T, hweq⟩ ↦ by
                change w' = w at hweq; subst hweq; exact hwT hw'T⟩
            invFun := fun ⟨w, hwA, hwD⟩ ↦
              ⟨⟨w, hwA, fun hwy : w = y.1.1 ↦ hwD (hwy ▸ Set.mem_insert y.1.1 T')⟩,
                trivial, fun hwT ↦ hwD (Set.mem_insert_of_mem _ ⟨⟨w, _⟩, hwT, rfl⟩)⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        map_rel_iff' := by
          rintro ⟨⟨u, _⟩, _, huT⟩ ⟨⟨v, _⟩, _, hvT⟩; simp [Subgraph.deleteVerts, huT, hvT] }
    have hodd_eq := oddComponents_ncard_eq_of_iso hiso_TD
    have hparity : Odd ((⊤ : (H.induce Uy).Subgraph).deleteVerts T).coe.oddComponents.ncard ↔
        Odd T.ncard := by
      rw [odd_ncard_oddComponents]
      have hsub_card : Nat.card ((⊤ : (H.induce Uy).Subgraph).deleteVerts T).verts + T.ncard =
          Nat.card Uy := by
        rw [Nat.card_coe_set_eq, Subgraph.deleteVerts_verts, Subgraph.verts_top]
        simpa [Nat.card_coe_set_eq] using
          Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ T) (Set.toFinite _)
      obtain ⟨m, hm⟩ := hUy_even
      constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨m - k - 1, by omega⟩
    have hviol2 : T.ncard + 2 ≤ (H.induce (A \ D)).oddComponents.ncard := by
      rw [← hodd_eq]
      by_cases hpar : Odd T.ncard
      · obtain ⟨a, ha⟩ := hpar; obtain ⟨b, hb⟩ := hparity.mpr ⟨a, ha⟩; omega
      · obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hpar
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp (mt hparity.mp hpar); omega
    have hstep := deleteVerts_oddComponents_step H K hD_sub
    have hK_odd : Odd K.supp.ncard := hall_odd K
    simp only [hK_odd, ↓reduceIte] at hstep
    have hS_disj_D : Disjoint S D := Set.disjoint_left.mpr fun w hwS hwD ↦ by
      obtain ⟨⟨_, _, hw'S⟩, _, rfl⟩ := hD_sub hwD; exact hw'S hwS
    have hSD_card : (S ∪ D).ncard = S.ncard + T.ncard + 1 := by
      rw [Set.ncard_union_eq hS_disj_D, hD_card]; omega
    have hle_SD := hle_odd (S ∪ D)
    dsimp only [A] at hviol2
    have hmax_SD := hS_max (S ∪ D) (by omega)
    omega
  exact ⟨S, hS_eq, hall_odd, hGS_nonempty, hfactor_crit⟩

/-- **Kotzig's unique perfect matching bridge theorem**: in any finite nonempty simple graph `H`
possessing a unique perfect matching `M`, at least one edge of `M` is a bridge of `H`. -/
theorem kotzig_exists_bridge_of_unique_isPerfectMatching
    {W : Type*} [Finite W] [Nonempty W] {H : SimpleGraph W} {M : H.Subgraph}
    (hM : M.IsPerfectMatching)
    (huniq : ∀ M' : H.Subgraph, M'.IsPerfectMatching → M' = M) :
    ∃ x y : W, M.Adj x y ∧ H.IsBridge s(x, y) := by
  classical
  cases nonempty_fintype W
  obtain ⟨S, hS_eq, hall_odd, hGS_ne, hfactor_crit⟩ := exists_maximal_tutte_barrier hM
  let GS := ((⊤ : H.Subgraph).deleteVerts S).coe
  have hGS_nonempty : Nonempty GS.ConnectedComponent := hGS_ne
  have hm_out : ∀ K : GS.ConnectedComponent, ∃ s : S, ∃ x : K.supp, M.Adj x.1.1 s.1 := fun K ↦ by
    obtain ⟨w, hwS, v, hMv, hvK⟩ := ConnectedComponent.odd_matches_node_outside hM ⟨K, hall_odd K⟩
    exact ⟨⟨w, hwS⟩, ⟨v, hvK⟩, hMv⟩
  choose π₀ x₀ hx₀ using hm_out
  have hπ₀_inj : Function.Injective π₀ := fun K₁ K₂ hπ ↦ by
    have hx_sub : (x₀ K₁).1 = (x₀ K₂).1 := Subtype.ext
      (hM.1.eq_of_adj_right (hx₀ K₁) (congrArg Subtype.val hπ ▸ hx₀ K₂))
    exact ConnectedComponent.eq_of_common_vertex (x₀ K₁).2 (hx_sub ▸ (x₀ K₂).2)
  have hcard_comp_eq_S : Fintype.card GS.ConnectedComponent = Fintype.card S := by
    have hodd_univ : GS.oddComponents = Set.univ :=
      Set.ext fun K ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall_odd K⟩
    have h1 : GS.oddComponents.ncard = Fintype.card GS.ConnectedComponent := by
      rw [hodd_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
    have h2 : S.ncard = Fintype.card S := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← h1, ← h2]; exact hS_eq
  let π₀_equiv : GS.ConnectedComponent ≃ S := Equiv.ofBijective π₀
    ((Fintype.bijective_iff_injective_and_card π₀).mpr ⟨hπ₀_inj, hcard_comp_eq_S⟩)
  by_contra hno_bridge; push Not at hno_bridge
  have hex_other : ∀ K : GS.ConnectedComponent,
      ∃ (y : K.supp) (t : S), H.Adj y.1.1 t.1 ∧ (y ≠ x₀ K ∨ t ≠ π₀ K) := by
    intro K; by_contra h_only; push Not at h_only
    let A : Set W := Subtype.val '' K.supp
    have hsA : (π₀ K).1 ∉ A := by
      rintro ⟨⟨w, _, hwS⟩, _, hweq⟩; change w = (π₀ K).1 at hweq; exact hwS (hweq.symm ▸ (π₀ K).2)
    refine hno_bridge (x₀ K).1.1 (π₀ K).1 (hx₀ K)
      (isBridge_of_unique_cut_edge (A := A) ⟨(x₀ K).1, (x₀ K).2, rfl⟩ hsA ?_)
    rintro u ⟨u_vert, huK, rfl⟩ v hvA huv
    by_cases hvS : v ∈ S
    · obtain ⟨hy_eq, ht_eq⟩ := h_only ⟨u_vert, huK⟩ ⟨v, hvS⟩ huv
      exact ⟨congrArg (fun q : K.supp ↦ q.1.1) hy_eq, congrArg Subtype.val ht_eq⟩
    · have hadjGS : GS.Adj u_vert ⟨v, trivial, hvS⟩ :=
        Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr ⟨trivial, u_vert.2.2, trivial, hvS, huv⟩)
      exact (hvA ⟨⟨v, trivial, hvS⟩, (K.mem_supp_congr_adj hadjGS).mp huK, rfl⟩).elim
  choose y₁ t₁ hy₁_adj hy₁_ne using hex_other
  by_cases hsame : ∃ K : GS.ConnectedComponent, t₁ K = π₀ K
  · obtain ⟨K₀, hK₀_t⟩ := hsame
    have hy_val_ne : (y₁ K₀).1.1 ≠ (x₀ K₀).1.1 := fun h ↦
      ((hy₁_ne K₀).resolve_right (not_not.mpr hK₀_t)) (Subtype.ext (Subtype.ext h))
    let z' : (K : GS.ConnectedComponent) → K.supp :=
      fun K ↦ if h : K = K₀ then h ▸ y₁ K₀ else x₀ K
    have hadj' : ∀ K, H.Adj (z' K).1.1 (π₀_equiv K).1 := fun K ↦ by
      by_cases hK : K = K₀
      · subst hK; simpa [z', π₀_equiv, hK₀_t] using hy₁_adj K
      · simp [z', hK, π₀_equiv, M.adj_sub (hx₀ K)]
    choose Mloc hMloc using fun K ↦ hfactor_crit K (z' K)
    obtain ⟨M', hM'pm, hM'adj⟩ :=
      glue_perfect_matching_over_barrier H S π₀_equiv z' hadj' Mloc hMloc
    have hMadj_y : M.Adj (y₁ K₀).1.1 (π₀ K₀).1 := by
      have h := huniq M' hM'pm ▸ hM'adj K₀; simpa [z', π₀_equiv] using h
    exact hy_val_ne (hM.1.eq_of_adj_right hMadj_y (hx₀ K₀))
  · push Not at hsame
    let σ : GS.ConnectedComponent → GS.ConnectedComponent := fun K ↦ π₀_equiv.symm (t₁ K)
    have hσ_ne : ∀ K, σ K ≠ K := fun K h ↦
      hsame K (by simpa [σ, π₀_equiv] using congrArg π₀_equiv h)
    obtain ⟨r, hr2, g, hg_inj, hg_step⟩ := exists_cycle_of_endo_ne σ hσ_ne
    let inCyc : GS.ConnectedComponent → Prop := fun K ↦ ∃ k : Fin r, g k = K
    let π₁_fun : GS.ConnectedComponent → S := fun K ↦ if inCyc K then t₁ K else π₀_equiv K
    have hπ₁_inj : Function.Injective π₁_fun := by
      intro K₁ K₂ h_eq
      by_cases h1 : inCyc K₁ <;> by_cases h2 : inCyc K₂ <;>
        simp only [π₁_fun, h1, h2, ↓reduceIte] at h_eq
      · obtain ⟨k₁, rfl⟩ := h1; obtain ⟨k₂, rfl⟩ := h2
        have hσ_eq : σ (g k₁) = σ (g k₂) := congrArg π₀_equiv.symm h_eq
        rw [hg_step k₁, hg_step k₂] at hσ_eq
        rw [fin_succ_mod_inj (congrArg Fin.val (hg_inj hσ_eq))]
      · obtain ⟨k₁, rfl⟩ := h1
        have hσ_eq : σ (g k₁) = K₂ := by simpa [σ] using congrArg π₀_equiv.symm h_eq
        rw [hg_step k₁] at hσ_eq
        exact (h2 ⟨⟨(k₁.1 + 1) % r, Nat.mod_lt _ (by omega)⟩, hσ_eq⟩).elim
      · obtain ⟨k₂, rfl⟩ := h2
        have hσ_eq : K₁ = σ (g k₂) := by simpa [σ] using congrArg π₀_equiv.symm h_eq
        rw [hg_step k₂] at hσ_eq
        exact (h1 ⟨⟨(k₂.1 + 1) % r, Nat.mod_lt _ (by omega)⟩, hσ_eq.symm⟩).elim
      · exact π₀_equiv.injective h_eq
    let π₁_equiv : GS.ConnectedComponent ≃ S := Equiv.ofBijective π₁_fun
      ((Fintype.bijective_iff_injective_and_card π₁_fun).mpr ⟨hπ₁_inj, hcard_comp_eq_S⟩)
    let z' : (K : GS.ConnectedComponent) → K.supp := fun K ↦ if inCyc K then y₁ K else x₀ K
    have hadj' : ∀ K, H.Adj (z' K).1.1 (π₁_equiv K).1 := fun K ↦ by
      by_cases hK : inCyc K <;>
        simp [z', π₁_equiv, π₁_fun, hK, hy₁_adj K, π₀_equiv, M.adj_sub (hx₀ K)]
    choose Mloc hMloc using fun K ↦ hfactor_crit K (z' K)
    obtain ⟨M', hM'pm, hM'adj⟩ :=
      glue_perfect_matching_over_barrier H S π₁_equiv z' hadj' Mloc hMloc
    let K₀ := g ⟨0, by omega⟩
    have hK₀_cyc : inCyc K₀ := ⟨⟨0, by omega⟩, rfl⟩
    have hMadj_0 : M.Adj (y₁ K₀).1.1 (t₁ K₀).1 := by
      have h := huniq M' hM'pm ▸ hM'adj K₀; simpa [z', π₁_equiv, π₁_fun, hK₀_cyc] using h
    let K₁ := σ K₀
    have hMadj_1 : M.Adj (x₀ K₁).1.1 (t₁ K₀).1 :=
      (π₀_equiv.apply_symm_apply (t₁ K₀)) ▸ hx₀ K₁
    have hx_sub : (y₁ K₀).1 = (x₀ K₁).1 :=
      Subtype.ext (hM.1.eq_of_adj_right hMadj_0 hMadj_1)
    exact hσ_ne K₀ (ConnectedComponent.eq_of_common_vertex (y₁ K₀).2 (hx_sub ▸ (x₀ K₁).2)).symm

end KotzigBridge

/-! ### Section 3: Dart-Port Subdivision Gadget and Cycle Extraction -/

section DartPortGadget

private abbrev GadgetVert (V : Type*) (G : SimpleGraph V) : Type _ := (V × Bool) ⊕ G.Dart

private def gadgetInv {V : Type*} {G : SimpleGraph V} : GadgetVert V G → GadgetVert V G
  | .inl (v, b) => .inl (v, !b)
  | .inr d => .inr d.symm

private lemma gadgetInv_involutive {V : Type*} {G : SimpleGraph V} (w : GadgetVert V G) :
    gadgetInv (gadgetInv w) = w := by
  cases w with | inl vb => cases vb; simp [gadgetInv] | inr d => simp [gadgetInv]

private lemma gadgetInv_ne {V : Type*} {G : SimpleGraph V} (w : GadgetVert V G) :
    gadgetInv w ≠ w := by
  cases w with
  | inl vb => rcases vb with ⟨v, b⟩; cases b <;> simp [gadgetInv]
  | inr d => simp [gadgetInv, Dart.symm_ne]

private def dartColor {V C : Type*} {G : SimpleGraph V} (col : G.EdgeLabeling C) (d : G.Dart) : C :=
  col ⟨d.edge, d.edge_mem⟩

private lemma dartColor_symm {V C : Type*} {G : SimpleGraph V} (col : G.EdgeLabeling C)
    (d : G.Dart) : dartColor col d.symm = dartColor col d :=
  congrArg col (Subtype.ext d.edge_symm)

private def dartPort {V C : Type*} {G : SimpleGraph V} (col : G.EdgeLabeling C)
    (port : V → C → Bool) (d : G.Dart) : GadgetVert V G :=
  .inl (d.fst, port d.fst (dartColor col d))

private def gadgetGraph {V C : Type*} (G : SimpleGraph V) (col : G.EdgeLabeling C)
    (port : V → C → Bool) : SimpleGraph (GadgetVert V G) where
  Adj w₁ w₂ :=
    w₂ = gadgetInv w₁ ∨
    (∃ d : G.Dart, (w₁ = dartPort col port d ∧ w₂ = .inr d) ∨
      (w₂ = dartPort col port d ∧ w₁ = .inr d))
  symm := ⟨by
    rintro w₁ w₂ (rfl | ⟨d, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    exacts [.inl (gadgetInv_involutive w₁).symm, .inr ⟨d, .inr ⟨h1, h2⟩⟩, .inr ⟨d, .inl ⟨h1, h2⟩⟩]⟩
  loopless := ⟨by
    rintro w (hinv | ⟨d, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact gadgetInv_ne w hinv.symm
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2⟩

private def gadgetBaseMatching {V C : Type*} (G : SimpleGraph V) (col : G.EdgeLabeling C)
    (port : V → C → Bool) : (gadgetGraph G col port).Subgraph where
  verts := Set.univ
  Adj w₁ w₂ := w₂ = gadgetInv w₁
  adj_sub h := .inl h
  edge_vert _ := trivial
  symm := ⟨fun _ _ h ↦ h ▸ (gadgetInv_involutive _).symm⟩

private lemma gadgetBaseMatching_isPerfectMatching {V C : Type*} (G : SimpleGraph V)
    (col : G.EdgeLabeling C) (port : V → C → Bool) :
    (gadgetBaseMatching G col port).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr fun w ↦ ⟨gadgetInv w, rfl, fun _ hy ↦ hy⟩

private lemma gadgetGraph_adj_inr_iff {V C : Type*} {G : SimpleGraph V} {col : G.EdgeLabeling C}
    {port : V → C → Bool} {d : G.Dart} {w : GadgetVert V G} :
    (gadgetGraph G col port).Adj (.inr d) w ↔ w = .inr d.symm ∨ w = dartPort col port d := by
  constructor
  · rintro (hinv | ⟨d', ⟨h1, _⟩ | ⟨h1, h2⟩⟩)
    · exact .inl hinv
    · cases h1
    · injection h2 with hd'; subst hd'; exact .inr h1
  · rintro (rfl | rfl); exacts [.inl rfl, .inr ⟨d, .inr ⟨rfl, rfl⟩⟩]

private def dartSeq {α : Type*} (next : α → α) : ℕ → α → α
  | 0, d => d
  | m + 1, d => dartSeq next m (next d)

private lemma dartSeq_eq_iterate {α : Type*} (next : α → α) (m : ℕ) (d : α) :
    dartSeq next m d = next^[m] d := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => rw [dartSeq, ih, ← Function.iterate_succ_apply]

private def dartIterWalk {V : Type*} {G : SimpleGraph V} {D₁ : Set G.Dart} (next : D₁ → D₁)
    (hnext_fst : ∀ d : D₁, (next d).1.fst = d.1.snd) :
    (m : ℕ) → (d : D₁) → G.Walk d.1.fst (dartSeq next m d).1.fst
  | 0, _ => Walk.nil
  | m + 1, d =>
    Walk.cons (by rw [hnext_fst d]; exact d.1.adj) (dartIterWalk next hnext_fst m (next d))

private lemma dartIterWalk_length {V : Type*} {G : SimpleGraph V} {D₁ : Set G.Dart}
    (next : D₁ → D₁) (hnext_fst : ∀ d : D₁, (next d).1.fst = d.1.snd) (m : ℕ) (d : D₁) :
    (dartIterWalk next hnext_fst m d).length = m := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => simp [dartIterWalk, dartSeq, ih]

private lemma dartIterWalk_getVert {V : Type*} {G : SimpleGraph V} {D₁ : Set G.Dart}
    (next : D₁ → D₁) (hnext_fst : ∀ d : D₁, (next d).1.fst = d.1.snd) (m : ℕ) (d : D₁)
    {k : ℕ} (hk : k ≤ m) :
    (dartIterWalk next hnext_fst m d).getVert k = (next^[k] d).1.fst := by
  induction m generalizing d k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [dartIterWalk, dartSeq, Walk.getVert_cons_succ]
      rw [ih (next d) (by omega), ← Function.iterate_succ_apply]

private lemma dartIterWalk_firstEdgeColor {V C : Type*} {G : SimpleGraph V}
    {col : G.EdgeLabeling C} {D₁ : Set G.Dart} (next : D₁ → D₁)
    (hnext_fst : ∀ d : D₁, (next d).1.fst = d.1.snd) (m : ℕ) (d : D₁) :
    (dartIterWalk next hnext_fst (m + 1) d).firstEdgeColor? col = some (dartColor col d.1) := by
  simp only [dartIterWalk, dartSeq, Walk.firstEdgeColor?_cons, Option.some.injEq]
  exact congrArg col (Subtype.ext (by simp [hnext_fst d]))

private lemma dartIterWalk_lastEdgeColor {V C : Type*} {G : SimpleGraph V}
    {col : G.EdgeLabeling C} {D₁ : Set G.Dart} (next : D₁ → D₁)
    (hnext_fst : ∀ d : D₁, (next d).1.fst = d.1.snd) (m : ℕ) (d : D₁) :
    (dartIterWalk next hnext_fst (m + 1) d).lastEdgeColor? col =
      some (dartColor col (next^[m] d).1) := by
  induction m generalizing d with
  | zero =>
    simp only [dartIterWalk, dartSeq, Walk.lastEdgeColor?_cons, Walk.lastEdgeColor?_nil,
      Option.none_or, Option.some.injEq, Function.iterate_zero, id_eq]
    exact congrArg col (Subtype.ext (by simp [hnext_fst d]))
  | succ m ih =>
    have hnotnil : ¬ (dartIterWalk next hnext_fst (m + 1) (next d)).Nil := by
      rw [Walk.not_nil_iff_lt_length, dartIterWalk_length]; omega
    exact (Walk.lastEdgeColor?_cons_of_not_nil _ hnotnil col).trans
      ((ih (next d)).trans (by rw [← Function.iterate_succ_apply]))

private lemma dartIterWalk_isProperlyColored {V C : Type*} {G : SimpleGraph V}
    {col : G.EdgeLabeling C} {D₁ : Set G.Dart} (next : D₁ → D₁)
    (hnext_fst : ∀ d : D₁, (next d).1.fst = d.1.snd)
    (hnext_col : ∀ d : D₁, dartColor col (next d).1 ≠ dartColor col d.1) (m : ℕ) (d : D₁) :
    (dartIterWalk next hnext_fst m d).IsProperlyColored col := by
  induction m generalizing d with
  | zero => simp [dartIterWalk, dartSeq]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [dartIterWalk, dartSeq]
      exact Walk.isProperlyColored_toWalk _ col
    | succ m =>
      let hadj_d : G.Adj d.1.fst (next d).1.fst := by rw [hnext_fst d]; exact d.1.adj
      refine (Walk.isProperlyColored_cons hadj_d
        (dartIterWalk next hnext_fst (m + 1) (next d)) col).mpr ⟨?_, ih (next d)⟩
      rw [dartIterWalk_firstEdgeColor]
      intro b hb
      simp only [Option.mem_def, Option.some.injEq] at hb; subst hb
      have heq_edge : (⟨s(d.1.fst, (next d).1.fst), hadj_d⟩ : G.edgeSet) =
          ⟨d.1.edge, d.1.edge_mem⟩ :=
        Subtype.ext (by simp [hnext_fst d])
      rw [heq_edge]; exact (hnext_col d).symm

private abbrev gadgetActiveDarts {V C : Type*} {G : SimpleGraph V} (col : G.EdgeLabeling C)
    (port : V → C → Bool) (M₁ : (gadgetGraph G col port).Subgraph) : Set G.Dart :=
  {d : G.Dart | M₁.Adj (.inr d) (dartPort col port d)}

private lemma gadgetActiveDarts_step_of_ne_base
    {V C : Type*} {G : SimpleGraph V} {col : G.EdgeLabeling C} {port : V → C → Bool}
    {M₁ : (gadgetGraph G col port).Subgraph} (hM₁ : M₁.IsPerfectMatching)
    (hne : M₁ ≠ gadgetBaseMatching G col port) :
    (∀ {d : G.Dart}, d ∈ gadgetActiveDarts col port M₁ →
      d.symm ∈ gadgetActiveDarts col port M₁) ∧
    (gadgetActiveDarts col port M₁).Nonempty ∧
    ∃ next : gadgetActiveDarts col port M₁ → gadgetActiveDarts col port M₁,
      (∀ d, (next d).1.fst = d.1.snd) ∧
      (∀ d, dartColor col (next d).1 ≠ dartColor col d.1) := by
  classical
  let D₁ : Set G.Dart := gadgetActiveDarts col port M₁
  have hD₁_symm : ∀ {d : G.Dart}, d ∈ D₁ → d.symm ∈ D₁ := fun {d} hd ↦ by
    obtain ⟨w, hMw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM₁) (.inr d.symm)
    rcases gadgetGraph_adj_inr_iff.mp (M₁.adj_sub hMw) with rfl | rfl
    · rw [Dart.symm_symm] at hMw; cases hM₁.1.eq_of_adj_left hd hMw.symm
    · exact hMw
  have hD₁_ne : D₁.Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hM₁_inr : ∀ d : G.Dart, M₁.Adj (.inr d) (.inr d.symm) := fun d ↦ by
      obtain ⟨w, hMw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM₁) (.inr d)
      rcases gadgetGraph_adj_inr_iff.mp (M₁.adj_sub hMw) with rfl | rfl
      · exact hMw
      · have hd : d ∈ D₁ := hMw; rw [h_empty] at hd; exact hd.elim
    have hM₁_inl : ∀ (v : V) (b : Bool), M₁.Adj (.inl (v, b)) (.inl (v, !b)) := fun v b ↦ by
      obtain ⟨w, hMw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM₁) (.inl (v, b))
      rcases M₁.adj_sub hMw with rfl | ⟨d, ⟨_, rfl⟩ | ⟨_, h2⟩⟩
      · exact hMw
      · cases hM₁.1.eq_of_adj_left hMw.symm (hM₁_inr d)
      · cases h2
    apply hne; ext w₁ w₂
    · simp [hM₁.2.verts_eq_univ, gadgetBaseMatching]
    · refine ⟨fun h12 ↦ ?_, ?_⟩
      · cases w₁ with
        | inl vb => exact hM₁.1.eq_of_adj_left h12 (hM₁_inl vb.1 vb.2)
        | inr d => exact hM₁.1.eq_of_adj_left h12 (hM₁_inr d)
      · rintro rfl; cases w₁ with | inl vb => exact hM₁_inl vb.1 vb.2 | inr d => exact hM₁_inr d
  have hnext_ex : ∀ d : D₁, ∃ d' : D₁, d'.1.fst = d.1.snd ∧
      port d.1.snd (dartColor col d'.1) = !port d.1.snd (dartColor col d.1) := by
    intro ⟨d, hd⟩
    let b := port d.snd (dartColor col d)
    have hM_b : M₁.Adj (.inl (d.snd, b)) (.inr d.symm) := by
      have hp : dartPort col port d.symm = .inl (d.snd, b) := by simp [dartPort, b, dartColor_symm]
      rw [← hp]; exact (hD₁_symm hd).symm
    obtain ⟨w, hMw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hM₁) (.inl (d.snd, !b))
    rcases M₁.adj_sub hMw with hinv | ⟨d', ⟨h1, rfl⟩ | ⟨_, h2⟩⟩
    · simp only [gadgetInv, Bool.not_not] at hinv; subst hinv
      cases hM₁.1.eq_of_adj_left hM_b hMw.symm
    · have hd'_mem : d' ∈ D₁ := by
        change M₁.Adj (.inr d') (dartPort col port d')
        rw [← h1]; exact hMw.symm
      dsimp only [b] at h1
      simp only [dartPort, Sum.inl.injEq, Prod.mk.injEq] at h1
      obtain ⟨h1_fst, h1_port⟩ := h1
      rw [← h1_fst] at h1_port
      exact ⟨⟨d', hd'_mem⟩, h1_fst.symm, h1_port.symm⟩
    · cases h2
  choose next hnext_fst hnext_port using hnext_ex
  have hnext_col : ∀ d : D₁, dartColor col (next d).1 ≠ dartColor col d.1 := fun d heq ↦ by
    have hp := hnext_port d; rw [heq] at hp; cases port d.1.snd (dartColor col d.1) <;> simp at hp
  exact ⟨hD₁_symm, hD₁_ne, next, hnext_fst, hnext_col⟩

private lemma exists_properlyColoredCycle_of_ne_gadgetBaseMatching
    {V C : Type*} [Finite V] {G : SimpleGraph V} {col : G.EdgeLabeling C} {port : V → C → Bool}
    {M₁ : (gadgetGraph G col port).Subgraph} (hM₁ : M₁.IsPerfectMatching)
    (hne : M₁ ≠ gadgetBaseMatching G col port) :
    ∃ (u : V) (p : G.Walk u u), p.IsProperlyColoredCycle col := by
  classical
  cases nonempty_fintype V
  let D₁ : Set G.Dart := gadgetActiveDarts col port M₁
  obtain ⟨hD₁_symm, ⟨d₀_raw, hd₀_mem⟩, next, hnext_fst, hnext_col⟩ :=
    gadgetActiveDarts_step_of_ne_base hM₁ hne
  let d₀ : D₁ := ⟨d₀_raw, hd₀_mem⟩
  have hex_rep : ∃ r : ℕ, 1 ≤ r ∧ ∃ a : ℕ, (next^[a + r] d₀).1.fst = (next^[a] d₀).1.fst := by
    obtain ⟨x, y, hxy, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card V + 1) ↦ (next^[k.1] d₀).1.fst) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hlt
    · exact ⟨y.1 - x.1, by omega, x.1,
        by rw [show x.1 + (y.1 - x.1) = y.1 by omega]; exact heq.symm⟩
    · exact ⟨x.1 - y.1, by omega, y.1, by rw [show y.1 + (x.1 - y.1) = x.1 by omega]; exact heq⟩
  let r := Nat.find hex_rep
  obtain ⟨hr1, a, ha⟩ := Nat.find_spec hex_rep
  change 1 ≤ r at hr1; change (next^[a + r] d₀).1.fst = (next^[a] d₀).1.fst at ha
  let d_start : D₁ := next^[a] d₀
  have hiter_shift : ∀ k : ℕ, next^[k] d_start = next^[a + k] d₀ := fun k ↦ by
    change next^[k] (next^[a] d₀) = next^[a + k] d₀
    rw [← Function.iterate_add_apply, Nat.add_comm]
  have hclose : (next^[r] d_start).1.fst = d_start.1.fst := by
    rw [hiter_shift r]; exact ha
  have hnodup : ∀ j k : Fin r,
      (next^[j.1] d_start).1.fst = (next^[k.1] d_start).1.fst → j = k := by
    intro j k hjk; by_contra hjk_ne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk_ne) with hlt | hlt
    · refine Nat.find_min hex_rep (m := k.1 - j.1) (by omega) ⟨by omega, a + j.1, ?_⟩
      rw [show a + j.1 + (k.1 - j.1) = a + k.1 by omega, ← hiter_shift, ← hiter_shift]
      exact hjk.symm
    · refine Nat.find_min hex_rep (m := j.1 - k.1) (by omega) ⟨by omega, a + k.1, ?_⟩
      rw [show a + k.1 + (j.1 - k.1) = a + j.1 by omega, ← hiter_shift, ← hiter_shift]; exact hjk
  have hr3 : 3 ≤ r := by
    by_contra hlt3
    rcases (show r = 1 ∨ r = 2 by omega) with hr_one | hr_two
    · rw [hr_one, Function.iterate_one] at hclose
      rw [hnext_fst d_start] at hclose; exact d_start.1.fst_ne_snd hclose.symm
    · have h2 : (next (next d_start)).1.fst = d_start.1.fst := by
        have hc := hclose; rw [hr_two] at hc; exact hc
      rw [hnext_fst (next d_start)] at h2
      have hedge_eq : (next d_start).1.edge = d_start.1.edge := by
        change s((next d_start).1.fst, (next d_start).1.snd) = s(d_start.1.fst, d_start.1.snd)
        rw [hnext_fst d_start, h2, Sym2.eq_swap]
      exact hnext_col d_start (congrArg col (Subtype.ext hedge_eq))
  let r' := r - 2
  have hr_eq : r = r' + 2 := by omega
  let w_raw := dartIterWalk next hnext_fst (r' + 2) d_start
  have hw_end : (dartSeq next (r' + 2) d_start).1.fst = d_start.1.fst := by
    rw [dartSeq_eq_iterate, ← hr_eq]; exact hclose
  let q := dartIterWalk next hnext_fst (r' + 1) (next d_start)
  have hq_end : (dartSeq next (r' + 1) (next d_start)).1.fst = d_start.1.fst := hw_end
  let hadj₀ : G.Adj d_start.1.fst (next d_start).1.fst := by
    rw [hnext_fst d_start]; exact d_start.1.adj
  let p : G.Walk d_start.1.fst d_start.1.fst := Walk.cons hadj₀ (q.copy rfl hq_end)
  have hp_eq : p = w_raw.copy rfl hw_end := (Walk.copy_cons hadj₀ q rfl hw_end).symm
  refine ⟨d_start.1.fst, p, ?_, ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    have hlen : p.length = r := by
      rw [hp_eq, Walk.length_copy, dartIterWalk_length, hr_eq]
    refine ⟨?_, by omega⟩
    have htail_path : p.tail.IsPath ↔ q.IsPath := by
      change (Walk.cons hadj₀ (q.copy rfl hq_end)).tail.IsPath ↔ q.IsPath
      rw [Walk.tail_cons]
      exact (Walk.isPath_copy (q.copy rfl hq_end) _ _).trans (Walk.isPath_copy q rfl hq_end)
    rw [htail_path, Walk.isPath_iff_injective_get_support]
    have hq_len : q.support.length = r := by rw [Walk.length_support, dartIterWalk_length]; omega
    have hget : ∀ idx : Fin q.support.length,
        q.support.get idx = (next^[(idx.1 + 1) % r] d_start).1.fst := fun idx ↦ by
      have hidx_le : idx.1 ≤ r' + 1 := by omega
      have hidx_q : idx.1 ≤ q.length := by rw [dartIterWalk_length]; exact hidx_le
      rw [List.get_eq_getElem, (Walk.getVert_eq_support_getElem q hidx_q).symm,
        dartIterWalk_getVert next hnext_fst (r' + 1) (next d_start) hidx_le,
        ← Function.iterate_succ_apply, Nat.succ_eq_add_one]
      by_cases hlt : idx.1 + 1 < r
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [show idx.1 + 1 = r by omega, Nat.mod_self, Function.iterate_zero, id_eq, hclose]
    intro i j hij
    dsimp only at hij
    rw [hget i, hget j] at hij
    have hmod_eq : (i.1 + 1) % r = (j.1 + 1) % r := congrArg Fin.val
      (hnodup ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ ⟨(j.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ hij)
    have hfin := fin_succ_mod_inj (i := ⟨i.1, by omega⟩) (j := ⟨j.1, by omega⟩) hmod_eq
    exact Fin.ext (congrArg (fun x : Fin r ↦ x.1) hfin)
  · rw [hp_eq, Walk.isProperlyColored_copy]
    exact dartIterWalk_isProperlyColored next hnext_fst hnext_col (r' + 2) d_start
  · intro c_first hc_first c_last hc_last
    rw [hp_eq, Walk.firstEdgeColor?_copy, dartIterWalk_firstEdgeColor] at hc_first
    rw [hp_eq, Walk.lastEdgeColor?_copy, dartIterWalk_lastEdgeColor] at hc_last
    simp only [Option.mem_def, Option.some.injEq] at hc_first hc_last
    subst hc_first hc_last
    let d_in : D₁ := next^[r' + 1] d_start
    have hd_in_snd : d_in.1.snd = d_start.1.fst := by
      rw [← hnext_fst d_in]
      have hstep_in : next d_in = next^[r' + 2] d_start :=
        (Function.iterate_succ_apply' next (r' + 1) d_start).symm
      rw [hstep_in, ← dartSeq_eq_iterate]; exact hw_end
    intro hcol_eq
    change dartColor col d_start.1 = dartColor col d_in.1 at hcol_eq
    have hport_eq : dartPort col port d_in.1.symm = dartPort col port d_start.1 := by
      simp [dartPort, hd_in_snd, dartColor_symm, hcol_eq]
    have hM_in : M₁.Adj (dartPort col port d_start.1) (.inr d_in.1.symm) := by
      rw [← hport_eq]; exact (hD₁_symm d_in.2).symm
    have hdart_eq : d_in.1.symm = d_start.1 := by
      injection hM₁.1.eq_of_adj_left hM_in d_start.2.symm
    have hfst_eq : d_in.1.fst = (next d_start).1.fst := by
      rw [hnext_fst d_start]
      exact congrArg (fun d : G.Dart ↦ d.snd) hdart_eq
    have hval := congrArg Fin.val (hnodup ⟨r' + 1, by omega⟩ ⟨1, by omega⟩ hfst_eq)
    dsimp only at hval; omega

private lemma gadget_reachable_walk_lift {V C : Type*} {G : SimpleGraph V}
    {col : G.EdgeLabeling C} {port : V → C → Bool} {e₀ : Sym2 (GadgetVert V G)}
    (he₀ : ∃ w₀ : GadgetVert V G, e₀ = s(w₀, gadgetInv w₀)) {u w : V} (p : G.Walk u w)
    (hvert_ok : ∀ v ∈ p.support, s((.inl (v, false) : GadgetVert V G), .inl (v, true)) ≠ e₀)
    (hedges_ok : ∀ d : G.Dart, d.edge ∈ p.edges →
      s((.inr d : GadgetVert V G), .inr d.symm) ≠ e₀)
    (b₁ b₂ : Bool) :
    ((gadgetGraph G col port).deleteEdges {e₀}).Reachable (.inl (u, b₁)) (.inl (w, b₂)) := by
  have hcross_ne : ∀ (v : V) (b : Bool) (d : G.Dart),
      s((.inl (v, b) : GadgetVert V G), .inr d) ≠ e₀ := by
    intro v b d h; obtain ⟨w₀, rfl⟩ := he₀; cases w₀ <;> simp [gadgetInv] at h
  have hflip : ∀ (v : V), s((.inl (v, false) : GadgetVert V G), .inl (v, true)) ≠ e₀ →
      ∀ a₁ a₂ : Bool,
      ((gadgetGraph G col port).deleteEdges {e₀}).Reachable (.inl (v, a₁)) (.inl (v, a₂)) := by
    intro v hv a₁ a₂
    by_cases hab : a₁ = a₂
    · subst hab; exact Reachable.rfl
    · refine Adj.reachable (deleteEdges_adj.mpr ⟨.inl ?_, ?_⟩)
      · cases a₁ <;> cases a₂ <;> simp_all [gadgetInv]
      · rw [Set.mem_singleton_iff]; cases a₁ <;> cases a₂ <;> simp_all [Sym2.eq_swap]
  induction p generalizing b₁ with
  | nil => exact hflip _ (hvert_ok _ (by simp)) b₁ b₂
  | @cons x y z hxy q ih =>
    let d : G.Dart := ⟨(x, y), hxy⟩
    have hr1 := hflip x (hvert_ok x (by simp)) b₁ (port x (dartColor col d))
    have hr2 : ((gadgetGraph G col port).deleteEdges {e₀}).Reachable
        (dartPort col port d) (.inr d) :=
      Adj.reachable (deleteEdges_adj.mpr
        ⟨.inr ⟨d, .inl ⟨rfl, rfl⟩⟩, by rw [Set.mem_singleton_iff]; exact hcross_ne x _ d⟩)
    have hr3 : ((gadgetGraph G col port).deleteEdges {e₀}).Reachable (.inr d) (.inr d.symm) :=
      Adj.reachable (deleteEdges_adj.mpr
        ⟨.inl rfl, by rw [Set.mem_singleton_iff]; exact hedges_ok d (by simp [d])⟩)
    have hr4 : ((gadgetGraph G col port).deleteEdges {e₀}).Reachable
        (.inr d.symm) (dartPort col port d.symm) :=
      Adj.reachable (deleteEdges_adj.mpr
        ⟨.inr ⟨d.symm, .inr ⟨rfl, rfl⟩⟩, by
          rw [Set.mem_singleton_iff, Sym2.eq_swap]; exact hcross_ne y _ d.symm⟩)
    have hr5 := ih (fun v hv ↦ hvert_ok v (List.mem_cons_of_mem x hv))
      (fun d' hd' ↦ hedges_ok d' (List.mem_cons_of_mem _ hd')) (port y (dartColor col d.symm))
    exact hr1.trans (hr2.trans (hr3.trans (hr4.trans hr5)))

private lemma not_isBridge_gadget_of_twoConnected_twoColors {V C : Type*} {G : SimpleGraph V}
    {col : G.EdgeLabeling C} {port : V → C → Bool}
    (hconn : ∀ z : V, (G.induce {v : V | v ≠ z}).Preconnected)
    (htwo : ∀ z : V,
      (∃ u : V, ∃ hu : G.Adj z u, port z (col.get z u hu) = true) ∧
      (∃ w : V, ∃ hw : G.Adj z w, port z (col.get z w hw) = false))
    {x y : GadgetVert V G} (hM : (gadgetBaseMatching G col port).Adj x y) :
    ¬ (gadgetGraph G col port).IsBridge s(x, y) := by
  classical
  change y = gadgetInv x at hM; subst hM
  let H := gadgetGraph G col port
  let e₀ : Sym2 (GadgetVert V G) := s(x, gadgetInv x)
  have he₀ : ∃ w₀ : GadgetVert V G, e₀ = s(w₀, gadgetInv w₀) := ⟨x, rfl⟩
  have hcross_ne : ∀ (v : V) (a : Bool) (d : G.Dart),
      s((.inl (v, a) : GadgetVert V G), .inr d) ≠ e₀ := by
    intro v a d heq; cases x <;> simp [e₀, gadgetInv] at heq
  intro hbr; rw [isBridge_iff] at hbr; apply hbr
  cases x with
  | inl zb =>
    rcases zb with ⟨z, b⟩
    obtain ⟨⟨u, hu, hpu⟩, ⟨w, hw, hpw⟩⟩ := htwo z
    have hhop : ∀ {v : V} (hv : G.Adj z v) (a : Bool),
        port z (col.get z v hv) = a →
        (H.deleteEdges {e₀}).Reachable (.inl (z, a))
          (dartPort col port (⟨(z, v), hv⟩ : G.Dart).symm) := by
      intro v hv a hpa
      let dv : G.Dart := ⟨(z, v), hv⟩
      have hdv_port : dartPort col port dv = .inl (z, a) := by
        simpa [dartPort, dv, dartColor, EdgeLabeling.get_eq] using hpa
      have h1 : (H.deleteEdges {e₀}).Reachable (.inl (z, a)) (.inr dv) :=
        Adj.reachable (deleteEdges_adj.mpr
          ⟨.inr ⟨dv, .inl ⟨hdv_port.symm, rfl⟩⟩, by
            rw [Set.mem_singleton_iff]; exact hcross_ne z a dv⟩)
      have h2 : (H.deleteEdges {e₀}).Reachable (.inr dv) (.inr dv.symm) :=
        Adj.reachable (deleteEdges_adj.mpr ⟨.inl rfl, by simp [e₀, gadgetInv]⟩)
      have h3 : (H.deleteEdges {e₀}).Reachable (.inr dv.symm) (dartPort col port dv.symm) :=
        Adj.reachable (deleteEdges_adj.mpr
          ⟨.inr ⟨dv.symm, .inr ⟨rfl, rfl⟩⟩, by
            rw [Set.mem_singleton_iff, Sym2.eq_swap]; exact hcross_ne v _ dv.symm⟩)
      exact h1.trans (h2.trans h3)
    obtain ⟨q_ind⟩ := hconn z ⟨u, (G.ne_of_adj hu).symm⟩ ⟨w, (G.ne_of_adj hw).symm⟩
    let q := q_ind.map (Embedding.induce {v : V | v ≠ z}).toHom
    have hvert_ok : ∀ v ∈ q.support,
        s((.inl (v, false) : GadgetVert V G), .inl (v, true)) ≠ e₀ := by
      intro v hv heq
      dsimp only [q] at hv
      rw [Walk.support_map, List.mem_map] at hv
      obtain ⟨⟨v', hv'⟩, _, rfl⟩ := hv
      suffices v' = z from hv' this
      cases b <;> simpa [e₀, gadgetInv, Sym2.eq] using heq
    have hedges_ok : ∀ d : G.Dart, d.edge ∈ q.edges →
        s((.inr d : GadgetVert V G), .inr d.symm) ≠ e₀ := fun _ _ heq ↦ by
      simp [e₀, gadgetInv] at heq
    have hr_tf : (H.deleteEdges {e₀}).Reachable (.inl (z, true)) (.inl (z, false)) :=
      (hhop hu true hpu).trans
        ((gadget_reachable_walk_lift he₀ q hvert_ok hedges_ok _ _).trans (hhop hw false hpw).symm)
    cases b
    · dsimp only [gadgetInv]; exact hr_tf.symm
    · dsimp only [gadgetInv]; exact hr_tf
  | inr d =>
    let u := d.fst; let w := d.snd
    obtain ⟨⟨u₁, hu₁, hpu₁⟩, ⟨u₂, hu₂, hpu₂⟩⟩ := htwo u
    have hu₁₂_ne : u₁ ≠ u₂ := fun heq ↦ by
      subst heq; have hcol : col.get u u₁ hu₁ = col.get u u₁ hu₂ := rfl
      rw [hcol, hpu₂] at hpu₁; cases hpu₁
    obtain ⟨v', hv'_adj, hv'_ne_w⟩ : ∃ v' : V, G.Adj u v' ∧ v' ≠ w :=
      if h1 : u₁ = w then ⟨u₂, hu₂, fun h2 ↦ hu₁₂_ne (h1.trans h2.symm)⟩ else ⟨u₁, hu₁, h1⟩
    obtain ⟨q_ind⟩ := hconn u ⟨v', (G.ne_of_adj hv'_adj).symm⟩ ⟨w, d.snd_ne_fst⟩
    let q_tail := q_ind.map (Embedding.induce {v : V | v ≠ u}).toHom
    let q_tail_w : G.Walk v' w := q_tail
    let p : G.Walk u w := Walk.cons hv'_adj q_tail_w
    have hvert_ok : ∀ v ∈ p.support,
        s((.inl (v, false) : GadgetVert V G), .inl (v, true)) ≠ e₀ := fun _ _ heq ↦ by
      simp [e₀, gadgetInv] at heq
    have hq_edges_not_u : ∀ e ∈ q_tail.edges, u ∉ e := by
      intro e he hu_mem
      dsimp only [q_tail] at he
      rw [Walk.edges_map, List.mem_map] at he
      obtain ⟨e', _, rfl⟩ := he
      obtain ⟨⟨x, hx⟩, _, hx_eq⟩ := Sym2.mem_map.mp hu_mem
      exact hx hx_eq
    have hedges_ok : ∀ d' : G.Dart, d'.edge ∈ p.edges →
        s((.inr d' : GadgetVert V G), .inr d'.symm) ≠ e₀ := by
      intro d' hd' heq
      have hd'_edge : d'.edge = d.edge := by
        simp only [e₀, gadgetInv, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk, Sum.inr.injEq] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      change d'.edge ∈ s(u, v') :: q_tail_w.edges at hd'
      rw [List.mem_cons] at hd'
      rcases hd' with hd'_first | hd'_tail
      · rw [hd'_edge] at hd'_first
        have hpair : s(u, w) = s(u, v') := hd'_first
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hpair
        rcases hpair with ⟨_, h⟩ | ⟨h, _⟩
        · exact hv'_ne_w h.symm
        · exact (G.ne_of_adj hv'_adj) h
      · rw [hd'_edge] at hd'_tail
        exact hq_edges_not_u d.edge hd'_tail (Sym2.mem_mk_left u w)
    have hr_d_u : (H.deleteEdges {e₀}).Reachable (.inr d) (dartPort col port d) :=
      Adj.reachable (deleteEdges_adj.mpr
        ⟨.inr ⟨d, .inr ⟨rfl, rfl⟩⟩, by
          rw [Set.mem_singleton_iff, Sym2.eq_swap]; exact hcross_ne _ _ _⟩)
    have hr_dsym_w : (H.deleteEdges {e₀}).Reachable (.inr d.symm) (dartPort col port d.symm) :=
      Adj.reachable (deleteEdges_adj.mpr
        ⟨.inr ⟨d.symm, .inr ⟨rfl, rfl⟩⟩, by
          rw [Set.mem_singleton_iff, Sym2.eq_swap]; exact hcross_ne _ _ _⟩)
    exact hr_d_u.trans
      ((gadget_reachable_walk_lift he₀ p hvert_ok hedges_ok _ _).trans hr_dsym_w.symm)

end DartPortGadget

/-! ### Section 4: Yeo's Theorem and Concrete Non-Vacuity Witness -/

section YeoMain

/-- A vertex `z : V` is a *Yeo vertex* of an edge-colored graph `(G, col)` if no connected
component of `G - z` (`G.induce {v : V | v ≠ z}`) is joined to `z` by edges of more than one
color. -/
def IsYeoVertex {V C : Type*} (G : SimpleGraph V) (col : G.EdgeLabeling C) (z : V) : Prop :=
  ∀ (K : (G.induce {v : V | v ≠ z}).ConnectedComponent)
    (u w : {v : V | v ≠ z}),
    (G.induce {v : V | v ≠ z}).connectedComponentMk u = K →
    (G.induce {v : V | v ≠ z}).connectedComponentMk w = K →
    ∀ (hu : G.Adj z u.1) (hw : G.Adj z w.1),
      col.get z u.1 hu = col.get z w.1 hw

/-- Definitional expansion of `IsYeoVertex`. -/
lemma isYeoVertex_def {V C : Type*} (G : SimpleGraph V) (col : G.EdgeLabeling C) (z : V) :
    IsYeoVertex G col z =
      (∀ (K : (G.induce {v : V | v ≠ z}).ConnectedComponent)
        (u w : {v : V | v ≠ z}),
        (G.induce {v : V | v ≠ z}).connectedComponentMk u = K →
        (G.induce {v : V | v ≠ z}).connectedComponentMk w = K →
        ∀ (hu : G.Adj z u.1) (hw : G.Adj z w.1),
          col.get z u.1 hu = col.get z w.1 hw) :=
  rfl

/-- Unfolding characterization of `IsYeoVertex`. -/
@[simp, grind =]
theorem isYeoVertex_iff {V C : Type*} {G : SimpleGraph V} {col : G.EdgeLabeling C} {z : V} :
    IsYeoVertex G col z ↔
      ∀ (K : (G.induce {v : V | v ≠ z}).ConnectedComponent)
        (u w : {v : V | v ≠ z}),
        (G.induce {v : V | v ≠ z}).connectedComponentMk u = K →
        (G.induce {v : V | v ≠ z}).connectedComponentMk w = K →
        ∀ (hu : G.Adj z u.1) (hw : G.Adj z w.1),
          col.get z u.1 hu = col.get z w.1 hw :=
  Iff.rfl

/-- Reachability characterization of `IsYeoVertex` on `G.induce {v : V | v ≠ z}`. -/
theorem isYeoVertex_iff_reachable {V C : Type*} {G : SimpleGraph V} {col : G.EdgeLabeling C}
    {z : V} :
    IsYeoVertex G col z ↔
      ∀ (u w : {v : V | v ≠ z}),
        (G.induce {v : V | v ≠ z}).Reachable u w →
        ∀ (hu : G.Adj z u.1) (hw : G.Adj z w.1),
          col.get z u.1 hu = col.get z w.1 hw :=
  ⟨fun h u w hr hu hw ↦ h _ u w (ConnectedComponent.sound hr) rfl hu hw,
   fun h _ u w huK hwK hu hw ↦ h u w (ConnectedComponent.exact (huK.trans hwK.symm)) hu hw⟩

private lemma walk_stays_in_insert_component {V : Type*} {G : SimpleGraph V} {z z' : V}
    {K₀ : (G.induce {v : V | v ≠ z}).ConnectedComponent}
    {x y : {v : V | v ≠ z'}} (r : (G.induce {v : V | v ≠ z'}).Walk x y)
    (hx_mem : x.1 ∈ insert z (Subtype.val '' K₀.supp))
    (hr_avoid_z : ∀ w ∈ r.support, w = y ∨ w.1 ≠ z) (hr_path : r.IsPath) :
    ∀ w ∈ r.support, w.1 ∈ insert z (Subtype.val '' K₀.supp) := by
  classical
  induction r with
  | nil => intro w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hx_mem
  | @cons a b c hab r' ih =>
    have ha_ne_c : a ≠ c := fun heq ↦ by
      subst heq
      have hnd := hr_path.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 r'.end_mem_support
    have ha_ne_z : a.1 ≠ z := (hr_avoid_z a (by simp)).resolve_left ha_ne_c
    have ha_in_K₀ : (⟨a.1, ha_ne_z⟩ : {v : V | v ≠ z}) ∈ K₀.supp := by
      rcases Set.mem_insert_iff.mp hx_mem with ha_eq_z | ⟨⟨a', _⟩, ha'K, ha'eq⟩
      · exact (ha_ne_z ha_eq_z).elim
      · change a' = a.1 at ha'eq; subst ha'eq; exact ha'K
    have hb_mem : b.1 ∈ insert z (Subtype.val '' K₀.supp) :=
      if hb_eq_z : b.1 = z then Set.mem_insert_iff.mpr (.inl hb_eq_z)
      else
        let hadj_ind : (G.induce {v : V | v ≠ z}).Adj ⟨a.1, ha_ne_z⟩ ⟨b.1, hb_eq_z⟩ := hab
        Set.mem_insert_of_mem z ⟨⟨b.1, hb_eq_z⟩, (K₀.mem_supp_congr_adj hadj_ind).mp ha_in_K₀, rfl⟩
    intro w hw; rw [Walk.support_cons, List.mem_cons] at hw
    exact hw.elim (fun h ↦ h ▸ hx_mem) fun hw' ↦ ih hb_mem
      (fun w' hw'' ↦ hr_avoid_z w' (List.mem_cons_of_mem a hw''))
      (Walk.cons_isPath_iff hab r' |>.mp hr_path).1 w hw'

private lemma lift_walk_to_induce_punctured {V : Type*} {G : SimpleGraph V} {S : Set V}
    (z' : S) {a b : {v : V | v ≠ z'.1}} (q : (G.induce {v : V | v ≠ z'.1}).Walk a b)
    (hsupp : ∀ w ∈ q.support, w.1 ∈ S) (haS : a.1 ∈ S) (hbS : b.1 ∈ S) :
    ((G.induce S).induce {x : S | x ≠ z'}).Reachable
      ⟨⟨a.1, haS⟩, fun h ↦ a.2 (congrArg Subtype.val h)⟩
      ⟨⟨b.1, hbS⟩, fun h ↦ b.2 (congrArg Subtype.val h)⟩ := by
  induction q with
  | nil => exact Reachable.rfl
  | @cons x y c hxy q' ih =>
    have hyS : y.1 ∈ S := hsupp y (List.mem_cons_of_mem x q'.start_mem_support)
    have hstep : ((G.induce S).induce {x : S | x ≠ z'}).Adj
        ⟨⟨x.1, haS⟩, fun h ↦ x.2 (congrArg Subtype.val h)⟩
        ⟨⟨y.1, hyS⟩, fun h ↦ y.2 (congrArg Subtype.val h)⟩ := hxy
    exact hstep.reachable.trans (ih (fun w hw ↦ hsupp w (List.mem_cons_of_mem x hw)) hyS hbS)

private lemma subcomponent_inheritance {V C : Type*} {G : SimpleGraph V} {col : G.EdgeLabeling C}
    {z : V} {u_z w_z : {v : V | v ≠ z}}
    (hreach_z : (G.induce {v : V | v ≠ z}).Reachable u_z w_z)
    {hu_z : G.Adj z u_z.1} {hw_z : G.Adj z w_z.1}
    (hne_z : col.get z u_z.1 hu_z ≠ col.get z w_z.1 hw_z)
    (z' : (insert z (Subtype.val ''
      ((G.induce {v : V | v ≠ z}).connectedComponentMk u_z).supp) : Set V))
    (hz'_yeo : IsYeoVertex
      (G.induce (insert z (Subtype.val ''
        ((G.induce {v : V | v ≠ z}).connectedComponentMk u_z).supp)))
      (col.pullback (Embedding.induce _).toHom) z') :
    IsYeoVertex G col z'.1 := by
  classical
  let K₀ := (G.induce {v : V | v ≠ z}).connectedComponentMk u_z
  let S : Set V := insert z (Subtype.val '' K₀.supp)
  let G' := G.induce S
  have hz'_ne_z : z'.1 ≠ z := by
    intro hz_eq
    have hu_S : u_z.1 ∈ S := Set.mem_insert_of_mem z ⟨u_z, rfl, rfl⟩
    have hw_S : w_z.1 ∈ S :=
      Set.mem_insert_of_mem z ⟨w_z, ConnectedComponent.sound hreach_z.symm, rfl⟩
    obtain ⟨p₀⟩ := hreach_z
    let φ_ind : (G.induce {v : V | v ≠ z}) →g (G.induce {v : V | v ≠ z'.1}) :=
      ⟨fun x ↦ ⟨x.1, hz_eq.symm ▸ x.2⟩, fun h ↦ h⟩
    let p₀' := p₀.map φ_ind
    have hp₀'_S : ∀ w ∈ p₀'.support, w.1 ∈ S := by
      intro w hw
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact Set.mem_insert_of_mem z
        ⟨x, ConnectedComponent.sound (p₀.takeUntil x hx).reachable.symm, rfl⟩
    have hreach' := lift_walk_to_induce_punctured z' p₀' hp₀'_S hu_S hw_S
    have hu'_adj : G'.Adj z' ⟨(φ_ind u_z).1, hu_S⟩ := by
      change G.Adj z'.1 u_z.1; rw [hz_eq]; exact hu_z
    have hw'_adj : G'.Adj z' ⟨(φ_ind w_z).1, hw_S⟩ := by
      change G.Adj z'.1 w_z.1; rw [hz_eq]; exact hw_z
    have hcol_eq := (isYeoVertex_iff_reachable.mp hz'_yeo) _ _ hreach' hu'_adj hw'_adj
    have hcol_u : col ⟨s(z'.1, u_z.1), hu'_adj⟩ = col.get z u_z.1 hu_z :=
      congrArg col (Subtype.ext (by simp [hz_eq]))
    have hcol_w : col ⟨s(z'.1, w_z.1), hw'_adj⟩ = col.get z w_z.1 hw_z :=
      congrArg col (Subtype.ext (by simp [hz_eq]))
    exact hne_z (hcol_u.symm.trans (hcol_eq.trans hcol_w))
  have hz'_in_K₀ : (⟨z'.1, hz'_ne_z⟩ : {v : V | v ≠ z}) ∈ K₀.supp := by
    rcases Set.mem_insert_iff.mp z'.2 with h_eq | ⟨⟨v, _⟩, hvK, hveq⟩
    · exact (hz'_ne_z h_eq).elim
    · change v = z'.1 at hveq; subst hveq; exact hvK
  have hnbr_in_S : ∀ y : V, G.Adj z'.1 y → y ∈ S := fun y hadj ↦
    if hyz : y = z then Set.mem_insert_iff.mpr (.inl hyz)
    else
      let hadj_ind : (G.induce {v : V | v ≠ z}).Adj ⟨z'.1, hz'_ne_z⟩ ⟨y, hyz⟩ := hadj
      Set.mem_insert_of_mem z ⟨⟨y, hyz⟩, (K₀.mem_supp_congr_adj hadj_ind).mp hz'_in_K₀, rfl⟩
  rw [isYeoVertex_iff_reachable]
  intro a b ⟨q⟩ ha hb
  have haS : a.1 ∈ S := hnbr_in_S a.1 ha
  have hbS : b.1 ∈ S := hnbr_in_S b.1 hb
  let z_vert : {v : V | v ≠ z'.1} := ⟨z, hz'_ne_z.symm⟩
  have hreach_G' : (G'.induce {x : S | x ≠ z'}).Reachable
      ⟨⟨a.1, haS⟩, fun h ↦ a.2 (congrArg Subtype.val h)⟩
      ⟨⟨b.1, hbS⟩, fun h ↦ b.2 (congrArg Subtype.val h)⟩ := by
    by_cases hz_mem : z_vert ∈ q.support
    · let p₁ := (q.takeUntil z_vert hz_mem).toPath
      let p₂ := (q.reverse.takeUntil z_vert (by simpa using hz_mem)).toPath
      have havoid : ∀ w : {v : V | v ≠ z'.1}, w = z_vert ∨ w.1 ≠ z := fun w ↦
        if hwz : w.1 = z then .inl (Subtype.ext hwz) else .inr hwz
      have hp₁_S := walk_stays_in_insert_component p₁.1 haS (fun w _ ↦ havoid w) p₁.2
      have hp₂_S := walk_stays_in_insert_component p₂.1 hbS (fun w _ ↦ havoid w) p₂.2
      have hzS : z_vert.1 ∈ S := Set.mem_insert z _
      exact (lift_walk_to_induce_punctured z' p₁.1 hp₁_S haS hzS).trans
        (lift_walk_to_induce_punctured z' p₂.1 hp₂_S hbS hzS).symm
    · have hq_avoid : ∀ w ∈ q.toPath.1.support, w = b ∨ w.1 ≠ z := fun w hw ↦
        .inr fun hwz ↦ hz_mem ((show w = z_vert from Subtype.ext hwz) ▸
          Walk.support_toPath_subset_support q hw)
      exact lift_walk_to_induce_punctured z' q.toPath.1
        (walk_stays_in_insert_component q.toPath.1 haS hq_avoid q.toPath.2) haS hbS
  exact (isYeoVertex_iff_reachable.mp hz'_yeo) _ _ hreach_G' ha hb

/-- **Yeo's theorem** (`IsYeoVertex` form): every finite nonempty edge-colored simple graph
`(G, col)` containing no properly colored cycle has at least one vertex `z` such that no connected
component of `G - z` is joined to `z` by edges of more than one color. -/
theorem yeo_exists_isYeoVertex {V C : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (col : G.EdgeLabeling C)
    (hno : ¬ ∃ (u : V) (p : G.Walk u u), p.IsProperlyColoredCycle col) :
    ∃ z : V, IsYeoVertex G col z := by
  classical
  cases nonempty_fintype V
  suffices hmain : ∀ (n : ℕ) {W : Type _} [Fintype W] [Nonempty W],
      Fintype.card W = n → ∀ (G' : SimpleGraph W) (col' : G'.EdgeLabeling C),
        (¬ ∃ (u : W) (p : G'.Walk u u), p.IsProperlyColoredCycle col') →
        ∃ z : W, IsYeoVertex G' col' z from hmain (Fintype.card V) rfl G col hno
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ hcard G' col' hno'
    by_contra hno_yeo; push Not at hno_yeo
    have hfail : ∀ z : W, ∃ (u w : {v : W | v ≠ z}),
        (G'.induce {v : W | v ≠ z}).Reachable u w ∧
        ∃ (hu : G'.Adj z u.1) (hw : G'.Adj z w.1),
          col'.get z u.1 hu ≠ col'.get z w.1 hw := fun z ↦ by
      have hz := hno_yeo z; rw [isYeoVertex_iff_reachable] at hz; push Not at hz
      obtain ⟨u, w, hreach, hu, hw, hne⟩ := hz; exact ⟨u, w, hreach, hu, hw, hne⟩
    choose u_z w_z hreach_z hu_z hw_z hne_z using hfail
    have hconn : ∀ z : W, (G'.induce {v : W | v ≠ z}).Preconnected := by
      intro z
      let K₀ := (G'.induce {v : W | v ≠ z}).connectedComponentMk (u_z z)
      let S : Set W := insert z (Subtype.val '' K₀.supp)
      by_cases hS_univ : S = Set.univ
      · intro a b
        have hmemK : ∀ x : {v : W | v ≠ z}, x ∈ K₀.supp := fun x ↦ by
          have hxS : x.1 ∈ S := hS_univ ▸ Set.mem_univ x.1
          rcases Set.mem_insert_iff.mp hxS with hx_eq | ⟨⟨x', hx'⟩, hx'K, hx'eq⟩
          · exact (x.2 hx_eq).elim
          · change x' = x.1 at hx'eq
            have hsub : (⟨x', hx'⟩ : {v : W | v ≠ z}) = x := Subtype.ext hx'eq
            rwa [← hsub]
        exact ConnectedComponent.exact ((hmemK a).trans (hmemK b).symm)
      · have hS_lt : Fintype.card S < n := by
          rw [← hcard, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
            Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hS_univ) (Set.toFinite _)
        have hS_ne : Nonempty S := ⟨⟨z, Set.mem_insert z _⟩⟩
        let colS := col'.pullback (Embedding.induce S).toHom
        have hnoS : ¬ ∃ (u : S) (p : (G'.induce S).Walk u u), p.IsProperlyColoredCycle colS := by
          rintro ⟨u, p, hp⟩
          exact hno' ⟨u.1, p.map (Embedding.induce S).toHom,
            hp.map_of_injective Subtype.val_injective⟩
        obtain ⟨z', hz'⟩ := ih (Fintype.card S) hS_lt rfl (G'.induce S) colS hnoS
        exact (hno_yeo z'.1 (subcomponent_inheritance (hreach_z z) (hne_z z) z' hz')).elim
    let port : W → C → Bool := fun z c ↦ decide (c = col'.get z (u_z z).1 (hu_z z))
    have htwo : ∀ z : W,
        (∃ u : W, ∃ hu : G'.Adj z u, port z (col'.get z u hu) = true) ∧
        (∃ w : W, ∃ hw : G'.Adj z w, port z (col'.get z w hw) = false) := fun z ↦
      ⟨⟨(u_z z).1, hu_z z, by simp [port]⟩, ⟨(w_z z).1, hw_z z, by simp [port, (hne_z z).symm]⟩⟩
    let H := gadgetGraph G' col' port
    let M₀ := gadgetBaseMatching G' col' port
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have hW_gad_ne : Nonempty (GadgetVert W G') := ⟨.inl (w₀, false)⟩
    have hM₀_pm : M₀.IsPerfectMatching := gadgetBaseMatching_isPerfectMatching G' col' port
    by_cases huniq : ∀ M' : H.Subgraph, M'.IsPerfectMatching → M' = M₀
    · obtain ⟨x, y, hxM₀, hbr⟩ := kotzig_exists_bridge_of_unique_isPerfectMatching hM₀_pm huniq
      exact not_isBridge_gadget_of_twoConnected_twoColors hconn htwo hxM₀ hbr
    · push Not at huniq; obtain ⟨M₁, hM₁_pm, hM₁_ne⟩ := huniq
      exact hno' (exists_properlyColoredCycle_of_ne_gadgetBaseMatching hM₁_pm hM₁_ne)

/-- **Yeo's theorem**: in any finite nonempty edge-colored simple graph `(G, col)` with no
properly colored cycle, there exists a vertex `z` such that no connected component of `G - z` is
joined to `z` with edges of more than one color. -/
theorem yeo_theorem {V C : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (col : G.EdgeLabeling C)
    (hno : ¬ ∃ (u : V) (p : G.Walk u u), p.IsProperlyColoredCycle col) :
    ∃ z : V,
      ∀ (K : (G.induce {v : V | v ≠ z}).ConnectedComponent)
        (u w : {v : V | v ≠ z}),
        (G.induce {v : V | v ≠ z}).connectedComponentMk u = K →
        (G.induce {v : V | v ≠ z}).connectedComponentMk w = K →
        ∀ (hu : G.Adj z u.1) (hw : G.Adj z w.1),
          col.get z u.1 hu = col.get z w.1 hw :=
  yeo_exists_isYeoVertex G col hno

/-- Concrete non-vacuity witness on `K₄` (`⊤ : SimpleGraph (Fin 4)`) edge-colored with all `3`
colors of `Fin 3`: the coloring is surjective onto `Fin 3`, has no properly colored cycle, and
admits `1 : Fin 4` as its unique Yeo vertex. -/
theorem yeo_witness_fin4_fin3 :
    ∃ (col : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling (Fin 3)),
      Function.Surjective col ∧
      (¬ ∃ (u : Fin 4) (p : (⊤ : SimpleGraph (Fin 4)).Walk u u), p.IsProperlyColoredCycle col) ∧
      IsYeoVertex (⊤ : SimpleGraph (Fin 4)) col 1 ∧
      ∀ z : Fin 4, IsYeoVertex (⊤ : SimpleGraph (Fin 4)) col z → z = 1 := by
  let f : Fin 4 → Fin 4 → Fin 3 := fun u v ↦
    if u = 1 ∨ v = 1 then 0 else if u = 2 ∨ v = 2 then 1 else 2
  let col : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling (Fin 3) :=
    EdgeLabeling.mk (fun u v _ ↦ f u v) (by intro u v _; fin_cases u <;> fin_cases v <;> decide)
  refine ⟨col, ?_, ?_, ?_, ?_⟩
  · intro c; fin_cases c
    · exact ⟨⟨s(0, 1), by decide⟩, by
        change col.get 0 1 (by decide) = 0; simp [col, f, EdgeLabeling.get_mk]⟩
    · exact ⟨⟨s(0, 2), by decide⟩, by
        change col.get 0 2 (by decide) = 1; simp [col, f, EdgeLabeling.get_mk]⟩
    · exact ⟨⟨s(0, 3), by decide⟩, by
        change col.get 0 3 (by decide) = 2; simp [col, f, EdgeLabeling.get_mk]⟩
  · rintro ⟨u, p, hp⟩
    have h1_not_mem : (1 : Fin 4) ∉ p.support := by
      intro h1
      let q := p.rotate 1 h1
      have hq : q.IsProperlyColoredCycle col := hp.rotate h1
      have hc1 : col.get q.penultimate 1 (q.adj_penultimate hq.isCycle.not_nil) = 0 := by
        simp [col, f, EdgeLabeling.get_mk]
      have hc2 : col.get 1 q.snd (q.adj_snd hq.isCycle.not_nil) = 0 := by
        simp [col, f, EdgeLabeling.get_mk]
      exact hq.get_penultimate_ne_snd (hc1.trans hc2.symm)
    have hlen3 : 3 ≤ p.length := hp.isCycle.three_le_length
    have h2_mem : (2 : Fin 4) ∈ p.support := by
      by_contra h2_not
      have hsub2 : p.support.tail ⊆ [0, 3] := by
        intro v hv; have hv_supp := List.mem_of_mem_tail hv; fin_cases v <;> simp_all
      have hle2 := hp.isCycle.support_nodup.length_le_of_subset hsub2
      simp only [List.length_tail, Walk.length_support, Nat.add_sub_cancel,
        List.length_cons, List.length_nil] at hle2
      omega
    let q := p.rotate 2 h2_mem
    have hq : q.IsProperlyColoredCycle col := hp.rotate h2_mem
    have hq_not_1 : ∀ v ∈ q.support, v ≠ (1 : Fin 4) := by
      intro v hv rfl
      dsimp only [q] at hv
      rw [Walk.rotate, Walk.support_append] at hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · exact h1_not_mem (Walk.support_dropUntil_subset_support p h2_mem hv1)
      · exact h1_not_mem (Walk.support_takeUntil_subset_support p h2_mem (List.mem_of_mem_tail hv2))
    have hpen_ne1 : q.penultimate ≠ 1 :=
      hq_not_1 q.penultimate (Walk.getVert_mem_support q (q.length - 1))
    have hsnd_ne1 : q.snd ≠ 1 := hq_not_1 q.snd (Walk.getVert_mem_support q 1)
    have hc1 : col.get q.penultimate 2 (q.adj_penultimate hq.isCycle.not_nil) = 1 := by
      simp [col, f, EdgeLabeling.get_mk, hpen_ne1]
    have hc2 : col.get 2 q.snd (q.adj_snd hq.isCycle.not_nil) = 1 := by
      simp [col, f, EdgeLabeling.get_mk, hsnd_ne1]
    exact hq.get_penultimate_ne_snd (hc1.trans hc2.symm)
  · rw [isYeoVertex_iff]
    intro _ u w _ _ hu hw
    have hc1 : col.get 1 u.1 hu = 0 := by simp [col, f, EdgeLabeling.get_mk]
    have hc2 : col.get 1 w.1 hw = 0 := by simp [col, f, EdgeLabeling.get_mk]
    exact hc1.trans hc2.symm
  · intro z hz; rw [isYeoVertex_iff_reachable] at hz; fin_cases z
    · have heq := hz ⟨1, by decide⟩ ⟨2, by decide⟩ (Adj.reachable (by decide))
        (by decide) (by decide)
      simp [col, f, EdgeLabeling.get_mk] at heq
    · rfl
    · have heq := hz ⟨1, by decide⟩ ⟨0, by decide⟩ (Adj.reachable (by decide))
        (by decide) (by decide)
      simp [col, f, EdgeLabeling.get_mk] at heq
    · have heq := hz ⟨1, by decide⟩ ⟨0, by decide⟩ (Adj.reachable (by decide))
        (by decide) (by decide)
      simp [col, f, EdgeLabeling.get_mk] at heq

end YeoMain

end Papers.arxiv_2207_01699
