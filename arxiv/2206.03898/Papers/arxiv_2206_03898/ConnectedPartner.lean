module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03898.Defs

import Papers.arxiv_2206_03898.TreeDeterminers

/-!
# Connected Partners for Asymmetric Ramsey Equivalence

Formalization of Section 4.3 (`thm:non-equivalentpairs` (c), `\label{thm:connectedG}`) of
Boyadzhiyska, Clemens, Gupta, and Rollin, *Ramsey equivalence for asymmetric pairs of graphs*
(`arXiv:2206.03898`, DOI `10.1137/23m1558239`, CC BY 4.0), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.03898».thm_connectedG`: `thm:non-equivalentpairs` (c)
  (`\label{thm:connectedG}`): if `T` is a finite tree, `t ≥ 3`, and `G` is a finite connected
  graph not isomorphic to `T`, then `(T, K_t) ≁ (G, K_t)`.

## Source correspondence

- `paper.tex:255`, `826-852` (`\label{thm:connectedG}`): `thm_connectedG`.

-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph

/-! ### 1. Auxiliary Lemmas -/

section Helpers

private lemma fin2_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> simp_all

private lemma labelGraph_adj_iff_get {V K : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling K}
    {k : K} {x y : V} : (C.labelGraph k).Adj x y ↔ ∃ H : G.Adj x y, C.get x y H = k :=
  EdgeLabeling.labelGraph_adj x y

private lemma exists_adj_of_connected_nontrivial {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hnt : Nontrivial V) : ∃ a b : V, G.Adj a b := by
  obtain ⟨a, b, hab⟩ := hnt
  obtain ⟨w⟩ := hG a b
  cases w with
  | nil => exact absurd rfl hab
  | cons hadj _ => exact ⟨_, _, hadj⟩

private lemma walk_map_isCycle_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    (c.map f).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_map]
    exact hc.edges_nodup.map (Sym2.map.injective hf)
  · intro hnil
    have hlen := congrArg Walk.length hnil
    rw [Walk.length_map, Walk.length_nil] at hlen
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons _ _ => simp at hlen
  · rw [Walk.support_map, ← List.map_tail]
    exact hc.support_nodup.map hf

end Helpers

/-! ### 2. Section 4.3: Connected Partners (`thm:connectedG`) -/

section ConnectedPartner

/-- Any two connected simple graphs on 2 vertices are isomorphic. -/
private lemma iso_of_connected_card_two {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V}
    (hT : T.Connected) (hG : G.Connected) (hW : Nat.card W = 2) (hV : Nat.card V = 2) :
    Nonempty (G ≃g T) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have : Fintype V := Fintype.ofFinite V
  have hFW : Fintype.card W = 2 := by rw [← Nat.card_eq_fintype_card, hW]
  have hFV : Fintype.card V = 2 := by rw [← Nat.card_eq_fintype_card, hV]
  have hT_top : T = ⊤ := by
    ext x y
    simp only [top_adj]
    refine ⟨fun h ↦ h.ne, fun hxy ↦ ?_⟩
    obtain ⟨a, b, hab⟩ := exists_adj_of_connected_nontrivial hT
      (Fintype.one_lt_card_iff_nontrivial.mp (by omega))
    have hpair : ∀ z : W, z = a ∨ z = b := by
      intro z
      by_contra! hne
      have h3 : ({a, b, z} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne.2.symm]
        · simp [hab.ne, hne.1.symm]
      have hle : ({a, b, z} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
      omega
    rcases hpair x with rfl | rfl <;> rcases hpair y with rfl | rfl
    exacts [absurd rfl hxy, hab, hab.symm, absurd rfl hxy]
  have hG_top : G = ⊤ := by
    ext x y
    simp only [top_adj]
    refine ⟨fun h ↦ h.ne, fun hxy ↦ ?_⟩
    obtain ⟨a, b, hab⟩ := exists_adj_of_connected_nontrivial hG
      (Fintype.one_lt_card_iff_nontrivial.mp (by omega))
    have hpair : ∀ z : V, z = a ∨ z = b := by
      intro z
      by_contra! hne
      have h3 : ({a, b, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne.2.symm]
        · simp [hab.ne, hne.1.symm]
      have hle : ({a, b, z} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    rcases hpair x with rfl | rfl <;> rcases hpair y with rfl | rfl
    exacts [absurd rfl hxy, hab, hab.symm, absurd rfl hxy]
  let e : V ≃ W := (Fintype.equivFinOfCardEq hFV).trans (Fintype.equivFinOfCardEq hFW).symm
  exact ⟨⟨e, fun {a b} ↦ by simp [hT_top, hG_top]⟩⟩

/-- A `K_2` paired with `K_t` (`t ≥ 3`) is not Ramsey equivalent to `(G, K_t)` for any connected
graph `G` on at least 3 vertices. -/
private lemma not_areRamseyEquiv_of_card_two_and_three_le {t : ℕ} (ht : 3 ≤ t)
    {W V : Type*} [Finite W] [Finite V] {T : SimpleGraph W} {G : SimpleGraph V}
    (_hT : T.Connected) (hG : G.Connected) (hW : Nat.card W = 2) (hV : 3 ≤ Nat.card V) :
    ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) G (⊤ : SimpleGraph (Fin t)) := by
  classical
  intro hEq
  let F : SimpleGraph (Fin t) := ⊤
  have hF_TK : F.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) := by
    rw [isEdgeRamsey₂_iff]
    intro C
    by_cases hred : ∃ i j : Fin t, ∃ hij : F.Adj i j, C.get i j hij = 0
    · left
      obtain ⟨i, j, hij, h0⟩ := hred
      have : Fintype W := Fintype.ofFinite W
      have hFW : Fintype.card W = 2 := by rw [← Nat.card_eq_fintype_card, hW]
      let eW : W ≃ Fin 2 := Fintype.equivFinOfCardEq hFW
      let f : W → Fin t := fun w ↦ if eW w = 0 then i else j
      have hf_inj : Function.Injective f := by
        intro w₁ w₂ hw
        apply eW.injective
        have hne : i ≠ j := hij
        dsimp only [f] at hw
        by_cases h1 : eW w₁ = 0 <;> by_cases h2 : eW w₂ = 0
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceIte] at hw; exact absurd hw hne
        · simp only [h1, h2, ↓reduceIte] at hw; exact absurd hw.symm hne
        · exact (fin2_ne_zero h1).trans (fin2_ne_zero h2).symm
      refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hf_inj⟩⟩
      have hne_e : eW a ≠ eW b := eW.injective.ne hab.ne
      dsimp only [f]
      by_cases ha : eW a = 0
      · have hb : eW b ≠ 0 := fun h ↦ hne_e (ha.trans h.symm)
        simp only [ha, hb, ↓reduceIte]
        exact labelGraph_adj_iff_get.mpr ⟨hij, h0⟩
      · have hb : eW b = 0 := by
          by_contra hb0
          exact hne_e ((fin2_ne_zero ha).trans (fin2_ne_zero hb0).symm)
        simp only [ha, hb, ↓reduceIte]
        exact (labelGraph_adj_iff_get.mpr ⟨hij, h0⟩).symm
    · right
      push Not at hred
      refine ⟨⟨⟨id, fun {i j} hij ↦ ?_⟩, Function.injective_id⟩⟩
      exact labelGraph_adj_iff_get.mpr ⟨hij, fin2_ne_zero (hred i j hij)⟩
  let C : F.EdgeLabeling (Fin 2) := EdgeLabeling.mk
    (fun i j _ ↦ if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then 0 else 1)
    (fun _ _ _ ↦ if_congr (by tauto) rfl rfl)
  have hC_noG : ¬ G ⊑ C.labelGraph 0 := by
    rintro ⟨f⟩
    have hV_nt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hf_small : ∀ x : V, (f x).1 < 2 := by
      intro x
      obtain ⟨y, hy⟩ := exists_ne x
      obtain ⟨w⟩ := hG x y
      cases w with
      | nil => exact absurd rfl hy
      | cons hadj _ =>
        rename_i z _
        obtain ⟨_, hget⟩ := labelGraph_adj_iff_get.mp (f.toHom.map_adj hadj)
        have hval : (if ((f x).1 = 0 ∧ (f z).1 = 1) ∨ ((f x).1 = 1 ∧ (f z).1 = 0)
            then (0 : Fin 2) else 1) = 0 := hget
        rw [ite_eq_left_iff] at hval
        by_contra! hge
        exact one_ne_zero (hval (by omega))
    have : Fintype V := Fintype.ofFinite V
    have hfinj : Function.Injective (f : V → Fin t) := f.injective
    have hle := Fintype.card_le_of_injective (fun x : V ↦ (⟨(f x).1, hf_small x⟩ : Fin 2))
      (fun x y hxy ↦ hfinj (Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) hxy)))
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    omega
  have hC_noK : ¬ (⊤ : SimpleGraph (Fin t)) ⊑ C.labelGraph 1 := by
    rintro ⟨g⟩
    have hbij : Function.Bijective g := Finite.injective_iff_bijective.mp g.injective
    obtain ⟨i, hi⟩ := hbij.2 ⟨0, by omega⟩
    obtain ⟨j, hj⟩ := hbij.2 ⟨1, by omega⟩
    have hij : i ≠ j := fun h ↦ by
      have h01 : (⟨0, by omega⟩ : Fin t) = ⟨1, by omega⟩ := hi.symm.trans (h ▸ hj)
      exact Nat.zero_ne_one (congrArg Fin.val h01)
    obtain ⟨_, hget⟩ := labelGraph_adj_iff_get.mp (g.toHom.map_adj hij)
    have hval : (if ((g i).1 = 0 ∧ (g j).1 = 1) ∨ ((g i).1 = 1 ∧ (g j).1 = 0)
        then (0 : Fin 2) else 1) = 1 := hget
    rw [hi, hj] at hval
    simp at hval
  exact (isEdgeRamsey₂_iff.mp ((hEq.isEdgeRamsey₂_iff F).mp hF_TK) C).elim hC_noG hC_noK

/-- If `G` is connected, `T` is a finite tree, `G ⊑ T`, and `G ≄g T`, then `G` is a tree and
`¬ T ⊑ G`. -/
private lemma isTree_and_not_isContained_of_isContained_isTree {W V : Type*}
    [Finite W] [Finite V] {T : SimpleGraph W} {G : SimpleGraph V}
    (hT : T.IsTree) (hG : G.Connected) (hne : IsEmpty (G ≃g T)) (hGT : G ⊑ T) :
    G.IsTree ∧ ¬ T ⊑ G := by
  classical
  obtain ⟨f⟩ := hGT
  have hG_acyc : G.IsAcyclic := fun v c hc ↦
    hT.isAcyclic (c.map f.toHom) (walk_map_isCycle_of_injective f.toHom f.injective hc)
  have hG_tree : G.IsTree := ⟨hG, hG_acyc⟩
  refine ⟨hG_tree, fun ⟨g⟩ ↦ ?_⟩
  have : Fintype W := Fintype.ofFinite W
  have : Fintype V := Fintype.ofFinite V
  have hcard_le1 : Fintype.card V ≤ Fintype.card W := Fintype.card_le_of_injective f f.injective
  have hcard_le2 : Fintype.card W ≤ Fintype.card V := Fintype.card_le_of_injective g g.injective
  have hcard_eq : Fintype.card V = Fintype.card W := le_antisymm hcard_le1 hcard_le2
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard_eq⟩
  let eqv : V ≃ W := Equiv.ofBijective f hf_bij
  have hE_eq : G.edgeFinset.card = T.edgeFinset.card := by
    have h1 := hG_tree.card_edgeFinset
    have h2 := hT.card_edgeFinset
    omega
  have hmap_sub : G.edgeFinset.image (Sym2.map f) ⊆ T.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.inductionOn with | hf x y =>
    exact T.mem_edgeFinset.mpr (f.toHom.map_adj (G.mem_edgeFinset.mp he'))
  have hmap_eq : G.edgeFinset.image (Sym2.map f) = T.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le hmap_sub
    have hfinj : Function.Injective (f : V → W) := f.injective
    rw [Finset.card_image_of_injective G.edgeFinset (Sym2.map.injective hfinj), hE_eq]
  refine hne.false ⟨eqv, fun {a b} ↦ ?_⟩
  refine ⟨fun hTadj ↦ ?_, fun hGadj ↦ f.toHom.map_adj hGadj⟩
  have hmem : s(f a, f b) ∈ G.edgeFinset.image (Sym2.map f) :=
    hmap_eq.symm ▸ T.mem_edgeFinset.mpr hTadj
  obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hmem
  induction e' using Sym2.inductionOn with | hf x y =>
  have hGxy : G.Adj x y := G.mem_edgeFinset.mp he'
  rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [← f.injective hx, ← f.injective hy]; exact hGxy
  · rw [← f.injective hx, ← f.injective hy]; exact hGxy.symm

/-- If a coloring on `F' ≤ F` colors all `Sum.inl ↔ Sum.inr` edges blue (`1`), then any
connected graph embedded in the red subgraph `C.labelGraph 0` lands either entirely in `Sum.inl`
or entirely in `.inr (e, _)` for a single `e`. -/
private lemma conn_split {W Idx B A : Type*} {H : SimpleGraph A} (hH : H.Connected)
    {F F' : SimpleGraph (W ⊕ (Idx × B))} (hF' : F' ≤ F)
    (hF_inr : ∀ {e₁ e₂ : Idx} {x₁ x₂ : B},
      F.Adj (.inr (e₁, x₁)) (.inr (e₂, x₂)) → e₁ = e₂)
    (C : F'.EdgeLabeling (Fin 2))
    (hcross : ∀ (w : W) (e : Idx) (x : B) (h : F'.Adj (.inl w) (.inr (e, x))),
      C.get (.inl w) (.inr (e, x)) h = 1)
    (f : H.Copy (C.labelGraph 0)) :
    (∀ a : A, ∃ w : W, f a = .inl w) ∨
      ∃ e : Idx, ∀ a : A, ∃ x : B, f a = .inr (e, x) := by
  let tag : W ⊕ (Idx × B) → Option Idx := fun z ↦ match z with
    | .inl _ => none
    | .inr (e, _) => some e
  have htag_adj : ∀ {z₁ z₂ : W ⊕ (Idx × B)},
      (C.labelGraph 0).Adj z₁ z₂ → tag z₁ = tag z₂ := by
    intro z₁ z₂ hadj
    obtain ⟨hF'adj, hget⟩ := labelGraph_adj_iff_get.mp hadj
    rcases z₁ with w₁ | ⟨e₁, x₁⟩ <;> rcases z₂ with w₂ | ⟨e₂, x₂⟩
    · rfl
    · exact absurd (hget.symm.trans (hcross w₁ e₂ x₂ hF'adj)) zero_ne_one
    · rw [EdgeLabeling.get_comm] at hget
      exact absurd (hget.symm.trans (hcross w₂ e₁ x₁ hF'adj.symm)) zero_ne_one
    · have heq : e₁ = e₂ := hF_inr (hF' hF'adj)
      simp [tag, heq]
  have htag_walk : ∀ {a b : A}, H.Walk a b → tag (f a) = tag (f b) := fun p ↦ by
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (htag_adj (f.toHom.map_adj hadj)).trans ih
  let a₀ : A := hH.nonempty.some
  have hconst : ∀ a : A, tag (f a) = tag (f a₀) := fun a ↦ htag_walk (hH a a₀).some
  cases h0 : tag (f a₀) with
  | none =>
    left; intro a
    have ha := (hconst a).trans h0
    rcases hfa : f a with w | ⟨e, x⟩
    · exact ⟨w, rfl⟩
    · simp [tag, hfa] at ha
  | some e =>
    right; refine ⟨e, fun a ↦ ?_⟩
    have ha := (hconst a).trans h0
    rcases hfa : f a with w | ⟨e', x⟩
    · simp [tag, hfa] at ha
    · simp only [tag, hfa, Option.some.injEq] at ha
      subst ha; exact ⟨x, rfl⟩

/-- Core construction for Section 4.3 (`paper.tex:835-852`): when `T` is a tree on at least 3
vertices, `G` is connected, and `¬ G ⊑ T`, we have `(T, K_t) ≁ (G, K_t)`. -/
private lemma not_areRamseyEquiv_of_not_isContained {t : ℕ} (ht : 3 ≤ t)
    {W V : Type*} [Finite W] {T : SimpleGraph W} {G : SimpleGraph V}
    (hT : T.IsTree) (hW : 3 ≤ Nat.card W) (hG_conn : G.Connected) (hnot : ¬ G ⊑ T) :
    ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) G (⊤ : SimpleGraph (Fin t)) := by
  classical
  intro hEq
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨VD, _, D, u, v, hWB, ⟨isoN⟩⟩ := exists_wellBehaved_tree_determiner ht hT hW
  rw [isWellBehavedDeterminer_def, isDeterminer_def] at hWB
  obtain ⟨⟨huv, _, hDet⟩, C_wb, hCwb_noT, hCwb_noK, hCwb_inc⟩ := hWB
  have huv_ne : u ≠ v := huv.ne
  -- Orient each edge `e ∈ T.edgeFinset` as `(ep₁ e, ep₂ e)`.
  have hep_ex : ∀ e : T.edgeFinset, ∃ a b : W, T.Adj a b ∧ s(a, b) = e.1 := fun e ↦ by
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with | hf a b =>
    exact ⟨a, b, T.mem_edgeFinset.mp he, rfl⟩
  let ep₁ : T.edgeFinset → W := fun e ↦ (hep_ex e).choose
  let ep₂ : T.edgeFinset → W := fun e ↦ (hep_ex e).choose_spec.choose
  have hep_adj : ∀ e : T.edgeFinset, T.Adj (ep₁ e) (ep₂ e) :=
    fun e ↦ (hep_ex e).choose_spec.choose_spec.1
  have hep_mk : ∀ e : T.edgeFinset, s(ep₁ e, ep₂ e) = e.1 :=
    fun e ↦ (hep_ex e).choose_spec.choose_spec.2
  have hep_ne : ∀ e : T.edgeFinset, ep₁ e ≠ ep₂ e := fun e ↦ (hep_adj e).ne
  -- Build `F` by attaching a copy `D_e` of `D` to each edge `e` of `T`.
  let DInt := {x : VD // x ≠ u ∧ x ≠ v}
  let FV := W ⊕ (T.edgeFinset × DInt)
  let F : SimpleGraph FV :=
    { Adj := fun a b ↦ match a, b with
        | .inl w₁, .inl w₂ => T.Adj w₁ w₂
        | .inl w, .inr (e, x) => (w = ep₁ e ∧ D.Adj u x.1) ∨ (w = ep₂ e ∧ D.Adj v x.1)
        | .inr (e, x), .inl w => (w = ep₁ e ∧ D.Adj x.1 u) ∨ (w = ep₂ e ∧ D.Adj x.1 v)
        | .inr (e₁, x₁), .inr (e₂, x₂) => e₁ = e₂ ∧ D.Adj x₁.1 x₂.1
      symm := ⟨fun {a b} h ↦ by
        rcases a with w₁ | ⟨e₁, x₁⟩ <;> rcases b with w₂ | ⟨e₂, x₂⟩
        · exact h.symm
        · exact h.imp (fun ⟨hw, ha⟩ ↦ ⟨hw, ha.symm⟩) (fun ⟨hw, ha⟩ ↦ ⟨hw, ha.symm⟩)
        · exact h.imp (fun ⟨hw, ha⟩ ↦ ⟨hw, ha.symm⟩) (fun ⟨hw, ha⟩ ↦ ⟨hw, ha.symm⟩)
        · exact ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun a h ↦ by
        rcases a with w | ⟨e, x⟩
        · exact T.loopless.irrefl w h
        · exact D.loopless.irrefl x.1 h.2⟩ }
  -- Canonical embedding `embD e : D ↪g F` for each edge `e` of `T`.
  let ι : T.edgeFinset → VD → FV := fun e x ↦
    if hxu : x = u then .inl (ep₁ e)
    else if hxv : x = v then .inl (ep₂ e)
    else .inr (e, ⟨x, hxu, hxv⟩)
  have hι_inj : ∀ e : T.edgeFinset, Function.Injective (ι e) := by
    intro e x y hxy
    dsimp only [ι] at hxy
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · exact hxu.trans hyu.symm
    · by_cases hyv : y = v
      · rw [dite_eq_left hxu, dite_eq_right hyu, dite_eq_left hyv] at hxy
        exact absurd (Sum.inl.inj hxy) (hep_ne e)
      · rw [dite_eq_left hxu, dite_eq_right hyu, dite_eq_right hyv] at hxy
        cases hxy
    · by_cases hxv : x = v
      · rw [dite_eq_right hxu, dite_eq_left hxv, dite_eq_left hyu] at hxy
        exact absurd (Sum.inl.inj hxy).symm (hep_ne e)
      · rw [dite_eq_right hxu, dite_eq_right hxv, dite_eq_left hyu] at hxy
        cases hxy
    · by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact hxv.trans hyv.symm
      · rw [dite_eq_right hxu, dite_eq_left hxv, dite_eq_right hyu, dite_eq_right hyv] at hxy
        cases hxy
      · rw [dite_eq_right hxu, dite_eq_right hxv, dite_eq_right hyu, dite_eq_left hyv] at hxy
        cases hxy
      · rw [dite_eq_right hxu, dite_eq_right hxv, dite_eq_right hyu, dite_eq_right hyv] at hxy
        exact congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj hxy)).2
  let embD : T.edgeFinset → D ↪g F := fun e ↦
    ⟨⟨ι e, hι_inj e⟩, fun {x y} ↦ by
      dsimp only [Function.Embedding.coeFn_mk, ι]
      by_cases hxu : x = u
      · by_cases hyu : y = u
        · rw [dite_eq_left hxu, dite_eq_left hyu, hxu, hyu]
          exact ⟨fun h ↦ absurd h (T.loopless.irrefl _),
            fun h ↦ absurd h (D.loopless.irrefl _)⟩
        · by_cases hyv : y = v
          · rw [dite_eq_left hxu, dite_eq_right hyu, dite_eq_left hyv, hxu, hyv]
            exact ⟨fun _ ↦ huv, fun _ ↦ hep_adj e⟩
          · rw [dite_eq_left hxu, dite_eq_right hyu, dite_eq_right hyv, hxu]
            dsimp only [F]
            simp [hep_ne e]
      · by_cases hxv : x = v
        · by_cases hyu : y = u
          · rw [dite_eq_right hxu, dite_eq_left hxv, dite_eq_left hyu, hxv, hyu]
            exact ⟨fun _ ↦ huv.symm, fun _ ↦ (hep_adj e).symm⟩
          · by_cases hyv : y = v
            · rw [dite_eq_right hxu, dite_eq_left hxv, dite_eq_right hyu, dite_eq_left hyv,
                hxv, hyv]
              exact ⟨fun h ↦ absurd h (T.loopless.irrefl _),
                fun h ↦ absurd h (D.loopless.irrefl _)⟩
            · rw [dite_eq_right hxu, dite_eq_left hxv, dite_eq_right hyu, dite_eq_right hyv, hxv]
              dsimp only [F]
              simp [(hep_ne e).symm]
        · by_cases hyu : y = u
          · rw [dite_eq_right hxu, dite_eq_right hxv, dite_eq_left hyu, hyu]
            dsimp only [F]
            simp [hep_ne e]
          · by_cases hyv : y = v
            · rw [dite_eq_right hxu, dite_eq_right hxv, dite_eq_right hyu, dite_eq_left hyv, hyv]
              dsimp only [F]
              simp [(hep_ne e).symm]
            · rw [dite_eq_right hxu, dite_eq_right hxv, dite_eq_right hyu, dite_eq_right hyv]
              dsimp only [F]
              simp⟩
  -- Gluing an edge-indexed family of `D`-colorings into an `F`-coloring.
  let glueColoring : (T.edgeFinset → D.EdgeLabeling (Fin 2)) → F.EdgeLabeling (Fin 2) :=
    fun φ ↦ EdgeLabeling.mk
      (fun a b hab ↦ match a, b, hab with
        | .inl w₁, .inl w₂, h =>
            (φ ⟨s(w₁, w₂), T.mem_edgeFinset.mpr h⟩).get u v huv
        | .inl w, .inr (e, x), h =>
            if hw : w = ep₁ e then
              (φ e).get u x.1 (h.elim (fun h1 ↦ h1.2)
                fun h2 ↦ absurd (hw.symm.trans h2.1) (hep_ne e))
            else
              (φ e).get v x.1 (h.elim (fun h1 ↦ absurd h1.1 hw) fun h2 ↦ h2.2)
        | .inr (e, x), .inl w, h =>
            if hw : w = ep₁ e then
              (φ e).get u x.1 (h.elim (fun h1 ↦ h1.2.symm)
                fun h2 ↦ absurd (hw.symm.trans h2.1) (hep_ne e))
            else
              (φ e).get v x.1 (h.elim (fun h1 ↦ absurd h1.1 hw) fun h2 ↦ h2.2.symm)
        | .inr (e₁, x₁), .inr (e₂, x₂), h =>
            (φ e₁).get x₁.1 x₂.1 h.2)
      (fun a b hab ↦ by
        rcases a with w₁ | ⟨e₁, x₁⟩ <;> rcases b with w₂ | ⟨e₂, x₂⟩
        · dsimp only
          have heq : (⟨s(w₁, w₂), T.mem_edgeFinset.mpr hab⟩ : T.edgeFinset) =
              ⟨s(w₂, w₁), T.mem_edgeFinset.mpr hab.symm⟩ := Subtype.ext Sym2.eq_swap
          rw [heq]
        · dsimp only
        · dsimp only
        · dsimp only
          rcases hab with ⟨rfl, hadj⟩
          exact ((φ e₁).get_comm x₂.1 x₁.1 hadj).symm)
  have hglue_pullback : ∀ (φ : T.edgeFinset → D.EdgeLabeling (Fin 2)) (e : T.edgeFinset)
      {x y : VD} (hxy : D.Adj x y),
      (glueColoring φ).get (ι e x) (ι e y) ((embD e).map_rel_iff.mpr hxy) =
        (φ e).get x y hxy := by
    intro φ e x y hxy
    have hF_get_eq : ∀ (C : F.EdgeLabeling (Fin 2)) {a a' b b' : FV}
        (ha : a = a') (hb : b = b') (h1 : F.Adj a b) (h2 : F.Adj a' b'),
        C.get a b h1 = C.get a' b' h2 := by
      rintro C a _ b _ rfl rfl _ _; rfl
    have hιu : ι e u = .inl (ep₁ e) := dite_eq_left rfl
    have hιv : ι e v = .inl (ep₂ e) := (dite_eq_right huv_ne.symm).trans (dite_eq_left rfl)
    have hιx : ∀ {z} (hzu : z ≠ u) (hzv : z ≠ v),
        ι e z = .inr (e, ⟨z, hzu, hzv⟩) :=
      fun hzu hzv ↦ (dite_eq_right hzu).trans (dite_eq_right hzv)
    by_cases hxu : x = u
    · subst x
      by_cases hyu : y = u
      · exact absurd hyu.symm hxy.ne
      · by_cases hyv : y = v
        · subst y
          rw [hF_get_eq (glueColoring φ) hιu hιv _ (hep_adj e)]
          dsimp only [glueColoring, F]
          rw [EdgeLabeling.get_mk]
          dsimp only
          have heq : (⟨s(ep₁ e, ep₂ e), T.mem_edgeFinset.mpr (hep_adj e)⟩ : T.edgeFinset) = e :=
            Subtype.ext (hep_mk e)
          rw [heq]
        · rw [hF_get_eq (glueColoring φ) hιu (hιx hyu hyv) _ (Or.inl ⟨rfl, hxy⟩)]
          dsimp only [glueColoring, F]
          rw [EdgeLabeling.get_mk]
          dsimp only
          rw [dite_eq_left rfl]
    · by_cases hxv : x = v
      · subst x
        by_cases hyu : y = u
        · subst y
          rw [hF_get_eq (glueColoring φ) hιv hιu _ (hep_adj e).symm]
          dsimp only [glueColoring, F]
          rw [EdgeLabeling.get_mk]
          dsimp only
          have heq : (⟨s(ep₂ e, ep₁ e), T.mem_edgeFinset.mpr (hep_adj e).symm⟩ : T.edgeFinset) =
              e := Subtype.ext (Sym2.eq_swap.trans (hep_mk e))
          rw [heq]
          exact ((φ e).get_comm u v hxy).symm
        · by_cases hyv : y = v
          · exact absurd hyv.symm hxy.ne
          · rw [hF_get_eq (glueColoring φ) hιv (hιx hyu hyv) _ (Or.inr ⟨rfl, hxy⟩)]
            dsimp only [glueColoring, F]
            rw [EdgeLabeling.get_mk]
            dsimp only
            rw [dite_eq_right (hep_ne e).symm]
      · by_cases hyu : y = u
        · subst y
          rw [hF_get_eq (glueColoring φ) (hιx hxu hxv) hιu _ (Or.inl ⟨rfl, hxy⟩)]
          dsimp only [glueColoring, F]
          rw [EdgeLabeling.get_mk]
          dsimp only
          rw [dite_eq_left rfl]
          exact ((φ e).get_comm u x hxy).symm
        · by_cases hyv : y = v
          · subst y
            rw [hF_get_eq (glueColoring φ) (hιx hxu hxv) hιv _ (Or.inr ⟨rfl, hxy⟩)]
            dsimp only [glueColoring, F]
            rw [EdgeLabeling.get_mk]
            dsimp only
            rw [dite_eq_right (hep_ne e).symm]
            exact ((φ e).get_comm v x hxy).symm
          · rw [hF_get_eq (glueColoring φ) (hιx hxu hxv) (hιx hyu hyv) _ ⟨rfl, hxy⟩]
            rfl
  -- Step 1: `F` is edge-Ramsey for `(T, K_t)`.
  have hF_TK : F.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) := by
    rw [isEdgeRamsey₂_iff]
    intro C
    by_cases hT0 : T ⊑ C.labelGraph 0
    · exact Or.inl hT0
    · by_cases hK1 : (⊤ : SimpleGraph (Fin t)) ⊑ C.labelGraph 1
      · exact Or.inr hK1
      · exfalso
        apply hT0
        refine ⟨⟨⟨Sum.inl, fun {w₁ w₂} hw ↦ ?_⟩, Sum.inl_injective⟩⟩
        let e : T.edgeFinset := ⟨s(w₁, w₂), T.mem_edgeFinset.mpr hw⟩
        let Ce : D.EdgeLabeling (Fin 2) := C.pullback (embD e).toHom
        have hCe_noT : ¬ T ⊑ Ce.labelGraph 0 :=
          fun h ↦ hT0 (h.trans ((embD e).toCopy.isContained_labelGraph_pullback C 0))
        have hCe_noK : ¬ (⊤ : SimpleGraph (Fin t)) ⊑ Ce.labelGraph 1 :=
          fun h ↦ hK1 (h.trans ((embD e).toCopy.isContained_labelGraph_pullback C 1))
        have h0 : C.get (ι e u) (ι e v) ((embD e).map_rel_iff.mpr huv) = 0 :=
          hDet Ce hCe_noT hCe_noK
        have hιu : ι e u = .inl (ep₁ e) := by simp [ι]
        have hιv : ι e v = .inl (ep₂ e) := by simp [ι, huv_ne.symm]
        have hpair : s(ep₁ e, ep₂ e) = s(w₁, w₂) := hep_mk e
        refine labelGraph_adj_iff_get.mpr ⟨hw, ?_⟩
        rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simpa [hιu, hιv, h1, h2] using h0
        · rw [EdgeLabeling.get_comm]
          simpa [hιu, hιv, h1, h2] using h0
  -- Step 2: Every `t`-clique in `F` lies inside `range (ι e)` for some `e : T.edgeFinset`.
  have hclique_in_De : ∀ (κ : (⊤ : SimpleGraph (Fin t)).Copy F),
      ∃ e : T.edgeFinset, ∀ i : Fin t, ∃ x : VD, κ i = ι e x := by
    intro κ
    by_cases hinr : ∃ (i : Fin t) (e : T.edgeFinset) (x : DInt), κ i = .inr (e, x)
    · obtain ⟨i₀, e, x₀, hi₀⟩ := hinr
      refine ⟨e, fun i ↦ ?_⟩
      by_cases hii : i = i₀
      · subst hii
        exact ⟨x₀.1, by simp [ι, x₀.2.1, x₀.2.2, hi₀]⟩
      · have hadj : F.Adj (κ i) (.inr (e, x₀)) := hi₀ ▸ κ.toHom.map_adj hii
        rcases hκi : κ i with w | ⟨e', x'⟩
        · rw [hκi] at hadj
          rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact ⟨u, by simp [ι]⟩
          · exact ⟨v, by simp [ι, huv_ne.symm]⟩
        · rw [hκi] at hadj
          rcases hadj with ⟨rfl, _⟩
          exact ⟨x'.1, by simp [ι, x'.2.1, x'.2.2]⟩
    · exfalso
      push Not at hinr
      have hinl : ∀ i : Fin t, ∃ w : W, κ i = .inl w := fun i ↦ by
        rcases hκ : κ i with w | ⟨e, x⟩
        · exact ⟨w, rfl⟩
        · exact (hinr i e x hκ).elim
      let w0 := (hinl ⟨0, by omega⟩).choose
      let w1 := (hinl ⟨1, by omega⟩).choose
      let w2 := (hinl ⟨2, by omega⟩).choose
      have hw0 : κ ⟨0, by omega⟩ = .inl w0 := (hinl ⟨0, by omega⟩).choose_spec
      have hw1 : κ ⟨1, by omega⟩ = .inl w1 := (hinl ⟨1, by omega⟩).choose_spec
      have hw2 : κ ⟨2, by omega⟩ = .inl w2 := (hinl ⟨2, by omega⟩).choose_spec
      have hadj01 : T.Adj w0 w1 := by
        have := κ.toHom.map_adj (Fin.ne_of_val_ne (by decide : 0 ≠ 1) :
          (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩)
        simpa [hw0, hw1, F] using this
      have hadj12 : T.Adj w1 w2 := by
        have := κ.toHom.map_adj (Fin.ne_of_val_ne (by decide : 1 ≠ 2) :
          (⟨1, by omega⟩ : Fin t) ≠ ⟨2, by omega⟩)
        simpa [hw1, hw2, F] using this
      have hadj20 : T.Adj w2 w0 := by
        have := κ.toHom.map_adj (Fin.ne_of_val_ne (by decide : 2 ≠ 0) :
          (⟨2, by omega⟩ : Fin t) ≠ ⟨0, by omega⟩)
        simpa [hw2, hw0, F] using this
      let tri : T.Walk w0 w0 := .cons hadj01 (.cons hadj12 (.cons hadj20 .nil))
      have htri : tri.IsCycle := by
        rw [Walk.isCycle_def, Walk.isTrail_def]
        refine ⟨?_, by simp [tri], ?_⟩
        · simp [tri, hadj01.ne, hadj12.ne, hadj20.ne, hadj01.ne.symm, hadj20.ne.symm]
        · simp [tri, hadj12.ne, hadj20.ne, hadj01.ne.symm]
      exact hT.isAcyclic tri htri
  -- Fix an edge `e₀ ∈ T.edgeFinset` and consider `F' = F - e₀`.
  obtain ⟨a₀, b₀, hab₀⟩ := exists_adj_of_connected_nontrivial hT.connected
    (Finite.one_lt_card_iff_nontrivial.mp (by omega))
  let e₀ : T.edgeFinset := ⟨s(a₀, b₀), T.mem_edgeFinset.mpr hab₀⟩
  let badEdge : Sym2 FV := s(.inl (ep₁ e₀), .inl (ep₂ e₀))
  let F' : SimpleGraph FV := F.deleteEdges {badEdge}
  have hF'_le : F' ≤ F := deleteEdges_le _
  have hF_inr : ∀ {e₁ e₂ : T.edgeFinset} {x₁ x₂ : DInt},
      F.Adj (.inr (e₁, x₁)) (.inr (e₂, x₂)) → e₁ = e₂ :=
    fun h ↦ h.1
  -- Step 3: `¬ F'.IsEdgeRamsey₂ T K_t` using the well-behaved coloring `C_wb`.
  have hF'_not_TK : ¬ F'.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) := by
    intro hRam
    let C0_full : F.EdgeLabeling (Fin 2) := glueColoring (fun _ ↦ C_wb)
    let C0 : F'.EdgeLabeling (Fin 2) := C0_full.pullback (Hom.ofLE hF'_le)
    have hC0_noK : ¬ (⊤ : SimpleGraph (Fin t)) ⊑ C0.labelGraph 1 := by
      rintro ⟨κ⟩
      let κF : (⊤ : SimpleGraph (Fin t)).Copy F :=
        ⟨⟨κ, fun hadj ↦ hF'_le ((EdgeLabeling.labelGraph_le C0) (κ.toHom.map_adj hadj))⟩,
          κ.injective⟩
      obtain ⟨e, he⟩ := hclique_in_De κF
      let xOf : Fin t → VD := fun i ↦ (he i).choose
      have hxOf_spec : ∀ i, κ i = ι e (xOf i) := fun i ↦ (he i).choose_spec
      apply hCwb_noK
      refine ⟨⟨⟨xOf, fun {i j} hij ↦ ?_⟩, fun i j hij ↦
        κ.injective ((hxOf_spec i).trans ((congrArg (ι e) hij).trans (hxOf_spec j).symm))⟩⟩
      obtain ⟨hF'adj, hget⟩ := labelGraph_adj_iff_get.mp (κ.toHom.map_adj hij)
      have hFadj : F.Adj (ι e (xOf i)) (ι e (xOf j)) := by
        rw [← hxOf_spec i, ← hxOf_spec j]
        exact hF'_le hF'adj
      have hDadj : D.Adj (xOf i) (xOf j) := (embD e).map_rel_iff.mp hFadj
      refine labelGraph_adj_iff_get.mpr ⟨hDadj, ?_⟩
      have hget' : C0_full ⟨s(κ i, κ j), hF'_le hF'adj⟩ = 1 := hget
      have hpair : (⟨s(ι e (xOf i), ι e (xOf j)), hFadj⟩ : F.edgeSet) =
          ⟨s(κ i, κ j), hF'_le hF'adj⟩ :=
        Subtype.ext (by dsimp only; rw [hxOf_spec i, hxOf_spec j])
      have h1 : C0_full.get (ι e (xOf i)) (ι e (xOf j)) hFadj = 1 := by
        change C0_full ⟨s(ι e (xOf i), ι e (xOf j)), hFadj⟩ = 1
        rw [hpair]; exact hget'
      exact (hglue_pullback (fun _ ↦ C_wb) e hDadj).symm.trans h1
    have hC0_noT : ¬ T ⊑ C0.labelGraph 0 := by
      rintro ⟨f⟩
      have hcross : ∀ (w : W) (e : T.edgeFinset) (x : DInt) (h : F'.Adj (.inl w) (.inr (e, x))),
          C0.get (.inl w) (.inr (e, x)) h = 1 := by
        intro w e x h
        have hFadj : F.Adj (.inl w) (.inr (e, x)) := hF'_le h
        change C0_full.get (.inl w) (.inr (e, x)) hFadj = 1
        rcases hFadj with ⟨rfl, hdu⟩ | ⟨rfl, hdv⟩
        · have h1 := hglue_pullback (fun _ ↦ C_wb) e hdu
          have hιu : ι e u = .inl (ep₁ e) := by simp [ι]
          have hιx : ι e x.1 = .inr (e, x) := by simp [ι, x.2.1, x.2.2]
          have hne_e : s(u, x.1) ≠ s(u, v) := fun hs ↦ by
            rcases Sym2.eq_iff.mp hs with ⟨_, hxv⟩ | ⟨huv', _⟩
            exacts [x.2.2 hxv, huv_ne huv']
          simpa [C0_full, hιu, hιx] using h1.trans (hCwb_inc u x.1 hdu hne_e (Or.inl rfl))
        · have h1 := hglue_pullback (fun _ ↦ C_wb) e hdv
          have hιv : ι e v = .inl (ep₂ e) := by simp [ι, huv_ne.symm]
          have hιx : ι e x.1 = .inr (e, x) := by simp [ι, x.2.1, x.2.2]
          have hne_e : s(v, x.1) ≠ s(u, v) := fun hs ↦ by
            rcases Sym2.eq_iff.mp hs with ⟨hvu, _⟩ | ⟨_, hxu⟩
            exacts [huv_ne.symm hvu, x.2.1 hxu]
          simpa [C0_full, hιv, hιx] using
            h1.trans (hCwb_inc v x.1 hdv hne_e (Or.inr (Or.inl rfl)))
      rcases conn_split hT.connected hF'_le hF_inr C0 hcross f with hinl | ⟨e, hinr⟩
      · -- `f` lands inside `T - e₀`, impossible by edge counting!
        let g : W → W := fun w ↦ (hinl w).choose
        have hg_spec : ∀ w, f w = .inl (g w) := fun w ↦ (hinl w).choose_spec
        have hg_inj : Function.Injective g :=
          fun a b h ↦ f.injective ((hg_spec a).trans (h ▸ (hg_spec b).symm))
        let T' := T.deleteEdges {e₀.1}
        have hg_hom : ∀ {a b : W}, T.Adj a b → T'.Adj (g a) (g b) := by
          intro a b hab
          have hF'adj : F'.Adj (.inl (g a)) (.inl (g b)) := by
            rw [← hg_spec a, ← hg_spec b]
            exact (EdgeLabeling.labelGraph_le C0) (f.toHom.map_adj hab)
          rw [deleteEdges_adj] at hF'adj ⊢
          refine ⟨hF'adj.1, fun hmem ↦ hF'adj.2 ?_⟩
          rw [Set.mem_singleton_iff] at hmem ⊢
          rw [← hep_mk e₀] at hmem
          have h := congrArg (Sym2.map (Sum.inl : W → FV)) hmem
          simp only [Sym2.map_mk] at h
          exact h
        have hsub : T.edgeFinset.image (Sym2.map g) ⊆ T'.edgeFinset := by
          intro e he
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
          induction e' using Sym2.inductionOn with | hf x y =>
          exact T'.mem_edgeFinset.mpr (hg_hom (T.mem_edgeFinset.mp he'))
        have hle : T.edgeFinset.card ≤ T'.edgeFinset.card := by
          calc T.edgeFinset.card = (T.edgeFinset.image (Sym2.map g)).card :=
                (Finset.card_image_of_injective _ (Sym2.map.injective hg_inj)).symm
            _ ≤ T'.edgeFinset.card := Finset.card_le_card hsub
        have hlt : T'.edgeFinset.card < T.edgeFinset.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩)
          · intro e he
            exact T.mem_edgeFinset.mpr (edgeSet_mono (deleteEdges_le _) (T'.mem_edgeFinset.mp he))
          · have hmem : e₀.1 ∈ T'.edgeFinset := heq.symm ▸ e₀.2
            have hnot : e₀.1 ∉ T'.edgeFinset := by
              rw [T'.mem_edgeFinset, edgeSet_deleteEdges]; simp
            exact hnot hmem
        omega
      · -- `f` lands inside `D_e` (away from `{u, v}`), giving `T ⊑ C_wb.labelGraph 0`.
        let xOf : W → DInt := fun w ↦ (hinr w).choose
        have hxOf_spec : ∀ w, f w = .inr (e, xOf w) := fun w ↦ (hinr w).choose_spec
        apply hCwb_noT
        refine ⟨⟨⟨fun w ↦ (xOf w).1, fun {a b} hab ↦ ?_⟩, fun a b h ↦
          f.injective ((hxOf_spec a).trans <|
            (congrArg (fun x ↦ Sum.inr (e, x)) (Subtype.ext h)).trans (hxOf_spec b).symm)⟩⟩
        obtain ⟨hF'adj, hget⟩ := labelGraph_adj_iff_get.mp (f.toHom.map_adj hab)
        have hFadj : F.Adj (.inr (e, xOf a)) (.inr (e, xOf b)) := by
          rw [← hxOf_spec a, ← hxOf_spec b]
          exact hF'_le hF'adj
        refine labelGraph_adj_iff_get.mpr ⟨hFadj.2, ?_⟩
        have h1 := hglue_pullback (fun _ ↦ C_wb) e hFadj.2
        have hιa : ι e (xOf a).1 = .inr (e, xOf a) := by simp [ι, (xOf a).2.1, (xOf a).2.2]
        have hιb : ι e (xOf b).1 = .inr (e, xOf b) := by simp [ι, (xOf b).2.1, (xOf b).2.2]
        have hFadj_ι : F.Adj (ι e (xOf a).1) (ι e (xOf b).1) := (embD e).map_rel_iff.mpr hFadj.2
        have hget' : C0_full ⟨s(f a, f b), hF'_le hF'adj⟩ = 0 := hget
        have hpair : (⟨s(ι e (xOf a).1, ι e (xOf b).1), hFadj_ι⟩ : F.edgeSet) =
            ⟨s(f a, f b), hF'_le hF'adj⟩ :=
          Subtype.ext (by dsimp only; rw [hιa, hιb, ← hxOf_spec a, ← hxOf_spec b])
        have h0 : C0_full.get (ι e (xOf a).1) (ι e (xOf b).1) hFadj_ι = 0 := by
          change C0_full ⟨s(ι e (xOf a).1, ι e (xOf b).1), hFadj_ι⟩ = 0
          rw [hpair]; exact hget'
        exact (h1.symm.trans h0)
    exact (isEdgeRamsey₂_iff.mp hRam C0).elim hC0_noT hC0_noK
  -- Step 4: Transfer `¬ F'.IsEdgeRamsey₂ T K_t` to `¬ F'.IsEdgeRamsey₂ G K_t` and extend/recolor.
  have hF'_not_GK : ¬ F'.IsEdgeRamsey₂ G (⊤ : SimpleGraph (Fin t)) :=
    fun h ↦ hF'_not_TK ((hEq.isEdgeRamsey₂_iff F').mpr h)
  rw [isEdgeRamsey₂_iff] at hF'_not_GK
  obtain ⟨c, hc⟩ := not_forall.mp hF'_not_GK
  obtain ⟨hc_noG, hc_noK⟩ := not_or.mp hc
  have hF_not_GK : ¬ F.IsEdgeRamsey₂ G (⊤ : SimpleGraph (Fin t)) := by
    -- First try extending `c` to `F` by coloring `badEdge` blue (`1`).
    let c₁ : F.EdgeLabeling (Fin 2) := EdgeLabeling.mk
      (fun a b hab ↦ if hne : s(a, b) = badEdge then 1
        else c.get a b (deleteEdges_adj.mpr ⟨hab, by rw [Set.mem_singleton_iff]; exact hne⟩))
      (fun a b hab ↦ by
        by_cases h : s(a, b) = badEdge
        · have h' : s(b, a) = badEdge := Sym2.eq_swap.trans h
          simp [h, h']
        · have h' : s(b, a) ≠ badEdge := fun hs ↦ h (Sym2.eq_swap.trans hs)
          simp only [h, h', ↓reduceDIte]
          exact c.get_comm a b
            (deleteEdges_adj.mpr ⟨hab.symm, by rw [Set.mem_singleton_iff]; exact h'⟩))
    have hc₁_noG : ¬ G ⊑ c₁.labelGraph 0 := by
      intro hG0
      apply hc_noG
      refine hG0.mono_right fun {a b} hab ↦ ?_
      obtain ⟨hFadj, hget⟩ := labelGraph_adj_iff_get.mp hab
      have hne : s(a, b) ≠ badEdge := by
        intro heq
        have h1 : c₁.get a b hFadj = 1 := by
          dsimp only [c₁]; rw [EdgeLabeling.get_mk, dite_eq_left heq]
        exact zero_ne_one (hget.symm.trans h1)
      have hF'adj : F'.Adj a b :=
        deleteEdges_adj.mpr ⟨hFadj, by rw [Set.mem_singleton_iff]; exact hne⟩
      refine labelGraph_adj_iff_get.mpr ⟨hF'adj, ?_⟩
      dsimp only [c₁] at hget
      rw [EdgeLabeling.get_mk, dite_eq_right hne] at hget
      exact hget
    by_cases hc₁_K : (⊤ : SimpleGraph (Fin t)) ⊑ c₁.labelGraph 1
    · -- A blue `K_t` was created; it must equal `ι e₀ '' ({u, v} ∪ N(u) ∪ N(v))`.
      obtain ⟨κ⟩ := hc₁_K
      let κF : (⊤ : SimpleGraph (Fin t)).Copy F :=
        ⟨⟨κ, fun hadj ↦ (EdgeLabeling.labelGraph_le c₁) (κ.toHom.map_adj hadj)⟩, κ.injective⟩
      -- `κ` must contain both endpoints of `badEdge`, else it lies in `c.labelGraph 1`.
      have huses_bad : ∃ i j : Fin t, i ≠ j ∧ s(κ i, κ j) = badEdge := by
        by_contra! hnobad
        apply hc_noK
        refine ⟨⟨⟨κ, fun {i j} hij ↦ ?_⟩, κ.injective⟩⟩
        obtain ⟨hFadj, hget⟩ := labelGraph_adj_iff_get.mp (κ.toHom.map_adj hij)
        have hne := hnobad i j hij
        have hF'adj : F'.Adj (κ i) (κ j) :=
          deleteEdges_adj.mpr ⟨hFadj, by rw [Set.mem_singleton_iff]; exact hne⟩
        refine labelGraph_adj_iff_get.mpr ⟨hF'adj, ?_⟩
        dsimp only [c₁] at hget
        rw [EdgeLabeling.get_mk,
          dite_eq_right (show s(κ.toHom i, κ.toHom j) ≠ badEdge from hne)] at hget
        exact hget
      obtain ⟨i₁, i₂, hi₁₂, hbad_eq⟩ := huses_bad
      obtain ⟨e, he⟩ := hclique_in_De κF
      -- Show `e = e₀` since both endpoints of `badEdge` lie in `range (ι e)`.
      have he_eq : e = e₀ := by
        have hmem_inl : ∀ w : W, (∃ x : VD, .inl w = ι e x) → w = ep₁ e ∨ w = ep₂ e := by
          rintro w ⟨x, hx⟩
          dsimp only [ι] at hx
          split_ifs at hx
          · exact Or.inl (Sum.inl.inj hx)
          · exact Or.inr (Sum.inl.inj hx)
        have h12 : (κ i₁ = .inl (ep₁ e₀) ∧ κ i₂ = .inl (ep₂ e₀)) ∨
            (κ i₁ = .inl (ep₂ e₀) ∧ κ i₂ = .inl (ep₁ e₀)) := Sym2.eq_iff.mp hbad_eq
        have hp1 : ep₁ e₀ = ep₁ e ∨ ep₁ e₀ = ep₂ e := by
          rcases h12 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hmem_inl _ ⟨(he i₁).choose, h1.symm.trans (he i₁).choose_spec⟩
          · exact hmem_inl _ ⟨(he i₂).choose, h2.symm.trans (he i₂).choose_spec⟩
        have hp2 : ep₂ e₀ = ep₁ e ∨ ep₂ e₀ = ep₂ e := by
          rcases h12 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hmem_inl _ ⟨(he i₂).choose, h2.symm.trans (he i₂).choose_spec⟩
          · exact hmem_inl _ ⟨(he i₁).choose, h1.symm.trans (he i₁).choose_spec⟩
        apply Subtype.ext
        rw [← hep_mk e, ← hep_mk e₀]
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (hep_ne e₀)
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exact absurd (h1.trans h2.symm) (hep_ne e₀)
      subst he_eq
      let Nuv : Set VD := {u, v} ∪ D.neighborSet u ∪ D.neighborSet v
      let xOf : Fin t → VD := fun i ↦ (he i).choose
      have hxOf_spec : ∀ i, κ i = ι e₀ (xOf i) := fun i ↦ (he i).choose_spec
      have hxOf_inj : Function.Injective xOf :=
        fun i j hij ↦ κ.injective ((hxOf_spec i).trans (hij ▸ (hxOf_spec j).symm))
      have hbad_uv : (xOf i₁ = u ∧ xOf i₂ = v) ∨ (xOf i₁ = v ∧ xOf i₂ = u) := by
        have hιu : ι e₀ u = .inl (ep₁ e₀) := by simp [ι]
        have hιv : ι e₀ v = .inl (ep₂ e₀) := by simp [ι, huv_ne.symm]
        rcases Sym2.eq_iff.mp hbad_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hι_inj e₀ ((hxOf_spec i₁).symm.trans (h1.trans hιu.symm)),
            hι_inj e₀ ((hxOf_spec i₂).symm.trans (h2.trans hιv.symm))⟩
        · exact Or.inr ⟨hι_inj e₀ ((hxOf_spec i₁).symm.trans (h1.trans hιv.symm)),
            hι_inj e₀ ((hxOf_spec i₂).symm.trans (h2.trans hιu.symm))⟩
      have hxOf_mem : ∀ i : Fin t, xOf i ∈ Nuv := by
        intro i
        by_cases hiu : xOf i = u
        · exact Or.inl (Or.inl (Or.inl hiu))
        · by_cases hiv : xOf i = v
          · exact Or.inl (Or.inl (Or.inr hiv))
          · rcases hbad_uv with ⟨h1, _⟩ | ⟨_, h2⟩
            · have hii₁ : i ≠ i₁ := fun h ↦ hiu (h ▸ h1)
              have hFadj : F.Adj (ι e₀ u) (ι e₀ (xOf i)) := by
                rw [← h1, ← hxOf_spec i₁, ← hxOf_spec i]
                exact κF.toHom.map_adj hii₁.symm
              exact Or.inl (Or.inr ((embD e₀).map_rel_iff.mp hFadj))
            · have hii₂ : i ≠ i₂ := fun h ↦ hiu (h ▸ h2)
              have hFadj : F.Adj (ι e₀ u) (ι e₀ (xOf i)) := by
                rw [← h2, ← hxOf_spec i₂, ← hxOf_spec i]
                exact κF.toHom.map_adj hii₂.symm
              exact Or.inl (Or.inr ((embD e₀).map_rel_iff.mp hFadj))
      let xOfSub : Fin t → Nuv := fun i ↦ ⟨xOf i, hxOf_mem i⟩
      have hxOfSub_inj : Function.Injective xOfSub :=
        fun i j h ↦ hxOf_inj (congrArg Subtype.val h)
      have hNuv_card : Fintype.card Nuv = t := by
        rw [Fintype.card_congr isoN.toEquiv, Fintype.card_fin]
      have hxOfSub_bij : Function.Bijective xOfSub :=
        (Fintype.bijective_iff_injective_and_card xOfSub).mpr
          ⟨hxOfSub_inj, by rw [Fintype.card_fin, hNuv_card]⟩
      -- Let `C_D` be `c` pulled back to `D_{e₀} - e₀` with `uv` colored red (`0`).
      have hι_ne_bad : ∀ {x y : VD}, s(x, y) ≠ s(u, v) → s(ι e₀ x, ι e₀ y) ≠ badEdge := by
        intro x y hne hbad
        have hιu : ι e₀ u = .inl (ep₁ e₀) := by simp [ι]
        have hιv : ι e₀ v = .inl (ep₂ e₀) := by simp [ι, huv_ne.symm]
        rcases Sym2.eq_iff.mp hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx := hι_inj e₀ (h1.trans hιu.symm)
          have hy := hι_inj e₀ (h2.trans hιv.symm)
          exact hne (by simp [hx, hy])
        · have hx := hι_inj e₀ (h1.trans hιv.symm)
          have hy := hι_inj e₀ (h2.trans hιu.symm)
          exact hne (by rw [Sym2.eq_swap]; simp [hx, hy])
      let C_D : D.EdgeLabeling (Fin 2) := EdgeLabeling.mk
        (fun x y hxy ↦ if h : s(x, y) = s(u, v) then 0
          else c.get (ι e₀ x) (ι e₀ y)
            (deleteEdges_adj.mpr ⟨(embD e₀).map_rel_iff.mpr hxy,
              by rw [Set.mem_singleton_iff]; exact hι_ne_bad h⟩))
        (fun x y hxy ↦ by
          by_cases h : s(x, y) = s(u, v)
          · have h' : s(y, x) = s(u, v) := Sym2.eq_swap.trans h
            simp [h, h']
          · have h' : s(y, x) ≠ s(u, v) := fun hs ↦ h (Sym2.eq_swap.trans hs)
            simp only [h, h', ↓reduceDIte]
            exact c.get_comm (ι e₀ x) (ι e₀ y)
              (deleteEdges_adj.mpr ⟨(embD e₀).map_rel_iff.mpr hxy.symm,
                by rw [Set.mem_singleton_iff]; exact hι_ne_bad h'⟩))
      have hCD_noK : ¬ (⊤ : SimpleGraph (Fin t)) ⊑ C_D.labelGraph 1 := by
        rintro ⟨q⟩
        apply hc_noK
        refine ⟨⟨⟨fun i ↦ ι e₀ (q i), fun {i j} hij ↦ ?_⟩,
          fun i j h ↦ q.injective (hι_inj e₀ h)⟩⟩
        obtain ⟨hDadj, hget⟩ := labelGraph_adj_iff_get.mp (q.toHom.map_adj hij)
        have hne : s(q i, q j) ≠ s(u, v) := by
          intro heq
          have h0 : C_D.get (q i) (q j) hDadj = 0 := by
            dsimp only [C_D]; rw [EdgeLabeling.get_mk, dite_eq_left heq]
          exact zero_ne_one (h0.symm.trans hget)
        have hF'adj : F'.Adj (ι e₀ (q i)) (ι e₀ (q j)) :=
          deleteEdges_adj.mpr ⟨(embD e₀).map_rel_iff.mpr hDadj,
            by rw [Set.mem_singleton_iff]; exact hι_ne_bad hne⟩
        refine labelGraph_adj_iff_get.mpr ⟨hF'adj, ?_⟩
        dsimp only [C_D] at hget
        rw [EdgeLabeling.get_mk,
          dite_eq_right (show s(q.toHom i, q.toHom j) ≠ s(u, v) from hne)] at hget
        exact hget
      have hCD_inc : ∀ (x y : VD) (hxy : D.Adj x y), s(x, y) ≠ s(u, v) →
          (x = u ∨ x = v ∨ y = u ∨ y = v) → C_D.get x y hxy = 1 := by
        intro x y hxy hne hinc
        have hxN : x ∈ Nuv := by
          rcases hinc with rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inr hxy.symm)
          · exact Or.inr hxy.symm
        have hyN : y ∈ Nuv := by
          rcases hinc with rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr hxy)
          · exact Or.inr hxy
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inl (Or.inr rfl))
        obtain ⟨ix, hix⟩ := hxOfSub_bij.2 ⟨x, hxN⟩
        obtain ⟨iy, hiy⟩ := hxOfSub_bij.2 ⟨y, hyN⟩
        have hx_eq : xOf ix = x := congrArg Subtype.val hix
        have hy_eq : xOf iy = y := congrArg Subtype.val hiy
        have hixy : ix ≠ iy := fun h ↦ hxy.ne (hx_eq.symm.trans (h ▸ hy_eq))
        obtain ⟨hFadj_xy, hget⟩ := labelGraph_adj_iff_get.mp (κ.toHom.map_adj hixy)
        have hFadj_ι : F.Adj (ι e₀ x) (ι e₀ y) := (embD e₀).map_rel_iff.mpr hxy
        have hpair : (⟨s(ι e₀ x, ι e₀ y), hFadj_ι⟩ : F.edgeSet) = ⟨s(κ ix, κ iy), hFadj_xy⟩ :=
          Subtype.ext (by dsimp only; rw [hxOf_spec ix, hxOf_spec iy, hx_eq, hy_eq])
        have hget' : c₁.get (ι e₀ x) (ι e₀ y) hFadj_ι = 1 := by
          change c₁ ⟨s(ι e₀ x, ι e₀ y), hFadj_ι⟩ = 1
          rw [hpair]; exact hget
        have hne_bad := hι_ne_bad hne
        have hF'adj : F'.Adj (ι e₀ x) (ι e₀ y) :=
          deleteEdges_adj.mpr ⟨hFadj_ι, by rw [Set.mem_singleton_iff]; exact hne_bad⟩
        have hc1 : c.get (ι e₀ x) (ι e₀ y) hF'adj = 1 := by
          dsimp only [c₁] at hget'
          rw [EdgeLabeling.get_mk, dite_eq_right hne_bad] at hget'
          exact hget'
        dsimp only [C_D]
        rw [EdgeLabeling.get_mk, dite_eq_right hne]
        exact hc1
      -- Recolor `F` via `c₂ := glueColoring (fun _ ↦ C_D)`.
      let c₂ : F.EdgeLabeling (Fin 2) := glueColoring (fun _ ↦ C_D)
      have hc₂_noK : ¬ (⊤ : SimpleGraph (Fin t)) ⊑ c₂.labelGraph 1 := by
        rintro ⟨q⟩
        let qF : (⊤ : SimpleGraph (Fin t)).Copy F :=
          ⟨⟨q, fun hadj ↦ (EdgeLabeling.labelGraph_le c₂) (q.toHom.map_adj hadj)⟩, q.injective⟩
        obtain ⟨e, he⟩ := hclique_in_De qF
        let yOf : Fin t → VD := fun i ↦ (he i).choose
        have hyOf_spec : ∀ i, q i = ι e (yOf i) := fun i ↦ (he i).choose_spec
        apply hCD_noK
        refine ⟨⟨⟨yOf, fun {i j} hij ↦ ?_⟩, fun i j h ↦
          q.injective ((hyOf_spec i).trans ((congrArg (ι e) h).trans (hyOf_spec j).symm))⟩⟩
        obtain ⟨hFadj, hget⟩ := labelGraph_adj_iff_get.mp (q.toHom.map_adj hij)
        have hFadj' : F.Adj (ι e (yOf i)) (ι e (yOf j)) := by
          rw [← hyOf_spec i, ← hyOf_spec j]; exact hFadj
        have hDadj : D.Adj (yOf i) (yOf j) := (embD e).map_rel_iff.mp hFadj'
        refine labelGraph_adj_iff_get.mpr ⟨hDadj, ?_⟩
        have hpair : (⟨s(ι e (yOf i), ι e (yOf j)), hFadj'⟩ : F.edgeSet) =
            ⟨s(q i, q j), hFadj⟩ :=
          Subtype.ext (by dsimp only; rw [hyOf_spec i, hyOf_spec j])
        have h1 : c₂.get (ι e (yOf i)) (ι e (yOf j)) hFadj' = 1 := by
          change c₂ ⟨s(ι e (yOf i), ι e (yOf j)), hFadj'⟩ = 1
          rw [hpair]; exact hget
        exact (hglue_pullback (fun _ ↦ C_D) e hDadj).symm.trans h1
      have hc₂_noG : ¬ G ⊑ c₂.labelGraph 0 := by
        rintro ⟨f⟩
        have hcross : ∀ (w : W) (e : T.edgeFinset) (x : DInt) (h : F.Adj (.inl w) (.inr (e, x))),
            c₂.get (.inl w) (.inr (e, x)) h = 1 := by
          intro w e x h
          rcases h with ⟨rfl, hdu⟩ | ⟨rfl, hdv⟩
          · have h1 := hglue_pullback (fun _ ↦ C_D) e hdu
            have hιu : ι e u = .inl (ep₁ e) := by simp [ι]
            have hιx : ι e x.1 = .inr (e, x) := by simp [ι, x.2.1, x.2.2]
            have hne_e : s(u, x.1) ≠ s(u, v) := fun hs ↦ by
              rcases Sym2.eq_iff.mp hs with ⟨_, hxv⟩ | ⟨huv', _⟩
              exacts [x.2.2 hxv, huv_ne huv']
            simpa [c₂, hιu, hιx] using h1.trans (hCD_inc u x.1 hdu hne_e (Or.inl rfl))
          · have h1 := hglue_pullback (fun _ ↦ C_D) e hdv
            have hιv : ι e v = .inl (ep₂ e) := by simp [ι, huv_ne.symm]
            have hιx : ι e x.1 = .inr (e, x) := by simp [ι, x.2.1, x.2.2]
            have hne_e : s(v, x.1) ≠ s(u, v) := fun hs ↦ by
              rcases Sym2.eq_iff.mp hs with ⟨hvu, _⟩ | ⟨_, hxu⟩
              exacts [huv_ne.symm hvu, x.2.1 hxu]
            simpa [c₂, hιv, hιx] using
              h1.trans (hCD_inc v x.1 hdv hne_e (Or.inr (Or.inl rfl)))
        rcases conn_split hG_conn le_rfl hF_inr c₂ hcross f with hinl | ⟨e, hinr⟩
        · apply hnot
          refine ⟨⟨⟨fun a ↦ (hinl a).choose, fun {a b} hab ↦ ?_⟩, fun a b h ↦ by
            change (hinl a).choose = (hinl b).choose at h
            exact f.injective ((hinl a).choose_spec.trans (by
              rw [h]; exact (hinl b).choose_spec.symm))⟩⟩
          have hFadj : F.Adj (.inl (hinl a).choose) (.inl (hinl b).choose) := by
            rw [← (hinl a).choose_spec, ← (hinl b).choose_spec]
            exact (EdgeLabeling.labelGraph_le c₂) (f.toHom.map_adj hab)
          exact hFadj
        · let yOf : V → DInt := fun a ↦ (hinr a).choose
          have hyOf_spec : ∀ a, f a = .inr (e, yOf a) := fun a ↦ (hinr a).choose_spec
          apply hc_noG
          refine ⟨⟨⟨fun a ↦ .inr (e₀, yOf a), fun {a b} hab ↦ ?_⟩, fun a b h ↦
            f.injective ((hyOf_spec a).trans (by
              have hx := (Prod.mk.inj (Sum.inr.inj h)).2
              rw [hx]; exact (hyOf_spec b).symm))⟩⟩
          obtain ⟨hFadj, hget⟩ := labelGraph_adj_iff_get.mp (f.toHom.map_adj hab)
          have hFadj' : F.Adj (.inr (e, yOf a)) (.inr (e, yOf b)) := by
            rw [← hyOf_spec a, ← hyOf_spec b]; exact hFadj
          have hDadj : D.Adj (yOf a).1 (yOf b).1 := hFadj'.2
          have hne_uv : s((yOf a).1, (yOf b).1) ≠ s(u, v) := fun hs ↦ by
            rcases Sym2.eq_iff.mp hs with ⟨ha, _⟩ | ⟨ha, _⟩
            exacts [(yOf a).2.1 ha, (yOf a).2.2 ha]
          have h1 := hglue_pullback (fun _ ↦ C_D) e hDadj
          have hιa : ι e (yOf a).1 = .inr (e, yOf a) := by simp [ι, (yOf a).2.1, (yOf a).2.2]
          have hιb : ι e (yOf b).1 = .inr (e, yOf b) := by simp [ι, (yOf b).2.1, (yOf b).2.2]
          have hFadj_ι : F.Adj (ι e (yOf a).1) (ι e (yOf b).1) := (embD e).map_rel_iff.mpr hDadj
          have hpair : (⟨s(ι e (yOf a).1, ι e (yOf b).1), hFadj_ι⟩ : F.edgeSet) =
              ⟨s(f a, f b), hFadj⟩ :=
            Subtype.ext (by dsimp only; rw [hιa, hιb, ← hyOf_spec a, ← hyOf_spec b])
          have h0 : c₂.get (ι e (yOf a).1) (ι e (yOf b).1) hFadj_ι = 0 := by
            change c₂ ⟨s(ι e (yOf a).1, ι e (yOf b).1), hFadj_ι⟩ = 0
            rw [hpair]; exact hget
          have hCD0 : C_D.get (yOf a).1 (yOf b).1 hDadj = 0 := h1.symm.trans h0
          have hι0a : ι e₀ (yOf a).1 = .inr (e₀, yOf a) := by
            simp [ι, (yOf a).2.1, (yOf a).2.2]
          have hι0b : ι e₀ (yOf b).1 = .inr (e₀, yOf b) := by
            simp [ι, (yOf b).2.1, (yOf b).2.2]
          have hne_bad : s((.inr (e₀, yOf a) : FV), .inr (e₀, yOf b)) ≠ badEdge := by
            rw [← hι0a, ← hι0b]; exact hι_ne_bad hne_uv
          have hF'0 : F'.Adj (.inr (e₀, yOf a)) (.inr (e₀, yOf b)) :=
            deleteEdges_adj.mpr ⟨⟨rfl, hDadj⟩, by rw [Set.mem_singleton_iff]; exact hne_bad⟩
          refine labelGraph_adj_iff_get.mpr ⟨hF'0, ?_⟩
          have hc_eq : c.get (.inr (e₀, yOf a)) (.inr (e₀, yOf b)) hF'0 =
              c.get (ι e₀ (yOf a).1) (ι e₀ (yOf b).1)
                (deleteEdges_adj.mpr ⟨(embD e₀).map_rel_iff.mpr hDadj,
                  by rw [Set.mem_singleton_iff]; exact hι_ne_bad hne_uv⟩) := by
            have hcongr : ∀ {p₁ p₂ q₁ q₂ : FV} (hp : p₁ = q₁) (hq : p₂ = q₂)
                (h1 : F'.Adj p₁ p₂) (h2 : F'.Adj q₁ q₂), c.get p₁ p₂ h1 = c.get q₁ q₂ h2 := by
              rintro _ _ _ _ rfl rfl _ _; rfl
            exact hcongr hι0a.symm hι0b.symm _ _
          rw [hc_eq]
          dsimp only [C_D] at hCD0
          rw [EdgeLabeling.get_mk, dite_eq_right hne_uv] at hCD0
          exact hCD0
      intro hRam
      exact (isEdgeRamsey₂_iff.mp hRam c₂).elim hc₂_noG hc₂_noK
    · intro hRam
      exact (isEdgeRamsey₂_iff.mp hRam c₁).elim hc₁_noG hc₁_K
  exact hF_not_GK ((hEq.isEdgeRamsey₂_iff F).mp hF_TK)

/-- **Theorem `thm:non-equivalentpairs` (c)** (`\label{thm:connectedG}`, `paper.tex:255`,
`826-852`): if `T` is a finite tree, `t ≥ 3`, and `G` is a finite connected graph not isomorphic
to `T`, then `(T, K_t) ≁ (G, K_t)`. -/
theorem thm_connectedG {t : ℕ} (ht : 3 ≤ t) {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V}
    (hT : T.IsTree) (hG_conn : G.Connected) (hne : IsEmpty (G ≃g T)) :
    ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) G (⊤ : SimpleGraph (Fin t)) := by
  classical
  have hW_pos : 1 ≤ Nat.card W := by have := hT.connected.nonempty; exact Nat.card_pos
  have hV_pos : 1 ≤ Nat.card V := by have := hG_conn.nonempty; exact Nat.card_pos
  by_cases hW1 : Nat.card W = 1
  · intro hEq
    have hSubW : Subsingleton W := (Nat.card_eq_one_iff_unique.mp hW1).1
    have hUnit_TK : (⊥ : SimpleGraph Unit).IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) :=
      isEdgeRamsey₂_iff.mpr fun _ ↦ Or.inl
        ⟨⟨⟨fun _ ↦ (), fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab.ne⟩,
          fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
    have hUnit_GK : (⊥ : SimpleGraph Unit).IsEdgeRamsey₂ G (⊤ : SimpleGraph (Fin t)) :=
      (hEq.isEdgeRamsey₂_iff (⊥ : SimpleGraph Unit)).mp hUnit_TK
    rcases isEdgeRamsey₂_iff.mp hUnit_GK (fun _ ↦ 1) with h | h
    · obtain ⟨f⟩ := h
      have hSubV : Subsingleton V := ⟨fun a b ↦ f.injective (Subsingleton.elim _ _)⟩
      let e : V ≃ W := ⟨fun _ ↦ hT.connected.nonempty.some, fun _ ↦ hG_conn.nonempty.some,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
      exact hne.false ⟨e, fun {a b} ↦ by simp [Subsingleton.elim a b]⟩
    · obtain ⟨g⟩ := h
      have hle := Fintype.card_le_of_injective g g.injective
      simp at hle; omega
  · by_cases hV1 : Nat.card V = 1
    · intro hEq
      have hSubV : Subsingleton V := (Nat.card_eq_one_iff_unique.mp hV1).1
      have hUnit_GK : (⊥ : SimpleGraph Unit).IsEdgeRamsey₂ G (⊤ : SimpleGraph (Fin t)) :=
        isEdgeRamsey₂_iff.mpr fun _ ↦ Or.inl
          ⟨⟨⟨fun _ ↦ (), fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab.ne⟩,
            fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
      have hUnit_TK : (⊥ : SimpleGraph Unit).IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) :=
        (hEq.isEdgeRamsey₂_iff (⊥ : SimpleGraph Unit)).mpr hUnit_GK
      rcases isEdgeRamsey₂_iff.mp hUnit_TK (fun _ ↦ 1) with h | h
      · obtain ⟨f⟩ := h
        have hSubW : Subsingleton W := ⟨fun a b ↦ f.injective (Subsingleton.elim _ _)⟩
        let e : V ≃ W := ⟨fun _ ↦ hT.connected.nonempty.some, fun _ ↦ hG_conn.nonempty.some,
          fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
        exact hne.false ⟨e, fun {a b} ↦ by simp [Subsingleton.elim a b]⟩
      · obtain ⟨g⟩ := h
        have hle := Fintype.card_le_of_injective g g.injective
        simp at hle; omega
    · by_cases hW2 : Nat.card W = 2
      · by_cases hV2 : Nat.card V = 2
        · exact ((iso_of_connected_card_two hT.connected hG_conn hW2 hV2).elim
            fun e ↦ hne.false e).elim
        · exact not_areRamseyEquiv_of_card_two_and_three_le ht hT.connected hG_conn hW2 (by omega)
      · by_cases hV2 : Nat.card V = 2
        · intro hEq
          exact not_areRamseyEquiv_of_card_two_and_three_le ht hG_conn hT.connected hV2
            (by omega) hEq.symm
        · by_cases hGT : G ⊑ T
          · obtain ⟨hG_tree, hnotTG⟩ :=
              isTree_and_not_isContained_of_isContained_isTree hT hG_conn hne hGT
            intro hEq
            exact not_areRamseyEquiv_of_not_isContained ht hG_tree (by omega) hT.connected
              hnotTG hEq.symm
          · exact not_areRamseyEquiv_of_not_isContained ht hT (by omega) hG_conn hGT

end ConnectedPartner

end Papers.arxiv_2206_03898
