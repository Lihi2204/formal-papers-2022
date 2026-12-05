module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11505.Growing
public import Papers.arxiv_2201_11505.PetersenTwoHandles

import Mathlib.Tactic.FinCases

/-!
# Characterization of Pentagraphs Containing $\mathcal{P}^2$ (Theorem `P-2`)

Formalization of Theorem `P-2` of Maria Chudnovsky and Paul Seymour, *Proof of a conjecture of
Plummer and Zha* (`arXiv:2201.11505`, lines 434–747 of `main.tex`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_11505.IsInSomeSide`: membership of a neighborhood set in one of the four
  sides $\{1,2,3\}, \{3,4,5\}, \{5,6,7\}, \{7,8,1\}$ of an embedded $\mathcal{P}^2$.
- `Papers.arxiv_2201_11505.IsPentagraph.iso_petersen_le_two_or_cutset`: every finite pentagraph
  containing an induced subgraph isomorphic to $\mathcal{P}^2$ (`petersenTwo`) is isomorphic to
  `SimpleGraph.petersenGraph`, `petersenZero`, `petersenOne`, or `petersenTwo`, or admits a
  $P_3$-cutset or a strong parity star-cutset (`P-2`).

## Source correspondence

All references are to `main.tex` (`arXiv:2201.11505`):
- Lines 434–466: reduction via `growing` and `P-1`, sides of $H$, minimal connected exterior
  subgraph $F$ (chosen minimal with $N_H(F)$ neither a clique nor contained in a side, which holds
  for every component of $G \setminus V(H)$ since $G$ admits neither a clique cutset nor a
  $P_3$-cutset), minimal-interior path $P$, symmetry normalization, and path $Q$.
- Lines 469–595: Steps (1), (2), and (3).
- Lines 599–747: $1$-$3$ handles, maximal $D$, strong parity star-cutset exclusion, Step (4), and
  9-case elimination (in `Papers.arxiv_2201_11505.PetersenTwoHandles`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

/-! ### 1. Sides of $\mathcal{P}^2$, Minimal Exterior $F$, and Path Interior Connectedness -/

section SidesAndMinimalF

variable {V : Type*} {G : SimpleGraph V}

/-- A subset `N` of `Set.range g` lies in one of the four *sides* `{g 0, g 1, g 2}`,
`{g 2, g 3, g 4}`, `{g 4, g 5, g 6}`, `{g 6, g 7, g 0}` of `g : petersenTwoModel ↪g G`. -/
def IsInSomeSide (g : petersenTwoModel ↪g G) (N : Set V) : Prop :=
  N ⊆ {g 0, g 1, g 2} ∨ N ⊆ {g 2, g 3, g 4} ∨ N ⊆ {g 4, g 5, g 6} ∨ N ⊆ {g 6, g 7, g 0}

private lemma isInSomeSide_comp_rot (g : petersenTwoModel ↪g G) (k : Fin 4) (N : Set V) :
    IsInSomeSide ((petersenTwoModelRot k).toEmbedding.trans g) N ↔ IsInSomeSide g N := by
  have hval : ∀ i : Fin 8, ((petersenTwoModelRot k).toEmbedding.trans g) i =
      g (petersenTwoModelRot k i) := fun _ ↦ rfl
  simp only [IsInSomeSide, hval, petersenTwoModelRot_apply]
  fin_cases k <;> simp only [Fin.isValue, Fin.reduceAdd] <;> tauto

private lemma isInSomeSide_comp_refl02 (g : petersenTwoModel ↪g G) (N : Set V) :
    IsInSomeSide (petersenTwoModelRefl02.toEmbedding.trans g) N ↔ IsInSomeSide g N := by
  have hval : ∀ i : Fin 8, (petersenTwoModelRefl02.toEmbedding.trans g) i = g (2 - i) := fun i ↦ by
    change g (petersenTwoModelRefl02 i) = g (2 - i)
    rw [petersenTwoModelRefl02_apply]
  have h0 : ({g 2, g 1, g 0} : Set V) = {g 0, g 1, g 2} := by ext x; simp; tauto
  have h1 : ({g 0, g 7, g 6} : Set V) = {g 6, g 7, g 0} := by ext x; simp; tauto
  have h2 : ({g 6, g 5, g 4} : Set V) = {g 4, g 5, g 6} := by ext x; simp; tauto
  have h3 : ({g 4, g 3, g 2} : Set V) = {g 2, g 3, g 4} := by ext x; simp; tauto
  simp only [IsInSomeSide, hval]
  change (N ⊆ {g 2, g 1, g 0} ∨ N ⊆ {g 0, g 7, g 6} ∨ N ⊆ {g 6, g 5, g 4} ∨
    N ⊆ {g 4, g 3, g 2}) ↔ _
  rw [h0, h1, h2, h3]; tauto

private lemma range_comp_iso_p2 (σ : petersenTwoModel ≃g petersenTwoModel)
    (g : petersenTwoModel ↪g G) : Set.range (σ.toEmbedding.trans g) = Set.range g := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩

private lemma not_isInSomeSide_of_mem_0_3 (g : petersenTwoModel ↪g G) {N : Set V}
    (h0 : g 0 ∈ N) (h3 : g 3 ∈ N) : ¬ IsInSomeSide g N := by
  rintro (h | h | h | h)
  · rcases h h3 with h' | h' | h' <;> exact absurd (g.injective h') (by decide)
  · rcases h h0 with h' | h' | h' <;> exact absurd (g.injective h') (by decide)
  · rcases h h0 with h' | h' | h' <;> exact absurd (g.injective h') (by decide)
  · rcases h h3 with h' | h' | h' <;> exact absurd (g.injective h') (by decide)

private lemma not_isInSomeSide_of_mem_0_2_k (g : petersenTwoModel ↪g G) {N : Set V}
    {k : Fin 8} (hk : k = 3 ∨ k = 4 ∨ k = 5) (h0 : g 0 ∈ N) (h2 : g 2 ∈ N) (hkN : g k ∈ N) :
    ¬ IsInSomeSide g N := by
  rintro (h | h | h | h)
  · rcases h hkN with h' | h' | h' <;> rcases hk with rfl | rfl | rfl <;>
      exact absurd (g.injective h') (by decide)
  · rcases h h0 with h' | h' | h' <;> exact absurd (g.injective h') (by decide)
  · rcases h h0 with h' | h' | h' <;> exact absurd (g.injective h') (by decide)
  · rcases h h2 with h' | h' | h' <;> exact absurd (g.injective h') (by decide)

private lemma exists_step_out {S : Set V} {a b : V} (q : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u v : V, u ∈ S ∧ v ∉ S ∧ G.Adj u v ∧ v ∈ q.support := by
  induction q with
  | nil => exact absurd ha hb
  | @cons x y _ hxy r ih =>
    by_cases hy : y ∈ S
    · obtain ⟨u, v, hu, hv, huv, hvq⟩ := ih hy hb
      exact ⟨u, v, hu, hv, huv, List.mem_cons_of_mem _ hvq⟩
    · exact ⟨x, y, ha, hy, hxy, List.mem_cons_of_mem _ r.start_mem_support⟩

/-- If `C` is a connected component of `G.induce V_Hᶜ` whose neighborhood in `V_H` is contained in
`S ⊆ V_H` with `y ∈ V_H \ S`, then `G.induce Sᶜ` is disconnected. -/
private lemma not_preconnected_of_comp_nbr_subset {V_H S : Set V} {w₀ y : V} (hw₀ : w₀ ∉ V_H)
    (hSsub : S ⊆ V_H) (hyV : y ∈ V_H) (hyS : y ∉ S)
    (hnbr : {u ∈ V_H | ∃ c ∈ Subtype.val ''
      ((G.induce V_Hᶜ).connectedComponentMk ⟨w₀, hw₀⟩).supp, G.Adj u c} ⊆ S) :
    ¬ (G.induce Sᶜ).Preconnected := by
  let C := (G.induce V_Hᶜ).connectedComponentMk ⟨w₀, hw₀⟩
  let F₀ : Set V := Subtype.val '' C.supp
  obtain ⟨hF₀sub, hantiF₀⟩ := isAnticomplete_connectedComponent_compl C
  have hw₀F : w₀ ∈ F₀ := ⟨⟨w₀, hw₀⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
  have hw₀S : w₀ ∈ Sᶜ := fun h ↦ hw₀ (hSsub h)
  intro hpre
  obtain ⟨q⟩ := hpre ⟨w₀, hw₀S⟩ ⟨y, hyS⟩
  let q' : G.Walk w₀ y := q.map (Embedding.induce Sᶜ).toHom
  have hy_notF : y ∉ F₀ := fun hyF ↦ (hF₀sub hyF) hyV
  obtain ⟨u, v, huF, hvF, huv, hvq⟩ := exists_step_out q' hw₀F hy_notF
  have hvS : v ∈ Sᶜ := by
    have h1 : q'.support = q.support.map (Embedding.induce Sᶜ).toHom := Walk.support_map _ _
    have hvq' : v ∈ q.support.map (Embedding.induce Sᶜ).toHom := h1 ▸ hvq
    rw [List.mem_map] at hvq'
    rcases hvq' with ⟨z, _, rfl⟩
    exact z.2
  by_cases hvV : v ∈ V_H
  · exact hvS (hnbr ⟨hvV, u, huF, huv.symm⟩)
  · exact (isAnticomplete_iff.mp hantiF₀).2 huF ⟨hvV, hvF⟩ huv

/-- In a finite pentagraph with no $P_3$-cutset and no clique cutset, if `Set.range g ≠ Set.univ`,
there exists a minimum-cardinality nonempty connected subset `F ⊆ (Set.range g)ᶜ` whose
neighborhood in `Set.range g` is neither a clique nor contained in a side of `g`. -/
private lemma exists_min_connected_F [Finite V] (hG : IsPentagraph G)
    (hno_p3 : ¬ HasP3Cutset G) (hno_cl : ¬ HasCliqueCutset G)
    (g : petersenTwoModel ↪g G) (hne : Set.range g ≠ Set.univ) :
    ∃ F : Set V, F ⊆ (Set.range g)ᶜ ∧ F.Nonempty ∧ (G.induce F).Preconnected ∧
      ¬ IsInSomeSide g {u ∈ Set.range g | ∃ x ∈ F, G.Adj u x} ∧
      ¬ G.IsClique {u ∈ Set.range g | ∃ x ∈ F, G.Adj u x} ∧
      ∀ F' : Set V, F' ⊆ (Set.range g)ᶜ → F'.Nonempty → (G.induce F').Preconnected →
        ¬ IsInSomeSide g {u ∈ Set.range g | ∃ x ∈ F', G.Adj u x} →
        ¬ G.IsClique {u ∈ Set.range g | ∃ x ∈ F', G.Adj u x} → F.ncard ≤ F'.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∉ Set.range g := by
    by_contra! h; apply hne; ext x; simp [h x]
  let C := (G.induce (Set.range g)ᶜ).connectedComponentMk ⟨w₀, hw₀⟩
  let F₀ : Set V := Subtype.val '' C.supp
  let N₀ : Set V := {u ∈ Set.range g | ∃ x ∈ F₀, G.Adj u x}
  have hF₀sub : F₀ ⊆ (Set.range g)ᶜ := (isAnticomplete_connectedComponent_compl C).1
  have hF₀ne : F₀.Nonempty := ⟨w₀, ⟨w₀, hw₀⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
  have hF₀conn : (G.induce F₀).Preconnected := by
    rintro ⟨a, ⟨a', ha', rfl⟩⟩ ⟨b, ⟨b', hb', rfl⟩⟩
    obtain ⟨w⟩ := ConnectedComponent.exact (ha'.trans hb'.symm)
    refine ⟨(w.map (Embedding.induce (Set.range g)ᶜ).toHom).induce F₀ fun z hz ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨c, hc, rfl⟩
    have hreach : (G.induce (Set.range g)ᶜ).Reachable a' c := ⟨w.takeUntil c hc⟩
    exact ⟨c, (ConnectedComponent.sound hreach.symm).trans ha', rfl⟩
  have hN₀_not_cl : ¬ G.IsClique N₀ := by
    intro hcl
    have hex_y : ∃ y ∈ Set.range g, y ∉ N₀ := by
      by_contra! hall
      have h0 : g 0 ∈ N₀ := hall (g 0) ⟨0, rfl⟩
      have h1 : g 1 ∈ N₀ := hall (g 1) ⟨1, rfl⟩
      have h2 : g 2 ∈ N₀ := hall (g 2) ⟨2, rfl⟩
      rcases hG.eq_or_eq_or_eq_of_isClique hcl h0 h1 h2 with h | h | h <;>
        exact absurd (g.injective h) (by decide)
    obtain ⟨y, hyV, hyN⟩ := hex_y
    have hdisc := not_preconnected_of_comp_nbr_subset hw₀ (S := N₀) (fun _ hx ↦ hx.1) hyV hyN
      subset_rfl
    exact hno_cl (hasCliqueCutset_iff.mpr ⟨N₀, isCliqueCutset_iff.mpr ⟨hcl, hdisc⟩⟩)
  have hN₀_not_side : ¬ IsInSomeSide g N₀ := by
    have hside : ∀ a b c d : Fin 8, a ≠ c → petersenTwoModel.Adj a b →
        petersenTwoModel.Adj b c → ¬ petersenTwoModel.Adj a c →
        d ≠ a → d ≠ b → d ≠ c → N₀ ⊆ {g a, g b, g c} → False := by
      intro a b c d hac hab hbc hn_ac hda hdb hdc hsub
      have hdisc := not_preconnected_of_comp_nbr_subset hw₀
        (by rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩) ⟨d, rfl⟩
        (by rintro (h | h | h) <;> [exact hda (g.injective h); exact hdb (g.injective h);
              exact hdc (g.injective h)]) hsub
      exact hno_p3 (hasP3Cutset_iff_exists_triple.mpr ⟨g a, g b, g c, g.injective.ne hac,
        g.map_adj_iff.mpr hab, g.map_adj_iff.mpr hbc, fun h ↦ hn_ac (g.map_adj_iff.mp h), hdisc⟩)
    rintro (h | h | h | h)
    · exact hside 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h
    · exact hside 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h
    · exact hside 4 5 6 0 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h
    · exact hside 6 7 0 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h
  let good (F : Set V) : Prop :=
    F ⊆ (Set.range g)ᶜ ∧ F.Nonempty ∧ (G.induce F).Preconnected ∧
      ¬ IsInSomeSide g {u ∈ Set.range g | ∃ x ∈ F, G.Adj u x} ∧
      ¬ G.IsClique {u ∈ Set.range g | ∃ x ∈ F, G.Adj u x}
  let fam : Finset (Finset V) := Finset.univ.filter (fun F ↦ good (F : Set V))
  have hfam_ne : fam.Nonempty := by
    refine ⟨F₀.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Set.coe_toFinset]
    exact ⟨hF₀sub, hF₀ne, hF₀conn, hN₀_not_side, hN₀_not_cl⟩
  obtain ⟨Ffin, hFfin_mem, hFfin_min⟩ := Finset.exists_min_image fam Finset.card hfam_ne
  obtain ⟨hFsub, hFne, hFconn, hFns, hFnc⟩ := (Finset.mem_filter.mp hFfin_mem).2
  refine ⟨(Ffin : Set V), hFsub, hFne, hFconn, hFns, hFnc,
    fun F' h1 h2 h3 h4 h5 ↦ ?_⟩
  have hmem : F'.toFinset ∈ fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Set.coe_toFinset]; exact ⟨h1, h2, h3, h4, h5⟩
  have hle := hFfin_min F'.toFinset hmem
  rw [Set.ncard_coe_finset, ← Set.ncard_coe_finset F'.toFinset, Set.coe_toFinset] at *
  exact hle

/-- The second vertex of any walk of length at least $2$ lies in its interior. -/
private lemma snd_mem_interiorVerts {u v : V} {p : G.Walk u v} (h2 : 2 ≤ p.length) :
    p.snd ∈ interiorVerts p := by
  cases p with
  | nil => simp at h2
  | cons _ q =>
    cases q with
    | nil => simp at h2
    | cons _ r =>
      rw [mem_interiorVerts_iff, Walk.support_cons, List.tail_cons, Walk.support_cons,
        List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]
      exact List.mem_cons_self

/-- The penultimate vertex of any walk of length at least $2$ lies in its interior. -/
private lemma penultimate_mem_interiorVerts {u v : V} {p : G.Walk u v} (h2 : 2 ≤ p.length) :
    p.penultimate ∈ interiorVerts p := by
  have h := snd_mem_interiorVerts (p := p.reverse) (by simpa using h2)
  simpa [Walk.snd_reverse] using h

/-- The interior vertices of a simple path of length at least $2$ induce a connected subgraph. -/
private lemma preconnected_interiorVerts_of_isPath {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (h2 : 2 ≤ p.length) : (G.induce (interiorVerts p)).Preconnected := by
  classical
  cases p with
  | nil => simp at h2
  | @cons _ w _ h₁ q =>
    have hq1 : 1 ≤ q.length := by simp at h2; omega
    have hw_ne_v : w ≠ v := by
      intro h; subst h
      have h0 : q.length = 0 := Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp.of_cons)
      omega
    have hw_int : w ∈ interiorVerts (Walk.cons h₁ q) :=
      mem_interiorVerts_of_mem_support_ne hp (List.mem_cons_of_mem _ q.start_mem_support)
        h₁.ne.symm hw_ne_v
    have hto_w : ∀ x : (interiorVerts (Walk.cons h₁ q) : Set V),
        (G.induce (interiorVerts (Walk.cons h₁ q))).Reachable ⟨w, hw_int⟩ x := by
      rintro ⟨x, hx⟩
      obtain ⟨hxsupp, hxu, hxv⟩ := (mem_interiorVerts_iff_of_isPath hp).mp hx
      have hxq : x ∈ q.support := (List.mem_cons.mp hxsupp).resolve_left hxu
      let r := q.takeUntil x hxq
      have hrsub : ∀ z ∈ r.support, z ∈ interiorVerts (Walk.cons h₁ q) := by
        intro z hz
        have hzq : z ∈ q.support := Walk.support_takeUntil_subset_support q hxq hz
        have hzu : z ≠ u := fun heq ↦
          (List.nodup_cons.mp hp.support_nodup).1 (heq ▸ hzq)
        have hzv : z ≠ v := by
          intro heq; subst heq
          have hspec := q.take_spec hxq
          let q₂ := q.dropUntil x hxq
          have hq₂ne : 1 ≤ q₂.length := by
            by_contra! h0
            exact hxv (Walk.eq_of_length_eq_zero (by omega : q₂.length = 0))
          have hvtail : z ∈ q₂.support.tail := by
            cases hq₂c : q₂ with
            | nil => simp [hq₂c] at hq₂ne
            | cons _ s => simp [Walk.support_cons]
          have hnd := (hspec ▸ hp.of_cons).support_nodup
          rw [Walk.support_append, List.nodup_append] at hnd
          exact hnd.2.2 z hz z hvtail rfl
        exact mem_interiorVerts_of_mem_support_ne hp (List.mem_cons_of_mem _ hzq) hzu hzv
      exact ⟨r.induce (interiorVerts (Walk.cons h₁ q)) hrsub⟩
    intro a b
    exact (hto_w a).symm.trans (hto_w b)

/-- The union of two connected induced subgraphs joined by an edge is connected. -/
private lemma preconnected_union_of_adj {A B : Set V} {a b : V}
    (hA : (G.induce A).Preconnected) (hB : (G.induce B).Preconnected)
    (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :
    (G.induce (A ∪ B)).Preconnected := by
  let homA : G.induce A →g G.induce (A ∪ B) := ⟨fun x ↦ ⟨x.1, Or.inl x.2⟩, fun h ↦ h⟩
  let homB : G.induce B →g G.induce (A ∪ B) := ⟨fun x ↦ ⟨x.1, Or.inr x.2⟩, fun h ↦ h⟩
  have rab : (G.induce (A ∪ B)).Reachable ⟨a, Or.inl ha⟩ ⟨b, Or.inr hb⟩ :=
    SimpleGraph.Adj.reachable hab
  have hto_a : ∀ x : (A ∪ B : Set V), (G.induce (A ∪ B)).Reachable x ⟨a, Or.inl ha⟩ := by
    rintro ⟨x, hxA | hxB⟩
    · exact (hA ⟨x, hxA⟩ ⟨a, ha⟩).map homA
    · exact ((hB ⟨x, hxB⟩ ⟨b, hb⟩).map homB).trans rab.symm
  intro x y
  exact (hto_a x).trans (hto_a y).symm

end SidesAndMinimalF

/-! ### 2. Minimal-Interior Path $P$ Inside $F$ -/

section MinimalPathInF

variable {V : Type*} {G : SimpleGraph V}

private lemma adj_start_of_minimal_walk_in_F (hG : IsPentagraph G) {V_H F : Set V}
    {s t v : V} (hs : s ∈ V_H) (ht : t ∈ V_H) (hv : v ∈ V_H) (hvs_ne : v ≠ s) (hvt_ne : v ≠ t)
    {P : G.Walk s t} (hP : P.IsPath) (hlen : 3 ≤ P.length) (hint : interiorVerts P ⊆ F)
    (hmin : ∀ (s' t' : V) (P' : G.Walk s' t'),
      s' ∈ V_H → t' ∈ V_H → s' ≠ t' → ¬ G.Adj s' t' →
      interiorVerts P' ⊆ F → P.length ≤ P'.length)
    {x : V} (hx : x ∈ interiorVerts P) (hvx : G.Adj v x) : G.Adj v s := by
  classical
  by_contra hvs
  obtain ⟨hxsupp, _, hxt⟩ := (mem_interiorVerts_iff_of_isPath hP).mp hx
  let q₁ := P.takeUntil x hxsupp
  let q₂ := P.dropUntil x hxsupp
  have hspec : q₁.append q₂ = P := P.take_spec hxsupp
  have hsum : q₁.length + q₂.length = P.length := by rw [← Walk.length_append, hspec]
  have hq₂pos : 1 ≤ q₂.length := by
    by_contra! h0; exact hxt (Walk.eq_of_length_eq_zero (by omega : q₂.length = 0))
  let W₁ : G.Walk s v := q₁.concat hvx.symm
  have hW₁int : interiorVerts W₁ ⊆ F := by
    intro y hy
    rw [mem_interiorVerts_iff, Walk.support_concat, List.tail_append_of_ne_nil
      (Walk.support_ne_nil q₁), List.dropLast_concat] at hy
    have hyq₁ : y ∈ q₁.support := List.mem_of_mem_tail hy
    have hys : y ≠ s := fun heq ↦
      (hP.takeUntil hxsupp).start_notMem_tail_support (by simpa [q₁, heq] using hy)
    have hyt : y ≠ t := by
      intro heq
      have hqt_mem : t ∈ q₂.support.tail := by
        cases hq₂c : q₂ with
        | nil => simp [hq₂c] at hq₂pos
        | cons _ _ => simp [Walk.support_cons]
      have hnd := (hspec ▸ hP).support_nodup
      rw [Walk.support_append, List.nodup_append] at hnd
      exact hnd.2.2 t (heq ▸ hyq₁) t hqt_mem rfl
    exact hint (mem_interiorVerts_of_mem_support_ne hP
      (Walk.support_takeUntil_subset_support P hxsupp hyq₁) hys hyt)
  have hmin₁ := hmin s v W₁ hs hv hvs_ne.symm (fun h ↦ hvs h.symm) hW₁int
  rw [Walk.length_concat] at hmin₁
  have hq₂1 : q₂.length = 1 := by omega
  have hxt_adj : G.Adj x t := Walk.adj_of_length_eq_one hq₂1
  have hnvt : ¬ G.Adj v t := hG.not_adj_of_commonNeighbor hvx hxt_adj
  let W₂ : G.Walk v t := Walk.cons hvx q₂
  have hW₂int : interiorVerts W₂ ⊆ F := by
    intro y hy
    have hq₂eq : q₂ = Walk.cons hxt_adj Walk.nil := by
      cases hq₂c : q₂ with
      | nil => simp [hq₂c] at hq₂1
      | cons _ r => cases r with | nil => rfl | cons _ _ => simp [hq₂c] at hq₂1
    have hyx : y = x := by simpa [W₂, hq₂eq, mem_interiorVerts_iff] using hy
    exact hyx ▸ hint hx
  have hmin₂ := hmin v t W₂ hv ht hvt_ne hnvt hW₂int
  rw [Walk.length_cons, hq₂1] at hmin₂
  omega

private lemma not_adj_both_ends_of_isInducedPath' {s t v : V} {Q : G.Walk s t}
    (hQ : IsInducedPath Q) (hQ3 : 3 ≤ Q.length) (hv : v ∈ interiorVerts Q) :
    ¬ (G.Adj v s ∧ G.Adj v t) := by
  rintro ⟨hvs, hvt⟩
  rw [isInducedPath_iff] at hQ
  obtain ⟨hvsupp, hvs_ne, _⟩ := (mem_interiorVerts_iff_of_isPath hQ.1).mp hv
  have hst : s ≠ t := by
    rintro rfl
    cases Q with
    | nil => simp at hQ3
    | cons _ q => exact (List.nodup_cons.mp hQ.1.support_nodup).1 q.end_mem_support
  cases Q with
  | nil => simp at hQ3
  | @cons _ w₁ _ h₁ q =>
    have hed1 : s(s, v) ∈ (Walk.cons h₁ q).edges :=
      hQ.2.mem_edges (Walk.start_mem_support _) hvsupp hvs.symm
    have hvw₁ : v = w₁ := by simpa using hQ.1.eq_snd_of_mem_edges hed1
    subst hvw₁
    have hed2 : s(v, t) ∈ (Walk.cons h₁ q).edges :=
      hQ.2.mem_edges hvsupp (Walk.end_mem_support _) hvt
    rw [Walk.edges_cons, List.mem_cons] at hed2
    have hed2_q : s(v, t) ∈ q.edges := hed2.resolve_left fun h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨hvs', _⟩ | ⟨_, hts⟩
      · exact hvs_ne hvs'
      · exact hst hts.symm
    cases q with
    | nil => simp at hQ3
    | @cons _ w₂ _ h₂ r =>
      have htw₂ : t = w₂ := by simpa using hQ.1.of_cons.eq_snd_of_mem_edges hed2_q
      subst htw₂
      cases r with
      | nil => simp at hQ3
      | @cons _ _ _ _ r' =>
        have hnd := hQ.1.of_cons.of_cons.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 r'.end_mem_support

/-- Minimal-length induced path `P` between two nonadjacent vertices `s, t ∈ V_H` with interior in
a connected exterior subset `F ⊆ V_Hᶜ` whose neighborhood `N_H(F)` is not a clique. -/
private lemma exists_min_path_in_F (hG : IsPentagraph G) {V_H F : Set V}
    (hFsub : F ⊆ V_Hᶜ) (hFconn : (G.induce F).Preconnected)
    (hdeg1 : ∀ v ∉ V_H, ∀ x ∈ V_H, ∀ y ∈ V_H, G.Adj v x → G.Adj v y → x = y)
    (hnot_cl : ¬ G.IsClique {u ∈ V_H | ∃ x ∈ F, G.Adj u x}) :
    ∃ (s t : V) (hs : s ∈ V_H) (ht : t ∈ V_H), s ≠ t ∧ ¬ G.Adj s t ∧
      ¬ IsLinked (G.induce V_H) ⟨s, hs⟩ ⟨t, ht⟩ ∧
      ∃ P : G.Walk s t, IsInducedPath P ∧ 3 ≤ P.length ∧ interiorVerts P ⊆ F ∧
        ∀ v ∈ V_H, v ≠ s → v ≠ t → (∃ x ∈ interiorVerts P, G.Adj v x) →
          G.Adj v s ∧ G.Adj v t := by
  rw [SimpleGraph.isClique_iff] at hnot_cl
  unfold Set.Pairwise at hnot_cl; push Not at hnot_cl
  rcases hnot_cl with ⟨s₀, ⟨hs₀, a₀, ha₀, hs₀a₀⟩, t₀, ⟨ht₀, b₀, hb₀, ht₀b₀⟩, hne₀, hnadj₀⟩
  obtain ⟨P₀, _, _, hP₀int⟩ := exists_isInducedPath_interior_subset F hne₀ hnadj₀ ha₀ hb₀
    hs₀a₀ ht₀b₀.symm (hFconn ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩)
  let L : Set ℕ := {n : ℕ | ∃ (s' t' : V) (P' : G.Walk s' t'),
    s' ∈ V_H ∧ t' ∈ V_H ∧ s' ≠ t' ∧ ¬ G.Adj s' t' ∧ interiorVerts P' ⊆ F ∧ P'.length = n}
  have hL : L.Nonempty := ⟨P₀.length, s₀, t₀, P₀, hs₀, ht₀, hne₀, hnadj₀, hP₀int, rfl⟩
  obtain ⟨s, t, P₁, hs, ht, hst, hnadj, hP₁int, hlen₁⟩ := Nat.sInf_mem hL
  obtain ⟨P, hP_ind, hP_le, _, hP_sub⟩ := exists_isInducedPath_of_walk P₁
  have hP_int : interiorVerts P ⊆ F := hP_sub.trans hP₁int
  have hP_min : ∀ (s' t' : V) (P' : G.Walk s' t'),
      s' ∈ V_H → t' ∈ V_H → s' ≠ t' → ¬ G.Adj s' t' →
      interiorVerts P' ⊆ F → P.length ≤ P'.length := fun s' t' P' hs' ht' hn' ha' hi' ↦
    (hP_le.trans hlen₁.le).trans (Nat.sInf_le ⟨s', t', P', hs', ht', hn', ha', hi', rfl⟩)
  have hP3 : 3 ≤ P.length := by
    have hP2 := two_le_length_of_isInducedPath_of_not_adj P hst hnadj
    by_contra! hlt
    obtain ⟨x, hxint, hsx, hxt⟩ := interiorVerts_length_two (by omega : P.length = 2)
    exact hst (hdeg1 x (hFsub (hP_int (hxint ▸ Set.mem_singleton x))) s hs t ht hsx.symm hxt)
  have hP_path : P.IsPath := (isInducedPath_iff.mp hP_ind).1
  have hnbr : ∀ v ∈ V_H, v ≠ s → v ≠ t → (∃ x ∈ interiorVerts P, G.Adj v x) →
      G.Adj v s ∧ G.Adj v t := by
    rintro v hv hvs hvt ⟨x, hx, hvx⟩
    refine ⟨adj_start_of_minimal_walk_in_F hG hs ht hv hvs hvt hP_path hP3 hP_int hP_min hx hvx, ?_⟩
    have hPrev_min : ∀ (s' t' : V) (P' : G.Walk s' t'),
        s' ∈ V_H → t' ∈ V_H → s' ≠ t' → ¬ G.Adj s' t' →
        interiorVerts P' ⊆ F → P.reverse.length ≤ P'.length := fun s' t' P' hs' ht' hn' ha' hi' ↦ by
      rw [Walk.length_reverse]; exact hP_min s' t' P' hs' ht' hn' ha' hi'
    exact adj_start_of_minimal_walk_in_F hG ht hs hv hvt hvs hP_path.reverse
      (by simpa using hP3) (by simpa using hP_int) hPrev_min (by simpa using hx) hvx
  have hnlink : ¬ IsLinked (G.induce V_H) ⟨s, hs⟩ ⟨t, ht⟩ := by
    rw [isLinked_iff]
    rintro ⟨_, _, Q₁, Q₂, hQ₁, hQ₂, hl₁, hl₂, hev, hodd⟩
    have hglue : ∀ Q : (G.induce V_H).Walk ⟨s, hs⟩ ⟨t, ht⟩,
        IsInducedPath Q → 3 ≤ Q.length → Even (P.length + Q.length) := by
      intro Q hQ hQ3
      let Q' : G.Walk s t := Q.map (Embedding.induce V_H).toHom
      have hQ' : IsInducedPath Q' := isInducedPath_map_embedding (Embedding.induce V_H) hQ
      have hQ'_len : Q'.length = Q.length := Walk.length_map _ _
      have hQ'int : interiorVerts Q' ⊆ V_H := by
        intro y hy
        have hys : y ∈ Q.support.map (Embedding.induce (G := G) V_H).toHom :=
          Walk.support_map _ _ ▸ mem_support_of_mem_interiorVerts hy
        rw [List.mem_map] at hys; rcases hys with ⟨w, _, rfl⟩; exact w.2
      have hanti : IsAnticomplete G (interiorVerts P) (interiorVerts Q') := by
        rw [isAnticomplete_iff]
        refine ⟨Set.disjoint_left.mpr fun z hzP hzQ ↦ hFsub (hP_int hzP) (hQ'int hzQ),
          fun x hxP y hyQ hxy ↦ ?_⟩
        obtain ⟨_, hys, hyt⟩ :=
          (mem_interiorVerts_iff_of_isPath (isInducedPath_iff.mp hQ').1).mp hyQ
        exact not_adj_both_ends_of_isInducedPath' hQ' (hQ'_len ▸ hQ3) hyQ
          (hnbr y (hQ'int hyQ) hys hyt ⟨x, hxP, hxy.symm⟩)
      have hevQ := hG.even_length_add_of_isInducedPath hP_ind hQ' (by omega)
        (by omega) (by omega) hanti
      rwa [hQ'_len] at hevQ
    have h1e := hglue Q₁ hQ₁ hl₁
    have h2e := hglue Q₂ hQ₂ hl₂
    rw [Nat.even_add] at h1e h2e
    exact (Nat.not_odd_iff_even.mpr (h2e.mp (h1e.mpr hev))) hodd
  exact ⟨s, t, hs, ht, hst, hnadj, hnlink, P, hP_ind, hP3, hP_int, hnbr⟩

end MinimalPathInF

/-! ### 3. Steps (1)–(3) and Contradiction under Exterior Degree $\le 1$ -/

section Steps123

variable {V : Type*} {G : SimpleGraph V}

/-- After symmetry normalization (`s = g 0`, `t = g 2`, `q_k ∈ {g 3, g 4, g 5}`), Steps (1), (2),
(3), and `petersenTwo_handle_contradiction` derive `False`. -/
private lemma contradiction_of_normalized_PQ [Finite V] (hG : IsPentagraph G)
    (hno_star : ¬ HasStrongParityStarCutset G) (g : petersenTwoModel ↪g G)
    (hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j)
    {F : Set V} (hFsub : F ⊆ (Set.range g)ᶜ)
    (hFmin : ∀ F' : Set V, F' ⊆ (Set.range g)ᶜ → F'.Nonempty → (G.induce F').Preconnected →
      ¬ IsInSomeSide g {u ∈ Set.range g | ∃ x ∈ F', G.Adj u x} →
      ¬ G.IsClique {u ∈ Set.range g | ∃ x ∈ F', G.Adj u x} → F.ncard ≤ F'.ncard)
    {P : G.Walk (g 0) (g 2)} (hP : IsInducedPath P) (hP3 : 3 ≤ P.length)
    (hPint : interiorVerts P ⊆ F)
    (hP_no_rest : ∀ i : Fin 8, i ≠ 0 → i ≠ 1 → i ≠ 2 → ∀ x ∈ interiorVerts P, ¬ G.Adj (g i) x)
    {q₁ : V} {k : Fin 8} (hq₁P : q₁ ∈ interiorVerts P) (hk : k = 3 ∨ k = 4 ∨ k = 5)
    {Q : G.Walk q₁ (g k)} (hQ : IsInducedPath Q) (hQ2 : 2 ≤ Q.length)
    (hQint : interiorVerts Q ⊆ F \ interiorVerts P)
    (hQ_no_rest : ∀ i ∈ ({3, 4, 5, 6, 7} : Set (Fin 8)), i ≠ k →
      ∀ x ∈ interiorVerts Q, ¬ G.Adj (g i) x) : False := by
  have hQnotnil : ¬ Q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hPnotnil : ¬ P.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hQsnd_int : Q.snd ∈ interiorVerts Q := snd_mem_interiorVerts hQ2
  have hQpen_int : Q.penultimate ∈ interiorVerts Q := penultimate_mem_interiorVerts hQ2
  have hPsnd_int : P.snd ∈ interiorVerts P := snd_mem_interiorVerts (by omega)
  have hPpen_int : P.penultimate ∈ interiorVerts P := penultimate_mem_interiorVerts (by omega)
  -- F = interiorVerts P ∪ interiorVerts Q.
  have hPQ_conn : (G.induce (interiorVerts P ∪ interiorVerts Q)).Preconnected :=
    preconnected_union_of_adj (preconnected_interiorVerts_of_isPath (isInducedPath_iff.mp hP).1
      (by omega)) (preconnected_interiorVerts_of_isPath (isInducedPath_iff.mp hQ).1 hQ2)
      hq₁P hQsnd_int (Q.adj_snd hQnotnil)
  have hPQ_sub : interiorVerts P ∪ interiorVerts Q ⊆ F :=
    Set.union_subset hPint (hQint.trans Set.sdiff_subset)
  have hF_eq : interiorVerts P ∪ interiorVerts Q = F := by
    have hN0 : g 0 ∈ {u ∈ Set.range g | ∃ x ∈ interiorVerts P ∪ interiorVerts Q, G.Adj u x} :=
      ⟨⟨0, rfl⟩, P.snd, Or.inl hPsnd_int, P.adj_snd hPnotnil⟩
    have hN2 : g 2 ∈ {u ∈ Set.range g | ∃ x ∈ interiorVerts P ∪ interiorVerts Q, G.Adj u x} :=
      ⟨⟨2, rfl⟩, P.penultimate, Or.inl hPpen_int, (P.adj_penultimate hPnotnil).symm⟩
    have hNk : g k ∈ {u ∈ Set.range g | ∃ x ∈ interiorVerts P ∪ interiorVerts Q, G.Adj u x} :=
      ⟨⟨k, rfl⟩, Q.penultimate, Or.inr hQpen_int, (Q.adj_penultimate hQnotnil).symm⟩
    have hle := hFmin (interiorVerts P ∪ interiorVerts Q) (hPQ_sub.trans hFsub)
      ⟨q₁, Or.inl hq₁P⟩ hPQ_conn (not_isInSomeSide_of_mem_0_2_k g hk hN0 hN2 hNk)
      (fun hcl ↦ (by decide : ¬ petersenTwoModel.Adj 0 2)
        (g.map_adj_iff.mp (hcl hN0 hN2 (g.injective.ne (by decide)))))
    exact Set.eq_of_subset_of_ncard_le hPQ_sub hle F.toFinite
  have hF_no_rest : ∀ i ∈ ({3, 4, 5, 6, 7} : Set (Fin 8)), i ≠ k → ∀ x ∈ F, ¬ G.Adj (g i) x := by
    intro i hi hik x hxF
    rw [← hF_eq] at hxF
    rcases hxF with hxP | hxQ
    · have hi012 : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
      exact hP_no_rest i hi012.1 hi012.2.1 hi012.2.2 x hxP
    · exact hQ_no_rest i hi hik x hxQ
  have hlen3_F : ∀ {i j : Fin 8} {p : G.Walk (g i) (g j)}, IsInducedPath p → 2 ≤ p.length →
      interiorVerts p ⊆ F → 3 ≤ p.length := by
    intro i j p hp h2 hint
    by_contra! hlt
    obtain ⟨a, ha, hia, haj⟩ := interiorVerts_length_two (by omega : p.length = 2)
    exact (hp.ne_and_not_adj_of_two_le_length h2).1
      (congrArg g (hdeg1 a (hFsub (hint (ha ▸ Set.mem_singleton a))) i j hia.symm haj))
  have hFconn : (G.induce F).Preconnected := hF_eq ▸ hPQ_conn
  -- Step (1): k = 3.
  have hk3 : k = 3 := by
    rcases hk with rfl | rfl | rfl
    · rfl
    · exfalso
      obtain ⟨R, hR, hR2, hRint⟩ := exists_isInducedPath_interior_subset F
        (g.injective.ne (by decide))
        (fun h ↦ (by decide : ¬ petersenTwoModel.Adj 0 4) (g.map_adj_iff.mp h))
        (hPint hPsnd_int) (hQint hQpen_int).1 (P.adj_snd hPnotnil) (Q.adj_penultimate hQnotnil)
        (hFconn ⟨P.snd, hPint hPsnd_int⟩ ⟨Q.penultimate, (hQint hQpen_int).1⟩)
      have hR3 := hlen3_F hR hR2 hRint
      obtain ⟨Q₁, hQ₁, hQ₁l, _, hQ₁i⟩ := exists_model_induced_path g
        (by decide : isModelInducedPath 0 [7, 3, 4] 4 = true)
      obtain ⟨Q₂, hQ₂, hQ₂l, _, hQ₂i⟩ := exists_model_induced_path g
        (by decide : isModelInducedPath 0 [7, 6, 5, 4] 4 = true)
      have hQ₁l' : Q₁.length = 3 := hQ₁l
      have hQ₂l' : Q₂.length = 4 := hQ₂l
      have hanti : ∀ {W : G.Walk (g 0) (g 4)},
          (∀ z ∈ interiorVerts W, ∃ j ∈ ({3, 5, 6, 7} : Set (Fin 8)), z = g j) →
          IsAnticomplete G (interiorVerts R) (interiorVerts W) := by
        intro W hW; rw [isAnticomplete_iff]
        refine ⟨Set.disjoint_left.mpr fun z hzR hzW ↦ by
          obtain ⟨j, _, rfl⟩ := hW z hzW; exact hFsub (hRint hzR) ⟨j, rfl⟩,
          fun a haR b hbW hab ↦ ?_⟩
        obtain ⟨j, hj, rfl⟩ := hW b hbW
        rcases hj with rfl | rfl | rfl | rfl <;>
          exact hF_no_rest _ (by simp) (by decide) a (hRint haR) hab.symm
      exact hG.false_of_two_induced_paths hR hQ₁ hQ₂ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (hanti fun z hz ↦ by
          obtain ⟨j, hj, rfl⟩ := hQ₁i z hz
          have : j = 7 ∨ j = 3 := by
            have := List.all_eq_true.mp (by decide : [7, 3, 4].dropLast.all
              (fun m : Fin 8 ↦ decide (m = 7 ∨ m = 3)) = true) j hj
            exact of_decide_eq_true this
          rcases this with rfl | rfl <;> exact ⟨_, by simp, rfl⟩)
        (hanti fun z hz ↦ by
          obtain ⟨j, hj, rfl⟩ := hQ₂i z hz
          have : j = 7 ∨ j = 6 ∨ j = 5 := by
            have := List.all_eq_true.mp (by decide : [7, 6, 5, 4].dropLast.all
              (fun m : Fin 8 ↦ decide (m = 7 ∨ m = 6 ∨ m = 5)) = true) j hj
            exact of_decide_eq_true this
          rcases this with rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩)
    · exfalso
      obtain ⟨R, hR, hR2, hRint⟩ := exists_isInducedPath_interior_subset F
        (g.injective.ne (by decide))
        (fun h ↦ (by decide : ¬ petersenTwoModel.Adj 0 5) (g.map_adj_iff.mp h))
        (hPint hPsnd_int) (hQint hQpen_int).1 (P.adj_snd hPnotnil) (Q.adj_penultimate hQnotnil)
        (hFconn ⟨P.snd, hPint hPsnd_int⟩ ⟨Q.penultimate, (hQint hQpen_int).1⟩)
      have hR3 := hlen3_F hR hR2 hRint
      obtain ⟨Q₁, hQ₁, hQ₁l, _, hQ₁i⟩ := exists_model_induced_path g
        (by decide : isModelInducedPath 0 [7, 6, 5] 5 = true)
      obtain ⟨Q₂, hQ₂, hQ₂l, _, hQ₂i⟩ := exists_model_induced_path g
        (by decide : isModelInducedPath 0 [7, 3, 4, 5] 5 = true)
      have hQ₁l' : Q₁.length = 3 := hQ₁l
      have hQ₂l' : Q₂.length = 4 := hQ₂l
      have hanti : ∀ {W : G.Walk (g 0) (g 5)},
          (∀ z ∈ interiorVerts W, ∃ j ∈ ({3, 4, 6, 7} : Set (Fin 8)), z = g j) →
          IsAnticomplete G (interiorVerts R) (interiorVerts W) := by
        intro W hW; rw [isAnticomplete_iff]
        refine ⟨Set.disjoint_left.mpr fun z hzR hzW ↦ by
          obtain ⟨j, _, rfl⟩ := hW z hzW; exact hFsub (hRint hzR) ⟨j, rfl⟩,
          fun a haR b hbW hab ↦ ?_⟩
        obtain ⟨j, hj, rfl⟩ := hW b hbW
        rcases hj with rfl | rfl | rfl | rfl <;>
          exact hF_no_rest _ (by simp) (by decide) a (hRint haR) hab.symm
      exact hG.false_of_two_induced_paths hR hQ₁ hQ₂ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (hanti fun z hz ↦ by
          obtain ⟨j, hj, rfl⟩ := hQ₁i z hz
          have : j = 7 ∨ j = 6 := by
            have := List.all_eq_true.mp (by decide : [7, 6, 5].dropLast.all
              (fun m : Fin 8 ↦ decide (m = 7 ∨ m = 6)) = true) j hj
            exact of_decide_eq_true this
          rcases this with rfl | rfl <;> exact ⟨_, by simp, rfl⟩)
        (hanti fun z hz ↦ by
          obtain ⟨j, hj, rfl⟩ := hQ₂i z hz
          have : j = 7 ∨ j = 3 ∨ j = 4 := by
            have := List.all_eq_true.mp (by decide : [7, 3, 4, 5].dropLast.all
              (fun m : Fin 8 ↦ decide (m = 7 ∨ m = 3 ∨ m = 4)) = true) j hj
            exact of_decide_eq_true this
          rcases this with rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩)
  subst hk3
  -- Step (2): g 1 has no neighbor in F, and P has length 3.
  have h1_no_F : ∀ x ∈ F, ¬ G.Adj (g 1) x := by
    intro x hxF h1x
    obtain ⟨R, hR, hR2, hRint⟩ := exists_isInducedPath_interior_subset F
      (g.injective.ne (by decide))
      (fun h ↦ (by decide : ¬ petersenTwoModel.Adj 1 3) (g.map_adj_iff.mp h))
      hxF (hQint hQpen_int).1 h1x (Q.adj_penultimate hQnotnil)
      (hFconn ⟨x, hxF⟩ ⟨Q.penultimate, (hQint hQpen_int).1⟩)
    have hR3 := hlen3_F hR hR2 hRint
    obtain ⟨Q₁, hQ₁, hQ₁l, _, hQ₁i⟩ := exists_model_induced_path g
      (by decide : isModelInducedPath 1 [5, 4, 3] 3 = true)
    obtain ⟨Q₂, hQ₂, hQ₂l, _, hQ₂i⟩ := exists_model_induced_path g
      (by decide : isModelInducedPath 1 [5, 6, 7, 3] 3 = true)
    have hQ₁l' : Q₁.length = 3 := hQ₁l
    have hQ₂l' : Q₂.length = 4 := hQ₂l
    have hanti : ∀ {W : G.Walk (g 1) (g 3)},
        (∀ z ∈ interiorVerts W, ∃ j ∈ ({4, 5, 6, 7} : Set (Fin 8)), z = g j) →
        IsAnticomplete G (interiorVerts R) (interiorVerts W) := by
      intro W hW; rw [isAnticomplete_iff]
      refine ⟨Set.disjoint_left.mpr fun z hzR hzW ↦ by
        obtain ⟨j, _, rfl⟩ := hW z hzW; exact hFsub (hRint hzR) ⟨j, rfl⟩,
        fun a haR b hbW hab ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := hW b hbW
      rcases hj with rfl | rfl | rfl | rfl <;>
        exact hF_no_rest _ (by simp) (by decide) a (hRint haR) hab.symm
    exact hG.false_of_two_induced_paths hR hQ₁ hQ₂ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (hanti fun z hz ↦ by
        obtain ⟨j, hj, rfl⟩ := hQ₁i z hz
        have : j = 5 ∨ j = 4 := of_decide_eq_true (List.all_eq_true.mp
          (by decide : [5, 4, 3].dropLast.all (fun m : Fin 8 ↦ decide (m = 5 ∨ m = 4)) = true) j hj)
        rcases this with rfl | rfl <;> exact ⟨_, by simp, rfl⟩)
      (hanti fun z hz ↦ by
        obtain ⟨j, hj, rfl⟩ := hQ₂i z hz
        have : j = 5 ∨ j = 6 ∨ j = 7 := of_decide_eq_true (List.all_eq_true.mp
          (by decide : [5, 6, 7, 3].dropLast.all
            (fun m : Fin 8 ↦ decide (m = 5 ∨ m = 6 ∨ m = 7)) = true) j hj)
        rcases this with rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩)
  have hPlen3 : P.length = 3 := by
    obtain ⟨Q₁, hQ₁, hQ₁l, _, hQ₁i⟩ := exists_model_induced_path g
      (by decide : isModelInducedPath 0 [1, 2] 2 = true)
    obtain ⟨Q₂, hQ₂, hQ₂l, _, hQ₂i⟩ := exists_model_induced_path g
      (by decide : isModelInducedPath 0 [7, 3, 2] 2 = true)
    have hQ₁l' : Q₁.length = 2 := hQ₁l
    have hQ₂l' : Q₂.length = 3 := hQ₂l
    have hanti₁ : IsAnticomplete G (interiorVerts P) (interiorVerts Q₁) := by
      rw [isAnticomplete_iff]
      refine ⟨Set.disjoint_left.mpr fun z hzP hzQ ↦ by
        obtain ⟨j, _, rfl⟩ := hQ₁i z hzQ; exact hFsub (hPint hzP) ⟨j, rfl⟩,
        fun a haP b hbQ hab ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := hQ₁i b hbQ
      have hj1 : j = 1 := of_decide_eq_true (List.all_eq_true.mp
        (by decide : [1, 2].dropLast.all (fun m : Fin 8 ↦ decide (m = 1)) = true) j hj)
      subst hj1; exact h1_no_F a (hPint haP) hab.symm
    have hanti₂ : IsAnticomplete G (interiorVerts P) (interiorVerts Q₂) := by
      rw [isAnticomplete_iff]
      refine ⟨Set.disjoint_left.mpr fun z hzP hzQ ↦ by
        obtain ⟨j, _, rfl⟩ := hQ₂i z hzQ; exact hFsub (hPint hzP) ⟨j, rfl⟩,
        fun a haP b hbQ hab ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := hQ₂i b hbQ
      have hj' : j = 7 ∨ j = 3 := of_decide_eq_true (List.all_eq_true.mp
        (by decide : [7, 3, 2].dropLast.all (fun m : Fin 8 ↦ decide (m = 7 ∨ m = 3)) = true) j hj)
      rcases hj' with rfl | rfl <;>
        exact hP_no_rest _ (by decide) (by decide) (by decide) a haP hab.symm
    have hev3 := hG.even_length_add_of_isInducedPath hP hQ₂ (by omega) (by omega) (by omega) hanti₂
    have hoddP : Odd P.length := by rw [hQ₂l', Nat.even_iff] at hev3; rw [Nat.odd_iff]; omega
    have hodd2 : Odd (P.length + Q₁.length) := by
      rw [hQ₁l']; obtain ⟨m, hm⟩ := hoddP; exact ⟨m + 1, by omega⟩
    have h5 := hG.length_add_eq_five_of_odd hP hQ₁ (by omega) (by omega) hodd2 hanti₁
    omega
  obtain ⟨y₁, x₁, hy₁x₁_ne, hy₁P, hx₁P, hPint_eq, h0y₁, hy₁x₁, hx₁2⟩ :=
    interiorVerts_length_three (isInducedPath_iff.mp hP).1 hPlen3
  -- Compute F.ncard = (interiorVerts Q).ncard + 2.
  have hPQ_disj : Disjoint (interiorVerts P) (interiorVerts Q) :=
    Set.disjoint_right.mpr fun _ hxQ ↦ (hQint hxQ).2
  have hF_card : F.ncard = (interiorVerts Q).ncard + 2 := by
    rw [← hF_eq, Set.ncard_union_eq hPQ_disj (Set.toFinite _) (Set.toFinite _), hPint_eq,
      Set.ncard_pair hy₁x₁_ne]; omega
  -- Step (3): g 0 has no neighbor in insert q₁ (interiorVerts Q), hence q₁ = x₁.
  have h0_no_q1Q : ∀ z ∈ insert q₁ (interiorVerts Q), ¬ G.Adj (g 0) z := by
    intro z hz h0z
    let S : Set V := insert q₁ (interiorVerts Q)
    have hSsub : S ⊆ (Set.range g)ᶜ :=
      Set.insert_subset (hFsub (hPint hq₁P)) ((hQint.trans Set.sdiff_subset).trans hFsub)
    have hSconn : (G.induce S).Preconnected :=
      preconnected_insert_of_adj (preconnected_interiorVerts_of_isPath (isInducedPath_iff.mp hQ).1
        hQ2) hQsnd_int (Q.adj_snd hQnotnil)
    have hN0 : g 0 ∈ {u ∈ Set.range g | ∃ x ∈ S, G.Adj u x} := ⟨⟨0, rfl⟩, z, hz, h0z⟩
    have hN3 : g 3 ∈ {u ∈ Set.range g | ∃ x ∈ S, G.Adj u x} :=
      ⟨⟨3, rfl⟩, Q.penultimate, Or.inr hQpen_int, (Q.adj_penultimate hQnotnil).symm⟩
    have hle := hFmin S hSsub (Set.insert_nonempty q₁ _) hSconn
      (not_isInSomeSide_of_mem_0_3 g hN0 hN3)
      (fun hcl ↦ (by decide : ¬ petersenTwoModel.Adj 0 3)
        (g.map_adj_iff.mp (hcl hN0 hN3 (g.injective.ne (by decide)))))
    have hScard : S.ncard ≤ (interiorVerts Q).ncard + 1 := Set.ncard_insert_le q₁ _
    omega
  have hq₁_eq : q₁ = x₁ := by
    have hq₁' : q₁ ∈ ({y₁, x₁} : Set V) := hPint_eq ▸ hq₁P
    rcases hq₁' with rfl | rfl
    · exact absurd h0y₁ (h0_no_q1Q q₁ (Set.mem_insert q₁ _))
    · rfl
  -- Invoke handle contradiction!
  have hP_handle : IsHandle13 g P :=
    isHandle13_iff.mpr ⟨hP, hPlen3, hPint.trans hFsub, fun i hi0 hi2 z hz ↦ by
      by_cases hi1 : i = 1
      · subst hi1; exact h1_no_F z (hPint hz)
      · exact hP_no_rest i hi0 hi1 hi2 z hz⟩
  have hx₁X : x₁ ∈ handleX g := mem_handleX_def.mpr ⟨P, hP_handle, hx₁P, hx₁2⟩
  have hy₁Y : y₁ ∈ handleY g := mem_handleY_def.mpr ⟨P, hP_handle, hy₁P, h0y₁⟩
  refine petersenTwo_handle_contradiction hG hno_star g hdeg1 hx₁X hy₁Y hy₁x₁
    ⟨Q.snd, hQsnd_int⟩ (preconnected_interiorVerts_of_isPath (isInducedPath_iff.mp hQ).1 hQ2)
    ((hQint.trans Set.sdiff_subset).trans hFsub)
    ⟨Q.snd, hQsnd_int, hq₁_eq ▸ Q.adj_snd hQnotnil⟩
    ⟨Q.penultimate, hQpen_int, (Q.adj_penultimate hQnotnil).symm⟩
    (fun i hi q hqQ ↦ ?_) (fun S hSsub hSne hSconn ⟨a, haS, h0a⟩ ⟨b, hbS, h3b⟩ ↦ ?_)
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0_no_q1Q q (Or.inr hqQ)
    · exact h1_no_F q (hQint hqQ).1
    · exact hQ_no_rest 4 (by simp) (by decide) q hqQ
    · exact hQ_no_rest 5 (by simp) (by decide) q hqQ
    · exact hQ_no_rest 6 (by simp) (by decide) q hqQ
    · exact hQ_no_rest 7 (by simp) (by decide) q hqQ
  · have hN0 : g 0 ∈ {u ∈ Set.range g | ∃ x ∈ S, G.Adj u x} := ⟨⟨0, rfl⟩, a, haS, h0a⟩
    have hN3 : g 3 ∈ {u ∈ Set.range g | ∃ x ∈ S, G.Adj u x} := ⟨⟨3, rfl⟩, b, hbS, h3b⟩
    have hle := hFmin S hSsub hSne hSconn (not_isInSomeSide_of_mem_0_3 g hN0 hN3)
      (fun hcl ↦ (by decide : ¬ petersenTwoModel.Adj 0 3)
        (g.map_adj_iff.mp (hcl hN0 hN3 (g.injective.ne (by decide)))))
    omega

/-- Full contradiction under exterior degree $\le 1$ for an embedded `petersenTwoModel` when
`Set.range g ≠ Set.univ`, `¬ HasP3Cutset G`, and `¬ HasStrongParityStarCutset G`. -/
private lemma contradiction_of_deg_le_one [Finite V] (hG : IsPentagraph G)
    (hno_p3 : ¬ HasP3Cutset G) (hno_star : ¬ HasStrongParityStarCutset G)
    (hno_cl : ¬ HasCliqueCutset G) (g₀ : petersenTwoModel ↪g G) (hne : Set.range g₀ ≠ Set.univ)
    (hdeg1_0 : ∀ v ∉ Set.range g₀, ∀ i j : Fin 8, G.Adj v (g₀ i) → G.Adj v (g₀ j) → i = j) :
    False := by
  obtain ⟨F, hFsub, hFne, hFconn, hFns, hFnc, hFmin⟩ :=
    exists_min_connected_F hG hno_p3 hno_cl g₀ hne
  have hdeg1_set : ∀ v ∉ Set.range g₀, ∀ x ∈ Set.range g₀, ∀ y ∈ Set.range g₀,
      G.Adj v x → G.Adj v y → x = y := by
    rintro v hv _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hvi hvj
    exact congrArg g₀ (hdeg1_0 v hv i j hvi hvj)
  obtain ⟨s, t, hs, ht, hst, hnadj, hnlink, P₀, hP₀, hP₀3, hP₀int, hP₀nbr⟩ :=
    exists_min_path_in_F hG hFsub hFconn hdeg1_set hFnc
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := ht
  have hij : i ≠ j := fun h ↦ hst (congrArg g₀ h)
  have hnij : ¬ petersenTwoModel.Adj i j := fun h ↦ hnadj (g₀.map_adj_iff.mpr h)
  have hnlink_m : ¬ IsLinked petersenTwoModel i j := by
    intro hlink
    let e : petersenTwoModel ≃g G.induce (Set.range g₀) := g₀.isoInduceRange
    apply hnlink
    rw [isLinked_iff] at hlink ⊢
    rcases hlink with ⟨_, _, Q₁, Q₂, hQ₁, hQ₂, hl₁, hl₂, hev, hodd⟩
    have h1 : (Q₁.map e.toHom).length = Q₁.length := Walk.length_map _ _
    have h2 : (Q₂.map e.toHom).length = Q₂.length := Walk.length_map _ _
    refine ⟨fun h ↦ hst (congrArg Subtype.val h), hnadj,
      Q₁.map e.toHom, Q₂.map e.toHom,
      isInducedPath_map_embedding e.toEmbedding hQ₁, isInducedPath_map_embedding e.toEmbedding hQ₂,
      h1.symm ▸ hl₁, h2.symm ▸ hl₂, h1.symm ▸ hev, h2.symm ▸ hodd⟩
  -- Normalize (i, j) to (0, 2) via a D_4 automorphism preserving sides.
  have hex_σ : ∃ σ : petersenTwoModel ≃g petersenTwoModel,
      σ 0 = i ∧ σ 2 = j ∧
        ∀ N : Set V, IsInSomeSide (σ.toEmbedding.trans g₀) N ↔ IsInSomeSide g₀ N := by
    rw [not_isLinked_petersenTwo_iff hij hnij] at hnlink_m
    rcases hnlink_m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨petersenTwoModelRot 0, by simp, by simp, fun N ↦ isInSomeSide_comp_rot g₀ 0 N⟩
    · exact ⟨petersenTwoModelRefl02, by simp, by simp, fun N ↦ isInSomeSide_comp_refl02 g₀ N⟩
    · exact ⟨petersenTwoModelRot 1, by simp, by simp, fun N ↦ isInSomeSide_comp_rot g₀ 1 N⟩
    · exact ⟨petersenTwoModelRefl02.trans (petersenTwoModelRot 1), by simp, by simp, fun N ↦
        (isInSomeSide_comp_refl02 ((petersenTwoModelRot 1).toEmbedding.trans g₀) N).trans
          (isInSomeSide_comp_rot g₀ 1 N)⟩
    · exact ⟨petersenTwoModelRot 2, by simp, by simp, fun N ↦ isInSomeSide_comp_rot g₀ 2 N⟩
    · exact ⟨petersenTwoModelRefl02.trans (petersenTwoModelRot 2), by simp, by simp, fun N ↦
        (isInSomeSide_comp_refl02 ((petersenTwoModelRot 2).toEmbedding.trans g₀) N).trans
          (isInSomeSide_comp_rot g₀ 2 N)⟩
    · exact ⟨petersenTwoModelRot 3, by simp, by simp, fun N ↦ isInSomeSide_comp_rot g₀ 3 N⟩
    · exact ⟨petersenTwoModelRefl02.trans (petersenTwoModelRot 3), by simp, by simp, fun N ↦
        (isInSomeSide_comp_refl02 ((petersenTwoModelRot 3).toEmbedding.trans g₀) N).trans
          (isInSomeSide_comp_rot g₀ 3 N)⟩
  obtain ⟨σ, hσ0, hσ2, hσside⟩ := hex_σ
  let g₁ : petersenTwoModel ↪g G := σ.toEmbedding.trans g₀
  have hg₁_range : Set.range g₁ = Set.range g₀ := range_comp_iso_p2 σ g₀
  have hg₁0 : g₁ 0 = g₀ i := congrArg g₀ hσ0
  have hg₁2 : g₁ 2 = g₀ j := congrArg g₀ hσ2
  have hdeg1_1 : ∀ v ∉ Set.range g₁, ∀ a b : Fin 8, G.Adj v (g₁ a) → G.Adj v (g₁ b) → a = b := by
    intro v hv a b hva hvb
    exact σ.injective (hdeg1_0 v (hg₁_range ▸ hv) (σ a) (σ b) hva hvb)
  let P₁ : G.Walk (g₁ 0) (g₁ 2) := P₀.copy hg₁0.symm hg₁2.symm
  have hP₁ : IsInducedPath P₁ := by
    rcases isInducedPath_iff.mp hP₀ with ⟨hp, hc⟩
    refine isInducedPath_iff.mpr ⟨by simpa [P₁] using hp, ?_⟩
    rw [Walk.isChordless_iff_forall_mem_edges] at hc ⊢
    intro x y hx hy hadj
    simpa [P₁] using hc (by simpa [P₁] using hx) (by simpa [P₁] using hy) hadj
  have hP₁3 : 3 ≤ P₁.length := by simpa [P₁] using hP₀3
  have hP₁int_eq : interiorVerts P₁ = interiorVerts P₀ := by
    ext x; simp [P₁, mem_interiorVerts_iff]
  have hP₁int : interiorVerts P₁ ⊆ F := hP₁int_eq ▸ hP₀int
  have hP₁_no_rest : ∀ m : Fin 8, m ≠ 0 → m ≠ 1 → m ≠ 2 →
      ∀ x ∈ interiorVerts P₁, ¬ G.Adj (g₁ m) x := by
    intro m hm0 hm1 hm2 x hxP hmx
    have hboth := hP₀nbr (g₁ m) (hg₁_range ▸ ⟨m, rfl⟩)
      (fun h ↦ hm0 (g₁.injective (h.trans hg₁0.symm)))
      (fun h ↦ hm2 (g₁.injective (h.trans hg₁2.symm))) ⟨x, hP₁int_eq ▸ hxP, hmx⟩
    have hm_adj0 : petersenTwoModel.Adj m 0 := g₁.map_adj_iff.mp (hg₁0 ▸ hboth.1)
    have hm_adj2 : petersenTwoModel.Adj m 2 := g₁.map_adj_iff.mp (hg₁2 ▸ hboth.2)
    have : ∀ a : Fin 8, petersenTwoModel.Adj a 0 → petersenTwoModel.Adj a 2 → a = 1 := by decide
    exact hm1 (this m hm_adj0 hm_adj2)
  -- Since N_H(F) ⊄ {g₁ 0, g₁ 1, g₁ 2}, find a path Q from interiorVerts P₁ to {g₁ 3 .. g₁ 7}.
  let T₂ : Set V := {g₁ 3, g₁ 4, g₁ 5, g₁ 6, g₁ 7}
  have hex_T₂ : ∃ w₀ ∈ T₂, ∃ b₀ ∈ F, G.Adj w₀ b₀ := by
    by_contra! hno
    apply (hσside _).not.mpr hFns
    refine Or.inl fun u ⟨⟨m, hm⟩, x, hxF, hux⟩ ↦ ?_
    have hu' : u = g₁ (σ.symm m) := by simp [g₁, hm]
    rw [hu'] at hux ⊢
    generalize hr : σ.symm m = r at hux ⊢
    fin_cases r
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hux (hno _ (by simp [T₂]) x hxF)
    · exact absurd hux (hno _ (by simp [T₂]) x hxF)
    · exact absurd hux (hno _ (by simp [T₂]) x hxF)
    · exact absurd hux (hno _ (by simp [T₂]) x hxF)
    · exact absurd hux (hno _ (by simp [T₂]) x hxF)
  obtain ⟨w₀, hw₀T₂, b₀, hb₀F, hw₀b₀⟩ := hex_T₂
  have hP₁_anti_T₂ : ∀ a ∈ interiorVerts P₁, ∀ b ∈ T₂, ¬ G.Adj a b := by
    intro a haP b hbT₂ hab
    rcases hbT₂ with rfl | rfl | rfl | rfl | rfl <;>
      exact hP₁_no_rest _ (by decide) (by decide) (by decide) a haP hab.symm
  have hb₀_notP : b₀ ∉ interiorVerts P₁ := fun hbP ↦ hP₁_anti_T₂ b₀ hbP w₀ hw₀T₂ hw₀b₀.symm
  obtain ⟨a₀, ha₀P⟩ := nonempty_interiorVerts_of_two_le_length (by omega : 2 ≤ P₁.length)
  obtain ⟨wF⟩ := hFconn ⟨b₀, hb₀F⟩ ⟨a₀, hP₁int ha₀P⟩
  -- Find first step from F \ interiorVerts P₁ into interiorVerts P₁ along wF:
  have hex_bridge : ∃ a ∈ interiorVerts P₁, ∃ a' : V, ∃ ha' : a' ∈ F \ interiorVerts P₁,
      G.Adj a a' ∧ (G.induce (F \ interiorVerts P₁)).Reachable ⟨a', ha'⟩ ⟨b₀, hb₀F, hb₀_notP⟩ := by
    have hstep : ∀ {x y : F} (w : (G.induce F).Walk x y) (hx : x.1 ∉ interiorVerts P₁),
        y.1 ∈ interiorVerts P₁ → ∃ a ∈ interiorVerts P₁, ∃ a' : (F \ interiorVerts P₁ : Set V),
          G.Adj a a'.1 ∧ (G.induce (F \ interiorVerts P₁)).Reachable ⟨x.1, x.2, hx⟩ a' := by
      intro x y w hx hy
      induction w with
      | nil => exact absurd hy hx
      | @cons u v _ huv r ih =>
        by_cases hv : v.1 ∈ interiorVerts P₁
        · exact ⟨v.1, hv, ⟨u.1, u.2, hx⟩, huv.symm, Reachable.refl _⟩
        · obtain ⟨a, ha, a', haa', hreach⟩ := ih hv hy
          have ruv : (G.induce (F \ interiorVerts P₁)).Reachable ⟨u.1, u.2, hx⟩ ⟨v.1, v.2, hv⟩ :=
            SimpleGraph.Adj.reachable huv
          exact ⟨a, ha, a', haa', ruv.trans hreach⟩
    obtain ⟨a, ha, ⟨a', ha'⟩, haa', hreach⟩ := hstep wF hb₀_notP ha₀P
    exact ⟨a, ha, a', ha', haa', hreach.symm⟩
  obtain ⟨a_br, ha_brP, a'_br, ha'_br, ha_br_adj, hreach_br⟩ := hex_bridge
  have hd₁₂ : Disjoint (interiorVerts P₁) T₂ := Set.disjoint_left.mpr fun z hzP hzT₂ ↦ by
    have hzH : z ∉ Set.range g₁ := hg₁_range ▸ hFsub (hP₁int hzP)
    rcases hzT₂ with rfl | rfl | rfl | rfl | rfl <;> exact hzH ⟨_, rfl⟩
  obtain ⟨q₁, hq₁P, qk, hqkT₂, Q, hQ, hQ2, hQint, _, hQmin₂⟩ :=
    exists_isInducedPath_between_sets_min hd₁₂ hP₁_anti_T₂ ha_brP hw₀T₂ ha'_br ⟨hb₀F, hb₀_notP⟩
      ha_br_adj hw₀b₀.symm hreach_br
  have hQ_no_other : ∀ w ∈ T₂, w ≠ qk → ∀ x ∈ interiorVerts Q, ¬ G.Adj w x := by
    intro w hw hwk x hxQ hwx
    have hxpen : x = Q.penultimate := hQmin₂ w hw hwk x hxQ hwx
    subst hxpen
    have hQnn : ¬ Q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hpen_H : Q.penultimate ∉ Set.range g₁ := hg₁_range ▸ hFsub (hQint hxQ).1
    have hmem_T₂ : ∀ z ∈ T₂, ∃ m : Fin 8, z = g₁ m := by
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    obtain ⟨mw, rfl⟩ := hmem_T₂ w hw
    obtain ⟨mk, rfl⟩ := hmem_T₂ qk hqkT₂
    exact hwk (congrArg g₁ (hdeg1_1 Q.penultimate hpen_H mw mk hwx.symm (Q.adj_penultimate hQnn)))
  -- Normalize qk ∈ {g₁ 3, g₁ 4, g₁ 5} via petersenTwoModelRefl02 if qk ∈ {g₁ 6, g₁ 7}.
  have hFmin₁ : ∀ F' : Set V, F' ⊆ (Set.range g₁)ᶜ → F'.Nonempty → (G.induce F').Preconnected →
      ¬ IsInSomeSide g₁ {u ∈ Set.range g₁ | ∃ x ∈ F', G.Adj u x} →
      ¬ G.IsClique {u ∈ Set.range g₁ | ∃ x ∈ F', G.Adj u x} → F.ncard ≤ F'.ncard := by
    intro F' h1 h2 h3 h4 h5
    rw [hg₁_range] at h1 h5
    exact hFmin F' h1 h2 h3 (fun hs ↦ h4 (by rw [hg₁_range]; exact (hσside _).mpr hs)) h5
  have hrefl : ∀ (k' : Fin 8), (k' = 3 ∨ k' = 4 ∨ k' = 5) →
      g₁ (2 - k') = qk → False := by
    intro k' hk' heqk
    let g₂ : petersenTwoModel ↪g G := petersenTwoModelRefl02.toEmbedding.trans g₁
    have hg₂_range : Set.range g₂ = Set.range g₁ := range_comp_iso_p2 petersenTwoModelRefl02 g₁
    have hg₂_val : ∀ m : Fin 8, g₂ m = g₁ (2 - m) := fun m ↦ by simp [g₂]
    have hdeg1_2 : ∀ v ∉ Set.range g₂, ∀ a b : Fin 8, G.Adj v (g₂ a) → G.Adj v (g₂ b) → a = b :=
      fun v hv a b hva hvb ↦
        petersenTwoModelRefl02.injective (hdeg1_1 v (hg₂_range ▸ hv) _ _ hva hvb)
    have hFmin₂ : ∀ F' : Set V, F' ⊆ (Set.range g₂)ᶜ → F'.Nonempty → (G.induce F').Preconnected →
        ¬ IsInSomeSide g₂ {u ∈ Set.range g₂ | ∃ x ∈ F', G.Adj u x} →
        ¬ G.IsClique {u ∈ Set.range g₂ | ∃ x ∈ F', G.Adj u x} → F.ncard ≤ F'.ncard := by
      intro F' h1 h2 h3 h4 h5
      rw [hg₂_range] at h1 h5
      exact hFmin₁ F' h1 h2 h3
        (fun hs ↦ h4 (by rw [hg₂_range]; exact (isInSomeSide_comp_refl02 g₁ _).mpr hs)) h5
    let P₂ : G.Walk (g₂ 0) (g₂ 2) := P₁.reverse.copy (by simp [hg₂_val]) (by simp [hg₂_val])
    have hP₂ : IsInducedPath P₂ := by
      rcases isInducedPath_iff.mp ((isInducedPath_reverse P₁).mpr hP₁) with ⟨hp, hc⟩
      refine isInducedPath_iff.mpr ⟨by simpa [P₂] using hp, ?_⟩
      rw [Walk.isChordless_iff_forall_mem_edges] at hc ⊢
      intro x y hx hy hadj
      simpa [P₂] using hc (by simpa [P₂] using hx) (by simpa [P₂] using hy) hadj
    have hP₂int_eq : interiorVerts P₂ = interiorVerts P₁ := by
      have hcopy : interiorVerts P₂ = interiorVerts P₁.reverse := by
        ext x; simp only [P₂, mem_interiorVerts_iff, Walk.support_copy]
      exact hcopy.trans (interiorVerts_reverse P₁)
    let Q₂ : G.Walk q₁ (g₂ k') := Q.copy rfl (heqk.symm.trans (hg₂_val k').symm)
    have hQ₂ : IsInducedPath Q₂ := by
      rcases isInducedPath_iff.mp hQ with ⟨hp, hc⟩
      refine isInducedPath_iff.mpr ⟨by simpa [Q₂] using hp, ?_⟩
      rw [Walk.isChordless_iff_forall_mem_edges] at hc ⊢
      intro x y hx hy hadj
      simpa [Q₂] using hc (by simpa [Q₂] using hx) (by simpa [Q₂] using hy) hadj
    have hQ₂int_eq : interiorVerts Q₂ = interiorVerts Q := by
      ext x; simp [Q₂, mem_interiorVerts_iff]
    refine contradiction_of_normalized_PQ hG hno_star g₂ hdeg1_2
      (hg₂_range.symm ▸ hg₁_range ▸ hFsub) hFmin₂ hP₂ (by simpa [P₂] using hP₁3)
      (hP₂int_eq ▸ hP₁int) (fun m hm0 hm1 hm2 x hxP ↦ ?_) (hP₂int_eq.symm ▸ hq₁P) hk'
      hQ₂ (by simpa [Q₂] using hQ2) (hP₂int_eq ▸ hQ₂int_eq ▸ hQint) (fun m hm hmk x hxQ ↦ ?_)
    · rw [hg₂_val]
      have h2m : (2 - m : Fin 8) ≠ 0 ∧ (2 - m : Fin 8) ≠ 1 ∧ (2 - m : Fin 8) ≠ 2 := by
        revert m hm0 hm1 hm2; decide
      exact hP₁_no_rest (2 - m) h2m.1 h2m.2.1 h2m.2.2 x (hP₂int_eq ▸ hxP)
    · have h2m_T₂ : g₂ m ∈ T₂ := by
        rw [hg₂_val]
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [T₂]
      have hne_qk : g₂ m ≠ qk :=
        fun h ↦ hmk (g₂.injective (h.trans (heqk.symm.trans (hg₂_val k').symm)))
      exact hQ_no_other (g₂ m) h2m_T₂ hne_qk x (hQ₂int_eq ▸ hxQ)
  rcases hqkT₂ with rfl | rfl | rfl | rfl | rfl
  · exact contradiction_of_normalized_PQ hG hno_star g₁ hdeg1_1 (hg₁_range ▸ hFsub) hFmin₁
      hP₁ hP₁3 hP₁int hP₁_no_rest hq₁P (Or.inl rfl) hQ hQ2 hQint
      (fun m hm hm3 x hxQ ↦ hQ_no_other (g₁ m) (by rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        simp [T₂]) (g₁.injective.ne hm3) x hxQ)
  · exact contradiction_of_normalized_PQ hG hno_star g₁ hdeg1_1 (hg₁_range ▸ hFsub) hFmin₁
      hP₁ hP₁3 hP₁int hP₁_no_rest hq₁P (Or.inr (Or.inl rfl)) hQ hQ2 hQint
      (fun m hm hm4 x hxQ ↦ hQ_no_other (g₁ m) (by rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        simp [T₂]) (g₁.injective.ne hm4) x hxQ)
  · exact contradiction_of_normalized_PQ hG hno_star g₁ hdeg1_1 (hg₁_range ▸ hFsub) hFmin₁
      hP₁ hP₁3 hP₁int hP₁_no_rest hq₁P (Or.inr (Or.inr rfl)) hQ hQ2 hQint
      (fun m hm hm5 x hxQ ↦ hQ_no_other (g₁ m) (by rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        simp [T₂]) (g₁.injective.ne hm5) x hxQ)
  · exact hrefl 4 (Or.inr (Or.inl rfl)) rfl
  · exact hrefl 3 (Or.inl rfl) rfl

end Steps123

/-! ### 4. Main Theorem `P-2` -/

section TheoremP2

private lemma iso_of_range_eq_univ_p2 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (huniv : Set.range f = Set.univ) : Nonempty (G ≃g H) := by
  let e : H ≃g G.induce (Set.range f) := f.isoInduceRange
  have hu : (G.induce (Set.range f)) ≃g G :=
    ⟨⟨fun x ↦ x.1, fun x ↦ ⟨x, huniv ▸ Set.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  exact ⟨(e.trans hu).symm⟩

private lemma exists_three_of_three_le_ncard_p2 {V : Type*} {S : Set V}
    (h : 3 ≤ S.ncard) : ∃ x y z, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have h1 : 2 ≤ (S \ {x}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {x}).ncard ≠ 0)
  have h2 : 1 ≤ ((S \ {x}) \ {y}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hy]; omega
  obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (by omega : ((S \ {x}) \ {y}).ncard ≠ 0)
  exact ⟨x, y, z, hx, hy.1, hz.1.1, Ne.symm hy.2, Ne.symm hz.2, Ne.symm hz.1.2⟩

/-- **Theorem `P-2`** (`arXiv:2201.11505`, lines 434–747):
Every finite pentagraph containing an induced subgraph isomorphic to $\mathcal{P}^2$
(`petersenTwo`) is isomorphic to `SimpleGraph.petersenGraph`, `petersenZero`, `petersenOne`, or
`petersenTwo`, or admits a $P_3$-cutset or a strong parity star-cutset. -/
theorem IsPentagraph.iso_petersen_le_two_or_cutset {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsPentagraph G) (hsub : Nonempty (petersenTwo ↪g G)) :
    Nonempty (G ≃g petersenGraph) ∨ Nonempty (G ≃g petersenZero) ∨
      Nonempty (G ≃g petersenOne) ∨ Nonempty (G ≃g petersenTwo) ∨
      HasP3Cutset G ∨ HasStrongParityStarCutset G := by
  by_cases hp3 : HasP3Cutset G
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp3))))
  · by_cases hstar : HasStrongParityStarCutset G
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hstar))))
    · obtain ⟨f⟩ := hsub
      by_cases huniv : Set.range f = Set.univ
      · exact Or.inr (Or.inr (Or.inr (Or.inl (iso_of_range_eq_univ_p2 f huniv))))
      · let g : petersenTwoModel ↪g G := petersenTwoEquivFin8.symm.toEmbedding.trans f
        have hgrange : Set.range g = Set.range f := by
          ext x; constructor
          · rintro ⟨i, rfl⟩; exact ⟨petersenTwoEquivFin8.symm i, rfl⟩
          · rintro ⟨a, rfl⟩; exact ⟨petersenTwoEquivFin8 a, by simp [g]⟩
        have hno_cl : ¬ HasCliqueCutset G := fun hcl ↦
          hstar (hG.hasStrongParityStarCutset_of_hasCliqueCutset
            (g.map_adj_iff.mpr (by decide : petersenTwoModel.Adj 0 1)) hcl)
        have hcard : 3 ≤ (Set.range f).ncard := by
          rw [← hgrange]
          have hsub3 : ({g 0, g 1, g 2} : Set V) ⊆ Set.range g := by
            rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
          have h3 : ({g 0, g 1, g 2} : Set V).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem, Set.ncard_pair (g.injective.ne (by decide))]
            rintro (h | h) <;> exact absurd (g.injective h) (by decide)
          exact h3 ▸ Set.ncard_le_ncard hsub3 (Set.toFinite _)
        let e : petersenTwo ≃g G.induce (Set.range f) := f.isoInduceRange
        have he_val : ∀ x, (e x).1 = f x := fun _ ↦ rfl
        rcases hG.growing hno_cl huniv hcard with
          ⟨v, hv, h3, hdist⟩ |
          ⟨s, hs, t, ht, _, _, v, hv, hun, hdist, _⟩ |
          ⟨h1, _⟩
        · -- Bullet 1: impossible since petersenTwoModel has no 3 pairwise distance->2 vertices.
          exfalso
          obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, h12, h23, h13⟩ :=
            exists_three_of_three_le_ncard_p2 h3
          let em : petersenTwoModel ≃g G.induce (Set.range f) := petersenTwoEquivFin8.symm.trans e
          let a := em.symm ⟨y₁, hy₁.1⟩
          let b := em.symm ⟨y₂, hy₂.1⟩
          let c := em.symm ⟨y₃, hy₃.1⟩
          have hd_ab : 2 < petersenTwoModel.edist a b := by
            rw [← em.edist_eq a b]; simpa [a, b] using hdist hy₁.1 hy₂.1 h12 hy₁.2 hy₂.2
          have hd_bc : 2 < petersenTwoModel.edist b c := by
            rw [← em.edist_eq b c]; simpa [b, c] using hdist hy₂.1 hy₃.1 h23 hy₂.2 hy₃.2
          have hd_ac : 2 < petersenTwoModel.edist a c := by
            rw [← em.edist_eq a c]; simpa [a, c] using hdist hy₁.1 hy₃.1 h13 hy₁.2 hy₃.2
          rw [two_lt_edist_petersenTwo_iff] at hd_ab hd_bc hd_ac
          have hno3 : ∀ x y z : Fin 8,
              ((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0) ∨ (x = 2 ∧ y = 6) ∨ (x = 6 ∧ y = 2)) →
              ((y = 0 ∧ z = 4) ∨ (y = 4 ∧ z = 0) ∨ (y = 2 ∧ z = 6) ∨ (y = 6 ∧ z = 2)) →
              ((x = 0 ∧ z = 4) ∨ (x = 4 ∧ z = 0) ∨ (x = 2 ∧ z = 6) ∨ (x = 6 ∧ z = 2)) →
              False := by decide
          exact hno3 a b c hd_ab hd_bc hd_ac
        · -- Bullet 2: extends to petersenOne, reducing to Theorem P-1.
          let s' := e.symm ⟨s, hs⟩
          let t' := e.symm ⟨t, ht⟩
          have hfs : f s' = s := by rw [← he_val]; simp [s']
          have hft : f t' = t := by rw [← he_val]; simp [t']
          have hvs : G.Adj v (f s') := by
            rw [hfs]; have : s ∈ ({u ∈ Set.range f | G.Adj v u} : Set V) := by rw [hun]; simp
            exact this.2
          have hvt : G.Adj v (f t') := by
            rw [hft]; have : t ∈ ({u ∈ Set.range f | G.Adj v u} : Set V) := by rw [hun]; simp
            exact this.2
          have honly : ∀ x, G.Adj v (f x) → x = s' ∨ x = t' := fun x hx ↦ by
            have hmem : f x ∈ ({u ∈ Set.range f | G.Adj v u} : Set V) := ⟨Set.mem_range_self x, hx⟩
            rw [hun, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with h | h
            · exact Or.inl (f.injective (h.trans hfs.symm))
            · exact Or.inr (f.injective (h.trans hft.symm))
          have hdist' : 2 < petersenTwo.edist s' t' := by
            rw [← e.edist_eq s' t']; simpa [s', t'] using hdist
          rcases hG.iso_petersen_le_one_or_hasCliqueCutset
              (embedding_petersenOne_of_extend_petersenTwo f hv hvs hvt honly hdist') with
              hP | hP0 | hP1 | hcl
          · exact Or.inl hP
          · exact Or.inr (Or.inl hP0)
          · exact Or.inr (Or.inr (Or.inl hP1))
          · exact absurd hcl hno_cl
        · -- Bullet 3: exterior degree ≤ 1 leads to a contradiction.
          exfalso
          have hdeg1 : ∀ v ∉ Set.range g, ∀ i j : Fin 8, G.Adj v (g i) → G.Adj v (g j) → i = j := by
            intro v hv i j hvi hvj
            by_contra hij
            have hsub2 : ({g i, g j} : Set V) ⊆ {u ∈ Set.range f | G.Adj v u} := by
              rintro _ (rfl | rfl)
              · exact ⟨hgrange ▸ ⟨i, rfl⟩, hvi⟩
              · exact ⟨hgrange ▸ ⟨j, rfl⟩, hvj⟩
            have h2 : 2 ≤ {u ∈ Set.range f | G.Adj v u}.ncard :=
              (Set.ncard_pair (g.injective.ne hij)).symm.le.trans
                (Set.ncard_le_ncard hsub2 (Set.toFinite _))
            have := h1 v (hgrange ▸ hv)
            omega
          exact contradiction_of_deg_le_one hG hp3 hstar hno_cl g (hgrange ▸ huniv) hdeg1

end TheoremP2

end Papers.arxiv_2201_11505
