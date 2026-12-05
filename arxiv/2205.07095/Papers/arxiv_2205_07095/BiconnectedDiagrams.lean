module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Rebenko, "Virial Expansions for
   Correlation Functions in Canonical Ensemble", arXiv:2205.07095 (v1),
   https://arxiv.org/abs/2205.07095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
public import Papers.arxiv_2205_07095.CanonicalEnsemble

/-!
# Rooted Biconnected Virial Diagrams and Graphical Representation

Formalizes Remarks 2–3 and Proposition 4.2 of Section 4.2 in A. L. Rebenko, *Virial Expansions for
Correlation Functions in Canonical Ensemble* (`arXiv:2205.07095v1`), under standard Lean axioms:
Mayer edge/diagram weights (`symMayerEdge`, `diagramWeight`), rooted 2-connected virial diagrams
(`rootClique`, `IsVirialDiagram`, `virialDiagrams`) with their `SimpleGraph.IsBiconnected` bridge,
and Proposition 4.2 (`virialGraphKernel`, `virialGraphKernel_recurrence`,
`virialGraphKernel_two_one`, `card_virialDiagrams_two_two`).
-/

public section
noncomputable section

open Finset SimpleGraph

namespace Papers.arxiv_2205_07095

/-! ### 1. Mayer edge weights and diagram weights -/

/-- Symmetrized Mayer edge factor `(exp(-β Φ(x, y)) + exp(-β Φ(y, x))) / 2 - 1` on `Sym2 S`. -/
def symMayerEdge {S : Type*} (Φ : S → S → WithTop ℝ) (β : ℝ) (e : Sym2 S) : ℝ := Sym2.lift ⟨fun x y
  ↦ (boltzmannExp β (Φ x y) + boltzmannExp β (Φ y x)) / 2 - 1, fun x y ↦ by ring⟩ e
theorem symMayerEdge_def {S : Type*} (Φ : S → S → WithTop ℝ) (β : ℝ) (e : Sym2 S) : symMayerEdge Φ β
  e = Sym2.lift ⟨fun x y ↦ (boltzmannExp β (Φ x y) + boltzmannExp β (Φ y x)) / 2 - 1, fun x y ↦ by
  ring⟩ e := by rfl
@[simp, grind =] theorem symMayerEdge_apply {S : Type*} (Φ : S → S → WithTop ℝ) (β : ℝ) (x y : S) :
  symMayerEdge Φ β s(x, y) = (boltzmannExp β (Φ x y) + boltzmannExp β (Φ y x)) / 2 - 1 := by rfl
theorem symMayerEdge_mk {S : Type*} {Φ : S → S → WithTop ℝ} (hΦ : IsSymmetricPotential Φ) (β : ℝ) (x
  y : S) : symMayerEdge Φ β s(x, y) = boltzmannExp β (Φ x y) - 1 := by
  rw [symMayerEdge_apply, isSymmetricPotential_iff.mp hΦ y x]; ring

/-- Edge-product Mayer weight `∏_{e ∈ E(G)} (exp(-β Φ(e)) - 1)` of a diagram `G` on `↥(η ∪ γ)`. -/
def diagramWeight {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β : ℝ) {η γ : Finset S} (G :
  SimpleGraph ↥(η ∪ γ)) : ℝ := ∏ e ∈ @Finset.filter (Sym2 ↥(η ∪ γ)) (· ∈ G.edgeSet)
  (Classical.decPred _) Finset.univ, symMayerEdge Φ β (e.map Subtype.val)
theorem diagramWeight_def {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β : ℝ) {η γ : Finset
  S} (G : SimpleGraph ↥(η ∪ γ)) : diagramWeight Φ β G = ∏ e ∈ @Finset.filter (Sym2 ↥(η ∪ γ)) (· ∈
  G.edgeSet) (Classical.decPred _) Finset.univ, symMayerEdge Φ β (e.map Subtype.val) := by rfl
private def cfilter {α : Type*} (p : α → Prop) (s : Finset α) : Finset α := @Finset.filter α p
  (Classical.decPred p) s
private lemma mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {x : α} : x ∈ cfilter p s ↔ x ∈
  s ∧ p x := @Finset.mem_filter α p (Classical.decPred p) s x
private def edgeFin {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) := cfilter (· ∈
  G.edgeSet) Finset.univ
private lemma mem_edgeFin {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V} : e ∈ edgeFin G ↔
  e ∈ G.edgeSet := by simp [edgeFin, mem_cfilter]
theorem diagramWeight_eq_prod_edgeFinset {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β : ℝ)
  {η γ : Finset S} (G : SimpleGraph ↥(η ∪ γ)) [DecidableRel G.Adj] : diagramWeight Φ β G = ∏ e ∈
  G.edgeFinset, symMayerEdge Φ β (e.map Subtype.val) := by
  rw [diagramWeight_def]; congr 1; ext e; simp
@[simp, grind =] theorem diagramWeight_bot {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β :
  ℝ) (η γ : Finset S) : diagramWeight Φ β (⊥ : SimpleGraph ↥(η ∪ γ)) = 1 := by
  rw [diagramWeight_def]; convert Finset.prod_empty; ext e; simp
theorem diagramWeight_sup_of_disjoint {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β : ℝ) {η
  γ : Finset S} {G₁ G₂ : SimpleGraph ↥(η ∪ γ)} (hdisj : ∀ u v, ¬ (G₁.Adj u v ∧ G₂.Adj u v)) :
  diagramWeight Φ β (G₁ ⊔ G₂) = diagramWeight Φ β G₁ * diagramWeight Φ β G₂ := by
  change (∏ e ∈ edgeFin (G₁ ⊔ G₂), symMayerEdge Φ β (e.map Subtype.val)) = (∏ e ∈ edgeFin G₁,
    symMayerEdge Φ β (e.map Subtype.val)) * ∏ e ∈ edgeFin G₂, symMayerEdge Φ β (e.map Subtype.val)
  rw [show edgeFin (G₁ ⊔ G₂) = edgeFin G₁ ∪ edgeFin G₂ by
      ext e; induction e using Sym2.ind with | _ u v => simp [mem_edgeFin],
    prod_union (Finset.disjoint_left.mpr fun e h1 h2 ↦ by induction e using Sym2.ind with
      | _ u v => exact hdisj u v ⟨mem_edgeFin.mp h1, mem_edgeFin.mp h2⟩)]

/-! ### 2. Rooted 2-connected virial diagrams and `SimpleGraph.IsBiconnected` bridge -/
private lemma sub_ne_of_ne {α : Type*} {p q : α → Prop} {x y : Subtype p} (hxy : x ≠ y) (hx : q x.1)
  (hy : q y.1) : (⟨x.1, hx⟩ : Subtype q) ≠ ⟨y.1, hy⟩ := fun h ↦ hxy (Subtype.ext (Subtype.mk.inj h))
private lemma sub_mk_ne {α : Type*} {p q : α → Prop} {x : Subtype p} {v : Subtype q} {hv : p v.1}
    (hxv : x ≠ ⟨v.1, hv⟩) (hx : q x.1) : (⟨x.1, hx⟩ : Subtype q) ≠ v := fun h ↦ by
  have hv' := congrArg Subtype.val h; exact hxv (Subtype.ext hv')
private lemma sub_ne_of_disjoint {S : Type*} {p : S → Prop} {A B : Finset S} (hd : Disjoint A B) {x
  y : Subtype p} (hx : x.1 ∈ A) (hy : y.1 ∈ B) : x ≠ y := fun h ↦ by
  have hv : x.1 = y.1 := congrArg Subtype.val h; exact Finset.disjoint_left.mp hd hx (hv ▸ hy)

/-- Simple graph on `↥(η ∪ γ)` placing a clique on all distinct root vertices in `η`. -/
def rootClique {S : Type*} [DecidableEq S] (η γ : Finset S) : SimpleGraph ↥(η ∪ γ) := {
  Adj := fun u v ↦ u ≠ v ∧ u.1 ∈ η ∧ v.1 ∈ η,
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩, loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
theorem rootClique_def {S : Type*} [DecidableEq S] (η γ : Finset S) : rootClique η γ = {
  Adj := fun u v ↦ u ≠ v ∧ u.1 ∈ η ∧ v.1 ∈ η,
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩, loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl
@[simp, grind =] theorem rootClique_adj {S : Type*} [DecidableEq S] {η γ : Finset S} {u v : ↥(η ∪
  γ)} : (rootClique η γ).Adj u v ↔ u ≠ v ∧ u.1 ∈ η ∧ v.1 ∈ η := by rfl

/-- Rooted 2-connected virial diagram predicate on `SimpleGraph ↥(η ∪ γ)`: no root–root edges,
every `y ∈ γ` reaches `η`, and for every `v ≠ y` every `y ∈ γ` reaches `η \ {v}` avoiding `v`. -/
def IsVirialDiagram {S : Type*} [DecidableEq S] (η γ : Finset S) (G : SimpleGraph ↥(η ∪ γ)) : Prop
  := (∀ u v : ↥(η ∪ γ), u.1 ∈ η → v.1 ∈ η → ¬ G.Adj u v) ∧ (∀ y : ↥(η ∪ γ), y.1 ∈ γ → ∃ x : ↥(η ∪
  γ), x.1 ∈ η ∧ G.Reachable y x) ∧ (∀ y v : ↥(η ∪ γ), y.1 ∈ γ → y ≠ v → ∃ x : ↥(η ∪ γ), x.1 ∈ η ∧ x
  ≠ v ∧ ∃ p : G.Walk y x, v ∉ p.support)
theorem isVirialDiagram_def {S : Type*} [DecidableEq S] (η γ : Finset S) (G : SimpleGraph ↥(η ∪ γ))
  : IsVirialDiagram η γ G = ((∀ u v : ↥(η ∪ γ), u.1 ∈ η → v.1 ∈ η → ¬ G.Adj u v) ∧ (∀ y : ↥(η ∪ γ),
  y.1 ∈ γ → ∃ x : ↥(η ∪ γ), x.1 ∈ η ∧ G.Reachable y x) ∧ (∀ y v : ↥(η ∪ γ), y.1 ∈ γ → y ≠ v → ∃ x :
  ↥(η ∪ γ), x.1 ∈ η ∧ x ≠ v ∧ ∃ p : G.Walk y x, v ∉ p.support)) := by rfl
@[simp, grind =] theorem isVirialDiagram_iff {S : Type*} [DecidableEq S] {η γ : Finset S} {G :
  SimpleGraph ↥(η ∪ γ)} : IsVirialDiagram η γ G ↔ (∀ u v : ↥(η ∪ γ), u.1 ∈ η → v.1 ∈ η → ¬ G.Adj u
  v) ∧ (∀ y : ↥(η ∪ γ), y.1 ∈ γ → ∃ x : ↥(η ∪ γ), x.1 ∈ η ∧ G.Reachable y x) ∧ (∀ y v : ↥(η ∪ γ),
  y.1 ∈ γ → y ≠ v → ∃ x : ↥(η ∪ γ), x.1 ∈ η ∧ x ≠ v ∧ ∃ p : G.Walk y x, v ∉ p.support) := by rfl

/-- Finite set of all rooted 2-connected virial diagrams on `↥(η ∪ γ)`. -/
def virialDiagrams {S : Type*} [DecidableEq S] (η γ : Finset S) : Finset (SimpleGraph ↥(η ∪ γ)) :=
  @Finset.filter (SimpleGraph ↥(η ∪ γ)) (IsVirialDiagram η γ) (Classical.decPred _) Finset.univ
theorem virialDiagrams_def {S : Type*} [DecidableEq S] (η γ : Finset S) : virialDiagrams η γ =
  @Finset.filter (SimpleGraph ↥(η ∪ γ)) (IsVirialDiagram η γ) (Classical.decPred _) Finset.univ :=
  by rfl
@[simp, grind =] theorem mem_virialDiagrams {S : Type*} [DecidableEq S] {η γ : Finset S} {G :
  SimpleGraph ↥(η ∪ γ)} : G ∈ virialDiagrams η γ ↔ IsVirialDiagram η γ G := by
  simp [virialDiagrams_def]
private lemma exists_walk_first_hit {V : Type*} {K G : SimpleGraph V} (P : V → Prop) (hadj : ∀ a b,
  K.Adj a b → ¬ P a → G.Adj a b) {y z : V} (q : K.Walk y z) (hz : P z) : ∃ x : V, P x ∧ x ∈
  q.support ∧ ∃ p : G.Walk y x, ∀ w ∈ p.support, w ∈ q.support := by
  classical
  induction q with
  | nil => exact ⟨_, hz, Walk.start_mem_support _, .nil, fun _ hw ↦ hw⟩
  | @cons u _ _ h_uw _ ih =>
    by_cases hu : P u
    · exact ⟨u, hu, Walk.start_mem_support _, .nil, fun _ hw ↦ by simp_all⟩
    · obtain ⟨x, hxP, hxq', p', hp'⟩ := ih hz
      refine ⟨x, hxP, List.mem_cons_of_mem u hxq', .cons (hadj u _ h_uw hu) p', fun v hv ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem u (hp' v hv')

/-- **Biconnectedness characterization**: for disjoint `η` and nonempty `γ`, `G` is a rooted
virial diagram on `(η, γ)` iff `G` has no root–root edges, `2 ≤ η.card`, and `G ⊔ rootClique η γ`
is biconnected (`SimpleGraph.IsBiconnected`). -/
theorem isVirialDiagram_iff_isBiconnected_sup_rootClique {S : Type*} [DecidableEq S] {η γ : Finset
  S} (hdisj : Disjoint η γ) (hγ : γ.Nonempty) (G : SimpleGraph ↥(η ∪ γ)) : IsVirialDiagram η γ G ↔
  (∀ u v : ↥(η ∪ γ), u.1 ∈ η → v.1 ∈ η → ¬ G.Adj u v) ∧ 2 ≤ η.card ∧ (G ⊔ rootClique η
  γ).IsBiconnected := by
  let H := G ⊔ rootClique η γ; classical
  have herase_card : ∀ (h2 : 2 ≤ η.card) (a : S), 0 < (η.erase a).card := fun h2 a ↦ by
    by_cases ha : a ∈ η <;> [rw [card_erase_of_mem ha]; rw [erase_eq_of_notMem ha]] <;> omega
  refine ⟨?_, ?_⟩
  · rintro ⟨hno, hreach, havoid⟩; obtain ⟨y₀, hy₀⟩ := hγ
    let y : ↥(η ∪ γ) := ⟨y₀, mem_union_right η hy₀⟩; obtain ⟨x₁, hx₁, _⟩ := hreach y hy₀
    obtain ⟨x₂, hx₂, hx₂₁, _⟩ := havoid y x₁ hy₀ (sub_ne_of_disjoint hdisj.symm hy₀ hx₁)
    have hcard : 2 ≤ η.card := one_lt_card_iff.mpr ⟨x₁.1, x₂.1, hx₁, hx₂, fun h ↦ hx₂₁ (Subtype.ext
      h.symm)⟩
    have hroot : ∀ a b : ↥(η ∪ γ), a.1 ∈ η → b.1 ∈ η → H.Reachable a b := fun a b ha hb ↦ if hab : a
      = b then hab ▸ .rfl else Adj.reachable (Or.inr ⟨hab, ha, hb⟩)
    have : Nonempty ↥(η ∪ γ) := ⟨x₁⟩
    have hH_conn : H.Connected := ⟨fun u w ↦ by
      have to_x₁ : ∀ z : ↥(η ∪ γ), H.Reachable z x₁ := fun z ↦ (Finset.mem_union.mp z.2).elim (fun
        hzη ↦ hroot z x₁ hzη hx₁) fun hzγ ↦
          let ⟨x, hx, hzx⟩ := hreach z hzγ; (hzx.mono le_sup_left).trans (hroot x x₁ hx hx₁)
      exact (to_x₁ u).trans (to_x₁ w).symm⟩
    refine ⟨hno, hcard, hH_conn, fun v hv_cut ↦ hH_conn.isCutVertex_iff_not_preconnected.mp hv_cut
      ?_⟩
    obtain ⟨r₀_val, hr₀_mem⟩ := Finset.card_pos.mp (herase_card hcard v.1)
    have hr₀ := mem_erase.mp hr₀_mem; let r₀ : ({v}ᶜ : Set ↥(η ∪ γ)) := ⟨⟨r₀_val, mem_union_left γ
      hr₀.2⟩, fun h ↦ hr₀.1 (congrArg Subtype.val h)⟩
    have to_r₀ : ∀ u : ({v}ᶜ : Set ↥(η ∪ γ)), (H.induce {v}ᶜ).Reachable u r₀ := fun u ↦ by
      rcases Finset.mem_union.mp u.1.2 with huη | huγ
      · exact if hur : u = r₀ then hur ▸ .rfl
        else Adj.reachable (Or.inr ⟨fun h ↦ hur (Subtype.ext h), huη, hr₀.2⟩)
      · obtain ⟨x, hxη, hxv, p, hpv⟩ := havoid u.1 v huγ u.2
        let q : (H.induce {v}ᶜ).Walk u ⟨x, hxv⟩ := (p.map (Hom.ofLE (le_sup_left : G ≤ H))).induce
          {v}ᶜ fun z hz hzv ↦ by
            rw [Walk.support_map, List.mem_map] at hz; obtain ⟨w, hw, rfl⟩ := hz
            exact hpv (hzv ▸ hw)
        exact q.reachable.trans (if hxr : (⟨x, hxv⟩ : ({v}ᶜ : Set ↥(η ∪ γ))) = r₀ then hxr ▸ .rfl
          else Adj.reachable (Or.inr ⟨fun h ↦ hxr (Subtype.ext h), hxη, hr₀.2⟩))
    exact fun a b ↦ (to_r₀ a).trans (to_r₀ b).symm
  · rintro ⟨hno, hcard, hbi⟩
    have hadj : ∀ a b : ↥(η ∪ γ), H.Adj a b → ¬ (a.1 ∈ η) → G.Adj a b := fun _ _ h ha ↦ h.elim id
      fun hc ↦ (ha hc.2.1).elim
    have havoid : ∀ y v : ↥(η ∪ γ), y.1 ∈ γ → y ≠ v → ∃ x : ↥(η ∪ γ), x.1 ∈ η ∧ x ≠ v ∧ ∃ p : G.Walk
      y x, v ∉ p.support := fun y v _ hyv ↦ by
      obtain ⟨z₀, hz₀_mem⟩ := Finset.card_pos.mp (herase_card hcard v.1)
      have hz₀ := mem_erase.mp hz₀_mem; let z : ↥(η ∪ γ) := ⟨z₀, mem_union_left γ hz₀.2⟩
      have hyv' : y ∈ ({v}ᶜ : Set ↥(η ∪ γ)) := Set.mem_compl_singleton_iff.mpr hyv
      have hzv' : z ∈ ({v}ᶜ : Set ↥(η ∪ γ)) := Set.mem_compl_singleton_iff.mpr fun h ↦ hz₀.1
        (congrArg Subtype.val h)
      obtain ⟨q₀⟩ := hbi.preconnected_induce_compl_singleton v ⟨y, hyv'⟩ ⟨z, hzv'⟩
      let q := q₀.map (Embedding.induce ({v}ᶜ : Set ↥(η ∪ γ))).toHom
      have hv_not_q : v ∉ q.support := fun hvq ↦ by
        rw [Walk.support_map, List.mem_map] at hvq; obtain ⟨w, _, hwv⟩ := hvq; exact w.2 hwv
      obtain ⟨x, hxη, hxq, p, hpq⟩ := exists_walk_first_hit (fun u ↦ u.1 ∈ η) hadj q hz₀.2
      exact ⟨x, hxη, fun hxv ↦ hv_not_q (hxv ▸ hxq), p, fun hvp ↦ hv_not_q (hpq v hvp)⟩
    refine ⟨hno, fun y hy ↦ ?_, havoid⟩; obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < #η)
    obtain ⟨x, hxη, _, p, _⟩ := havoid y ⟨z₀, mem_union_left γ hz₀⟩ hy (sub_ne_of_disjoint
      hdisj.symm hy hz₀); exact ⟨x, hxη, ⟨p⟩⟩

/-- Every field vertex `y ∈ γ` in a rooted virial diagram `G` has degree at least `2`. -/
theorem IsVirialDiagram.two_le_degree_of_mem_right {S : Type*} [DecidableEq S] {η γ : Finset S}
  (hdisj : Disjoint η γ) {G : SimpleGraph ↥(η ∪ γ)} (hG : IsVirialDiagram η γ G) {y : ↥(η ∪ γ)} (hy
  : y.1 ∈ γ) [Fintype (G.neighborSet y)] : 2 ≤ G.degree y := by
  obtain ⟨x₁, hx₁, ⟨p₁⟩⟩ := hG.2.1 y hy; cases p₁ with
  | nil => exact (sub_ne_of_disjoint hdisj.symm hy hx₁ rfl).elim
  | @cons _ u₁ _ hadj₁ _ =>
    obtain ⟨x₂, hx₂, _, p₂, hu₁_not⟩ := hG.2.2 y u₁ hy (G.ne_of_adj hadj₁); cases p₂ with
    | nil => exact (sub_ne_of_disjoint hdisj.symm hy hx₂ rfl).elim
    | @cons _ u₂ _ hadj₂ p₂' =>
      have hu₂_mem : u₂ ∈ (Walk.cons hadj₂ p₂').support := List.mem_cons_of_mem y
        (Walk.start_mem_support p₂'); rw [← G.card_neighborFinset_eq_degree]
      exact one_lt_card_iff.mpr ⟨u₁, u₂, (G.mem_neighborFinset y u₁).mpr hadj₁,
        (G.mem_neighborFinset y u₂).mpr hadj₂, fun h ↦ hu₁_not (h ▸ hu₂_mem)⟩

@[simp, grind =] theorem virialDiagrams_empty_right {S : Type*} [DecidableEq S] (η : Finset S) :
  virialDiagrams η ∅ = {⊥} := by
  ext G; simp only [mem_virialDiagrams, Finset.mem_singleton, isVirialDiagram_iff,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fun _ _ _ _ ↦ by simp⟩
  ext u v; simp only [bot_adj, iff_false]; exact h u v (by simpa using u.2) (by simpa using v.2)
theorem virialDiagrams_empty_left_of_nonempty {S : Type*} [DecidableEq S] {γ : Finset S} (hγ :
  γ.Nonempty) : virialDiagrams ∅ γ = ∅ := by
  ext G; simp only [mem_virialDiagrams, Finset.notMem_empty, iff_false, isVirialDiagram_iff]
  rintro ⟨_, hreach, _⟩; obtain ⟨y₀, hy₀⟩ := hγ
  obtain ⟨_, hx, _⟩ := hreach ⟨y₀, mem_union_right ∅ hy₀⟩ hy₀; exact hx.elim
theorem virialDiagrams_empty_left_of_ne_empty {S : Type*} [DecidableEq S] {γ : Finset S} (hγ : γ ≠
  ∅) : virialDiagrams ∅ γ = ∅ := virialDiagrams_empty_left_of_nonempty
  (Finset.nonempty_iff_ne_empty.mpr hγ)
theorem virialDiagrams_singleton_left_of_nonempty {S : Type*} [DecidableEq S] {x₁ : S} {γ : Finset
  S} (hdisj : Disjoint {x₁} γ) (hγ : γ.Nonempty) : virialDiagrams {x₁} γ = ∅ := by
  ext G; simp only [mem_virialDiagrams, Finset.notMem_empty, iff_false, isVirialDiagram_iff]
  rintro ⟨_, _, havoid⟩; obtain ⟨y₀, hy₀⟩ := hγ
  obtain ⟨x, hx, hxr, _⟩ := havoid ⟨y₀, mem_union_right {x₁} hy₀⟩ ⟨x₁, mem_union_left γ
    (mem_singleton_self x₁)⟩ hy₀ (sub_ne_of_disjoint hdisj.symm hy₀ (mem_singleton_self x₁))
  exact hxr (Subtype.ext (Finset.mem_singleton.mp hx))
theorem virialDiagrams_singleton_left_of_ne_empty {S : Type*} [DecidableEq S] {x₁ : S} {γ : Finset
  S} (hdisj : Disjoint {x₁} γ) (hγ : γ ≠ ∅) : virialDiagrams {x₁} γ = ∅ :=
  virialDiagrams_singleton_left_of_nonempty hdisj (Finset.nonempty_iff_ne_empty.mpr hγ)

/-! ### 3. Graphical virial kernel and boundary values -/

/-- Graphical virial kernel `ϱ ^ (|η| + |γ|) * exp(-β U(η)) * ∑_{G ∈ D*(η; γ)} w_G` on disjoint
`(η, γ)` and `0` otherwise. -/
def virialGraphKernel {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β ϱ : ℝ) (η γ : Finset S)
  : ℝ := if Disjoint η γ then ϱ ^ (η.card + γ.card) * boltzmannExp β (configEnergy Φ η) * ∑ G ∈
  virialDiagrams η γ, diagramWeight Φ β G else 0
theorem virialGraphKernel_def {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β ϱ : ℝ) (η γ :
  Finset S) : virialGraphKernel Φ β ϱ η γ = if Disjoint η γ then ϱ ^ (η.card + γ.card) *
  boltzmannExp β (configEnergy Φ η) * ∑ G ∈ virialDiagrams η γ, diagramWeight Φ β G else 0 := by rfl
theorem virialGraphKernel_of_disjoint {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
  {η γ : Finset S} (hdisj : Disjoint η γ) : virialGraphKernel Φ β ϱ η γ = ϱ ^ (η.card + γ.card) *
  boltzmannExp β (configEnergy Φ η) * ∑ G ∈ virialDiagrams η γ, diagramWeight Φ β G := by
  rw [virialGraphKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hdisj h]
theorem virialGraphKernel_of_not_disjoint {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β ϱ :
  ℝ) {η γ : Finset S} (h : ¬ Disjoint η γ) : virialGraphKernel Φ β ϱ η γ = 0 := by
  rw [virialGraphKernel_def, ite_eq_right_iff.mpr fun hd ↦ absurd hd h]
@[simp, grind =] theorem virialGraphKernel_empty_right {S : Type*} [DecidableEq S] (Φ : S → S →
  WithTop ℝ) (β ϱ : ℝ) (η : Finset S) : virialGraphKernel Φ β ϱ η ∅ = ϱ ^ η.card * boltzmannExp β
  (configEnergy Φ η) := by rw [virialGraphKernel_of_disjoint Φ β ϱ (disjoint_empty_right η)]; simp
theorem virialGraphKernel_empty_empty {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β ϱ : ℝ)
  : virialGraphKernel Φ β ϱ ∅ ∅ = 1 := by simp
theorem virialGraphKernel_empty_left_of_ne_empty {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ)
  (β ϱ : ℝ) {γ : Finset S} (hγ : γ ≠ ∅) : virialGraphKernel Φ β ϱ ∅ γ = 0 := by
  rw [virialGraphKernel_of_disjoint Φ β ϱ (disjoint_empty_left γ),
    virialDiagrams_empty_left_of_ne_empty hγ, Finset.sum_empty, mul_zero]
theorem virialGraphKernel_singleton_empty {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β ϱ :
  ℝ) (x₁ : S) : virialGraphKernel Φ β ϱ {x₁} ∅ = ϱ := by simp
theorem virialGraphKernel_singleton_of_ne_empty {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ)
  (β ϱ : ℝ) (x₁ : S) {γ : Finset S} (hγ : γ ≠ ∅) : virialGraphKernel Φ β ϱ {x₁} γ = 0 := by
  by_cases hdisj : Disjoint {x₁} γ
  · rw [virialGraphKernel_of_disjoint Φ β ϱ hdisj, virialDiagrams_singleton_left_of_ne_empty hdisj
      hγ, Finset.sum_empty, mul_zero]
  · exact virialGraphKernel_of_not_disjoint Φ β ϱ hdisj

/-! ### 4. Combinatorial decomposition and Proposition 4.2 -/
private structure TransferAdj {S : Type*} (P : Finset S) (G : SimpleGraph ↥P) {Q : Finset S} (u v :
  ↥Q) : Prop where (hu : u.1 ∈ P) (hv : v.1 ∈ P) (adj : G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩)
private def transferGraph {S : Type*} (P Q : Finset S) (G : SimpleGraph ↥P) : SimpleGraph ↥Q := {
  Adj := TransferAdj P G, symm := ⟨fun _ _ h ↦ ⟨h.hv, h.hu, h.adj.symm⟩⟩,
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.adj⟩ }
private lemma walk_support_subset_of_closed {V : Type*} {H : SimpleGraph V} {A : Set V} (hclosed : ∀
  u v, u ∈ A → H.Adj u v → v ∈ A) {a b : V} (ha : a ∈ A) (q : H.Walk a b) : ∀ w ∈ q.support, w ∈ A
  := by
  induction q with
  | nil => intro _ hw; simp_all
  | @cons u v _ hadj _ ih =>
    intro w hw; exact (List.mem_cons.mp hw).elim (fun h ↦ h ▸ ha) (ih (hclosed u v ha hadj) w)
private lemma walk_transferGraph {S : Type*} {P Q : Finset S} {H : SimpleGraph ↥P} {a b : ↥P} (q :
  H.Walk a b) (ha : a.1 ∈ Q) (hb : b.1 ∈ Q) (hsupp : ∀ w : ↥P, w ∈ q.support → w.1 ∈ Q) : ∃ p :
  (transferGraph P Q H).Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩, ∀ z ∈ p.support, ∃ w ∈ q.support, z.1 = w.1 := by
  induction q with
  | @nil u => exact ⟨.nil, fun _ hz ↦ ⟨u, Walk.start_mem_support .nil,
      congrArg Subtype.val (List.mem_singleton.mp hz)⟩⟩
  | @cons u v _ hadj q' ih =>
    have hv : v.1 ∈ Q := hsupp v (List.mem_cons_of_mem u (Walk.start_mem_support q'))
    obtain ⟨p', hp'⟩ := ih hv hb fun w hw ↦ hsupp w (List.mem_cons_of_mem u hw)
    refine ⟨.cons ⟨u.2, v.2, hadj⟩ p', fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ ⟨u,
      Walk.start_mem_support _, congrArg Subtype.val h⟩) fun hz' ↦ ?_⟩
    obtain ⟨w, hw, hzw⟩ := hp' z hz'; exact ⟨w, List.mem_cons_of_mem u hw, hzw⟩
private lemma walk_avoid_transfer {S : Type*} {P Q : Finset S} {H : SimpleGraph ↥P} {K : SimpleGraph
  ↥Q} (hle : transferGraph P Q H ≤ K) {a b : ↥P} (q : H.Walk a b) (ha : a.1 ∈ Q) (hb : b.1 ∈ Q) {v :
  ↥Q} (hsupp : ∀ w : ↥P, w ∈ q.support → w.1 ∈ Q) (hav : ∀ w : ↥P, w ∈ q.support → w.1 ≠ v.1) : ∃ p
  : K.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩, v ∉ p.support := by
  obtain ⟨p₀, hp₀⟩ := walk_transferGraph q ha hb hsupp
  refine ⟨p₀.map (Hom.ofLE hle), fun hvp ↦ ?_⟩; rw [Walk.support_map, List.mem_map] at hvp
  obtain ⟨z, hz, rfl⟩ := hvp; obtain ⟨w, hw, hzw⟩ := hp₀ z hz; exact hav w hw hzw.symm
section Decomposition
variable {S : Type*} [DecidableEq S]
private lemma diagramWeight_transferGraph (Φ : S → S → WithTop ℝ) (β : ℝ) {η₁ γ₁ η₂ γ₂ : Finset S}
  (hsub : η₁ ∪ γ₁ ⊆ η₂ ∪ γ₂) (G : SimpleGraph ↥(η₁ ∪ γ₁)) : diagramWeight Φ β (transferGraph (η₁ ∪
  γ₁) (η₂ ∪ γ₂) G) = diagramWeight Φ β G := by
  let emb : ↥(η₁ ∪ γ₁) → ↥(η₂ ∪ γ₂) := fun x ↦ ⟨x.1, hsub x.2⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ by
    have hv := congrArg Subtype.val h; exact Subtype.ext hv
  change (∏ e ∈ edgeFin (transferGraph (η₁ ∪ γ₁) (η₂ ∪ γ₂) G), symMayerEdge Φ β (e.map Subtype.val))
    = ∏ e ∈ edgeFin G, symMayerEdge Φ β (e.map Subtype.val)
  symm; refine prod_bij (fun e _ ↦ e.map emb) ?_ (fun _ _ _ _ h ↦ Sym2.map.injective hemb_inj h) ?_
    fun e _ ↦ by induction e using Sym2.ind with | _ _ _ => rfl
  · intro e he; have heG := mem_edgeFin.mp he
    induction e using Sym2.ind with | _ u v => exact mem_edgeFin.mpr ⟨u.2, v.2, heG⟩
  · intro e₂ he₂; have he₂G := mem_edgeFin.mp he₂; induction e₂ using Sym2.ind with
    | _ u v => exact ⟨s(⟨u.1, he₂G.hu⟩, ⟨v.1, he₂G.hv⟩), mem_edgeFin.mpr he₂G.adj, rfl⟩
private def IsExtendedDiagram (θ γ ξ : Finset S) (H : SimpleGraph ↥(θ ∪ γ)) : Prop := (∀ u v : ↥(θ ∪
  γ), u.1 ∈ θ → v.1 ∈ θ → ¬ H.Adj u v) ∧ ((γ \ ξ).Nonempty → (θ ∪ ξ).Nonempty) ∧ (∀ y v : ↥(θ ∪ γ),
  y.1 ∈ γ \ ξ → y ≠ v → ∃ x : ↥(θ ∪ γ), x.1 ∈ θ ∪ ξ ∧ x ≠ v ∧ ∃ p : H.Walk y x, v ∉ p.support)
private lemma IsExtendedDiagram.reachable_of_mem {θ γ ξ : Finset S} (hdisj : Disjoint θ γ) (hξ : ξ ⊆
  γ) {H : SimpleGraph ↥(θ ∪ γ)} (hH : IsExtendedDiagram θ γ ξ H) {y : ↥(θ ∪ γ)} (hy : y.1 ∈ γ \ ξ) :
  ∃ x : ↥(θ ∪ γ), x.1 ∈ θ ∪ ξ ∧ H.Reachable y x := by
  obtain ⟨r₀, hr₀⟩ := hH.2.1 ⟨y.1, hy⟩; let r : ↥(θ ∪ γ) := ⟨r₀, union_subset_union_right hξ hr₀⟩
  have hd_out : Disjoint (θ ∪ ξ) (γ \ ξ) := disjoint_union_left.mpr ⟨hdisj.mono_right sdiff_subset,
    disjoint_sdiff_self_right⟩
  obtain ⟨x, hx, _, p, _⟩ := hH.2.2 y r hy (sub_ne_of_disjoint hd_out.symm hy hr₀)
  exact ⟨x, hx, ⟨p⟩⟩
private lemma extended_avoid_of_le {θ₀ γ₀ ξ₀ Q R : Finset S} (hd₀ : Disjoint θ₀ γ₀) (hξ₀ : ξ₀ ⊆ γ₀)
  (hsub : θ₀ ∪ γ₀ ⊆ Q) (hinc : θ₀ ∪ ξ₀ ⊆ R) {H₀ : SimpleGraph ↥(θ₀ ∪ γ₀)} (hH₀ : IsExtendedDiagram
  θ₀ γ₀ ξ₀ H₀) {H : SimpleGraph ↥Q} (hle : transferGraph (θ₀ ∪ γ₀) Q H₀ ≤ H) {y v : ↥Q} (hyv : y ≠
  v) (hy : y.1 ∈ γ₀ \ ξ₀) : ∃ x : ↥Q, x.1 ∈ R ∧ x ≠ v ∧ ∃ p : H.Walk y x, v ∉ p.support := by
  have hy₀ : y.1 ∈ θ₀ ∪ γ₀ := mem_union_right θ₀ (mem_sdiff.mp hy).1
  by_cases hv₀ : v.1 ∈ θ₀ ∪ γ₀
  · obtain ⟨x, hx, hxv, q, hvq⟩ := hH₀.2.2 ⟨y.1, hy₀⟩ ⟨v.1, hv₀⟩ hy (sub_ne_of_ne hyv hy₀ hv₀)
    obtain ⟨p, hpv⟩ := walk_avoid_transfer hle q y.2 (hsub x.2) (fun w _ ↦ hsub w.2) fun w hw h ↦
      hvq ((Subtype.ext h : w = ⟨v.1, hv₀⟩) ▸ hw)
    exact ⟨⟨x.1, hsub x.2⟩, hinc hx, sub_mk_ne hxv (hsub x.2), p, hpv⟩
  · obtain ⟨x, hx, ⟨q⟩⟩ := hH₀.reachable_of_mem hd₀ hξ₀ (y := ⟨y.1, hy₀⟩) hy
    obtain ⟨p, hpv⟩ := walk_avoid_transfer hle q y.2 (hsub x.2) (fun w _ ↦ hsub w.2) fun w _ h ↦ hv₀
      (h ▸ w.2); refine ⟨⟨x.1, hsub x.2⟩, hinc hx, fun h ↦ ?_, p, hpv⟩
    have hval : x.1 = v.1 := congrArg Subtype.val h; exact hv₀ (hval ▸ x.2)
private lemma transfer_closed_isExtended {θ γ ξ θ₀ γ₀ ξ₀ : Finset S} {H : SimpleGraph ↥(θ ∪ γ)} (hH
  : IsExtendedDiagram θ γ ξ H) (hsub : θ₀ ∪ γ₀ ⊆ θ ∪ γ) (hθ : θ₀ ⊆ θ) (hsdiff : γ₀ \ ξ₀ ⊆ γ \ ξ)
  (hclosed : ∀ u v : ↥(θ ∪ γ), u.1 ∈ θ₀ ∪ γ₀ → H.Adj u v → v.1 ∈ θ₀ ∪ γ₀) (hinter : ∀ z, z ∈ θ ∪ ξ →
  z ∈ θ₀ ∪ γ₀ → z ∈ θ₀ ∪ ξ₀) (hne : (γ₀ \ ξ₀).Nonempty → (θ₀ ∪ ξ₀).Nonempty) : IsExtendedDiagram θ₀
  γ₀ ξ₀ (transferGraph (θ ∪ γ) (θ₀ ∪ γ₀) H) := by
  refine ⟨fun _ _ hu hv htr ↦ hH.1 _ _ (hθ hu) (hθ hv) htr.adj, hne, fun y v hy hyv ↦ ?_⟩
  obtain ⟨x, hx, hxq_ne, q, hvq⟩ := hH.2.2 ⟨y.1, hsub y.2⟩ ⟨v.1, hsub v.2⟩ (hsdiff hy) (sub_ne_of_ne
    hyv (hsub y.2) (hsub v.2))
  have hsupp := walk_support_subset_of_closed (A := {w : ↥(θ ∪ γ) | w.1 ∈ θ₀ ∪ γ₀}) hclosed y.2 q
  have hx₀ : x.1 ∈ θ₀ ∪ γ₀ := hsupp x (Walk.end_mem_support q)
  obtain ⟨p, hpv⟩ := walk_avoid_transfer le_rfl q y.2 hx₀ hsupp fun w hw h ↦ hvq ((Subtype.ext h : w
    = ⟨v.1, hsub v.2⟩) ▸ hw); exact ⟨⟨x.1, hx₀⟩, hinter x.1 hx hx₀, sub_mk_ne hxq_ne hx₀, p, hpv⟩
private def extendedDiagrams (θ γ ξ : Finset S) : Finset (SimpleGraph ↥(θ ∪ γ)) := cfilter
  (IsExtendedDiagram θ γ ξ) Finset.univ
private lemma mem_extendedDiagrams {θ γ ξ : Finset S} {H : SimpleGraph ↥(θ ∪ γ)} : H ∈
  extendedDiagrams θ γ ξ ↔ IsExtendedDiagram θ γ ξ H := by simp [extendedDiagrams, mem_cfilter]
private def innerGraph (θ γ ξ : Finset S) : SimpleGraph ↥(θ ∪ γ) := {
  Adj := fun u v ↦ u ≠ v ∧ u.1 ∈ θ ∪ ξ ∧ v.1 ∈ θ ∪ ξ ∧ ¬ (u.1 ∈ θ ∧ v.1 ∈ θ),
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h3, h2, fun ⟨a, b⟩ ↦ h4 ⟨b, a⟩⟩⟩,
  loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
private def innerPairSet (θ γ ξ : Finset S) : Finset (Sym2 ↥(θ ∪ γ)) := edgeFin (innerGraph θ γ ξ)
private lemma mem_innerPairSet_mk {θ γ ξ : Finset S} {u v : ↥(θ ∪ γ)} : s(u, v) ∈ innerPairSet θ γ ξ
  ↔ u ≠ v ∧ u.1 ∈ θ ∪ ξ ∧ v.1 ∈ θ ∪ ξ ∧ ¬ (u.1 ∈ θ ∧ v.1 ∈ θ) := mem_edgeFin
private def graphOfPairs (θ γ ξ : Finset S) (E : Finset (Sym2 ↥(θ ∪ γ))) : SimpleGraph ↥(θ ∪ γ) := {
  Adj := fun u v ↦ s(u, v) ∈ E ∧ s(u, v) ∈ innerPairSet θ γ ξ,
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ by rw [Sym2.eq_swap]; exact ⟨h1, h2⟩⟩,
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ (mem_innerPairSet_mk.mp h2).1 rfl⟩ }
private lemma diagramWeight_graphOfPairs (Φ : S → S → WithTop ℝ) (β : ℝ) {θ γ ξ : Finset S} {E :
  Finset (Sym2 ↥(θ ∪ γ))} (hE : E ⊆ innerPairSet θ γ ξ) : diagramWeight Φ β (graphOfPairs θ γ ξ E) =
  ∏ e ∈ E, symMayerEdge Φ β (e.map Subtype.val) := by
  change (∏ e ∈ edgeFin (graphOfPairs θ γ ξ E), symMayerEdge Φ β (e.map Subtype.val)) = _
  congr 1; ext e; rw [mem_edgeFin]
  induction e using Sym2.ind with | _ _ _ => exact ⟨And.left, fun he ↦ ⟨he, hE he⟩⟩
private lemma prod_innerPairSet_one_add {Φ : S → S → WithTop ℝ} (hΦ : IsSymmetricPotential Φ) (β :
  ℝ) {θ γ ξ : Finset S} (hdisj : Disjoint θ γ) (hξ : ξ ⊆ γ) : (∏ e ∈ innerPairSet θ γ ξ, (1 +
  symMayerEdge Φ β (e.map Subtype.val))) = boltzmannExp β (configEnergy Φ ξ) * boltzmannExp β
  (crossEnergy Φ θ ξ) := by
  induction ξ using Finset.induction_on with
  | empty =>
    rw [show innerPairSet θ γ ∅ = ∅ by ext e; induction e using Sym2.ind with | _ u v =>
      simp only [mem_innerPairSet_mk, union_empty, Finset.notMem_empty, iff_false]
      exact fun ⟨_, hu, hv, hn⟩ ↦ hn ⟨hu, hv⟩]; simp
  | @insert z s hz ih =>
    have hsγ : s ⊆ γ := (subset_insert z s).trans hξ; have hzγ : z ∈ γ := hξ (mem_insert_self z s)
    have hzθ : z ∉ θ := Finset.disjoint_right.mp hdisj hzγ
    have hzs_θ : z ∉ θ ∪ s := notMem_union.mpr ⟨hzθ, hz⟩
    let starFn : ↥(θ ∪ s) → Sym2 ↥(θ ∪ γ) := fun w ↦ s(⟨z, mem_union_right θ hzγ⟩, ⟨w.1,
      union_subset_union_right hsγ w.2⟩)
    have hinj : Function.Injective starFn := fun w₁ _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, hw⟩ | ⟨_, hzw⟩
      · exact Subtype.ext (Subtype.mk.inj hw)
      · have hval : w₁.1 = z := Subtype.mk.inj hzw; exact (hzs_θ (hval ▸ w₁.2)).elim
    have hsub_ins : θ ∪ s ⊆ θ ∪ insert z s := union_subset_union_right (subset_insert z s)
    have hmem_z_or : ∀ {x : S}, x ∈ θ ∪ insert z s → x = z ∨ x ∈ θ ∪ s := fun hx ↦
      (Finset.mem_union.mp hx).elim (fun h ↦ Or.inr (mem_union_left s h)) fun hxzs ↦
      (Finset.mem_insert.mp hxzs).imp id (mem_union_right θ)
    have hsplit : innerPairSet θ γ (insert z s) = innerPairSet θ γ s ∪ (Finset.univ : Finset ↥(θ ∪
      s)).image starFn := by
      ext e; induction e using Sym2.ind with | _ u v =>
        simp only [mem_innerPairSet_mk, Finset.mem_image, Finset.mem_univ, true_and, starFn,
          Sym2.eq_iff, Finset.mem_union (s := innerPairSet θ γ s)]
        refine ⟨fun ⟨huv, hu, hv, hnotθ⟩ ↦ ?_, ?_⟩
        · rcases hmem_z_or hu with huz | hus <;> rcases hmem_z_or hv with hvz | hvs
          · exact (huv (Subtype.ext (huz.trans hvz.symm))).elim
          · exact Or.inr ⟨⟨v.1, hvs⟩, Or.inl ⟨Subtype.ext huz.symm, Subtype.ext rfl⟩⟩
          · exact Or.inr ⟨⟨u.1, hus⟩, Or.inr ⟨Subtype.ext hvz.symm, Subtype.ext rfl⟩⟩
          · exact Or.inl ⟨huv, hus, hvs, hnotθ⟩
        · rintro (⟨huv, hu, hv, hnotθ⟩ | ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          · exact ⟨huv, hsub_ins hu, hsub_ins hv, hnotθ⟩
          · exact ⟨fun h ↦ hzs_θ ((Subtype.mk.inj h : z = w.1) ▸ w.2), mem_union_right θ
              (mem_insert_self z s), hsub_ins w.2, fun ⟨hz_in, _⟩ ↦ hzθ hz_in⟩
          · exact ⟨fun h ↦ hzs_θ ((Subtype.mk.inj h : w.1 = z) ▸ w.2), hsub_ins w.2, mem_union_right
              θ (mem_insert_self z s), fun ⟨_, hz_in⟩ ↦ hzθ hz_in⟩
    have hdisj_sets : Disjoint (innerPairSet θ γ s) ((Finset.univ : Finset ↥(θ ∪ s)).image starFn)
      := Finset.disjoint_right.mpr fun _ hw hm ↦
      let ⟨_, _, hEq⟩ := Finset.mem_image.mp hw; hzs_θ (mem_innerPairSet_mk.mp (hEq ▸ hm)).2.1
    rw [hsplit, prod_union hdisj_sets, ih hsγ, prod_image fun _ _ _ _ h ↦ hinj h]
    have hterm : ∀ w : ↥(θ ∪ s), 1 + symMayerEdge Φ β ((starFn w).map Subtype.val) = boltzmannExp β
      (Φ z w.1) := fun w ↦ by
      change 1 + symMayerEdge Φ β s(z, w.1) = boltzmannExp β (Φ z w.1)
      rw [symMayerEdge_mk hΦ]; ring
    simp_rw [hterm]; rw [prod_coe_sort (θ ∪ s) fun x ↦ boltzmannExp β (Φ z x), prod_union
      (hdisj.mono_right hsγ), show (∏ x ∈ θ, boltzmannExp β (Φ z x)) = boltzmannExp β (crossEnergy Φ
      θ {z}) by
        rw [crossEnergy_singleton_right, boltzmannExp_finset_sum]
        exact prod_congr rfl fun x _ ↦ by rw [isSymmetricPotential_iff.mp hΦ z x],
      ← boltzmannExp_finset_sum, ← crossEnergy_singleton_left, configEnergy_insert hΦ hz,
      crossEnergy_insert_right Φ θ hz, boltzmannExp_add, boltzmannExp_add]; ring
private lemma sum_extendedDiagrams_eq {Φ : S → S → WithTop ℝ} (hΦ : IsSymmetricPotential Φ) (β : ℝ)
  {θ γ ξ : Finset S} (hdisj : Disjoint θ γ) (hξ : ξ ⊆ γ) : ∑ H ∈ extendedDiagrams θ γ ξ,
  diagramWeight Φ β H = boltzmannExp β (configEnergy Φ ξ) * boltzmannExp β (crossEnergy Φ θ ξ) * ∑
  G₀ ∈ virialDiagrams (θ ∪ ξ) (γ \ ξ), diagramWeight Φ β G₀ := by
  have hU : (θ ∪ ξ) ∪ (γ \ ξ) = θ ∪ γ := by rw [union_assoc, union_sdiff_of_subset hξ]
  have hd_out : Disjoint (θ ∪ ξ) (γ \ ξ) := disjoint_union_left.mpr ⟨hdisj.mono_right sdiff_subset,
    disjoint_sdiff_self_right⟩
  symm; trans ∑ p ∈ (innerPairSet θ γ ξ).powerset ×ˢ virialDiagrams (θ ∪ ξ) (γ \ ξ), (∏ e ∈ p.1,
    symMayerEdge Φ β (e.map Subtype.val)) * diagramWeight Φ β p.2
  · rw [← prod_innerPairSet_one_add hΦ β hdisj hξ, prod_one_add, sum_mul, sum_product]
    exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
  let buildH : Finset (Sym2 ↥(θ ∪ γ)) × SimpleGraph ↥((θ ∪ ξ) ∪ (γ \ ξ)) → SimpleGraph ↥(θ ∪ γ) :=
    fun p ↦ graphOfPairs θ γ ξ p.1 ⊔ transferGraph ((θ ∪ ξ) ∪ (γ \ ξ)) (θ ∪ γ) p.2
  have hE_char : ∀ {E G₀}, E ⊆ innerPairSet θ γ ξ → IsVirialDiagram (θ ∪ ξ) (γ \ ξ) G₀ → ∀ u v, s(u,
    v) ∈ E ↔ (buildH (E, G₀)).Adj u v ∧ s(u, v) ∈ innerPairSet θ γ ξ := fun hE hG₀ u v ↦ ⟨fun he ↦
    ⟨Or.inl ⟨he, hE he⟩, hE he⟩, fun ⟨hadj, hm⟩ ↦ hadj.elim And.left fun htr ↦ (hG₀.1 _ _
    (mem_innerPairSet_mk.mp hm).2.1 (mem_innerPairSet_mk.mp hm).2.2.1 htr.adj).elim⟩
  have hG_char : ∀ {E G₀}, IsVirialDiagram (θ ∪ ξ) (γ \ ξ) G₀ → ∀ u v, G₀.Adj u v ↔ (buildH (E,
    G₀)).Adj ⟨u.1, hU ▸ u.2⟩ ⟨v.1, hU ▸ v.2⟩ ∧ s(⟨u.1, hU ▸ u.2⟩, ⟨v.1, hU ▸ v.2⟩) ∉ innerPairSet θ
    γ ξ := fun hG₀ u v ↦ ⟨fun hg ↦ ⟨Or.inr ⟨u.2, v.2, hg⟩, fun hm ↦ hG₀.1 u v
    (mem_innerPairSet_mk.mp hm).2.1 (mem_innerPairSet_mk.mp hm).2.2.1 hg⟩, fun ⟨hadj, hnm⟩ ↦
    hadj.elim (fun hgp ↦ (hnm hgp.2).elim) fun htr ↦ htr.adj⟩
  refine sum_bij (fun p _ ↦ buildH p) ?_ ?_ ?_ ?_
  · rintro ⟨E, G₀⟩ hp; have hG₀ := mem_virialDiagrams.mp (mem_product.mp hp).2
    rw [mem_extendedDiagrams]; refine ⟨fun u v huθ hvθ hadj ↦ hadj.elim (fun ⟨_, hm⟩ ↦
      (mem_innerPairSet_mk.mp hm).2.2.2 ⟨huθ, hvθ⟩) (fun htr ↦ hG₀.1 _ _ (mem_union_left ξ huθ)
      (mem_union_left ξ hvθ) htr.adj), fun ⟨y₀, hy₀⟩ ↦ (hG₀.2.1 ⟨y₀, mem_union_right (θ ∪ ξ) hy₀⟩
      hy₀).elim (fun x hx ↦ ⟨x.1, hx.1⟩), fun y v hy hyv ↦ ?_⟩
    obtain ⟨x, hx, hxv, p₀, hp₀v⟩ := hG₀.2.2 ⟨y.1, hU.symm ▸ y.2⟩ ⟨v.1, hU.symm ▸ v.2⟩ hy
      (sub_ne_of_ne hyv (hU.symm ▸ y.2) (hU.symm ▸ v.2))
    obtain ⟨pH, hpHv⟩ := walk_avoid_transfer (le_sup_right : _ ≤ buildH (E, G₀)) p₀ y.2 (hU ▸ x.2)
      (fun w _ ↦ hU ▸ w.2) fun w hw h ↦ hp₀v ((Subtype.ext h : w = ⟨v.1, hU.symm ▸ v.2⟩) ▸ hw)
    exact ⟨⟨x.1, hU ▸ x.2⟩, hx, sub_mk_ne hxv (hU ▸ x.2), pH, hpHv⟩
  · rintro ⟨E₁, G₁⟩ hp₁ ⟨E₂, G₂⟩ hp₂ heq
    rcases mem_product.mp hp₁ with ⟨hE₁, hG₁⟩; rcases mem_product.mp hp₂ with ⟨hE₂, hG₂⟩
    exact Prod.ext (by ext e; induction e using Sym2.ind with
        | _ u v => rw [hE_char (mem_powerset.mp hE₁) (mem_virialDiagrams.mp hG₁), hE_char
          (mem_powerset.mp hE₂) (mem_virialDiagrams.mp hG₂), heq])
      (by ext u v; rw [hG_char (mem_virialDiagrams.mp hG₁), hG_char (mem_virialDiagrams.mp hG₂),
        heq])
  · intro H hH; have hH_ext := mem_extendedDiagrams.mp hH
    let E := cfilter (· ∈ H.edgeSet) (innerPairSet θ γ ξ)
    have hE : E ⊆ innerPairSet θ γ ξ := fun _ hx ↦ (mem_cfilter.mp hx).1
    let Hcut : SimpleGraph ↥(θ ∪ γ) := {
      Adj := fun u v ↦ H.Adj u v ∧ ¬ (u.1 ∈ θ ∪ ξ ∧ v.1 ∈ θ ∪ ξ),
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩⟩⟩,
      loopless := ⟨fun _ ⟨h, _⟩ ↦ H.loopless.irrefl _ h⟩ }
    let G₀ := transferGraph (θ ∪ γ) ((θ ∪ ξ) ∪ (γ \ ξ)) Hcut
    have hadj_cut : ∀ a b : ↥(θ ∪ γ), H.Adj a b → ¬ (a.1 ∈ θ ∪ ξ) → Hcut.Adj a b := fun _ _ hab ha ↦
      ⟨hab, fun ⟨ha', _⟩ ↦ ha ha'⟩
    have havoid₀ : ∀ y v : ↥((θ ∪ ξ) ∪ (γ \ ξ)), y.1 ∈ γ \ ξ → y ≠ v → ∃ x : ↥((θ ∪ ξ) ∪ (γ \ ξ)),
      x.1 ∈ θ ∪ ξ ∧ x ≠ v ∧ ∃ p : G₀.Walk y x, v ∉ p.support := by
      intro y v hy hyv; obtain ⟨z, hz, _, q, hvq⟩ := hH_ext.2.2 ⟨y.1, hU ▸ y.2⟩ ⟨v.1, hU ▸ v.2⟩ hy
        (sub_ne_of_ne hyv (hU ▸ y.2) (hU ▸ v.2))
      obtain ⟨x, hx, hxq, p, hpq⟩ := exists_walk_first_hit (fun u ↦ u.1 ∈ θ ∪ ξ) hadj_cut q hz
      obtain ⟨p₀, hp₀v⟩ := walk_avoid_transfer (le_rfl : _ ≤ G₀) p y.2 (hU.symm ▸ x.2) (fun w _ ↦
        hU.symm ▸ w.2) fun w hw h ↦ hvq ((Subtype.ext h : w = ⟨v.1, hU ▸ v.2⟩) ▸ hpq w hw)
      refine ⟨⟨x.1, hU.symm ▸ x.2⟩, hx, fun h ↦ ?_, p₀, hp₀v⟩
      have hvx : (⟨v.1, hU ▸ v.2⟩ : ↥(θ ∪ γ)) = x := Subtype.ext (congrArg Subtype.val h).symm
      exact hvq (hvx ▸ hxq)
    have hG₀_mem : IsVirialDiagram (θ ∪ ξ) (γ \ ξ) G₀ := by
      refine ⟨fun _ _ hu hv htr ↦ htr.adj.2 ⟨hu, hv⟩, fun y hy ↦ ?_, havoid₀⟩
      obtain ⟨r₀, hr₀⟩ := hH_ext.2.1 ⟨y.1, hy⟩
      obtain ⟨x, hx, _, p, _⟩ := havoid₀ y ⟨r₀, mem_union_left (γ \ ξ) hr₀⟩ hy (sub_ne_of_disjoint
        hd_out.symm hy hr₀); exact ⟨x, hx, ⟨p⟩⟩
    refine ⟨(E, G₀), mem_product.mpr ⟨mem_powerset.mpr hE, mem_virialDiagrams.mpr hG₀_mem⟩, ?_⟩
    ext u v; simp only [buildH, graphOfPairs, transferGraph, G₀, Hcut]
    refine ⟨fun h ↦ h.elim (fun ⟨he, _⟩ ↦ (mem_cfilter.mp he).2) (·.adj.adj.1), fun hh ↦ ?_⟩
    by_cases hin : u.1 ∈ θ ∪ ξ ∧ v.1 ∈ θ ∪ ξ
    · have hm : s(u, v) ∈ innerPairSet θ γ ξ := mem_innerPairSet_mk.mpr ⟨H.ne_of_adj hh, hin.1,
        hin.2, fun ⟨huθ, hvθ⟩ ↦ hH_ext.1 u v huθ hvθ hh⟩
      exact Or.inl ⟨mem_cfilter.mpr ⟨hm, hh⟩, hm⟩
    · exact Or.inr ⟨hU.symm ▸ u.2, hU.symm ▸ v.2, ⟨u.2, v.2, hh, hin⟩⟩
  · rintro ⟨E, G₀⟩ hp; rcases mem_product.mp hp with ⟨hE, hG₀⟩; dsimp only [buildH]
    rw [diagramWeight_sup_of_disjoint, diagramWeight_graphOfPairs Φ β (mem_powerset.mp hE),
      diagramWeight_transferGraph Φ β hU.le G₀]
    rintro u v ⟨⟨_, hm⟩, htr⟩; exact (mem_virialDiagrams.mp hG₀).1 _ _ (mem_innerPairSet_mk.mp
      hm).2.1 (mem_innerPairSet_mk.mp hm).2.2.1 htr.adj
private def badSet (θ γ : Finset S) (H : SimpleGraph ↥(θ ∪ γ)) : Finset S := cfilter (fun y ↦ ∀ (hy
  : y ∈ θ ∪ γ) (x : ↥(θ ∪ γ)), x.1 ∈ θ → ¬ H.Reachable ⟨y, hy⟩ x) γ
private lemma mem_badSet {θ γ : Finset S} {H : SimpleGraph ↥(θ ∪ γ)} {y : S} : y ∈ badSet θ γ H ↔ y
  ∈ γ ∧ ∀ (hy : y ∈ θ ∪ γ) (x : ↥(θ ∪ γ)), x.1 ∈ θ → ¬ H.Reachable ⟨y, hy⟩ x := mem_cfilter
private lemma exists_reachable_of_notMem_badSet {θ γ : Finset S} {H : SimpleGraph ↥(θ ∪ γ)} {y : ↥(θ
  ∪ γ)} (hy : y.1 ∈ γ) (hnot : y.1 ∉ badSet θ γ H) : ∃ x : ↥(θ ∪ γ), x.1 ∈ θ ∧ H.Reachable y x := by
  by_contra hno; push Not at hno; exact hnot (mem_badSet.mpr ⟨hy, fun hy' x hx ↦ by
    rw [show (⟨y.1, hy'⟩ : ↥(θ ∪ γ)) = y from Subtype.ext rfl]; exact hno x hx⟩)
private def rootStarGraph {η γ : Finset S} (hdisj : Disjoint η γ) {x₁ : S} (hx₁ : x₁ ∈ η)
    (ξ : Finset S) : SimpleGraph ↥(η ∪ γ) := {
  Adj := fun u v ↦ (u.1 = x₁ ∧ v.1 ∈ ξ ∩ γ) ∨ (v.1 = x₁ ∧ u.1 ∈ ξ ∩ γ),
  symm := ⟨fun _ _ h ↦ h.symm⟩,
  loopless := ⟨fun _ h ↦ Finset.disjoint_left.mp hdisj hx₁
    ((h.elim id id).1 ▸ (Finset.mem_inter.mp (h.elim id id).2).2)⟩ }
private lemma diagramWeight_rootStarGraph {Φ : S → S → WithTop ℝ} (hΦ : IsSymmetricPotential Φ) (β :
  ℝ) {η γ : Finset S} (hdisj : Disjoint η γ) {x₁ : S} (hx₁ : x₁ ∈ η) {ξ : Finset S} (hξ : ξ ⊆ γ) :
  diagramWeight Φ β (rootStarGraph hdisj hx₁ ξ) = mayerK Φ β x₁ ξ := by
  let fn : ↥ξ → Sym2 ↥(η ∪ γ) := fun y ↦ s(⟨x₁, mem_union_left γ hx₁⟩, ⟨y.1, mem_union_right η (hξ
    y.2)⟩); have hx₁γ : x₁ ∉ γ := Finset.disjoint_left.mp hdisj hx₁
  have hE : edgeFin (rootStarGraph hdisj hx₁ ξ) = (Finset.univ : Finset ↥ξ).image fn := by
    ext e; rw [mem_edgeFin]; refine ⟨fun hm ↦ ?_, fun he ↦ ?_⟩
    · induction e using Sym2.ind with | _ u v =>
        simp only [Finset.mem_image, Finset.mem_univ, true_and, fn, Sym2.eq_iff]
        exact hm.elim (fun ⟨hux, hvξ⟩ ↦ ⟨⟨v.1, (Finset.mem_inter.mp hvξ).1⟩, Or.inl ⟨Subtype.ext
          hux.symm, Subtype.ext rfl⟩⟩) fun ⟨hvx, huξ⟩ ↦ ⟨⟨u.1, (Finset.mem_inter.mp huξ).1⟩, Or.inr
          ⟨Subtype.ext hvx.symm, Subtype.ext rfl⟩⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
      exact Or.inl ⟨rfl, Finset.mem_inter.mpr ⟨y.2, hξ y.2⟩⟩
  have hinj : Function.Injective fn := fun y₁ _ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, hy⟩ | ⟨_, hry⟩
    · exact Subtype.ext (Subtype.mk.inj hy)
    · have hval : y₁.1 = x₁ := Subtype.mk.inj hry; exact (hx₁γ (hval ▸ hξ y₁.2)).elim
  change (∏ e ∈ edgeFin (rootStarGraph hdisj hx₁ ξ), symMayerEdge Φ β (e.map Subtype.val)) = _
  rw [hE, prod_image fun _ _ _ _ h ↦ hinj h]
  simp_rw [show ∀ y : ↥ξ, symMayerEdge Φ β ((fn y).map Subtype.val) = boltzmannExp β (Φ x₁ y.1) - 1
    from fun y ↦ symMayerEdge_mk hΦ β x₁ y.1]
  rw [prod_coe_sort ξ fun y ↦ boltzmannExp β (Φ x₁ y) - 1, ← mayerK_def]
private def extPairsOn (A : Finset (Finset S)) (θ γ : Finset S) : Finset (Finset S × SimpleGraph ↥(θ
  ∪ γ)) := cfilter (fun p ↦ IsExtendedDiagram θ γ p.1 p.2) (A ×ˢ Finset.univ)
private lemma mem_extPairsOn {A : Finset (Finset S)} {θ γ : Finset S} {p : Finset S × SimpleGraph
  ↥(θ ∪ γ)} : p ∈ extPairsOn A θ γ ↔ p.1 ∈ A ∧ IsExtendedDiagram θ γ p.1 p.2 := by
  simp [extPairsOn, mem_cfilter]
private lemma sum_extPairsOn (A : Finset (Finset S)) (θ γ : Finset S) (g : Finset S → SimpleGraph
  ↥(θ ∪ γ) → ℝ) : ∑ p ∈ extPairsOn A θ γ, g p.1 p.2 = ∑ ξ ∈ A, ∑ H ∈ extendedDiagrams θ γ ξ, g ξ H
  := by
  rw [extPairsOn, cfilter, sum_filter, sum_product]
  refine sum_congr rfl fun ξ _ ↦ ?_; rw [extendedDiagrams, cfilter, sum_filter]
private def badSector (θ γ B : Finset S) : Finset (Finset S × SimpleGraph ↥(θ ∪ γ)) := (extPairsOn
  γ.powerset θ γ).filter fun p ↦ badSet θ γ p.2 = B
private lemma mem_badSector {θ γ B : Finset S} {p : Finset S × SimpleGraph ↥(θ ∪ γ)} : p ∈ badSector
  θ γ B ↔ p.1 ⊆ γ ∧ IsExtendedDiagram θ γ p.1 p.2 ∧ badSet θ γ p.2 = B := by
  simp [badSector, mem_extPairsOn, and_assoc]
private lemma sum_goodSector_eq {Φ : S → S → WithTop ℝ} (hΦ : IsSymmetricPotential Φ) (β : ℝ) {η γ :
  Finset S} (hdisj : Disjoint η γ) {x₁ : S} (hx₁ : x₁ ∈ η) : ∑ p ∈ badSector (η.erase x₁) γ ∅,
  mayerK Φ β x₁ p.1 * diagramWeight Φ β p.2 = ∑ G ∈ virialDiagrams η γ, diagramWeight Φ β G := by
  set θ := η.erase x₁; have hsub : θ ∪ γ ⊆ η ∪ γ := union_subset_union_left (erase_subset x₁ η)
  have hx₁_not : x₁ ∉ θ ∪ γ := notMem_union.mpr ⟨notMem_erase x₁ η, Finset.disjoint_left.mp hdisj
    hx₁⟩; let r₁ : ↥(η ∪ γ) := ⟨x₁, mem_union_left γ hx₁⟩
  let buildG : Finset S × SimpleGraph ↥(θ ∪ γ) → SimpleGraph ↥(η ∪ γ) := fun p ↦ rootStarGraph hdisj
    hx₁ p.1 ⊔ transferGraph (θ ∪ γ) (η ∪ γ) p.2
  have hξ_char : ∀ {ξ H}, ξ ⊆ γ → ∀ y, y ∈ ξ ↔ ∃ hy : y ∈ γ, (buildG (ξ, H)).Adj r₁ ⟨y,
    mem_union_right η hy⟩ := fun hξ y ↦ ⟨fun hy ↦ ⟨hξ hy, Or.inl (Or.inl ⟨rfl, Finset.mem_inter.mpr
    ⟨hy, hξ hy⟩⟩)⟩, fun ⟨hyγ, hadj⟩ ↦ hadj.elim (fun hs ↦ hs.elim (fun h ↦ (Finset.mem_inter.mp
    h.2).1) fun h ↦ (hx₁_not (h.1 ▸ mem_union_right θ hyγ)).elim) fun htr ↦ (hx₁_not htr.hu).elim⟩
  have hH_char : ∀ {ξ H} (u v : ↥(θ ∪ γ)), H.Adj u v ↔ (buildG (ξ, H)).Adj ⟨u.1, hsub u.2⟩ ⟨v.1,
    hsub v.2⟩ := fun u v ↦ ⟨fun hh ↦ Or.inr ⟨u.2, v.2, hh⟩, fun hadj ↦ hadj.elim (fun hs ↦ hs.elim
    (fun h ↦ (hx₁_not (h.1 ▸ u.2)).elim) fun h ↦ (hx₁_not (h.1 ▸ v.2)).elim) fun htr ↦ htr.adj⟩
  refine sum_bij (fun p _ ↦ buildG p) ?_ ?_ ?_ ?_
  · rintro ⟨ξ, H⟩ hp; obtain ⟨hξ, hH_ext, hbad_empty⟩ := mem_badSector.mp hp
    dsimp only at hξ hH_ext hbad_empty
    have hgood : ∀ y : ↥(θ ∪ γ), y.1 ∈ γ → ∃ x : ↥(θ ∪ γ), x.1 ∈ θ ∧ H.Reachable y x := fun y hy ↦
      exists_reachable_of_notMem_badSet hy (by rw [hbad_empty]; exact Finset.notMem_empty _)
    let G := buildG (ξ, H); rw [mem_virialDiagrams, isVirialDiagram_iff]; refine ⟨?_, ?_, ?_⟩
    · rintro u v huη hvη ((⟨_, hvξ⟩ | ⟨_, huξ⟩) | htr)
      · exact Finset.disjoint_left.mp hdisj hvη (Finset.mem_inter.mp hvξ).2
      · exact Finset.disjoint_left.mp hdisj huη (Finset.mem_inter.mp huξ).2
      · exact hH_ext.1 _ _ (mem_erase.mpr ⟨fun h ↦ hx₁_not (h ▸ htr.hu), huη⟩) (mem_erase.mpr ⟨fun h
          ↦ hx₁_not (h ▸ htr.hv), hvη⟩) htr.adj
    · intro y hy; obtain ⟨x, hxθ, ⟨q⟩⟩ := hgood ⟨y.1, mem_union_right θ hy⟩ hy
      obtain ⟨p, _⟩ := walk_transferGraph q y.2 (hsub x.2) fun w _ ↦ hsub w.2
      exact ⟨⟨x.1, hsub x.2⟩, erase_subset x₁ η hxθ, p.reachable.mono le_sup_right⟩
    · intro y v hy hyv; have hy' : y.1 ∈ θ ∪ γ := mem_union_right θ hy
      by_cases hvx₁ : v.1 = x₁
      · obtain ⟨x, hxθ, ⟨q⟩⟩ := hgood ⟨y.1, hy'⟩ hy
        obtain ⟨p, hpv⟩ := walk_avoid_transfer (le_sup_right : _ ≤ G) q y.2 (hsub x.2) (fun w _ ↦
          hsub w.2) fun w _ h ↦ hx₁_not (hvx₁ ▸ h ▸ w.2)
        exact ⟨⟨x.1, hsub x.2⟩, erase_subset x₁ η hxθ, fun h ↦ (mem_erase.mp hxθ).1 ((congrArg
          Subtype.val h).trans hvx₁), p, hpv⟩
      · have hv' : v.1 ∈ θ ∪ γ := (Finset.mem_union.mp v.2).elim (fun hvη ↦ mem_union_left γ
          (mem_erase.mpr ⟨hvx₁, hvη⟩)) (mem_union_right θ)
        have hr₁v : r₁ ≠ v := fun h ↦ hvx₁ (congrArg Subtype.val h).symm
        by_cases hyξ : y.1 ∈ ξ
        · exact ⟨r₁, hx₁, hr₁v, .cons (Or.inl (Or.inr ⟨rfl, Finset.mem_inter.mpr ⟨hyξ, hy⟩⟩)) .nil,
            by simp [hyv.symm, hr₁v.symm]⟩
        · obtain ⟨w, hw, hwv₀, q, hvq⟩ := hH_ext.2.2 ⟨y.1, hy'⟩ ⟨v.1, hv'⟩ (mem_sdiff.mpr ⟨hy, hyξ⟩)
            (sub_ne_of_ne hyv hy' hv')
          obtain ⟨pG, hvpG⟩ := walk_avoid_transfer (le_sup_right : _ ≤ G) q y.2 (hsub w.2) (fun u _
            ↦ hsub u.2) fun u hu h ↦ hvq ((Subtype.ext h : u = ⟨v.1, hv'⟩) ▸ hu)
          rcases Finset.mem_union.mp hw with hwθ | hwξ
          · exact ⟨⟨w.1, hsub w.2⟩, erase_subset x₁ η hwθ, sub_mk_ne hwv₀ (hsub w.2), pG, hvpG⟩
          · have hadj_wr : G.Adj ⟨w.1, hsub w.2⟩ r₁ := Or.inl (Or.inr ⟨rfl, Finset.mem_inter.mpr
              ⟨hwξ, hξ hwξ⟩⟩); refine ⟨r₁, hx₁, hr₁v, pG.append (.cons hadj_wr .nil), fun hvp ↦ ?_⟩
            rw [Walk.support_append, List.mem_append] at hvp
            exact hvp.elim hvpG fun hvp₂ ↦ by simp at hvp₂; exact hr₁v hvp₂.symm
  · rintro ⟨ξ₁, H₁⟩ hp₁ ⟨ξ₂, H₂⟩ hp₂ heq
    exact Prod.ext (by ext y; rw [hξ_char (mem_badSector.mp hp₁).1, hξ_char (mem_badSector.mp
      hp₂).1, heq]) (by ext u v; rw [hH_char, hH_char, heq])
  · intro G hG_mem; have hG := mem_virialDiagrams.mp hG_mem
    let ξ := cfilter (fun y ↦ ∃ hy : y ∈ η ∪ γ, G.Adj r₁ ⟨y, hy⟩) γ
    have hξ : ξ ⊆ γ := fun _ hx ↦ (mem_cfilter.mp hx).1; let H := transferGraph (η ∪ γ) (θ ∪ γ) G
    have hr₁_neigh : ∀ b : ↥(η ∪ γ), G.Adj r₁ b → b.1 ∈ ξ := fun b hb ↦ (Finset.mem_union.mp
      b.2).elim (fun hbη ↦ (hG.1 r₁ b hx₁ hbη hb).elim) fun hbγ ↦ mem_cfilter.mpr ⟨hbγ, b.2, hb⟩
    have hmem_ξ : ∀ b : ↥(η ∪ γ), b.1 ∈ ξ ∩ γ ↔ G.Adj r₁ b := fun b ↦ ⟨fun hb ↦
      ((mem_cfilter.mp (Finset.mem_inter.mp hb).1).2).elim fun hy hadj ↦
        (Subtype.ext rfl : (⟨b.1, hy⟩ : ↥(η ∪ γ)) = b) ▸ hadj,
      fun hb ↦ Finset.mem_inter.mpr ⟨hr₁_neigh b hb, hξ (hr₁_neigh b hb)⟩⟩
    let Gavoid : SimpleGraph ↥(η ∪ γ) := {
      Adj := fun a b ↦ G.Adj a b ∧ a ≠ r₁ ∧ b ≠ r₁,
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩,
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
    have hadj_av : ∀ a b : ↥(η ∪ γ), G.Adj a b → ¬ (a.1 ∈ η ∪ ξ) → Gavoid.Adj a b := fun a _ hab ha
      ↦ ⟨hab, fun h ↦ ha (mem_union_left ξ ((congrArg Subtype.val h : a.1 = x₁).symm ▸ hx₁)), fun h
      ↦ ha (mem_union_right η (hr₁_neigh a (h ▸ hab : G.Adj a r₁).symm))⟩
    have hbad_empty : badSet θ γ H = ∅ := by
      ext y; simp only [Finset.notMem_empty, iff_false, mem_badSet]; rintro ⟨hyγ, hno⟩
      obtain ⟨x, hxη, hxr₁, q, hr₁q⟩ := hG.2.2 ⟨y, mem_union_right η hyγ⟩ r₁ hyγ (sub_ne_of_disjoint
        hdisj.symm hyγ hx₁); have hxθ : x.1 ∈ θ := mem_erase.mpr ⟨fun h ↦ hxr₁ (Subtype.ext h), hxη⟩
      obtain ⟨pH, _⟩ := walk_transferGraph q (mem_union_right θ hyγ) (mem_union_left γ hxθ) fun w hw
        ↦ (Finset.mem_union.mp w.2).elim (fun hwη ↦ mem_union_left γ (mem_erase.mpr ⟨fun h ↦ hr₁q
        ((Subtype.ext h : w = r₁) ▸ hw), hwη⟩)) (mem_union_right θ)
      exact hno (mem_union_right θ hyγ) ⟨x.1, mem_union_left γ hxθ⟩ hxθ ⟨pH⟩
    have hH_ext : IsExtendedDiagram θ γ ξ H := by
      refine ⟨fun _ _ hu hv htr ↦ hG.1 _ _ (erase_subset x₁ η hu) (erase_subset x₁ η hv) htr.adj,
        ?_, ?_⟩
      · rintro ⟨y₀, hy₀⟩; have h2 := ((isVirialDiagram_iff_isBiconnected_sup_rootClique hdisj ⟨y₀,
          (mem_sdiff.mp hy₀).1⟩ G).mp hG).2.1
        exact (Finset.card_pos.mp (by rw [card_erase_of_mem hx₁]; omega : 0 < θ.card)).mono
          Finset.subset_union_left
      · intro y v hy hyv; let yG : ↥(η ∪ γ) := ⟨y.1, hsub y.2⟩; let vG : ↥(η ∪ γ) := ⟨v.1, hsub v.2⟩
        obtain ⟨z, hzη, _, q, hvq⟩ := hG.2.2 yG vG (mem_sdiff.mp hy).1 (sub_ne_of_ne hyv (hsub y.2)
          (hsub v.2))
        obtain ⟨x, hx, hxq, p, hpq⟩ := exists_walk_first_hit (fun u ↦ u.1 ∈ η ∪ ξ) hadj_av q
          (mem_union_left ξ hzη)
        have hsupp_ne : ∀ w ∈ p.support, w ≠ r₁ := walk_support_subset_of_closed (H := Gavoid) (A :=
          {w : ↥(η ∪ γ) | w ≠ r₁}) (fun _ _ _ h ↦ h.2.2) (sub_ne_of_disjoint hdisj.symm
          (mem_sdiff.mp hy).1 hx₁) p
        have hx_θξ : x.1 ∈ θ ∪ ξ := (Finset.mem_union.mp hx).elim (fun hxη ↦ mem_union_left ξ
          (mem_erase.mpr ⟨fun h ↦ hsupp_ne x (Walk.end_mem_support p) (Subtype.ext h), hxη⟩))
          (mem_union_right θ); have hx_θγ : x.1 ∈ θ ∪ γ := union_subset_union_right hξ hx_θξ
        have hsupp_p : ∀ w : ↥(η ∪ γ), w ∈ p.support → w.1 ∈ θ ∪ γ := fun w hw ↦
          (Finset.mem_union.mp w.2).elim (fun hwη ↦ mem_union_left γ (mem_erase.mpr ⟨fun h ↦
          hsupp_ne w hw (Subtype.ext h), hwη⟩)) (mem_union_right θ)
        obtain ⟨pH, hpHv⟩ := walk_avoid_transfer (H := Gavoid) (K := H)
          (fun _ _ htr ↦ ⟨htr.hu, htr.hv, htr.adj.1⟩) p y.2 hx_θγ hsupp_p fun w hw h ↦
          hvq ((Subtype.ext h : w = vG) ▸ hpq w hw)
        refine ⟨⟨x.1, hx_θγ⟩, hx_θξ, fun h ↦ ?_, pH, hpHv⟩
        have hvx : vG = x := Subtype.ext (congrArg Subtype.val h).symm; exact hvq (hvx ▸ hxq)
    refine ⟨(ξ, H), mem_badSector.mpr ⟨hξ, hH_ext, hbad_empty⟩, ?_⟩
    ext u v; simp only [buildG, rootStarGraph, hmem_ξ, transferGraph, H]
    refine ⟨fun h ↦ h.elim (fun hs ↦ hs.elim (fun ⟨hu, hv⟩ ↦ (Subtype.ext hu.symm : r₁ = u) ▸ hv)
      fun ⟨hv, hu⟩ ↦ (Subtype.ext hv.symm : r₁ = v) ▸ hu.symm) fun htr ↦ htr.adj.adj, fun huv ↦ ?_⟩
    by_cases hux : u.1 = x₁
    · exact Or.inl (Or.inl ⟨hux, (Subtype.ext hux : u = r₁) ▸ huv⟩)
    · by_cases hvx : v.1 = x₁
      · exact Or.inl (Or.inr ⟨hvx, (Subtype.ext hvx : v = r₁) ▸ huv.symm⟩)
      · exact Or.inr ⟨(Finset.mem_union.mp u.2).elim (fun h ↦ mem_union_left γ (mem_erase.mpr ⟨hux,
          h⟩)) (mem_union_right θ), (Finset.mem_union.mp v.2).elim (fun h ↦ mem_union_left γ
          (mem_erase.mpr ⟨hvx, h⟩)) (mem_union_right θ), ⟨u.2, v.2, huv⟩⟩
  · rintro ⟨ξ, H⟩ hp; dsimp only [buildG]
    rw [diagramWeight_sup_of_disjoint, diagramWeight_rootStarGraph hΦ β hdisj hx₁ (mem_badSector.mp
      hp).1, diagramWeight_transferGraph Φ β hsub H]; rintro u v ⟨hstar, htr⟩
    exact hstar.elim (fun ⟨hux, _⟩ ↦ hx₁_not (hux ▸ htr.hu)) fun ⟨hvx, _⟩ ↦ hx₁_not (hvx ▸ htr.hv)
private lemma sum_badSector_eq {Φ : S → S → WithTop ℝ} (hΦ : IsSymmetricPotential Φ) (β : ℝ) {η γ B
  : Finset S} (hdisj : Disjoint η γ) {x₁ : S} (hx₁ : x₁ ∈ η) (hB : B ⊆ γ) (hB_ne : B.Nonempty) : ∑ p
  ∈ badSector (η.erase x₁) γ B, mayerK Φ β x₁ p.1 * diagramWeight Φ β p.2 = (∑ G₁ ∈ virialDiagrams η
  (γ \ B), diagramWeight Φ β G₁) * ∑ ζ ∈ B.powerset.erase ∅, mayerK Φ β x₁ ζ * ∑ H₂ ∈
  extendedDiagrams ∅ B ζ, diagramWeight Φ β H₂ := by
  set θ := η.erase x₁; have hd_θγ : Disjoint θ γ := hdisj.mono_left (erase_subset x₁ η)
  have hd_θB : Disjoint θ B := hd_θγ.mono_right hB
  have hsub₁ : θ ∪ (γ \ B) ⊆ θ ∪ γ := union_subset_union_right sdiff_subset
  have hsub₂ : ∅ ∪ B ⊆ θ ∪ γ := by rw [empty_union]; exact hB.trans Finset.subset_union_right
  have hd_parts : Disjoint (θ ∪ (γ \ B)) (∅ ∪ B) := by
    rw [empty_union]; exact disjoint_union_left.mpr ⟨hd_θB, disjoint_sdiff_self_left⟩
  let S₁ := badSector θ (γ \ B) ∅; let S₂ := extPairsOn (B.powerset.erase ∅) ∅ B
  symm; trans ∑ q ∈ S₁ ×ˢ S₂, (mayerK Φ β x₁ q.1.1 * diagramWeight Φ β q.1.2) * (mayerK Φ β x₁ q.2.1
    * diagramWeight Φ β q.2.2)
  · rw [← sum_goodSector_eq hΦ β (hdisj.mono_right sdiff_subset) hx₁, show (∑ ζ ∈ B.powerset.erase
      ∅, mayerK Φ β x₁ ζ * ∑ H₂ ∈ extendedDiagrams ∅ B ζ, diagramWeight Φ β H₂) = ∑ p₂ ∈ S₂, mayerK
      Φ β x₁ p₂.1 * diagramWeight Φ β p₂.2 by
        rw [sum_extPairsOn (B.powerset.erase ∅) ∅ B fun ζ H₂ ↦ mayerK Φ β x₁ ζ * diagramWeight Φ β
          H₂]; exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _, sum_mul, sum_product]
    exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
  let buildPair : (Finset S × SimpleGraph ↥(θ ∪ (γ \ B))) × (Finset S × SimpleGraph ↥(∅ ∪ B)) →
    Finset S × SimpleGraph ↥(θ ∪ γ) := fun q ↦ (q.1.1 ∪ q.2.1, transferGraph (θ ∪ (γ \ B)) (θ ∪ γ)
    q.1.2 ⊔ transferGraph (∅ ∪ B) (θ ∪ γ) q.2.2)
  let unbuild : Finset S × SimpleGraph ↥(θ ∪ γ) → (Finset S × SimpleGraph ↥(θ ∪ (γ \ B))) × (Finset
    S × SimpleGraph ↥(∅ ∪ B)) := fun p ↦ ((p.1 \ B, transferGraph (θ ∪ γ) (θ ∪ (γ \ B)) p.2), (p.1 ∩
    B, transferGraph (θ ∪ γ) (∅ ∪ B) p.2))
  have hunbuild : ∀ {ξ₀ ζ₀ H₁ K}, ξ₀ ⊆ γ \ B → ζ₀ ⊆ B → unbuild (buildPair ((ξ₀, H₁), (ζ₀, K))) =
      ((ξ₀, H₁), (ζ₀, K)) := fun h1 h2 ↦ by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · ext x; simp only [unbuild, buildPair, mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hx, hn⟩ ↦ hx.resolve_right fun hz ↦ hn (h2 hz),
        fun hx ↦ ⟨Or.inl hx, (mem_sdiff.mp (h1 hx)).2⟩⟩
    · ext u v; exact ⟨fun htr ↦ htr.adj.elim (fun h ↦ h.adj) fun h ↦
        (Finset.disjoint_left.mp hd_parts u.2 h.hu).elim, fun hh ↦ ⟨hsub₁ u.2, hsub₁ v.2,
        Or.inl ⟨u.2, v.2, hh⟩⟩⟩
    · ext x; simp only [unbuild, buildPair, Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxB⟩ ↦ hx.resolve_left fun hx' ↦ (mem_sdiff.mp (h1 hx')).2 hxB,
        fun hx ↦ ⟨Or.inr hx, h2 hx⟩⟩
    · ext u v; exact ⟨fun htr ↦ htr.adj.elim (fun h ↦
        (Finset.disjoint_right.mp hd_parts u.2 h.hu).elim) fun h ↦ h.adj,
        fun hk ↦ ⟨hsub₂ u.2, hsub₂ v.2, Or.inr ⟨u.2, v.2, hk⟩⟩⟩
  refine sum_bij (fun q _ ↦ buildPair q) ?_ ?_ ?_ ?_
  · rintro ⟨⟨ξ₁, H₁⟩, ⟨ζ, H₂⟩⟩ hq
    obtain ⟨hξ₁, hH₁, hbad₁⟩ := mem_badSector.mp (mem_product.mp hq).1
    obtain ⟨hζ_er, hH₂⟩ := mem_extPairsOn.mp (mem_product.mp hq).2
    dsimp only at hξ₁ hH₁ hbad₁ hζ_er hH₂
    have hζB : ζ ⊆ B := mem_powerset.mp (Finset.mem_of_mem_erase hζ_er)
    have hζ_ne : ζ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hζ_er).1
    let H := transferGraph (θ ∪ (γ \ B)) (θ ∪ γ) H₁ ⊔ transferGraph (∅ ∪ B) (θ ∪ γ) H₂
    have hclosed₂ : ∀ u v : ↥(θ ∪ γ), u.1 ∈ ∅ ∪ B → H.Adj u v → v.1 ∈ ∅ ∪ B := fun _ _ hu hadj ↦
      hadj.elim (fun htr ↦ (Finset.disjoint_right.mp hd_parts hu htr.hu).elim) fun htr ↦ htr.hv
    have hbad_eq : badSet θ γ H = B := by
      ext y; rw [mem_badSet]; refine ⟨fun ⟨hyγ, hno⟩ ↦ ?_, fun hyB ↦ ⟨hB hyB, fun _ x hxθ ⟨q⟩ ↦ ?_⟩⟩
      · by_contra hyB; have hy₁ : y ∈ γ \ B := mem_sdiff.mpr ⟨hyγ, hyB⟩
        obtain ⟨x, hxθ, ⟨q⟩⟩ := exists_reachable_of_notMem_badSet (y := ⟨y, mem_union_right θ hy₁⟩)
          hy₁ (by rw [hbad₁]; exact Finset.notMem_empty _)
        obtain ⟨p, _⟩ := walk_transferGraph q (mem_union_right θ hyγ) (hsub₁ x.2) fun w _ ↦ hsub₁
          w.2; exact hno (mem_union_right θ hyγ) ⟨x.1, hsub₁ x.2⟩ hxθ (p.reachable.mono le_sup_left)
      · exact Finset.disjoint_left.mp hd_parts (mem_union_left (γ \ B) hxθ)
          (walk_support_subset_of_closed (A := {w : ↥(θ ∪ γ) | w.1 ∈ ∅ ∪ B}) hclosed₂
          (mem_union_right ∅ hyB) q x (Walk.end_mem_support q))
    have hH_ext : IsExtendedDiagram θ γ (ξ₁ ∪ ζ) H := by
      refine ⟨fun _ _ huθ hvθ hadj ↦ hadj.elim (fun htr ↦ hH₁.1 _ _ huθ hvθ htr.adj) (fun htr ↦
        Finset.disjoint_left.mp hd_parts (mem_union_left (γ \ B) huθ) htr.hu), fun _ ↦ hζ_ne.mono
        (Finset.subset_union_right.trans Finset.subset_union_right), ?_⟩
      intro y v hy hyv; have hyγ := (mem_sdiff.mp hy).1; have hy_not := (mem_sdiff.mp hy).2
      by_cases hyB : y.1 ∈ B
      · exact extended_avoid_of_le (disjoint_empty_left B) hζB hsub₂ (fun _ ha ↦ mem_union_right θ
          (mem_union_right ξ₁ (by simpa using ha))) hH₂ le_sup_right hyv (mem_sdiff.mpr ⟨hyB, fun h
          ↦ hy_not (mem_union_right ξ₁ h)⟩)
      · exact extended_avoid_of_le (hd_θγ.mono_right sdiff_subset) hξ₁ hsub₁
          (union_subset_union_right Finset.subset_union_left) hH₁ le_sup_left hyv (mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨hyγ, hyB⟩, fun h ↦ hy_not (mem_union_left ζ h)⟩)
    exact mem_badSector.mpr ⟨union_subset (hξ₁.trans sdiff_subset) (hζB.trans hB), hH_ext, hbad_eq⟩
  · rintro ⟨⟨ξ₁, H₁⟩, ⟨ζ₁, K₁⟩⟩ hq₁ ⟨⟨ξ₂, H₂⟩, ⟨ζ₂, K₂⟩⟩ hq₂ heq
    have h1 := hunbuild (H₁ := H₁) (K := K₁) (mem_badSector.mp (mem_product.mp hq₁).1).1
      (mem_powerset.mp (Finset.mem_of_mem_erase (mem_extPairsOn.mp (mem_product.mp hq₁).2).1))
    have h2 := hunbuild (H₁ := H₂) (K := K₂) (mem_badSector.mp (mem_product.mp hq₂).1).1
      (mem_powerset.mp (Finset.mem_of_mem_erase (mem_extPairsOn.mp (mem_product.mp hq₂).2).1))
    rw [← h1, ← h2, heq]
  · rintro ⟨ξ, H⟩ hp; obtain ⟨hξ, hH_ext, hbad_eq⟩ := mem_badSector.mp hp
    dsimp only at hξ hH_ext hbad_eq; let ξ₁ := ξ \ B; let ζ := ξ ∩ B
    let H₁ := transferGraph (θ ∪ γ) (θ ∪ (γ \ B)) H; let H₂ := transferGraph (θ ∪ γ) (∅ ∪ B) H
    have hno_cross : ∀ u v : ↥(θ ∪ γ), u.1 ∈ θ ∪ (γ \ B) → v.1 ∈ ∅ ∪ B → ¬ H.Adj u v := by
      intro u v hu₁ hv₂ huv
      have hv_no := (mem_badSet.mp (hbad_eq ▸ (by simpa using hv₂) : v.1 ∈ badSet θ γ H)).2 v.2
      rcases Finset.mem_union.mp hu₁ with huθ | hu_sdiff
      · exact hv_no u huθ huv.symm.reachable
      · obtain ⟨x, hxθ, hux⟩ := exists_reachable_of_notMem_badSet (mem_sdiff.mp hu_sdiff).1
          (hbad_eq.symm ▸ (mem_sdiff.mp hu_sdiff).2)
        exact hv_no x hxθ (huv.symm.reachable.trans hux)
    have hpart_vert : ∀ w : ↥(θ ∪ γ), w.1 ∈ θ ∪ (γ \ B) ∨ w.1 ∈ ∅ ∪ B := fun w ↦
      (Finset.mem_union.mp w.2).elim (fun hwθ ↦ Or.inl (mem_union_left (γ \ B) hwθ)) fun hwγ ↦ if
      hwB : w.1 ∈ B then Or.inr (mem_union_right ∅ hwB) else Or.inl (mem_union_right θ
      (mem_sdiff.mpr ⟨hwγ, hwB⟩))
    have hclosed₁ : ∀ u v : ↥(θ ∪ γ), u.1 ∈ θ ∪ (γ \ B) → H.Adj u v → v.1 ∈ θ ∪ (γ \ B) := fun u v
      hu huv ↦ (hpart_vert v).resolve_right fun hv ↦ hno_cross u v hu hv huv
    have hclosed₂ : ∀ u v : ↥(θ ∪ γ), u.1 ∈ ∅ ∪ B → H.Adj u v → v.1 ∈ ∅ ∪ B := fun u v hu huv ↦
      (hpart_vert v).resolve_left fun hv ↦ hno_cross v u hv hu huv.symm
    have hζ_ne : ζ.Nonempty := by
      obtain ⟨y₀, hy₀B⟩ := hB_ne; by_cases hy₀ξ : y₀ ∈ ξ
      · exact ⟨y₀, Finset.mem_inter.mpr ⟨hy₀ξ, hy₀B⟩⟩
      · obtain ⟨x, hx, ⟨q⟩⟩ := hH_ext.reachable_of_mem hd_θγ hξ (y := ⟨y₀, mem_union_right θ (hB
          hy₀B)⟩) (mem_sdiff.mpr ⟨hB hy₀B, hy₀ξ⟩)
        have hxB : x.1 ∈ B := by
          simpa using walk_support_subset_of_closed (A := {w : ↥(θ ∪ γ) | w.1 ∈ ∅ ∪ B}) hclosed₂
            (mem_union_right ∅ hy₀B) q x (Walk.end_mem_support q)
        exact ⟨x.1, Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hx).resolve_left fun hxθ ↦
          Finset.disjoint_left.mp hd_θB hxθ hxB, hxB⟩⟩
    have hbad₁ : badSet θ (γ \ B) H₁ = ∅ := by
      ext y; simp only [Finset.notMem_empty, iff_false, mem_badSet]; rintro ⟨hy_sdiff, hno⟩
      have hyγ := (mem_sdiff.mp hy_sdiff).1
      obtain ⟨x, hxθ, ⟨q⟩⟩ := exists_reachable_of_notMem_badSet (y := ⟨y, mem_union_right θ hyγ⟩)
        hyγ (hbad_eq.symm ▸ (mem_sdiff.mp hy_sdiff).2)
      have hy₁ : y ∈ θ ∪ (γ \ B) := mem_union_right θ hy_sdiff
      obtain ⟨p, _⟩ := walk_transferGraph q hy₁ (mem_union_left (γ \ B) hxθ)
        (walk_support_subset_of_closed (A := {w : ↥(θ ∪ γ) | w.1 ∈ θ ∪ (γ \ B)}) hclosed₁ hy₁ q)
      exact hno hy₁ ⟨x.1, mem_union_left (γ \ B) hxθ⟩ hxθ ⟨p⟩
    have hsdiff₁ : (γ \ B) \ ξ₁ ⊆ γ \ ξ := fun _ hz ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp
      hz).1).1, fun h ↦ (mem_sdiff.mp hz).2 (mem_sdiff.mpr ⟨h, (mem_sdiff.mp (mem_sdiff.mp
      hz).1).2⟩)⟩
    have hH₁_ext : IsExtendedDiagram θ (γ \ B) ξ₁ H₁ := transfer_closed_isExtended hH_ext hsub₁
      Subset.rfl hsdiff₁ hclosed₁ (fun _ hz hz₁ ↦ (Finset.mem_union.mp hz).elim (mem_union_left _)
      fun hxξ ↦ mem_union_right θ (mem_sdiff.mpr ⟨hxξ, fun hxB ↦ Finset.disjoint_left.mp hd_parts
      hz₁ (mem_union_right ∅ hxB)⟩)) fun ⟨y₀, hy₀⟩ ↦ by
        by_contra hmt; rw [not_nonempty_iff_eq_empty] at hmt
        have hy₀_bad : y₀ ∈ badSet θ (γ \ B) H₁ := mem_badSet.mpr ⟨(mem_sdiff.mp hy₀).1, fun _ x hxθ
          _ ↦ Finset.notMem_empty x.1 (hmt ▸ mem_union_left ξ₁ hxθ)⟩
        rw [hbad₁] at hy₀_bad; exact Finset.notMem_empty _ hy₀_bad
    have hH₂_ext : IsExtendedDiagram ∅ B ζ H₂ := transfer_closed_isExtended hH_ext hsub₂
      (empty_subset θ) (fun _ hz ↦ mem_sdiff.mpr ⟨hB (mem_sdiff.mp hz).1, fun h ↦ (mem_sdiff.mp
      hz).2 (Finset.mem_inter.mpr ⟨h, (mem_sdiff.mp hz).1⟩)⟩) hclosed₂ (fun z hz hz₂ ↦ by
        have hzB : z ∈ B := by simpa using hz₂
        exact mem_union_right ∅ (Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hz).resolve_left fun hθ
          ↦ Finset.disjoint_left.mp hd_θB hθ hzB, hzB⟩))
      fun _ ↦ hζ_ne.mono Finset.subset_union_right
    refine ⟨((ξ₁, H₁), (ζ, H₂)), mem_product.mpr ⟨mem_badSector.mpr ⟨sdiff_subset_sdiff hξ
      Subset.rfl, hH₁_ext, hbad₁⟩, mem_extPairsOn.mpr ⟨mem_erase.mpr
      ⟨Finset.nonempty_iff_ne_empty.mp hζ_ne, mem_powerset.mpr inter_subset_right⟩, hH₂_ext⟩⟩,
      Prod.ext (sdiff_union_inter ξ B) ?_⟩
    ext u v; simp only [transferGraph, H₁, H₂]
    exact ⟨fun h ↦ h.elim (·.adj.adj) (·.adj.adj), fun hh ↦ (hpart_vert u).elim
      (fun hu₁ ↦ Or.inl ⟨hu₁, hclosed₁ u v hu₁ hh, ⟨u.2, v.2, hh⟩⟩)
      fun hu₂ ↦ Or.inr ⟨hu₂, hclosed₂ u v hu₂ hh, ⟨u.2, v.2, hh⟩⟩⟩
  · rintro ⟨⟨ξ₁, H₁⟩, ⟨ζ, H₂⟩⟩ hq
    have hd_ξζ : Disjoint ξ₁ ζ := disjoint_sdiff_self_left.mono (mem_badSector.mp (mem_product.mp
      hq).1).1 (mem_powerset.mp (Finset.mem_of_mem_erase (mem_extPairsOn.mp (mem_product.mp
      hq).2).1))
    dsimp only [buildPair]; rw [show mayerK Φ β x₁ (ξ₁ ∪ ζ) = mayerK Φ β x₁ ξ₁ * mayerK Φ β x₁ ζ by
      simp only [mayerK_def, prod_union hd_ξζ], diagramWeight_sup_of_disjoint,
      diagramWeight_transferGraph Φ β hsub₁ H₁, diagramWeight_transferGraph Φ β hsub₂ H₂]
    · ring
    · exact fun _ _ ⟨htr₁, htr₂⟩ ↦ Finset.disjoint_left.mp hd_parts htr₁.hu htr₂.hu
end Decomposition

/-- **Graphical representation of the virial recurrence kernel**: for any symmetric pair potential
`Φ`, disjoint configurations `η` and `γ`, and root `x₁ ∈ η`, `virialGraphKernel Φ β ϱ` satisfies
the nonlinear canonical virial recurrence relation. -/
theorem virialGraphKernel_recurrence {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ} (hΦ :
  IsSymmetricPotential Φ) (β ϱ : ℝ) {η γ : Finset S} (hdisj : Disjoint η γ) {x₁ : S} (hx₁ : x₁ ∈ η)
  : virialGraphKernel Φ β ϱ η γ = ϱ * boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) * (∑ ξ ∈
  γ.powerset, mayerK Φ β x₁ ξ * virialGraphKernel Φ β ϱ (η.erase x₁ ∪ ξ) (γ \ ξ)) - ∑ ξ ∈
  γ.powerset.erase ∅, virialGraphKernel Φ β ϱ η (γ \ ξ) * ∑ ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ
  * virialGraphKernel Φ β ϱ ζ (ξ \ ζ) := by
  set θ := η.erase x₁; have hd_θγ : Disjoint θ γ := hdisj.mono_left (erase_subset x₁ η)
  let All := extPairsOn γ.powerset θ γ
  let f : Finset S × SimpleGraph ↥(θ ∪ γ) → ℝ := fun p ↦ mayerK Φ β x₁ p.1 * diagramWeight Φ β p.2
  have hcomb : ∑ G ∈ virialDiagrams η γ, diagramWeight Φ β G = (∑ p ∈ All, f p) - ∑ B ∈
    γ.powerset.erase ∅, ∑ p ∈ badSector θ γ B, f p := by
    have hp : ∑ p ∈ All, f p = (∑ p ∈ badSector θ γ ∅, f p) + ∑ B ∈ γ.powerset.erase ∅, ∑ p ∈
      badSector θ γ B, f p := by
      rw [← sum_fiberwise_of_maps_to (g := fun p ↦ badSet θ γ p.2) fun _ _ ↦ mem_powerset.mpr fun _
        hx ↦ (mem_cfilter.mp hx).1, ← add_sum_erase γ.powerset _ (empty_mem_powerset γ)]; rfl
    rw [← sum_goodSector_eq hΦ β hdisj hx₁, hp]; ring
  have hfirst : ϱ ^ (η.card + γ.card) * boltzmannExp β (configEnergy Φ η) * (∑ p ∈ All, f p) = ϱ *
    boltzmannExp β (crossEnergy Φ {x₁} θ) * ∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ * virialGraphKernel Φ
    β ϱ (θ ∪ ξ) (γ \ ξ) := by
    rw [sum_extPairsOn γ.powerset θ γ fun ξ H ↦ mayerK Φ β x₁ ξ * diagramWeight Φ β H, mul_sum,
      mul_sum]; refine sum_congr rfl fun ξ hξ ↦ ?_
    have hξγ : ξ ⊆ γ := mem_powerset.mp hξ; have hd_θξ : Disjoint θ ξ := hd_θγ.mono_right hξγ
    have hd_out : Disjoint (θ ∪ ξ) (γ \ ξ) := disjoint_union_left.mpr ⟨hd_θγ.mono_right
      sdiff_subset, disjoint_sdiff_self_right⟩
    have hcard : 1 + ((θ ∪ ξ).card + (γ \ ξ).card) = η.card + γ.card := by
      have h1 : θ.card + 1 = η.card := card_erase_add_one hx₁
      have h2 := card_sdiff_add_card_eq_card hξγ; rw [card_union_of_disjoint hd_θξ]; omega
    rw [← mul_sum, sum_extendedDiagrams_eq hΦ β hd_θγ hξγ, virialGraphKernel_of_disjoint Φ β ϱ
      hd_out, show configEnergy Φ η = crossEnergy Φ {x₁} θ + configEnergy Φ θ by
        rw [← insert_erase hx₁, configEnergy_insert hΦ (notMem_erase x₁ η)],
      configEnergy_union_disjoint hΦ hd_θξ, boltzmannExp_add, boltzmannExp_add, boltzmannExp_add,
      show ϱ ^ (η.card + γ.card) = ϱ * ϱ ^ ((θ ∪ ξ).card + (γ \ ξ).card) by
        rw [← hcard, pow_add, pow_one]]; ring
  have hsecond : ϱ ^ (η.card + γ.card) * boltzmannExp β (configEnergy Φ η) * (∑ B ∈ γ.powerset.erase
    ∅, ∑ p ∈ badSector θ γ B, f p) = ∑ ξ ∈ γ.powerset.erase ∅, virialGraphKernel Φ β ϱ η (γ \ ξ) * ∑
    ζ ∈ ξ.powerset.erase ∅, mayerK Φ β x₁ ζ * virialGraphKernel Φ β ϱ ζ (ξ \ ζ) := by
    rw [mul_sum]; refine sum_congr rfl fun B hB ↦ ?_
    have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hB).1
    have hBγ : B ⊆ γ := mem_powerset.mp (mem_erase.mp hB).2
    rw [sum_badSector_eq hΦ β hdisj hx₁ hBγ hB_ne, virialGraphKernel_of_disjoint Φ β ϱ
      (hdisj.mono_right sdiff_subset)]
    have hinner : (∑ ζ ∈ B.powerset.erase ∅, mayerK Φ β x₁ ζ * virialGraphKernel Φ β ϱ ζ (B \ ζ)) =
      ϱ ^ B.card * ∑ ζ ∈ B.powerset.erase ∅, mayerK Φ β x₁ ζ * ∑ H₂ ∈ extendedDiagrams ∅ B ζ,
      diagramWeight Φ β H₂ := by
      rw [mul_sum]; refine sum_congr rfl fun ζ hζ ↦ ?_
      have hζB : ζ ⊆ B := mem_powerset.mp (Finset.mem_of_mem_erase hζ)
      have hcardB : ζ.card + (B \ ζ).card = B.card := (Nat.add_comm _ _).trans
        (card_sdiff_add_card_eq_card hζB)
      rw [sum_extendedDiagrams_eq hΦ β (disjoint_empty_left B) hζB, crossEnergy_empty_left,
        boltzmannExp_zero, mul_one, empty_union, virialGraphKernel_of_disjoint Φ β ϱ
        disjoint_sdiff_self_right, hcardB]; ring
    rw [hinner, show ϱ ^ (η.card + γ.card) = ϱ ^ (η.card + (γ \ B).card) * ϱ ^ B.card by
      rw [← pow_add]; congr 1; have := card_sdiff_add_card_eq_card hBγ; omega]; ring
  rw [virialGraphKernel_of_disjoint Φ β ϱ hdisj, hcomb, mul_sub, hfirst, hsecond]

/-! ### 5. Explicit low-order evaluations (`m = 2, n = 1` and `m = 2, n = 2`) -/

/-- Explicit evaluation of `T({x₁, x₂} | {y})`: only the 2-edge path `x₁ — y — x₂` survives
cancellation, giving `ϱ ^ 3 * exp(-β Φ(x₁, x₂)) * K(x₁, y) * K(x₂, y)`. -/
theorem virialGraphKernel_two_one {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ} (hΦ :
  IsSymmetricPotential Φ) (β ϱ : ℝ) {x₁ x₂ y : S} (hx₁₂ : x₁ ≠ x₂) (hx₁y : x₁ ≠ y) (hx₂y : x₂ ≠ y) :
  virialGraphKernel Φ β ϱ {x₁, x₂} {y} = ϱ ^ 3 * boltzmannExp β (Φ x₁ x₂) * (boltzmannExp β (Φ x₁ y)
  - 1) * (boltzmannExp β (Φ x₂ y) - 1) := by
  have hdisj : Disjoint ({x₁, x₂} : Finset S) {y} := disjoint_singleton_right.mpr (by
    simp [hx₁y.symm, hx₂y.symm])
  have hpow : ({y} : Finset S).powerset = {∅, {y}} := by ext s; simp [subset_singleton_iff]
  have herase_pow : ({y} : Finset S).powerset.erase ∅ = {{y}} := by
    rw [hpow, erase_insert (notMem_singleton.mpr (singleton_ne_empty y).symm)]
  rw [virialGraphKernel_recurrence hΦ β ϱ hdisj (mem_insert_self x₁ {x₂}), erase_insert
    (notMem_singleton.mpr hx₁₂), herase_pow, sum_singleton, herase_pow, sum_singleton, hpow,
    sum_pair (singleton_ne_empty y).symm]
  simp only [sdiff_empty, Finset.sdiff_self, union_empty, mayerK_empty, one_mul, mayerK_singleton,
    crossEnergy_singleton_left, sum_singleton, virialGraphKernel_singleton_of_ne_empty Φ β ϱ x₂
    (singleton_ne_empty y), virialGraphKernel_empty_right, card_singleton, pow_one,
    configEnergy_singleton, boltzmannExp_zero, mul_one]
  rw [singleton_union, card_pair hx₂y, card_pair hx₁₂, configEnergy_pair hΦ hx₂y, configEnergy_pair
    hΦ hx₁₂]; ring

/-- For two distinct root vertices `{x₁, x₂}` and two distinct field vertices `{y₁, y₂}` disjoint
from `{x₁, x₂}`, there are exactly `8` rooted 2-connected virial diagrams. -/
theorem card_virialDiagrams_two_two {S : Type*} [DecidableEq S] {x₁ x₂ y₁ y₂ : S} (hx₁₂ : x₁ ≠ x₂)
  (hy₁₂ : y₁ ≠ y₂) (hdisj : Disjoint ({x₁, x₂} : Finset S) {y₁, y₂}) : (virialDiagrams {x₁, x₂} {y₁,
  y₂}).card = 8 := by
  let Φ₂ : S → S → WithTop ℝ := fun _ _ ↦ ((-Real.log 2 : ℝ) : WithTop ℝ)
  have hΦ₂ : IsSymmetricPotential Φ₂ := isSymmetricPotential_iff.mpr fun _ _ ↦ rfl
  have hboltz : ∀ a b : S, boltzmannExp 1 (Φ₂ a b) = 2 := fun _ _ ↦ by
    rw [boltzmannExp_coe, show -(1 : ℝ) * -Real.log 2 = Real.log 2 by ring, Real.exp_log two_pos]
  have hweight : ∀ {A B : Finset S} (G : SimpleGraph ↥(A ∪ B)), diagramWeight Φ₂ 1 G = 1 := by
    intro _ _ _; rw [diagramWeight_def]; exact prod_eq_one fun e _ ↦ Sym2.ind (fun u v ↦ by
      change symMayerEdge Φ₂ 1 s(u.1, v.1) = 1; rw [symMayerEdge_mk hΦ₂, hboltz x₁ x₂]; norm_num) e
  have hmayer : ∀ (a : S) (ξ : Finset S), mayerK Φ₂ 1 a ξ = 1 := fun a _ ↦ by
    rw [mayerK_def]; exact prod_eq_one fun b _ ↦ by rw [hboltz a b]; norm_num
  have hne : ∀ a ∈ ({x₁, x₂} : Finset S), ∀ b ∈ ({y₁, y₂} : Finset S), a ≠ b := fun _ ha _ hb h ↦
    Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have ⟨hx₁y₁, hx₁y₂, hx₂y₁, hx₂y₂⟩ : x₁ ≠ y₁ ∧ x₁ ≠ y₂ ∧ x₂ ≠ y₁ ∧ x₂ ≠ y₂ := by
    refine ⟨hne _ ?_ _ ?_, hne _ ?_ _ ?_, hne _ ?_ _ ?_, hne _ ?_ _ ?_⟩ <;> simp
  have hpow1 (z : S) : ({z} : Finset S).powerset = {∅, {z}} := by ext s; simp [subset_singleton_iff]
  have hpow2 (g : Finset S → ℝ) :
      ∑ ξ ∈ ({y₁, y₂} : Finset S).powerset, g ξ = g ∅ + g {y₁} + g {y₂} + g {y₁, y₂} := by
    have hd : Disjoint ({y₂} : Finset S).powerset (({y₂} : Finset S).powerset.image (insert y₁)) :=
      Finset.disjoint_right.mpr fun _ hs hm ↦ (Finset.mem_image.mp hs).elim fun t ht ↦
        hy₁₂ (Finset.mem_singleton.mp (mem_powerset.mp hm (ht.2 ▸ mem_insert_self y₁ t)))
    have hinj : Set.InjOn (insert y₁) (({y₂} : Finset S).powerset : Set (Finset S)) := fun s₁ hs₁ s₂
      hs₂ heq ↦ by
        rw [← erase_insert fun h ↦ hy₁₂ (Finset.mem_singleton.mp (mem_powerset.mp hs₁ h)), ←
          erase_insert fun h ↦ hy₁₂ (Finset.mem_singleton.mp (mem_powerset.mp hs₂ h)), heq]
    rw [powerset_insert, sum_union hd, sum_image hinj, hpow1 y₂, sum_pair
      (singleton_ne_empty y₂).symm, sum_pair (singleton_ne_empty y₂).symm,
      show insert y₁ (∅ : Finset S) = {y₁} by ext z; simp]; ring
  have hsdiff_y₁ : ({y₁, y₂} : Finset S) \ {y₁} = {y₂} := by
    rw [sdiff_singleton_eq_erase, erase_insert (notMem_singleton.mpr hy₁₂)]
  have hsdiff_y₂ : ({y₁, y₂} : Finset S) \ {y₂} = {y₁} := by
    rw [pair_comm y₁ y₂, sdiff_singleton_eq_erase, erase_insert (notMem_singleton.mpr hy₁₂.symm)]
  have ht21 : ∀ {a b c : S}, a ≠ b → a ≠ c → b ≠ c → virialGraphKernel Φ₂ 1 1 {a, b} {c} = 2 :=
    fun hab hac hbc ↦ by rw [virialGraphKernel_two_one hΦ₂ 1 1 hab hac hbc, hboltz x₁ x₂]; norm_num
  have hrhs := virialGraphKernel_recurrence hΦ₂ 1 1 hdisj (mem_insert_self x₁ {x₂})
  rw [virialGraphKernel_of_disjoint Φ₂ 1 1 hdisj, one_pow, one_mul, configEnergy_pair hΦ₂ hx₁₂,
    hboltz x₁ x₂, show ∑ G ∈ virialDiagrams {x₁, x₂} {y₁, y₂}, diagramWeight Φ₂ 1 G =
    ((virialDiagrams {x₁, x₂} {y₁, y₂}).card : ℝ) by simp [hweight], erase_insert
    (notMem_singleton.mpr hx₁₂), crossEnergy_singleton_left, sum_singleton, hboltz x₁ x₂, one_mul,
    hpow2, sum_erase_eq_sub (empty_mem_powerset _), hpow2] at hrhs
  have hx₂_not : x₂ ∉ ({y₁, y₂} : Finset S) := by simp [hx₂y₁, hx₂y₂]
  simp only [hmayer, one_mul, sdiff_empty, Finset.sdiff_self, union_empty, singleton_union,
    hsdiff_y₁, hsdiff_y₂, virialGraphKernel_singleton_of_ne_empty Φ₂ 1 1 x₂ (insert_ne_empty y₁
    {y₂}), virialGraphKernel_empty_right, one_pow, hpow1, erase_insert (notMem_singleton.mpr
    (singleton_ne_empty _).symm), sum_singleton, sum_erase_eq_sub (empty_mem_powerset {y₁, y₂}),
    hpow2, virialGraphKernel_empty_left_of_ne_empty Φ₂ 1 1 (insert_ne_empty y₁ {y₂}),
    virialGraphKernel_singleton_of_ne_empty Φ₂ 1 1 y₁ (singleton_ne_empty y₂),
    virialGraphKernel_singleton_of_ne_empty Φ₂ 1 1 y₂ (singleton_ne_empty y₁),
    configEnergy_singleton, boltzmannExp_zero, configEnergy_pair hΦ₂ hx₁₂, configEnergy_pair hΦ₂
    hy₁₂, configEnergy_insert hΦ₂ hx₂_not, crossEnergy_singleton_left, sum_pair hy₁₂,
    boltzmannExp_add, hboltz, ht21 hx₂y₁ hx₂y₂ hy₁₂, ht21 hx₂y₂ hx₂y₁ hy₁₂.symm,
    ht21 hx₁₂ hx₁y₂ hx₂y₂, ht21 hx₁₂ hx₁y₁ hx₂y₁] at hrhs
  exact_mod_cast (by linarith : ((virialDiagrams {x₁, x₂} {y₁, y₂}).card : ℝ) = 8)

end Papers.arxiv_2205_07095
