module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Mömke, Hang Zhou, "Capacitated
   Vehicle Routing in Graphic Metrics", arXiv:2210.09806, https://arxiv.org/abs/2210.09806.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09806.Christofides
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cut-Vertex Induction for Graphic TSP and Corollary 3, Parts 2 and 3

This module formalizes the remaining arguments of Section 5 of Mömke and Zhou,
*Capacitated Vehicle Routing in Graphic Metrics* (`arXiv:2210.09806`):

* Exact cut-vertex decomposition of connected graphs (`exists_cutVertex_decomposition`,
  built on `TauCeti`'s canonical `SimpleGraph.IsVertexConnected 2` and
  `SimpleGraph.IsCutVertex`),
* Exact additivity of the optimal graphic TSP cost across a cut vertex
  (`optTSP_cutVertex_eq_add`, `main.tex:509`),
* The inductive proof of Lemma `lem:MS16` (`momke_svensson_cutVertex_induction`,
  `main.tex:484-514`) reducing arbitrary connected graphs to $2$-vertex-connected blocks
  together with the $2$-vertex-connected algebraic combination of Lemma 4.2 of
  Mömke–Svensson [JACM 2016] and Corollary 1 of Mucha [ToC 2014]
  (`momke_svensson_two_vc_algebra`),
* Equations `eqn:S2` and `eqn:S3` (`betterTour_christofides_ms_cost_le`,
  `betterTour_christofides_sv_cost_le`, `main.tex:519, 534`) and Parts 2 and 3 of
  Corollary `cor:all` (`corollary_momke_svensson_approx`,
  `corollary_sebo_vygen_approx`, `main.tex:188-193, 516-537`),
* Non-degenerate joint-hypothesis non-vacuity witness on the paper's Figure 1 bouquet
  instance `bouquetGraph 4 13` ($k = 13$, $n = 52$).

## Main results

* `Papers.arxiv_2210_09806.exists_cutVertex_decomposition`: any connected graph on at least
  $3$ vertices that is not $2$-vertex-connected splits at a cut vertex $v$ into two smaller
  connected induced subgraphs sharing only $v$.
* `Papers.arxiv_2210_09806.optTSP_cutVertex_eq_add`:
  $\mathrm{opt}_{\mathrm{TSP}}(G) = \mathrm{opt}_{\mathrm{TSP}}(G_1) +
  \mathrm{opt}_{\mathrm{TSP}}(G_2)$ across a cut-vertex split (`main.tex:509`).
* `Papers.arxiv_2210_09806.momke_svensson_two_vc_algebra`: algebraic combination of
  Mömke–Svensson Lemma 4.2 and Mucha Corollary 1 (`main.tex:498-500`).
* `Papers.arxiv_2210_09806.momke_svensson_cutVertex_induction`: the cut-vertex induction of
  Lemma `lem:MS16` (`main.tex:490-514`).
* `Papers.arxiv_2210_09806.betterTour_christofides_ms_cost_le` and
  `Papers.arxiv_2210_09806.corollary_momke_svensson_approx`: Equation `eqn:S2` and
  Corollary `cor:all`, Part 2 ($2 - \frac{1}{24}$ approximation).
* `Papers.arxiv_2210_09806.betterTour_christofides_sv_cost_le` and
  `Papers.arxiv_2210_09806.corollary_sebo_vygen_approx`: Equation `eqn:S3` and
  Corollary `cor:all`, Part 3 ($1.95$ approximation).
* `Papers.arxiv_2210_09806.bouquet_joint_nonvacuity`: unconditional non-degenerate witness
  on `bouquetGraph 4 13` (Figure 1, $k = 13$, $n = 52$).
-/

public section

namespace Papers.arxiv_2210_09806

open SimpleGraph

variable {W : Type*}

/-! ### Cut-vertex decomposition and exact TSP additivity (`main.tex:502-510`) -/

/-- Lift a walk in `G` whose support lies inside `S` to a walk in `G.induce S`. -/
private def liftWalkToInduce {G : SimpleGraph W} (S : Set W) :
    {u v : W} → (p : G.Walk u v) → (hsupp : ∀ x ∈ p.support, x ∈ S) →
      (G.induce S).Walk ⟨u, hsupp u p.start_mem_support⟩ ⟨v, hsupp v p.end_mem_support⟩
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, @Walk.cons _ _ a b _ hadj rest, hsupp =>
    Walk.cons (show (G.induce S).Adj ⟨a, hsupp a (Walk.start_mem_support _)⟩
        ⟨b, hsupp b (by simp [Walk.support_cons, rest.start_mem_support])⟩ from hadj)
      (liftWalkToInduce S rest fun x hx => hsupp x (by simp [Walk.support_cons, hx]))

private theorem length_liftWalkToInduce {G : SimpleGraph W} (S : Set W)
    {u v : W} (p : G.Walk u v) (hsupp : ∀ x ∈ p.support, x ∈ S) :
    (liftWalkToInduce S p hsupp).length = p.length := by
  induction p with
  | nil => rfl
  | cons hadj rest ih =>
    dsimp only [liftWalkToInduce]
    rw [Walk.length_cons, Walk.length_cons, ih]

private theorem mem_support_liftWalkToInduce {G : SimpleGraph W} (S : Set W)
    {u v : W} (p : G.Walk u v) (hsupp : ∀ x ∈ p.support, x ∈ S) {x : S}
    (hx : x.val ∈ p.support) : x ∈ (liftWalkToInduce S p hsupp).support := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    simp only [liftWalkToInduce, Walk.support_nil, List.mem_singleton]
    exact Subtype.ext hx
  | cons hadj rest ih =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    dsimp only [liftWalkToInduce]
    rw [Walk.support_cons, List.mem_cons]
    rcases hx with hEq | hrest
    · exact Or.inl (Subtype.ext hEq)
    · exact Or.inr (ih _ hrest)

/-- Along `r.takeUntil b hb`, the target vertex `b` does not appear before the final position. -/
private theorem dropLast_takeUntil_ne {G : SimpleGraph W} [DecidableEq W]
    {a b : W} (r : G.Walk a b) (hb : b ∈ r.support) :
    ∀ z ∈ (r.takeUntil b hb).support.dropLast, z ≠ b := by
  induction r with
  | nil => simp
  | @cons a d b' hadj rest ih =>
    by_cases hab : a = b'
    · subst hab
      simp
    · have hb' : b' ∈ rest.support := by
        simp only [Walk.support_cons, List.mem_cons] at hb
        exact hb.resolve_left (Ne.symm hab)
      have hne : (rest.takeUntil b' hb').support ≠ [] := Walk.support_ne_nil _
      intro z hz
      rw [Walk.takeUntil_cons (h := hab) (hwp := hb'), Walk.support_cons,
        List.dropLast_cons_of_ne_nil hne, List.mem_cons] at hz
      rcases hz with rfl | hrest
      · exact hab
      · exact ih hb' z hrest

/-- If `S ⊆ Set.univ` contains `v` and has no edges from `S \ {v}` to `Sᶜ`, then any walk
starting in `S \ {v}` and ending at `v` that avoids `v` on `dropLast` stays completely in `S`. -/
private theorem walk_stays_in_side {G : SimpleGraph W} {S : Set W} {v : W} (hvS : v ∈ S)
    (hno_out : ∀ x ∈ S, x ≠ v → ∀ y, G.Adj x y → y ∈ S) :
    ∀ {a c : W} (r : G.Walk a c), c = v → a ∈ S → a ≠ v →
      (∀ z ∈ r.support.dropLast, z ≠ v) → ∀ z ∈ r.support, z ∈ S := by
  intro a c r
  induction r with
  | nil =>
    intro _ ha _ _ z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | @cons a b c hadj rest ih =>
    intro hc ha hav hdl z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hrest
    · exact ha
    · have hbS : b ∈ S := hno_out a ha hav b hadj
      by_cases hbv : b = v
      · cases rest with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hrest
          exact hrest ▸ (hbv ▸ hvS)
        | cons hadj' rest' =>
          have hb_dl : b ∈ (Walk.cons hadj (Walk.cons hadj' rest')).support.dropLast := by
            simp [Walk.support_cons, List.dropLast_cons_of_ne_nil]
          exact absurd hbv (hdl b hb_dl)
      · refine ih hc hbS hbv (fun z' hz' => hdl z' ?_) z hrest
        have hne : rest.support ≠ [] := Walk.support_ne_nil rest
        simpa [Walk.support_cons, List.dropLast_cons_of_ne_nil hne] using
          List.mem_cons_of_mem a hz'

/-- Any connected finite graph on at least $3$ vertices that is not $2$-vertex-connected admits
a cut vertex `v` splitting `V(G)` into two connected induced subgraphs `V₁, V₂` with
`V₁ ∪ V₂ = univ`, `V₁ ∩ V₂ = {v}`, `|V₁| + |V₂| = |V(G)| + 1`, and no edges between
`V₁ \ {v}` and `V₂ \ {v}` (`main.tex:502-506`). -/
theorem exists_cutVertex_decomposition [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card W) (hnot2 : ¬ G.IsVertexConnected 2) :
    ∃ (v : W) (V₁ V₂ : Set W),
      G.IsCutVertex v ∧
      v ∈ V₁ ∧ v ∈ V₂ ∧
      V₁ ∪ V₂ = Set.univ ∧
      V₁ ∩ V₂ = {v} ∧
      (∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ v → y ≠ v → ¬ G.Adj x y) ∧
      (G.induce V₁).Connected ∧
      (G.induce V₂).Connected ∧
      2 ≤ Nat.card V₁ ∧ 2 ≤ Nat.card V₂ ∧
      Nat.card V₁ < Fintype.card W ∧ Nat.card V₂ < Fintype.card W ∧
      Nat.card V₁ + Nat.card V₂ = Fintype.card W + 1 := by
  classical
  have hcard_enat : (3 : ℕ∞) ≤ ENat.card W := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard
  have hex_cut : ∃ v : W, G.IsCutVertex v := by
    by_contra hall
    push Not at hall
    exact hnot2 (SimpleGraph.isVertexConnected_two_iff.mpr ⟨hcard_enat, hconn, hall⟩)
  obtain ⟨v, hv⟩ := hex_cut
  obtain ⟨u, w, huv, hwv, _, hsep⟩ :=
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  let ReachNoV : W → Prop := fun x => ∃ p : G.Walk u x, v ∉ p.support
  let V₁ : Set W := {x | x = v ∨ ReachNoV x}
  let V₂ : Set W := {x | x = v ∨ ¬ ReachNoV x}
  have hv₁ : v ∈ V₁ := Or.inl rfl
  have hv₂ : v ∈ V₂ := Or.inl rfl
  have hu₁ : u ∈ V₁ := Or.inr ⟨Walk.nil, by simp [huv.symm]⟩
  have hw₂ : w ∈ V₂ := Or.inr fun ⟨p, hp⟩ => hp (hsep p)
  have hunion : V₁ ∪ V₂ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, V₁, V₂, Set.mem_ofPred_eq]
    by_cases h : ReachNoV x
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  have hinter : V₁ ∩ V₂ = {v} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, V₁, V₂, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd h1 h2
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hno_edge : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ v → y ≠ v → ¬ G.Adj x y := by
    intro x hx y hy hxv hyv hadj
    rcases hx with rfl | ⟨p, hp⟩
    · exact absurd rfl hxv
    · rcases hy with rfl | hny
      · exact absurd rfl hyv
      · apply hny
        refine ⟨p.concat hadj, ?_⟩
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hp, Ne.symm hyv⟩
  have hclosed₁ : ∀ x ∈ V₁, x ≠ v → ∀ y, G.Adj x y → y ∈ V₁ := by
    intro x hx hxv y hadj
    by_cases hyv : y = v
    · exact hyv ▸ hv₁
    · by_contra hy1
      have hy2 : y ∈ V₂ := by
        have := Set.mem_univ y; rw [← hunion] at this; exact this.resolve_left hy1
      exact hno_edge x hx y hy2 hxv hyv hadj
  have hclosed₂ : ∀ x ∈ V₂, x ≠ v → ∀ y, G.Adj x y → y ∈ V₂ := by
    intro x hx hxv y hadj
    by_cases hyv : y = v
    · exact hyv ▸ hv₂
    · by_contra hy2
      have hy1 : y ∈ V₁ := by
        have := Set.mem_univ y; rw [← hunion] at this; exact this.resolve_right hy2
      exact hno_edge y hy1 x hx hyv hxv hadj.symm
  have hwalk_V₁ : ∀ x : V₁, (G.induce V₁).Reachable x ⟨v, hv₁⟩ := by
    intro ⟨x, hx⟩
    by_cases hxv : x = v
    · subst hxv; exact Reachable.refl _
    · obtain ⟨p⟩ := hconn x v
      let q := p.takeUntil v p.end_mem_support
      have hsupp : ∀ z ∈ q.support, z ∈ V₁ :=
        walk_stays_in_side hv₁ hclosed₁ q rfl hx hxv (dropLast_takeUntil_ne p p.end_mem_support)
      exact ⟨(liftWalkToInduce V₁ q hsupp).copy rfl rfl⟩
  have hwalk_V₂ : ∀ y : V₂, (G.induce V₂).Reachable y ⟨v, hv₂⟩ := by
    intro ⟨y, hy⟩
    by_cases hyv : y = v
    · subst hyv; exact Reachable.refl _
    · obtain ⟨p⟩ := hconn y v
      let q := p.takeUntil v p.end_mem_support
      have hsupp : ∀ z ∈ q.support, z ∈ V₂ :=
        walk_stays_in_side hv₂ hclosed₂ q rfl hy hyv (dropLast_takeUntil_ne p p.end_mem_support)
      exact ⟨(liftWalkToInduce V₂ q hsupp).copy rfl rfl⟩
  have : Nonempty V₁ := ⟨⟨v, hv₁⟩⟩
  have : Nonempty V₂ := ⟨⟨v, hv₂⟩⟩
  have hconn₁ : (G.induce V₁).Connected :=
    Connected.mk fun a b => (hwalk_V₁ a).trans (hwalk_V₁ b).symm
  have hconn₂ : (G.induce V₂).Connected :=
    Connected.mk fun a b => (hwalk_V₂ a).trans (hwalk_V₂ b).symm
  have hcard_union : (Set.toFinset V₁ ∪ Set.toFinset V₂).card = Fintype.card W := by
    have : Set.toFinset V₁ ∪ Set.toFinset V₂ = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      have hx := Set.mem_univ x
      rw [← hunion] at hx
      exact hx
    rw [this, Finset.card_univ]
  have hcard_inter : (Set.toFinset V₁ ∩ Set.toFinset V₂).card = 1 := by
    have : Set.toFinset V₁ ∩ Set.toFinset V₂ = {v} := by
      ext x
      simp only [Finset.mem_inter, Set.mem_toFinset, Finset.mem_singleton]
      have h := Set.ext_iff.mp hinter x
      simpa using h
    rw [this, Finset.card_singleton]
  have hadd : Fintype.card V₁ + Fintype.card V₂ = Fintype.card W + 1 := by
    have h1 := Finset.card_union_add_card_inter (Set.toFinset V₁) (Set.toFinset V₂)
    rw [hcard_union, hcard_inter, Set.toFinset_card, Set.toFinset_card] at h1
    exact h1.symm
  have hcard1 : 2 ≤ Fintype.card V₁ := by
    have hne : (⟨u, hu₁⟩ : V₁) ≠ ⟨v, hv₁⟩ := fun h => huv (congrArg Subtype.val h)
    have hsub : ({⟨u, hu₁⟩, ⟨v, hv₁⟩} : Finset V₁).card ≤ Fintype.card V₁ := Finset.card_le_univ _
    rw [Finset.card_pair hne] at hsub
    exact hsub
  have hcard2 : 2 ≤ Fintype.card V₂ := by
    have hne : (⟨w, hw₂⟩ : V₂) ≠ ⟨v, hv₂⟩ := fun h => hwv (congrArg Subtype.val h)
    have hsub : ({⟨w, hw₂⟩, ⟨v, hv₂⟩} : Finset V₂).card ≤ Fintype.card V₂ := Finset.card_le_univ _
    rw [Finset.card_pair hne] at hsub
    exact hsub
  rw [← Nat.card_eq_fintype_card (α := V₁)] at hadd hcard1
  rw [← Nat.card_eq_fintype_card (α := V₂)] at hadd hcard2
  exact ⟨v, V₁, V₂, hv, hv₁, hv₂, hunion, hinter, hno_edge, hconn₁, hconn₂,
    hcard1, hcard2, by omega, by omega, hadd⟩

private theorem induce_toHom_apply (G : SimpleGraph W) {S : Set W} (x : W) (hx : x ∈ S) :
    (@Embedding.induce _ G S).toHom ⟨x, hx⟩ = x := rfl

/-- Glue two TSP tours on `G.induce V₁` and `G.induce V₂` based at the shared cut vertex `v`
into a single TSP tour on `G` based at `v` of length `S₁.length + S₂.length`. -/
private def glueCutVertexTours {G : SimpleGraph W} {v : W} {V₁ V₂ : Set W}
    (hv₁ : v ∈ V₁) (hv₂ : v ∈ V₂)
    (S₁ : (G.induce V₁).Walk ⟨v, hv₁⟩ ⟨v, hv₁⟩)
    (S₂ : (G.induce V₂).Walk ⟨v, hv₂⟩ ⟨v, hv₂⟩) : G.Walk v v :=
  ((S₁.map (@Embedding.induce _ G V₁).toHom).copy
      (induce_toHom_apply G v hv₁) (induce_toHom_apply G v hv₁)).append
    ((S₂.map (@Embedding.induce _ G V₂).toHom).copy
      (induce_toHom_apply G v hv₂) (induce_toHom_apply G v hv₂))

private theorem length_glueCutVertexTours {G : SimpleGraph W} {v : W} {V₁ V₂ : Set W}
    (hv₁ : v ∈ V₁) (hv₂ : v ∈ V₂)
    (S₁ : (G.induce V₁).Walk ⟨v, hv₁⟩ ⟨v, hv₁⟩)
    (S₂ : (G.induce V₂).Walk ⟨v, hv₂⟩ ⟨v, hv₂⟩) :
    (glueCutVertexTours hv₁ hv₂ S₁ S₂).length = S₁.length + S₂.length := by
  unfold glueCutVertexTours
  rw [Walk.length_append, Walk.length_copy, Walk.length_copy, Walk.length_map, Walk.length_map]

private theorem isTSPTour_glueCutVertexTours {G : SimpleGraph W} {v : W} {V₁ V₂ : Set W}
    (hv₁ : v ∈ V₁) (hv₂ : v ∈ V₂) (hunion : V₁ ∪ V₂ = Set.univ)
    {S₁ : (G.induce V₁).Walk ⟨v, hv₁⟩ ⟨v, hv₁⟩} {S₂ : (G.induce V₂).Walk ⟨v, hv₂⟩ ⟨v, hv₂⟩}
    (hS₁ : IsTSPTour (G.induce V₁) ⟨v, hv₁⟩ S₁)
    (hS₂ : IsTSPTour (G.induce V₂) ⟨v, hv₂⟩ S₂) :
    IsTSPTour G v (glueCutVertexTours hv₁ hv₂ S₁ S₂) := by
  rw [isTSPTour_iff]
  intro x
  have hx : x ∈ V₁ ∪ V₂ := by rw [hunion]; exact Set.mem_univ x
  unfold glueCutVertexTours
  rw [Walk.mem_support_append_iff, Walk.support_copy, Walk.support_copy,
    Walk.support_map, Walk.support_map, List.mem_map, List.mem_map]
  rcases hx with hx₁ | hx₂
  · left
    exact ⟨⟨x, hx₁⟩, isTSPTour_iff.mp hS₁ ⟨x, hx₁⟩, rfl⟩
  · right
    exact ⟨⟨x, hx₂⟩, isTSPTour_iff.mp hS₂ ⟨x, hx₂⟩, rfl⟩

/-- Split any closed walk `w : G.Walk v v` at a cut-vertex separation `(V₁, V₂)` into two
closed walks `w₁` in `G.induce V₁` and `w₂` in `G.induce V₂` preserving total length and
covering all vertices of `w` on each side. -/
private theorem split_closedWalk_at_cutVertex {G : SimpleGraph W} {v : W} {V₁ V₂ : Set W}
    (hv₁ : v ∈ V₁) (hv₂ : v ∈ V₂) (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {v})
    (hno_edge : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ v → y ≠ v → ¬ G.Adj x y) :
    ∀ (L : ℕ) (w : G.Walk v v), w.length ≤ L →
      ∃ (w₁ : (G.induce V₁).Walk ⟨v, hv₁⟩ ⟨v, hv₁⟩)
        (w₂ : (G.induce V₂).Walk ⟨v, hv₂⟩ ⟨v, hv₂⟩),
        w₁.length + w₂.length = w.length ∧
        (∀ x : V₁, x.val ∈ w.support → x ∈ w₁.support) ∧
        (∀ y : V₂, y.val ∈ w.support → y ∈ w₂.support) := by
  classical
  have hclosed₁ : ∀ x ∈ V₁, x ≠ v → ∀ y, G.Adj x y → y ∈ V₁ := by
    intro x hx hxv y hadj
    by_cases hyv : y = v
    · exact hyv ▸ hv₁
    · by_contra hy1
      have hy2 : y ∈ V₂ := by
        have := Set.mem_univ y; rw [← hunion] at this; exact this.resolve_left hy1
      exact hno_edge x hx y hy2 hxv hyv hadj
  have hclosed₂ : ∀ x ∈ V₂, x ≠ v → ∀ y, G.Adj x y → y ∈ V₂ := by
    intro x hx hxv y hadj
    by_cases hyv : y = v
    · exact hyv ▸ hv₂
    · by_contra hy2
      have hy1 : y ∈ V₁ := by
        have := Set.mem_univ y; rw [← hunion] at this; exact this.resolve_right hy2
      exact hno_edge y hy1 x hx hyv hxv hadj.symm
  intro L
  induction L with
  | zero =>
    intro w hlen
    cases w with
    | nil =>
      refine ⟨Walk.nil, Walk.nil, rfl, ?_, ?_⟩
      · intro x hx
        simp only [Walk.support_nil, List.mem_singleton] at hx ⊢
        exact Subtype.ext hx
      · intro y hy
        simp only [Walk.support_nil, List.mem_singleton] at hy ⊢
        exact Subtype.ext hy
    | cons _ _ => simp at hlen
  | succ L ih =>
    intro w hlen
    cases w with
    | nil =>
      refine ⟨Walk.nil, Walk.nil, rfl, ?_, ?_⟩
      · intro x hx
        simp only [Walk.support_nil, List.mem_singleton] at hx ⊢
        exact Subtype.ext hx
      · intro y hy
        simp only [Walk.support_nil, List.mem_singleton] at hy ⊢
        exact Subtype.ext hy
    | @cons _ b _ hadj rest =>
      have hbv : b ≠ v := hadj.ne.symm
      let seg : G.Walk b v := rest.takeUntil v rest.end_mem_support
      let rem : G.Walk v v := rest.dropUntil v rest.end_mem_support
      have hspec : seg.append rem = rest := Walk.take_spec rest rest.end_mem_support
      have hlen_split : seg.length + rem.length = rest.length := by
        have := congrArg Walk.length hspec
        rwa [Walk.length_append] at this
      have hrem_le : rem.length ≤ L := by
        simp only [Walk.length_cons] at hlen
        omega
      obtain ⟨r₁, r₂, hr_len, hr₁_cov, hr₂_cov⟩ := ih rem hrem_le
      have hb_mem : b ∈ V₁ ∪ V₂ := by rw [hunion]; exact Set.mem_univ b
      rcases hb_mem with hb₁ | hb₂
      · -- Excursion `cons hadj seg` stays inside V₁.
        have hseg_V₁ : ∀ z ∈ seg.support, z ∈ V₁ :=
          walk_stays_in_side hv₁ hclosed₁ seg rfl hb₁ hbv
            (dropLast_takeUntil_ne rest rest.end_mem_support)
        have hexc_V₁ : ∀ z ∈ (Walk.cons hadj seg).support, z ∈ V₁ := by
          intro z hz
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hseg
          · exact hv₁
          · exact hseg_V₁ z hseg
        let exc₁ : (G.induce V₁).Walk ⟨v, hv₁⟩ ⟨v, hv₁⟩ :=
          (liftWalkToInduce V₁ (Walk.cons hadj seg) hexc_V₁).copy rfl rfl
        refine ⟨exc₁.append r₁, r₂, ?_, ?_, ?_⟩
        · simp only [exc₁, Walk.length_append, Walk.length_copy, length_liftWalkToInduce,
            Walk.length_cons]
          omega
        · intro x hx
          simp only [Walk.support_cons, List.mem_cons] at hx
          rw [Walk.mem_support_append_iff]
          rcases hx with hxEq | hxrest
          · left
            exact mem_support_liftWalkToInduce V₁ (Walk.cons hadj seg) hexc_V₁
              (by simp [Walk.support_cons, hxEq])
          · rw [← hspec, Walk.mem_support_append_iff] at hxrest
            rcases hxrest with hxseg | hxrem
            · left
              exact mem_support_liftWalkToInduce V₁ (Walk.cons hadj seg) hexc_V₁
                (by simp [Walk.support_cons, hxseg])
            · right
              exact hr₁_cov x hxrem
        · intro y hy
          simp only [Walk.support_cons, List.mem_cons] at hy
          rcases hy with hyEq | hyrest
          · exact hr₂_cov y (hyEq ▸ rem.start_mem_support)
          · rw [← hspec, Walk.mem_support_append_iff] at hyrest
            rcases hyrest with hyseg | hyrem
            · have hy1 : y.val ∈ V₁ := hseg_V₁ y.val hyseg
              have hyv : y.val = v := by
                have hmem : y.val ∈ V₁ ∩ V₂ := ⟨hy1, y.property⟩
                rw [hinter, Set.mem_singleton_iff] at hmem
                exact hmem
              exact hr₂_cov y (hyv ▸ rem.start_mem_support)
            · exact hr₂_cov y hyrem
      · -- Excursion `cons hadj seg` stays inside V₂.
        have hseg_V₂ : ∀ z ∈ seg.support, z ∈ V₂ :=
          walk_stays_in_side hv₂ hclosed₂ seg rfl hb₂ hbv
            (dropLast_takeUntil_ne rest rest.end_mem_support)
        have hexc_V₂ : ∀ z ∈ (Walk.cons hadj seg).support, z ∈ V₂ := by
          intro z hz
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hseg
          · exact hv₂
          · exact hseg_V₂ z hseg
        let exc₂ : (G.induce V₂).Walk ⟨v, hv₂⟩ ⟨v, hv₂⟩ :=
          (liftWalkToInduce V₂ (Walk.cons hadj seg) hexc_V₂).copy rfl rfl
        refine ⟨r₁, exc₂.append r₂, ?_, ?_, ?_⟩
        · simp only [exc₂, Walk.length_append, Walk.length_copy, length_liftWalkToInduce,
            Walk.length_cons]
          omega
        · intro x hx
          simp only [Walk.support_cons, List.mem_cons] at hx
          rcases hx with hxEq | hxrest
          · exact hr₁_cov x (hxEq ▸ rem.start_mem_support)
          · rw [← hspec, Walk.mem_support_append_iff] at hxrest
            rcases hxrest with hxseg | hxrem
            · have hx2 : x.val ∈ V₂ := hseg_V₂ x.val hxseg
              have hxv : x.val = v := by
                have hmem : x.val ∈ V₁ ∩ V₂ := ⟨x.property, hx2⟩
                rw [hinter, Set.mem_singleton_iff] at hmem
                exact hmem
              exact hr₁_cov x (hxv ▸ rem.start_mem_support)
            · exact hr₁_cov x hxrem
        · intro y hy
          simp only [Walk.support_cons, List.mem_cons] at hy
          rw [Walk.mem_support_append_iff]
          rcases hy with hyEq | hyrest
          · left
            exact mem_support_liftWalkToInduce V₂ (Walk.cons hadj seg) hexc_V₂
              (by simp [Walk.support_cons, hyEq])
          · rw [← hspec, Walk.mem_support_append_iff] at hyrest
            rcases hyrest with hyseg | hyrem
            · left
              exact mem_support_liftWalkToInduce V₂ (Walk.cons hadj seg) hexc_V₂
                (by simp [Walk.support_cons, hyseg])
            · right
              exact hr₂_cov y hyrem

/-- **Exact TSP additivity across a cut vertex (`main.tex:509`)**:
if `v` splits a connected graph `G` into connected induced subgraphs `G₁ = G.induce V₁` and
`G₂ = G.induce V₂` with `V₁ ∪ V₂ = univ`, `V₁ ∩ V₂ = {v}`, and no edges between `V₁ \ {v}` and
`V₂ \ {v}`, then $\mathrm{opt}_{\mathrm{TSP}}(G) = \mathrm{opt}_{\mathrm{TSP}}(G_1) +
\mathrm{opt}_{\mathrm{TSP}}(G_2)$. -/
theorem optTSP_cutVertex_eq_add [Finite W] {G : SimpleGraph W} (hconn : G.Connected)
    {v : W} {V₁ V₂ : Set W}
    (hv₁ : v ∈ V₁) (hv₂ : v ∈ V₂)
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {v})
    (hno_edge : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ v → y ≠ v → ¬ G.Adj x y)
    (hconn₁ : (G.induce V₁).Connected) (hconn₂ : (G.induce V₂).Connected) :
    optTSP G v = optTSP (G.induce V₁) ⟨v, hv₁⟩ + optTSP (G.induce V₂) ⟨v, hv₂⟩ := by
  apply le_antisymm
  · obtain ⟨S₁, hS₁, hlen₁⟩ := exists_optTSP_tour hconn₁ ⟨v, hv₁⟩
    obtain ⟨S₂, hS₂, hlen₂⟩ := exists_optTSP_tour hconn₂ ⟨v, hv₂⟩
    have hS := isTSPTour_glueCutVertexTours hv₁ hv₂ hunion hS₁ hS₂
    have hle := optTSP_le_length hS
    rw [length_glueCutVertexTours, hlen₁, hlen₂] at hle
    exact hle
  · obtain ⟨S, hS, hSlen⟩ := exists_optTSP_tour hconn v
    obtain ⟨w₁, w₂, hlen, hw₁, hw₂⟩ :=
      split_closedWalk_at_cutVertex hv₁ hv₂ hunion hinter hno_edge S.length S le_rfl
    have hT₁ : IsTSPTour (G.induce V₁) ⟨v, hv₁⟩ w₁ := by
      rw [isTSPTour_iff]
      intro x
      exact hw₁ x (isTSPTour_iff.mp hS x.val)
    have hT₂ : IsTSPTour (G.induce V₂) ⟨v, hv₂⟩ w₂ := by
      rw [isTSPTour_iff]
      intro y
      exact hw₂ y (isTSPTour_iff.mp hS y.val)
    have h1 := optTSP_le_length hT₁
    have h2 := optTSP_le_length hT₂
    omega

/-! ### Lemma `lem:MS16` algebraic step and cut-vertex induction (`main.tex:484-514`) -/

/-- **Algebraic combination of Mömke–Svensson [JACM 2016] Lemma 4.2 and Mucha [ToC 2014]
Corollary 1 (`main.tex:498-500`)**:
on a graph `G` with $n' = |V(G)|$ vertices, if a TSP tour `S` satisfies
$\mathrm{cost}(S) \le \frac{4}{3} n' + \frac{2}{3} c - \frac{2}{3}$ for a circulation cost
$c \le \frac{5}{3}\mathrm{opt}_{\mathrm{TSP}}(G) - \frac{3}{2} n'$, then
$\mathrm{cost}(S) \le \frac{n'}{3} + \frac{10}{9}\mathrm{opt}_{\mathrm{TSP}}(G) - \frac{2}{3}$. -/
theorem momke_svensson_two_vc_algebra [Fintype W] {G : SimpleGraph W} (O : W)
    {S : G.Walk O O} {c : ℝ}
    (hMS : (S.length : ℝ) ≤ (4 / 3) * (Fintype.card W : ℝ) + (2 / 3) * c - 2 / 3)
    (hMucha : c ≤ (5 / 3) * (optTSP G O : ℝ) - (3 / 2) * (Fintype.card W : ℝ)) :
    (S.length : ℝ) ≤ (Fintype.card W : ℝ) / 3 + (10 / 9) * (optTSP G O : ℝ) - 2 / 3 := by
  linarith

/-- Base case `|V(G)| = 2` for `lem:MS16`: any connected 2-vertex graph has a TSP tour of
length `2 ≤ 2 / 3 + (10 / 9) * optTSP - 2 / 3`. -/
private theorem exists_ms_tour_card_two [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W) (hcard : Fintype.card W = 2) :
    ∃ S : G.Walk O O, IsTSPTour G O S ∧
      (S.length : ℝ) ≤ (Fintype.card W : ℝ) / 3 + (10 / 9) * (optTSP G O : ℝ) - 2 / 3 := by
  have hne : ∃ u : W, u ≠ O := by
    by_contra h
    push Not at h
    have : Subsingleton W := ⟨fun a b => (h a).trans (h b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  obtain ⟨u, huO⟩ := hne
  have hall : ∀ x : W, x = O ∨ x = u := by
    classical
    intro x
    by_contra h
    push Not at h
    have hsub : ({O, u, x} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
    have hc3 : ({O, u, x} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.symm]
      simp [huO.symm, h.1.symm]
    omega
  have hadj : G.Adj O u := by
    obtain ⟨p⟩ := hconn O u
    cases p with
    | nil => exact absurd rfl huO.symm
    | @cons _ b _ hOb rest =>
      rcases hall b with rfl | rfl
      · exact absurd hOb (G.loopless.irrefl b)
      · exact hOb
  let S : G.Walk O O := Walk.cons hadj (Walk.cons hadj.symm Walk.nil)
  have hS : IsTSPTour G O S := by
    rw [isTSPTour_iff]
    intro x
    rcases hall x with rfl | rfl <;> simp [S]
  have hopt_ge : 2 ≤ optTSP G O := by
    have := card_le_optTSP hconn O (by omega)
    omega
  refine ⟨S, hS, ?_⟩
  have hlen : (S.length : ℝ) = 2 := by simp [S]
  have hcardR : (Fintype.card W : ℝ) = 2 := by exact_mod_cast hcard
  have hoptR : (2 : ℝ) ≤ (optTSP G O : ℝ) := by exact_mod_cast hopt_ge
  linarith

/-- **Cut-vertex induction for Lemma `lem:MS16` (`main.tex:484-514`)**:
given a connected graph $G$ with $n + 1$ vertices, if every $2$-vertex-connected induced
subgraph $G[B]$ admits a traveling salesman tour of cost at most
$\frac{|B|}{3} + \frac{10}{9}\mathrm{opt}_{\mathrm{TSP}}(G[B]) - \frac{2}{3}$
(as guaranteed by Lemma 4.2 of Mömke–Svensson [JACM 2016] and Corollary 1 of Mucha [ToC 2014]),
then $G$ admits a traveling salesman tour $S$ based at $O$ of cost at most
$\frac{n}{3} + \frac{10}{9}\mathrm{opt}_{\mathrm{TSP}}(G)$. -/
theorem momke_svensson_cutVertex_induction [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W)
    (h2vc : ∀ (B : Set W) [Fintype B] (b : B),
      (G.induce B).IsVertexConnected 2 →
      ∃ S : (G.induce B).Walk b b, IsTSPTour (G.induce B) b S ∧
        (S.length : ℝ) ≤
          (Fintype.card B : ℝ) / 3 + (10 / 9) * (optTSP (G.induce B) b : ℝ) - 2 / 3) :
    ∃ S : G.Walk O O, IsTSPTour G O S ∧
      (S.length : ℝ) ≤ ((terminals O).card : ℝ) / 3 + (10 / 9) * (optTSP G O : ℝ) := by
  classical
  by_cases hcard : 2 ≤ Fintype.card W
  swap
  · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨Walk.nil, ?_, ?_⟩
    · rw [isTSPTour_iff]
      intro v
      simp [Subsingleton.elim v O]
    · simp only [Walk.length_nil, Nat.cast_zero]
      positivity
  -- Prove the sharper bound n'/3 + (10/9)*optTSP - 2/3 by strong induction on |B|.
  have hind : ∀ (m : ℕ) (B : Set W) [Fintype B] (b : B),
      Fintype.card B ≤ m → 2 ≤ Fintype.card B → (G.induce B).Connected →
      ∃ S : (G.induce B).Walk b b, IsTSPTour (G.induce B) b S ∧
        (S.length : ℝ) ≤
          (Fintype.card B : ℝ) / 3 + (10 / 9) * (optTSP (G.induce B) b : ℝ) - 2 / 3 := by
    intro m
    induction m with
    | zero => intro B _ _ hle h2 _; omega
    | succ m ih =>
      intro B _ b hle h2 hBconn
      by_cases hc2 : Fintype.card B = 2
      · exact exists_ms_tour_card_two hBconn b hc2
      · have hc3 : 3 ≤ Fintype.card B := by omega
        by_cases h2B : (G.induce B).IsVertexConnected 2
        · exact h2vc B b h2B
        · obtain ⟨v, U₁, U₂, _, hv₁, hv₂, hunion, hinter, hno_edge, hconn₁, hconn₂,
              hU₁_ge, hU₂_ge, hU₁_lt, hU₂_lt, hadd⟩ :=
            exists_cutVertex_decomposition hBconn hc3 h2B
          rw [Nat.card_eq_fintype_card (α := U₁)] at hU₁_ge hU₁_lt hadd
          rw [Nat.card_eq_fintype_card (α := U₂)] at hU₂_ge hU₂_lt hadd
          -- Transport G.induce B induced on U₁ (resp. U₂) to G.induce (Subtype.val '' U₁).
          let B₁ : Set W := Subtype.val '' U₁
          let B₂ : Set W := Subtype.val '' U₂
          let e₁ : U₁ ≃ B₁ :=
            { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
              invFun := fun y =>
                ⟨⟨y.val, (Classical.choose_spec y.property).2 ▸
                    (Classical.choose y.property).property⟩, by
                  have hspec := Classical.choose_spec y.property
                  have heq : (⟨y.val, hspec.2 ▸ (Classical.choose y.property).property⟩ : B) =
                      Classical.choose y.property := Subtype.ext hspec.2.symm
                  rw [heq]
                  exact hspec.1⟩
              left_inv := fun x => Subtype.ext (Subtype.ext rfl)
              right_inv := fun y => Subtype.ext rfl }
          let e₂ : U₂ ≃ B₂ :=
            { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
              invFun := fun y =>
                ⟨⟨y.val, (Classical.choose_spec y.property).2 ▸
                    (Classical.choose y.property).property⟩, by
                  have hspec := Classical.choose_spec y.property
                  have heq : (⟨y.val, hspec.2 ▸ (Classical.choose y.property).property⟩ : B) =
                      Classical.choose y.property := Subtype.ext hspec.2.symm
                  rw [heq]
                  exact hspec.1⟩
              left_inv := fun x => Subtype.ext (Subtype.ext rfl)
              right_inv := fun y => Subtype.ext rfl }
          let iso₁ : (G.induce B).induce U₁ ≃g G.induce B₁ :=
            { toEquiv := e₁, map_rel_iff' := Iff.rfl }
          let iso₂ : (G.induce B).induce U₂ ≃g G.induce B₂ :=
            { toEquiv := e₂, map_rel_iff' := Iff.rfl }
          have hcard₁ : Fintype.card B₁ = Fintype.card U₁ := Fintype.card_congr e₁.symm
          have hcard₂ : Fintype.card B₂ = Fintype.card U₂ := Fintype.card_congr e₂.symm
          have hconnB₁ : (G.induce B₁).Connected := hconn₁.map iso₁.toHom iso₁.surjective
          have hconnB₂ : (G.induce B₂).Connected := hconn₂.map iso₂.toHom iso₂.surjective
          obtain ⟨T₁, hT₁, hT₁_len⟩ :=
            ih B₁ (iso₁ ⟨v, hv₁⟩) (by omega) (by omega) hconnB₁
          obtain ⟨T₂, hT₂, hT₂_len⟩ :=
            ih B₂ (iso₂ ⟨v, hv₂⟩) (by omega) (by omega) hconnB₂
          -- Map T₁ and T₂ back through iso₁.symm and iso₂.symm.
          let S₁ : ((G.induce B).induce U₁).Walk ⟨v, hv₁⟩ ⟨v, hv₁⟩ :=
            (T₁.map iso₁.symm.toHom).copy (iso₁.symm_apply_apply _) (iso₁.symm_apply_apply _)
          let S₂ : ((G.induce B).induce U₂).Walk ⟨v, hv₂⟩ ⟨v, hv₂⟩ :=
            (T₂.map iso₂.symm.toHom).copy (iso₂.symm_apply_apply _) (iso₂.symm_apply_apply _)
          have hS₁ : IsTSPTour ((G.induce B).induce U₁) ⟨v, hv₁⟩ S₁ := by
            rw [isTSPTour_iff]
            intro x
            simp only [S₁, Walk.support_copy, Walk.support_map, List.mem_map]
            exact ⟨iso₁ x, isTSPTour_iff.mp hT₁ (iso₁ x), iso₁.symm_apply_apply x⟩
          have hS₂ : IsTSPTour ((G.induce B).induce U₂) ⟨v, hv₂⟩ S₂ := by
            rw [isTSPTour_iff]
            intro x
            simp only [S₂, Walk.support_copy, Walk.support_map, List.mem_map]
            exact ⟨iso₂ x, isTSPTour_iff.mp hT₂ (iso₂ x), iso₂.symm_apply_apply x⟩
          have hopt_iso₁ : optTSP (G.induce B₁) (iso₁ ⟨v, hv₁⟩) =
              optTSP ((G.induce B).induce U₁) ⟨v, hv₁⟩ := by
            apply le_antisymm
            · obtain ⟨P, hP, hPlen⟩ := exists_optTSP_tour hconn₁ ⟨v, hv₁⟩
              have hP' : IsTSPTour (G.induce B₁) (iso₁ ⟨v, hv₁⟩) (P.map iso₁.toHom) := by
                rw [isTSPTour_iff]; intro y
                simp only [Walk.support_map, List.mem_map]
                exact ⟨iso₁.symm y, isTSPTour_iff.mp hP _, iso₁.apply_symm_apply y⟩
              exact (optTSP_le_length hP').trans (by rw [Walk.length_map, hPlen])
            · obtain ⟨P, hP, hPlen⟩ := exists_optTSP_tour hconnB₁ (iso₁ ⟨v, hv₁⟩)
              let P' := (P.map iso₁.symm.toHom).copy (iso₁.symm_apply_apply _)
                (iso₁.symm_apply_apply _)
              have hP' : IsTSPTour ((G.induce B).induce U₁) ⟨v, hv₁⟩ P' := by
                rw [isTSPTour_iff]; intro x
                simp only [P', Walk.support_copy, Walk.support_map, List.mem_map]
                exact ⟨iso₁ x, isTSPTour_iff.mp hP _, iso₁.symm_apply_apply x⟩
              exact (optTSP_le_length hP').trans (by rw [Walk.length_copy, Walk.length_map, hPlen])
          have hopt_iso₂ : optTSP (G.induce B₂) (iso₂ ⟨v, hv₂⟩) =
              optTSP ((G.induce B).induce U₂) ⟨v, hv₂⟩ := by
            apply le_antisymm
            · obtain ⟨P, hP, hPlen⟩ := exists_optTSP_tour hconn₂ ⟨v, hv₂⟩
              have hP' : IsTSPTour (G.induce B₂) (iso₂ ⟨v, hv₂⟩) (P.map iso₂.toHom) := by
                rw [isTSPTour_iff]; intro y
                simp only [Walk.support_map, List.mem_map]
                exact ⟨iso₂.symm y, isTSPTour_iff.mp hP _, iso₂.apply_symm_apply y⟩
              exact (optTSP_le_length hP').trans (by rw [Walk.length_map, hPlen])
            · obtain ⟨P, hP, hPlen⟩ := exists_optTSP_tour hconnB₂ (iso₂ ⟨v, hv₂⟩)
              let P' := (P.map iso₂.symm.toHom).copy (iso₂.symm_apply_apply _)
                (iso₂.symm_apply_apply _)
              have hP' : IsTSPTour ((G.induce B).induce U₂) ⟨v, hv₂⟩ P' := by
                rw [isTSPTour_iff]; intro x
                simp only [P', Walk.support_copy, Walk.support_map, List.mem_map]
                exact ⟨iso₂ x, isTSPTour_iff.mp hP _, iso₂.symm_apply_apply x⟩
              exact (optTSP_le_length hP').trans (by rw [Walk.length_copy, Walk.length_map, hPlen])
          let Sv := glueCutVertexTours hv₁ hv₂ S₁ S₂
          have hSv : IsTSPTour (G.induce B) v Sv :=
            isTSPTour_glueCutVertexTours hv₁ hv₂ hunion hS₁ hS₂
          obtain ⟨Sb, hSb, hSb_len⟩ := exists_rotate_isTSPTour hSv b
          have hopt_add :
              optTSP (G.induce B) v =
                optTSP ((G.induce B).induce U₁) ⟨v, hv₁⟩ +
                  optTSP ((G.induce B).induce U₂) ⟨v, hv₂⟩ :=
            optTSP_cutVertex_eq_add hBconn hv₁ hv₂ hunion hinter hno_edge hconn₁ hconn₂
          have hopt_dep : optTSP (G.induce B) v = optTSP (G.induce B) b :=
            optTSP_eq_of_depot hBconn v b
          refine ⟨Sb, hSb, ?_⟩
          have hlen_Sb : Sb.length = T₁.length + T₂.length := by
            rw [hSb_len, length_glueCutVertexTours]
            dsimp only [S₁, S₂]
            rw [Walk.length_copy, Walk.length_map, Walk.length_copy, Walk.length_map]
          have hlen_SbR : (Sb.length : ℝ) = (T₁.length : ℝ) + (T₂.length : ℝ) := by
            exact_mod_cast hlen_Sb
          have haddR :
              (Fintype.card U₁ : ℝ) + (Fintype.card U₂ : ℝ) = (Fintype.card B : ℝ) + 1 := by
            exact_mod_cast hadd
          have hoptR :
              (optTSP (G.induce B) b : ℝ) =
                (optTSP ((G.induce B).induce U₁) ⟨v, hv₁⟩ : ℝ) +
                  (optTSP ((G.induce B).induce U₂) ⟨v, hv₂⟩ : ℝ) := by
            rw [← hopt_dep, hopt_add]
            push_cast
            rfl
          rw [hcard₁, hopt_iso₁] at hT₁_len
          rw [hcard₂, hopt_iso₂] at hT₂_len
          linarith
  -- Apply `hind` to `B = Set.univ` and transfer back to `G`.
  let isoU : G.induce (Set.univ : Set W) ≃g G :=
    { toEquiv := Equiv.Set.univ W, map_rel_iff' := Iff.rfl }
  have hconnU : (G.induce (Set.univ : Set W)).Connected :=
    hconn.map isoU.symm.toHom isoU.symm.surjective
  have hcardU : Fintype.card (Set.univ : Set W) = Fintype.card W :=
    Fintype.card_congr (Equiv.Set.univ W)
  obtain ⟨SU, hSU, hSU_len⟩ :=
    hind (Fintype.card W) Set.univ ⟨O, Set.mem_univ O⟩ (by omega) (by omega) hconnU
  have hUto : isoU.toHom ⟨O, Set.mem_univ O⟩ = O := rfl
  have hUsymm : isoU.symm.toHom O = ⟨O, Set.mem_univ O⟩ := rfl
  let S : G.Walk O O := (SU.map isoU.toHom).copy hUto hUto
  have hS : IsTSPTour G O S := by
    rw [isTSPTour_iff]
    intro v
    simp only [S, Walk.support_copy, Walk.support_map, List.mem_map]
    exact ⟨⟨v, Set.mem_univ v⟩, isTSPTour_iff.mp hSU _, rfl⟩
  have hoptU : optTSP (G.induce (Set.univ : Set W)) ⟨O, Set.mem_univ O⟩ = optTSP G O := by
    apply le_antisymm
    · obtain ⟨P, hP, hPlen⟩ := exists_optTSP_tour hconn O
      let P' : (G.induce (Set.univ : Set W)).Walk ⟨O, Set.mem_univ O⟩ ⟨O, Set.mem_univ O⟩ :=
        (P.map isoU.symm.toHom).copy hUsymm hUsymm
      have hP' : IsTSPTour (G.induce (Set.univ : Set W)) ⟨O, Set.mem_univ O⟩ P' := by
        rw [isTSPTour_iff]; intro x
        simp only [P', Walk.support_copy, Walk.support_map, List.mem_map]
        exact ⟨x.val, isTSPTour_iff.mp hP x.val, rfl⟩
      exact (optTSP_le_length hP').trans (by
        dsimp only [P']; rw [Walk.length_copy, Walk.length_map, hPlen])
    · obtain ⟨P, hP, hPlen⟩ := exists_optTSP_tour hconnU ⟨O, Set.mem_univ O⟩
      let P' : G.Walk O O := (P.map isoU.toHom).copy hUto hUto
      have hP' : IsTSPTour G O P' := by
        rw [isTSPTour_iff]; intro x
        simp only [P', Walk.support_copy, Walk.support_map, List.mem_map]
        exact ⟨⟨x, Set.mem_univ x⟩, isTSPTour_iff.mp hP _, rfl⟩
      exact (optTSP_le_length hP').trans (by
        dsimp only [P']; rw [Walk.length_copy, Walk.length_map, hPlen])
  refine ⟨S, hS, ?_⟩
  have hSlen : (S.length : ℝ) = (SU.length : ℝ) := by
    dsimp only [S]; rw [Walk.length_copy, Walk.length_map]
  have hterm : ((terminals O).card : ℝ) + 1 = (Fintype.card W : ℝ) := by
    exact_mod_cast card_terminals_add_one O
  rw [hcardU, hoptU] at hSU_len
  linarith

/-! ### Equations `eqn:S2`, `eqn:S3`, and Corollary 3, Parts 2 and 3 -/

/-- **Equation `eqn:S2` (`main.tex:519`)**:
the shorter of the Christofides tour and a TSP tour satisfying the Mömke–Svensson/Mucha bound
$\frac{n}{3} + \frac{10}{9}\mathrm{opt}_{\mathrm{TSP}}$ has cost at most
$\frac{1}{2} n + \frac{23}{24}\mathrm{opt}_{\mathrm{TSP}}$. -/
theorem betterTour_christofides_ms_cost_le [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W) {S_MS : G.Walk O O}
    (hMS : (S_MS.length : ℝ) ≤ ((terminals O).card : ℝ) / 3 + (10 / 9) * (optTSP G O : ℝ)) :
    ((betterTour (christofidesGraphicTour hconn O) S_MS).length : ℝ) ≤
      (1 / 2) * ((terminals O).card : ℝ) + (23 / 24) * (optTSP G O : ℝ) := by
  have hchr := christofides_cost_le hconn O
  have hconv := length_betterTour_le_convex (christofidesGraphicTour hconn O) S_MS
    (w := 1 / 4) (by norm_num) (by norm_num)
  linarith

/-- **Corollary 3, Part 2 (`cor:all`, `main.tex:188-189, 516-522`)**:
applying the iterated tour partitioning algorithm on the shorter of the Christofides tour and
a Mömke–Svensson tour (satisfying $\mathrm{cost}(S_{\mathrm{MS}}) \le
\frac{n}{3} + \frac{10}{9}\mathrm{opt}_{\mathrm{TSP}}$) yields a
$\left(2 - \frac{1}{24}\right)$-approximate solution to the graphic CVRP. -/
theorem corollary_momke_svensson_approx [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W) {k : ℕ} (hk : 1 ≤ k) {S_MS : G.Walk O O} (hS_MS : IsTSPTour G O S_MS)
    (hMS : (S_MS.length : ℝ) ≤ ((terminals O).card : ℝ) / 3 + (10 / 9) * (optTSP G O : ℝ)) :
    (itpCost hconn O hk
      (isTSPTour_betterTour (isTSPTour_christofidesGraphicTour hconn O) hS_MS) : ℝ) ≤
      (2 - 1 / 24) * (opt G O k : ℝ) := by
  have h := itp_approx_of_tsp_bound hconn O hk
    (isTSPTour_betterTour (isTSPTour_christofidesGraphicTour hconn O) hS_MS)
    (β := 1 / 2) (γ := 23 / 24) (by norm_num) (by norm_num)
    (betterTour_christofides_ms_cost_le hconn O hMS)
  linarith

/-- **Equation `eqn:S3` (`main.tex:534`)**:
the shorter of the Christofides tour and a TSP tour satisfying the Sebő–Vygen bound
$\frac{7}{5}\mathrm{opt}_{\mathrm{TSP}}$ has cost at most
$\frac{1}{2} n + \frac{19}{20}\mathrm{opt}_{\mathrm{TSP}}$. -/
theorem betterTour_christofides_sv_cost_le [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W) {S_SV : G.Walk O O}
    (hSV : (S_SV.length : ℝ) ≤ (7 / 5) * (optTSP G O : ℝ)) :
    ((betterTour (christofidesGraphicTour hconn O) S_SV).length : ℝ) ≤
      (1 / 2) * ((terminals O).card : ℝ) + (19 / 20) * (optTSP G O : ℝ) := by
  have hchr := christofides_cost_le hconn O
  have hconv := length_betterTour_le_convex (christofidesGraphicTour hconn O) S_SV
    (w := 1 / 2) (by norm_num) (by norm_num)
  linarith

/-- **Corollary 3, Part 3 (`cor:all`, `main.tex:190-191, 531-537`)**:
applying the iterated tour partitioning algorithm on the shorter of the Christofides tour and
a Sebő–Vygen tour (satisfying $\mathrm{cost}(S_{\mathrm{SV}}) \le
\frac{7}{5}\mathrm{opt}_{\mathrm{TSP}}$) yields a $1.95$-approximate solution to the
graphic CVRP. -/
theorem corollary_sebo_vygen_approx [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W) {k : ℕ} (hk : 1 ≤ k) {S_SV : G.Walk O O} (hS_SV : IsTSPTour G O S_SV)
    (hSV : (S_SV.length : ℝ) ≤ (7 / 5) * (optTSP G O : ℝ)) :
    (itpCost hconn O hk
      (isTSPTour_betterTour (isTSPTour_christofidesGraphicTour hconn O) hS_SV) : ℝ) ≤
      (195 / 100) * (opt G O k : ℝ) := by
  have h := itp_approx_of_tsp_bound hconn O hk
    (isTSPTour_betterTour (isTSPTour_christofidesGraphicTour hconn O) hS_SV)
    (β := 1 / 2) (γ := 19 / 20) (by norm_num) (by norm_num)
    (betterTour_christofides_sv_cost_le hconn O hSV)
  linarith

/-! ### Non-degenerate joint-hypothesis non-vacuity witness (Figure 1: `k = 13, n = 52`) -/

/-- **Unconditional non-degenerate joint-hypothesis witness (Figure 1, `main.tex:173-176`)**:
on the $53$-vertex bouquet graph `bouquetGraph 4 13` ($q = 4$ cycles of length $14$,
$k = 13$, $n = 52$ terminals), all hypotheses of the Structure Theorem (`structure_theorem`),
Theorem 2 (`itp_approx_of_tsp_bound`), and all three parts of Corollary 3 (`cor:all`) are
jointly inhabited, with exact tightness $\mathrm{opt} = 56$. -/
theorem bouquet_joint_nonvacuity :
    let G := bouquetGraph 4 13
    ∃ (hconn : G.Connected) (S : G.Walk none none) (hS : IsTSPTour G none S),
      (terminals (none : Option (Fin 4 × Fin 13))).card = 52 ∧
      (opt G none 13 : ℝ) =
        radiusCost G none 13 + (52 : ℝ) / 2 - (52 : ℝ) / (2 * (13 : ℝ) ^ 2) ∧
      (S.length : ℝ) ≤ (52 : ℝ) / 3 + (10 / 9) * (optTSP G none : ℝ) ∧
      (S.length : ℝ) ≤ (7 / 5) * (optTSP G none : ℝ) ∧
      (itpCost hconn none (by omega : 1 ≤ 13)
        (isTSPTour_christofidesGraphicTour hconn none) : ℝ) ≤ 2 * (opt G none 13 : ℝ) ∧
      (itpCost hconn none (by omega : 1 ≤ 13)
        (isTSPTour_betterTour (isTSPTour_christofidesGraphicTour hconn none) hS) : ℝ) ≤
          (2 - 1 / 24) * (opt G none 13 : ℝ) ∧
      (itpCost hconn none (by omega : 1 ≤ 13)
        (isTSPTour_betterTour (isTSPTour_christofidesGraphicTour hconn none) hS) : ℝ) ≤
          (195 / 100) * (opt G none 13 : ℝ) := by
  intro G
  have htight := tight_instance_structure_theorem 4 6 (by omega)
  obtain ⟨hconn, hcard, _, hopt_eq⟩ := htight
  have hconnG : G.Connected := hconn
  obtain ⟨S, hS, hSlen⟩ := exists_optTSP_tour hconnG none
  have hopt_ge : 53 ≤ optTSP G none := by
    have hcardW : Fintype.card (Option (Fin 4 × Fin 13)) = 53 := by decide
    have := card_le_optTSP hconnG none (by omega)
    omega
  have hMS : (S.length : ℝ) ≤
      ((terminals (none : Option (Fin 4 × Fin 13))).card : ℝ) / 3 +
        (10 / 9) * (optTSP G none : ℝ) := by
    rw [hSlen]
    have hcardG : (terminals (none : Option (Fin 4 × Fin 13))).card = 52 := hcard
    rw [hcardG]
    have h1 : (53 : ℝ) ≤ (optTSP G none : ℝ) := by exact_mod_cast hopt_ge
    linarith
  have hSV : (S.length : ℝ) ≤ (7 / 5) * (optTSP G none : ℝ) := by
    rw [hSlen]
    have h1 : (0 : ℝ) ≤ (optTSP G none : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨hconnG, S, hS, hcard, ?_, ?_, hSV,
    corollary_christofides_two_approx hconnG none (by omega),
    corollary_momke_svensson_approx hconnG none (by omega) hS hMS,
    corollary_sebo_vygen_approx hconnG none (by omega) hS hSV⟩
  · simpa using hopt_eq
  · have hcardG : (terminals (none : Option (Fin 4 × Fin 13))).card = 52 := hcard
    simpa [hcardG] using hMS

end Papers.arxiv_2210_09806
