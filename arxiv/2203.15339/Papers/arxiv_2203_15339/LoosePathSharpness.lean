module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu,
   "Spectra of Weighted Uniform Hypertrees", arXiv:2203.15339, https://arxiv.org/abs/2203.15339,
   DOI: https://doi.org/10.37236/10942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15339.AlphaNormalDefs
public import Papers.arxiv_2203_15339.MultivariateMatching

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Loose `3`-Path Counterexample for Unqualified `{λ_e}`-Normality Sufficiency

Explicit construction and analysis of the `4`-edge `3`-uniform loose path `loosePathFourFinNine`
(`P_4^{(3)}`) on `Fin 9`, establishing its `3`-uniformity and hypertree structure, vanishing of
the rational and cleared-denominator multivariate matching evaluations and univariate matching
polynomial at `1` under `unweightedWeighting`, and failure of `{1}`-normality and `1`-normality
(`arXiv:2203.15339`, Section 4, proved under standard Lean axioms).

## Main declarations
- **Four-edge loose `3`-path**: `loosePathFourFinNine`, `loosePathFourFinNine_def`,
  `loosePathFourFinNine_vertexSet`, `loosePathFourFinNine_edgeSet`,
  `isUniform_loosePathFourFinNine`, `isConnected_loosePathFourFinNine`,
  `isAcyclic_loosePathFourFinNine`, `isHypertree_loosePathFourFinNine`.
- **Matching evaluations at `1`**: `tildeMuEval_loosePathFourFinNine_one`,
  `eval_tildeMuClearedMvPoly_loosePathFourFinNine_one`,
  `isRoot_weightedMatchingPoly_loosePathFourFinNine_one`,
  `isRoot_unweightedMatchingPoly_loosePathFourFinNine_one`.
- **Failure of normality and sufficiency counterexample**:
  `not_isSeqNormal_loosePathFourFinNine_one`, `not_isLambdaNormal_loosePathFourFinNine_one`,
  `not_lemma_4_1_sufficiency_loose_path_four_fin_nine`.

## Source correspondence
`main.tex`: Section 4 (, lines 565–647).

## Formalization Notes
In `arXiv:2203.15339`, Section 4 (, lines 565–647), the sufficiency direction
asserts without subhypergraph nonvanishing hypotheses that if `(T, w)` is a weighted `k`-tree and
`{λ_e}_{e ∈ E(T)}` satisfies `λ_e ≠ w(v)` for all `v ∈ e` and is a root of `μ̃(T, w)`, then `(T, w)`
is `{λ_e}`-normal; the proof sketch on line 646 reverses the pendant-reduction step in
`\eqref{proof400}` (line 605), whose denominator `1 - ∑_{g ∈ P(u)} ∏_{v ∈ g} w(g)/(λ_g - w(v))` can
vanish. On the `4`-edge `3`-uniform loose path `loosePathFourFinNine` (`P_4^{(3)}` on `Fin 9`) with
unweighted weights `w(v) = 0`, `w(e) = 1` and constant sequence `λ_e = 1`, all standing and local
assumptions of  hold and `tildeMuEval = 0` (`MvPolynomial.eval = 0`,
`unweightedMatchingPoly.IsRoot 1`), yet `(loosePathFourFinNine, w)` is neither `{1}`-normal nor
`1`-normal because the pendant hyperedge `{0, 1, 2}` forces `B(2, {0, 1, 2}) = 1` and hence
`B(2, {2, 3, 4}) = 0` (`not_lemma_4_1_sufficiency_loose_path_four_fin_nine`).
-/

public section
open scoped Finset

namespace Papers.arxiv_2203_15339

open Hypergraph

private abbrev lpEdge0 : Set (Fin 9) := {0, 1, 2}
private abbrev lpEdge1 : Set (Fin 9) := {2, 3, 4}
private abbrev lpEdge2 : Set (Fin 9) := {4, 5, 6}
private abbrev lpEdge3 : Set (Fin 9) := {6, 7, 8}

/-- The `4`-edge `3`-uniform loose path `P_4^{(3)}` on `Fin 9` with hyperedges `{0, 1, 2}`,
`{2, 3, 4}`, `{4, 5, 6}`, and `{6, 7, 8}`. -/
def loosePathFourFinNine : Hypergraph (Fin 9) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 8}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma loosePathFourFinNine_def :
    loosePathFourFinNine =
      { vertexSet := Set.univ
        edgeSet := {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 8}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp, grind =] theorem loosePathFourFinNine_vertexSet :
    V(loosePathFourFinNine) = Set.univ := by rfl

@[simp, grind =] theorem loosePathFourFinNine_edgeSet :
    E(loosePathFourFinNine) = {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 8}} := by rfl

/-- Finite vertex-type instance on `V(loosePathFourFinNine)` via equivalence with `Fin 9`. -/
local instance instFintypeLoosePathFourFinNine : Fintype V(loosePathFourFinNine) :=
  Fintype.ofEquiv (Fin 9)
    ⟨fun i ↦ ⟨i, loosePathFourFinNine_vertexSet ▸ Set.mem_univ i⟩,
     fun v ↦ v.1, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma lpEdge0_ne_lpEdge1 : lpEdge0 ≠ lpEdge1 := fun h ↦ by
  have h0 : (0 : Fin 9) ∈ lpEdge1 := h ▸ (by simp [lpEdge0]); simp [lpEdge1] at h0

private lemma mem_lpEdge0 : lpEdge0 ∈ E(loosePathFourFinNine) := Or.inl rfl
private lemma mem_lpEdge1 : lpEdge1 ∈ E(loosePathFourFinNine) := Or.inr (Or.inl rfl)
private lemma mem_lpEdge2 : lpEdge2 ∈ E(loosePathFourFinNine) := Or.inr (Or.inr (Or.inl rfl))
private lemma mem_lpEdge3 : lpEdge3 ∈ E(loosePathFourFinNine) := Or.inr (Or.inr (Or.inr rfl))

/-- `loosePathFourFinNine` is `3`-uniform. -/
theorem isUniform_loosePathFourFinNine : loosePathFourFinNine.IsUniform 3 := by
  rw [isUniform_def]; intro e he; rw [loosePathFourFinNine_edgeSet] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨Set.toFinite _, by
      rw [← (by simp : (({0, 1, 2} : Finset (Fin 9)) : Set (Fin 9)) = {0, 1, 2}),
        Set.ncard_coe_finset]; decide⟩
  · exact ⟨Set.toFinite _, by
      rw [← (by simp : (({2, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) = {2, 3, 4}),
        Set.ncard_coe_finset]; decide⟩
  · exact ⟨Set.toFinite _, by
      rw [← (by simp : (({4, 5, 6} : Finset (Fin 9)) : Set (Fin 9)) = {4, 5, 6}),
        Set.ncard_coe_finset]; decide⟩
  · exact ⟨Set.toFinite _, by
      rw [← (by simp : (({6, 7, 8} : Finset (Fin 9)) : Set (Fin 9)) = {6, 7, 8}),
        Set.ncard_coe_finset]; decide⟩

private lemma walk_split_at_edge {V : Type*} {H : Hypergraph V} {a b : V} (p : H.Walk a b)
    {e : Set V} (he_mem : e ∈ p.edges) :
    ∃ (x y : V), x ∈ e ∧ y ∈ e ∧ x ≠ y ∧ ∃ (p₁ : H.Walk a x) (p₂ : H.Walk y b),
      p.edges = p₁.edges ++ e :: p₂.edges := by
  induction p with
  | nil _ => simp at he_mem
  | @cons u v w f hf hu hv hne q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he_mem
    rcases he_mem with rfl | he_q
    · exact ⟨u, v, hu, hv, hne, .nil (H.mem_vertexSet_of_mem_edgeSet hf hu), q, by simp⟩
    · obtain ⟨x, y, hx, hy, hxy, q₁, p₂, hq_eq⟩ := ih he_q
      exact ⟨x, y, hx, hy, hxy, .cons f hf hu hv hne q₁, p₂, by simp [hq_eq]⟩

private lemma start_mem_edge_of_length_pos {V : Type*} {H : Hypergraph V} {a b : V}
    (q : H.Walk a b) (hlen : 1 ≤ q.length) : ∃ f ∈ q.edges, a ∈ f := by
  cases q with
  | nil _ => simp at hlen
  | cons f _ ha _ _ _ => exact ⟨f, by simp, ha⟩

private lemma exists_two_incident_other_edges_of_closed_walk {V : Type*} {H : Hypergraph V}
    {u : V} (w : H.Walk u u) (hlen : 2 ≤ w.length) (hnd : w.edges.Nodup) {e : Set V}
    (he : e ∈ w.edges) :
    ∃ (x y : V), x ∈ e ∧ y ∈ e ∧ x ≠ y ∧
      (∃ f₁ ∈ w.edges, f₁ ≠ e ∧ x ∈ f₁) ∧ (∃ f₂ ∈ w.edges, f₂ ≠ e ∧ y ∈ f₂) := by
  obtain ⟨x, y, hx, hy, hxy, p₁, p₂, hw_eq⟩ := walk_split_at_edge w he
  let r : H.Walk y x := p₂.append p₁
  have hr_len : 1 ≤ r.length := by
    have hwl : w.edges.length = w.length := w.length_edges
    rw [hw_eq, List.length_append, List.length_cons, p₁.length_edges, p₂.length_edges] at hwl
    rw [Walk.length_append]; omega
  have hr_sub : ∀ f ∈ r.edges, f ∈ w.edges ∧ f ≠ e := by
    intro f hf; rw [Walk.edges_append, List.mem_append] at hf
    rcases List.nodup_append.mp (hw_eq ▸ hnd) with ⟨_, hnd_c, hdisj⟩
    have he_not_p₂ : e ∉ p₂.edges := (List.nodup_cons.mp hnd_c).1
    have he_not_p₁ : e ∉ p₁.edges := fun hp₁ ↦ hdisj e hp₁ e (List.mem_cons_self ..) rfl
    rcases hf with hf₂ | hf₁
    · exact ⟨hw_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem e hf₂),
        fun hfe ↦ he_not_p₂ (hfe ▸ hf₂)⟩
    · exact ⟨hw_eq ▸ List.mem_append_left _ hf₁, fun hfe ↦ he_not_p₁ (hfe ▸ hf₁)⟩
  obtain ⟨f₂, hf₂_r, hy₂⟩ := start_mem_edge_of_length_pos r hr_len
  obtain ⟨f₁, hf₁_rev, hx₁⟩ :=
    start_mem_edge_of_length_pos r.reverse (by rwa [Walk.length_reverse])
  rw [Walk.edges_reverse, List.mem_reverse] at hf₁_rev
  exact ⟨x, y, hx, hy, hxy, ⟨f₁, (hr_sub f₁ hf₁_rev).1, (hr_sub f₁ hf₁_rev).2, hx₁⟩,
    ⟨f₂, (hr_sub f₂ hf₂_r).1, (hr_sub f₂ hf₂_r).2, hy₂⟩⟩

/-- `loosePathFourFinNine` is connected. -/
theorem isConnected_loosePathFourFinNine : loosePathFourFinNine.IsConnected := by
  rw [isConnected_def]
  refine ⟨⟨4, loosePathFourFinNine_vertexSet ▸ Set.mem_univ 4⟩, fun u _ v _ ↦ ?_⟩
  have h24 : loosePathFourFinNine.VertReachable 2 4 :=
    VertReachable.of_mem_edgeSet mem_lpEdge1 (by simp [lpEdge1]) (by simp [lpEdge1])
  have h64 : loosePathFourFinNine.VertReachable 6 4 :=
    VertReachable.of_mem_edgeSet mem_lpEdge2 (by simp [lpEdge2]) (by simp [lpEdge2])
  have h4x : ∀ x : Fin 9, loosePathFourFinNine.VertReachable 4 x := fun x ↦ by
    fin_cases x
    · exact h24.symm.trans
        (VertReachable.of_mem_edgeSet mem_lpEdge0 (by simp [lpEdge0]) (by simp [lpEdge0]))
    · exact h24.symm.trans
        (VertReachable.of_mem_edgeSet mem_lpEdge0 (by simp [lpEdge0]) (by simp [lpEdge0]))
    · exact h24.symm
    · exact VertReachable.of_mem_edgeSet mem_lpEdge1 (by simp [lpEdge1]) (by simp [lpEdge1])
    · exact VertReachable.refl (loosePathFourFinNine_vertexSet ▸ Set.mem_univ 4)
    · exact VertReachable.of_mem_edgeSet mem_lpEdge2 (by simp [lpEdge2]) (by simp [lpEdge2])
    · exact h64.symm
    · exact h64.symm.trans
        (VertReachable.of_mem_edgeSet mem_lpEdge3 (by simp [lpEdge3]) (by simp [lpEdge3]))
    · exact h64.symm.trans
        (VertReachable.of_mem_edgeSet mem_lpEdge3 (by simp [lpEdge3]) (by simp [lpEdge3]))
  exact (h4x u).symm.trans (h4x v)

/-- `loosePathFourFinNine` is Berge acyclic. -/
theorem isAcyclic_loosePathFourFinNine : loosePathFourFinNine.IsAcyclic := by
  rw [isAcyclic_def]; intro u w hcyc
  rcases Walk.isCycle_iff.mp hcyc with ⟨hlen, _, hnd⟩
  have hE : ∀ f ∈ w.edges, f = lpEdge0 ∨ f = lpEdge1 ∨ f = lpEdge2 ∨ f = lpEdge3 := fun f hf ↦ by
    simpa [loosePathFourFinNine_edgeSet, lpEdge0, lpEdge1, lpEdge2, lpEdge3] using
      w.mem_edgeSet_of_mem_edges hf
  have hnot0 : lpEdge0 ∉ w.edges := fun h0 ↦ by
    obtain ⟨x, y, hx, hy, hxy, ⟨f₁, hf₁, hf₁_ne, hxf₁⟩, ⟨f₂, hf₂, hf₂_ne, hyf₂⟩⟩ :=
      exists_two_incident_other_edges_of_closed_walk w hlen hnd h0
    have honly2 : ∀ z : Fin 9, z ∈ lpEdge0 → ∀ f ∈ w.edges, f ≠ lpEdge0 → z ∈ f → z = 2 := by
      intro z hz f hf hfne hzf; rcases hE f hf with rfl | rfl | rfl | rfl
      · exact (hfne rfl).elim
      · fin_cases z <;> simp [lpEdge0, lpEdge1] at hz hzf ⊢
      · fin_cases z <;> simp [lpEdge0, lpEdge2] at hz hzf
      · fin_cases z <;> simp [lpEdge0, lpEdge3] at hz hzf
    exact hxy ((honly2 x hx f₁ hf₁ hf₁_ne hxf₁).trans (honly2 y hy f₂ hf₂ hf₂_ne hyf₂).symm)
  have hnot3 : lpEdge3 ∉ w.edges := fun h3 ↦ by
    obtain ⟨x, y, hx, hy, hxy, ⟨f₁, hf₁, hf₁_ne, hxf₁⟩, ⟨f₂, hf₂, hf₂_ne, hyf₂⟩⟩ :=
      exists_two_incident_other_edges_of_closed_walk w hlen hnd h3
    have honly6 : ∀ z : Fin 9, z ∈ lpEdge3 → ∀ f ∈ w.edges, f ≠ lpEdge3 → z ∈ f → z = 6 := by
      intro z hz f hf hfne hzf; rcases hE f hf with rfl | rfl | rfl | rfl
      · fin_cases z <;> simp [lpEdge3, lpEdge0] at hz hzf
      · fin_cases z <;> simp [lpEdge3, lpEdge1] at hz hzf
      · fin_cases z <;> simp [lpEdge3, lpEdge2] at hz hzf ⊢
      · exact (hfne rfl).elim
    exact hxy ((honly6 x hx f₁ hf₁ hf₁_ne hxf₁).trans (honly6 y hy f₂ hf₂ hf₂_ne hyf₂).symm)
  have hE12 : ∀ f ∈ w.edges, f = lpEdge1 ∨ f = lpEdge2 := fun f hf ↦ by
    rcases hE f hf with rfl | h1 | h2 | rfl
    · exact (hnot0 hf).elim
    · exact Or.inl h1
    · exact Or.inr h2
    · exact (hnot3 hf).elim
  have hnot1 : lpEdge1 ∉ w.edges := fun h1 ↦ by
    obtain ⟨x, y, hx, hy, hxy, ⟨f₁, hf₁, hf₁_ne, hxf₁⟩, ⟨f₂, hf₂, hf₂_ne, hyf₂⟩⟩ :=
      exists_two_incident_other_edges_of_closed_walk w hlen hnd h1
    have honly4 : ∀ z : Fin 9, z ∈ lpEdge1 → ∀ f ∈ w.edges, f ≠ lpEdge1 → z ∈ f → z = 4 := by
      intro z hz f hf hfne hzf; rcases hE12 f hf with rfl | rfl
      · exact (hfne rfl).elim
      · fin_cases z <;> simp [lpEdge1, lpEdge2] at hz hzf ⊢
    exact hxy ((honly4 x hx f₁ hf₁ hf₁_ne hxf₁).trans (honly4 y hy f₂ hf₂ hf₂_ne hyf₂).symm)
  have hall2 : ∀ f ∈ w.edges, f = lpEdge2 := fun f hf ↦
    (hE12 f hf).elim (fun h1 ↦ (hnot1 (h1 ▸ hf)).elim) id
  have hlen_edges : 2 ≤ w.edges.length := by rwa [w.length_edges]
  match hedges : w.edges with
  | [] => simp [hedges] at hlen_edges
  | [_] => simp [hedges] at hlen_edges
  | a :: b :: _ =>
    rw [hedges] at hnd hall2
    have ha2 : a = lpEdge2 := hall2 a (List.mem_cons_self ..)
    have hb2 : b = lpEdge2 := hall2 b (List.mem_cons_of_mem a (List.mem_cons_self ..))
    exact (List.nodup_cons.mp hnd).1 (ha2.trans hb2.symm ▸ List.mem_cons_self ..)

/-- `loosePathFourFinNine` is a hypertree. -/
theorem isHypertree_loosePathFourFinNine : loosePathFourFinNine.IsHypertree :=
  isHypertree_def loosePathFourFinNine |>.mpr
    ⟨isConnected_loosePathFourFinNine,
     isUniform_loosePathFourFinNine.hasNonemptyEdges (by decide),
     isAcyclic_loosePathFourFinNine⟩

private lemma edgeRatioFactor_unweighted_one (e : Set (Fin 9)) :
    edgeRatioFactor (unweightedWeighting (Fin 9) ℂ) (1 : ℂ) e = 1 := by
  rw [edgeRatioFactor_eq_prod_toFinset _ _ (Set.toFinite e)]; simp

/-- Under `unweightedWeighting (Fin 9) ℂ`, the rational multivariate matching expression
`tildeMuEval` of `loosePathFourFinNine` vanishes at the constant sequence `fun _ ↦ 1`. -/
theorem tildeMuEval_loosePathFourFinNine_one :
    tildeMuEval loosePathFourFinNine (unweightedWeighting (Fin 9) ℂ) (fun _ ↦ (1 : ℂ)) = 0 := by
  let H := loosePathFourFinNine
  let w := unweightedWeighting (Fin 9) ℂ
  rw [tildeMuEval_eq_deleteEdge_sub (Set.toFinite V(H)) w (fun _ ↦ (1 : ℂ)) mem_lpEdge1
    ⟨2, by simp [lpEdge1]⟩]
  have hInd1 : E(H.induce (V(H) \ lpEdge1)) = {lpEdge3} := by
    ext f
    rw [mem_induce_edgeSet_iff, loosePathFourFinNine_vertexSet, loosePathFourFinNine_edgeSet]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hsub⟩
      · exact ((hsub (by simp : (2 : Fin 9) ∈ lpEdge0)).2 (by simp [lpEdge1])).elim
      · exact ((hsub (by simp : (2 : Fin 9) ∈ lpEdge1)).2 (by simp [lpEdge1])).elim
      · exact ((hsub (by simp : (4 : Fin 9) ∈ lpEdge2)).2 (by simp [lpEdge1])).elim
      · rfl
    · rintro rfl
      refine ⟨Or.inr (Or.inr (Or.inr rfl)), fun x hx ↦ ⟨Set.mem_univ x, ?_⟩⟩
      fin_cases x <;> simp [lpEdge3, lpEdge1] at hx ⊢
  have hValInd1 :
      tildeMuEval (H.induce (V(H) \ lpEdge1)) w (fun _ ↦ (1 : ℂ)) = 0 := by
    rw [tildeMuEval_of_edgeSet_eq_singleton hInd1, edgeRatioFactor_unweighted_one, sub_self]
  let G := H.deleteEdge lpEdge1
  have he0_G : lpEdge0 ∈ E(G) :=
    mem_deleteEdge_edgeSet_iff.mpr ⟨mem_lpEdge0, lpEdge0_ne_lpEdge1⟩
  have hValG : tildeMuEval G w (fun _ ↦ (1 : ℂ)) = 0 := by
    rw [tildeMuEval_eq_deleteEdge_sub (Set.toFinite V(G)) w (fun _ ↦ (1 : ℂ)) he0_G
      ⟨0, by simp [lpEdge0]⟩]
    have hEqE : E(G.deleteEdge lpEdge0) = E(G.induce (V(G) \ lpEdge0)) := by
      ext f
      rw [mem_deleteEdge_edgeSet_iff, mem_induce_edgeSet_iff, deleteEdge_vertexSet,
        loosePathFourFinNine_vertexSet]
      refine ⟨fun ⟨hfG, hfne0⟩ ↦ ⟨hfG, ?_⟩,
        fun ⟨hfG, hsub⟩ ↦ ⟨hfG, fun hf0 ↦
          (hsub (hf0 ▸ (by simp : (0 : Fin 9) ∈ lpEdge0))).2 (by simp [lpEdge0])⟩⟩
      rcases mem_deleteEdge_edgeSet_iff.mp hfG with ⟨hfH, hfne1⟩
      rw [loosePathFourFinNine_edgeSet] at hfH
      rcases hfH with rfl | rfl | rfl | rfl
      · exact (hfne0 rfl).elim
      · exact (hfne1 rfl).elim
      · intro x hx; refine ⟨Set.mem_univ x, ?_⟩; fin_cases x <;> simp [lpEdge0] at hx ⊢
      · intro x hx; refine ⟨Set.mem_univ x, ?_⟩; fin_cases x <;> simp [lpEdge0] at hx ⊢
    have hCongr :
        tildeMuEval (G.deleteEdge lpEdge0) w (fun _ ↦ (1 : ℂ)) =
          tildeMuEval (G.induce (V(G) \ lpEdge0)) w (fun _ ↦ (1 : ℂ)) :=
      tildeMuEval_congr hEqE (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    rw [edgeRatioFactor_unweighted_one, one_mul, hCongr, sub_self]
  rw [hValG, hValInd1, mul_zero, sub_zero]

/-- Evaluating `tildeMuClearedMvPoly` of `loosePathFourFinNine` under `unweightedWeighting` at the
constant sequence `fun _ ↦ 1` yields `0`. -/
theorem eval_tildeMuClearedMvPoly_loosePathFourFinNine_one :
    MvPolynomial.eval (fun _ : E(loosePathFourFinNine) ↦ (1 : ℂ))
      (tildeMuClearedMvPoly loosePathFourFinNine (unweightedWeighting (Fin 9) ℂ)) = 0 :=
  (eval_tildeMuClearedMvPoly_eq_zero_iff (Set.toFinite V(loosePathFourFinNine))
    (unweightedWeighting (Fin 9) ℂ) (fun _ ↦ (1 : ℂ)) (fun _ _ _ ↦ by simp)).mpr
    tildeMuEval_loosePathFourFinNine_one

/-- `1 : ℂ` is a root of `weightedMatchingPoly loosePathFourFinNine 3` under
`unweightedWeighting (Fin 9) ℂ`. -/
theorem isRoot_weightedMatchingPoly_loosePathFourFinNine_one :
    (weightedMatchingPoly loosePathFourFinNine 3 (unweightedWeighting (Fin 9) ℂ)).IsRoot 1 :=
  (isRoot_weightedMatchingPoly_iff_tildeMuEval_eq_zero (Set.toFinite V(loosePathFourFinNine))
    isUniform_loosePathFourFinNine (unweightedWeighting (Fin 9) ℂ) 1 (fun _ _ ↦ by simp)).mpr
    tildeMuEval_loosePathFourFinNine_one

/-- `1 : ℂ` is a root of `unweightedMatchingPoly loosePathFourFinNine ℂ 3`. -/
theorem isRoot_unweightedMatchingPoly_loosePathFourFinNine_one :
    (unweightedMatchingPoly loosePathFourFinNine ℂ 3).IsRoot 1 := by
  rw [unweightedMatchingPoly_def]; exact isRoot_weightedMatchingPoly_loosePathFourFinNine_one

private lemma degree_loosePathFourFinNine_zero : loosePathFourFinNine.degree 0 = 1 := by
  have hinc : loosePathFourFinNine.incEdges 0 = {lpEdge0} := by
    ext f; rw [mem_incEdges_iff, loosePathFourFinNine_edgeSet]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hf ↦ hf ▸ ⟨Or.inl rfl, by simp [lpEdge0]⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl, h0⟩ <;> simp [lpEdge0] at h0 ⊢
  rw [degree_def, hinc, Set.ncard_singleton]

private lemma degree_loosePathFourFinNine_one : loosePathFourFinNine.degree 1 = 1 := by
  have hinc : loosePathFourFinNine.incEdges 1 = {lpEdge0} := by
    ext f; rw [mem_incEdges_iff, loosePathFourFinNine_edgeSet]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hf ↦ hf ▸ ⟨Or.inl rfl, by simp [lpEdge0]⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl, h1⟩ <;> simp [lpEdge0] at h1 ⊢
  rw [degree_def, hinc, Set.ncard_singleton]

/-- `(loosePathFourFinNine, unweightedWeighting (Fin 9) ℂ)` is not `{1}`-normal. -/
theorem not_isSeqNormal_loosePathFourFinNine_one :
    ¬ IsSeqNormal loosePathFourFinNine (unweightedWeighting (Fin 9) ℂ) (fun _ ↦ (1 : ℂ)) := by
  intro hN
  rcases isSeqNormal_iff.mp hN with ⟨B, hB⟩
  let v₀ : V(loosePathFourFinNine) := ⟨0, loosePathFourFinNine_vertexSet ▸ Set.mem_univ 0⟩
  let v₁ : V(loosePathFourFinNine) := ⟨1, loosePathFourFinNine_vertexSet ▸ Set.mem_univ 1⟩
  let v₂ : V(loosePathFourFinNine) := ⟨2, loosePathFourFinNine_vertexSet ▸ Set.mem_univ 2⟩
  let e₀ : E(loosePathFourFinNine) := ⟨lpEdge0, mem_lpEdge0⟩
  let e₁ : E(loosePathFourFinNine) := ⟨lpEdge1, mem_lpEdge1⟩
  have hB0 : B v₀ e₀ = 1 :=
    hB.apply_eq_one_of_degree_eq_one (by simp [v₀, e₀, lpEdge0]) degree_loosePathFourFinNine_zero
  have hB1 : B v₁ e₀ = 1 :=
    hB.apply_eq_one_of_degree_eq_one (by simp [v₁, e₀, lpEdge0]) degree_loosePathFourFinNine_one
  have hvfin : vertFinsetOf loosePathFourFinNine lpEdge0 = {v₀, v₁, v₂} := by
    ext ⟨x, hx⟩; rw [mem_vertFinsetOf]; fin_cases x <;> simp [v₀, v₁, v₂, lpEdge0]
  have hcol := (isSeqNormalWith_iff_finset.mp hB).2.2.2 e₀
  change (∏ v ∈ vertFinsetOf loosePathFourFinNine lpEdge0, B v e₀) =
    ∏ v ∈ vertFinsetOf loosePathFourFinNine lpEdge0,
      ((unweightedWeighting (Fin 9) ℂ).edge lpEdge0 /
        ((1 : ℂ) - (unweightedWeighting (Fin 9) ℂ).vertex v.1)) at hcol
  simp only [unweightedWeighting_edge, unweightedWeighting_vertex, sub_zero, div_one,
    Finset.prod_const_one, hvfin] at hcol
  rw [Finset.prod_insert (by decide : v₀ ∉ ({v₁, v₂} : Finset V(loosePathFourFinNine))),
    Finset.prod_insert (by decide : v₁ ∉ ({v₂} : Finset V(loosePathFourFinNine))),
    Finset.prod_singleton, hB0, hB1, one_mul, one_mul] at hcol
  have hrow_set : {e : E(loosePathFourFinNine) | v₂.1 ∈ e.1} = {e₀, e₁} := by
    ext ⟨f, hf⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq,
      v₂, e₀, e₁]
    refine ⟨fun h2 ↦ ?_, ?_⟩
    · have hf' := hf; rw [loosePathFourFinNine_edgeSet] at hf'
      rcases hf' with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp at h2
      · simp at h2
    · rintro (rfl | rfl) <;> simp [lpEdge0, lpEdge1]
  have he01_ne : e₀ ≠ e₁ := fun h ↦ lpEdge0_ne_lpEdge1 (congrArg Subtype.val h)
  have hrow2 := hB.finsum_row_eq_one v₂
  rw [hrow_set, finsum_mem_insert _ (by simp [he01_ne]) (Set.finite_singleton _),
    finsum_mem_singleton, hcol] at hrow2
  exact hB.isWeightedIncidenceMatrix.ne_zero_of_mem (v := v₂) (e := e₁)
    (by simp [v₂, e₁, lpEdge1]) (add_eq_left.mp hrow2)

/-- `(loosePathFourFinNine, unweightedWeighting (Fin 9) ℂ)` is not `1`-normal. -/
theorem not_isLambdaNormal_loosePathFourFinNine_one :
    ¬ IsLambdaNormal loosePathFourFinNine (unweightedWeighting (Fin 9) ℂ) (1 : ℂ) :=
  fun h ↦ not_isSeqNormal_loosePathFourFinNine_one h.isSeqNormal

/-- Genuine-carrier counterexample to the unqualified sufficiency direction of
(`arXiv:2203.15339`, Section 4): `loosePathFourFinNine` (`P_4^{(3)}` on `Fin 9`) is a `3`-uniform
hypertree, `unweightedWeighting` is a nonnegative weighting with nonzero hyperedge weights and
`1 ≠ w(v)` for all `v`, and the constant sequence `λ_e = 1` satisfies `tildeMuEval = 0` and
`MvPolynomial.eval = 0`, yet `(loosePathFourFinNine, w)` is neither `{1}`-normal nor `1`-normal. -/
theorem not_lemma_4_1_sufficiency_loose_path_four_fin_nine :
    loosePathFourFinNine.IsUniform 3 ∧
      loosePathFourFinNine.IsHypertree ∧
      IsNonnegWeighting loosePathFourFinNine (unweightedWeighting (Fin 9) ℝ) ∧
      (∀ e ∈ E(loosePathFourFinNine), (unweightedWeighting (Fin 9) ℂ).edge e ≠ 0) ∧
      (∀ v ∈ V(loosePathFourFinNine), (1 : ℂ) ≠ (unweightedWeighting (Fin 9) ℂ).vertex v) ∧
      tildeMuEval loosePathFourFinNine (unweightedWeighting (Fin 9) ℂ) (fun _ ↦ 1) = 0 ∧
      MvPolynomial.eval (fun _ : E(loosePathFourFinNine) ↦ (1 : ℂ))
        (tildeMuClearedMvPoly loosePathFourFinNine (unweightedWeighting (Fin 9) ℂ)) = 0 ∧
      ¬ IsSeqNormal loosePathFourFinNine (unweightedWeighting (Fin 9) ℂ) (fun _ ↦ 1) ∧
      ¬ IsLambdaNormal loosePathFourFinNine (unweightedWeighting (Fin 9) ℂ) 1 :=
  ⟨isUniform_loosePathFourFinNine,
   isHypertree_loosePathFourFinNine,
   isNonnegWeighting_unweightedWeighting loosePathFourFinNine,
   fun _ _ ↦ by simp,
   fun _ _ ↦ by simp,
   tildeMuEval_loosePathFourFinNine_one,
   eval_tildeMuClearedMvPoly_loosePathFourFinNine_one,
   not_isSeqNormal_loosePathFourFinNine_one,
   not_isLambdaNormal_loosePathFourFinNine_one⟩

end Papers.arxiv_2203_15339
