module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, R. Prabha, Sandi Klavzar,
   "Generalization of edge general position problem", arXiv:2207.07357,
   https://arxiv.org/abs/2207.07357. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Papers.arxiv_2207_07357.Defs
public import Papers.arxiv_2207_07357.PreliminaryBounds
public import Papers.arxiv_2207_07357.TorusPartition

/-!
# Edge General Position Numbers of Torus Graphs

This module formalizes the box-product geodesic projection lemmas, the parallel-edge exclusion
principle on torus graphs, and the exact evaluation of $(2^t + 1)\text{-}\mathrm{gp}_e(C_{2^r}
\square C_{2^r})$ from Section 3 of
`Generalization_of_edge_general_position_problem.tex` (`arXiv:2207.07357`):

1. **Box-product geodesic projections**: projections `ofBoxProdLeft` and `ofBoxProdRight` of
   geodesics in `G □ H` are geodesics in `G` and `H`, and map horizontal/vertical walk edges
   injectively into the projected walk edges.
2. **Parallel-edge exclusion and distance characterization**: no geodesic in a simple graph can
   contain two distinct edges `s(x₁, x₂)` and `s(y₁, y₂)` satisfying `d(x₁, y₂) = d(x₂, y₁) =
   d(x₁, y₁) + 1 = d(x₂, y₂) + 1`, and distinct parallel torus edges cannot share a geodesic.
3. **Torus evaluation (`thm:torus-gp_e`)**: for all `r ≥ 3` and `t : ℕ` with
   `2 ^ t ≤ 2 ^ (r - 1) - 2` (including `t = 0`),
   `edgeKGeneralPositionNum (torusGraph (2 ^ r) (2 ^ r)) (2 ^ t + 1) = 2 ^ (r + t + 1)`.

## Main declarations

* `Papers.arxiv_2207_07357.Walk.IsGeodesic.ofBoxProdLeft`
* `Papers.arxiv_2207_07357.Walk.IsGeodesic.ofBoxProdRight`
* `Papers.arxiv_2207_07357.not_isHorizontalEdge_and_isVerticalEdge`
* `Papers.arxiv_2207_07357.map_fst_mem_ofBoxProdLeft_edges_of_isHorizontalEdge`
* `Papers.arxiv_2207_07357.map_snd_mem_ofBoxProdRight_edges_of_isVerticalEdge`
* `Papers.arxiv_2207_07357.injOn_map_fst_of_isGeodesic`
* `Papers.arxiv_2207_07357.injOn_map_snd_of_isGeodesic`
* `Papers.arxiv_2207_07357.not_mem_edges_both_of_dist_eq`
* `Papers.arxiv_2207_07357.isParallelTorusEdges_horiz`
* `Papers.arxiv_2207_07357.isParallelTorusEdges_vert`
* `Papers.arxiv_2207_07357.dist_parallelTorusEdges_horiz`
* `Papers.arxiv_2207_07357.dist_parallelTorusEdges_vert`
* `Papers.arxiv_2207_07357.not_mem_edges_both_of_isParallelTorusEdges`
* `Papers.arxiv_2207_07357.edgeKGeneralPositionNum_torusGraph_pow_two`

## Source correspondence

Corresponds to Section 3 of
`Generalization_of_edge_general_position_problem.tex` (`arXiv:2207.07357`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07357

open SimpleGraph

/-! ### 1. Box-Product Geodesic Projections and Edge Injectivity -/

section BoxProdProjections

variable {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}

/-- The left projection `p.ofBoxProdLeft` of a geodesic walk `p` in `G □ H` is a geodesic
walk in `G`. -/
theorem Walk.IsGeodesic.ofBoxProdLeft [DecidableEq β] [DecidableRel G.Adj]
    {x y : α × β} {p : (G □ H).Walk x y} (hp : p.IsGeodesic) :
    p.ofBoxProdLeft.IsGeodesic := by
  classical
  rw [Walk.isGeodesic_iff] at hp ⊢
  have hlen : p.length = p.ofBoxProdLeft.length + p.ofBoxProdRight.length :=
    Walk.length_boxProd p
  have hdist : (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 :=
    dist_boxProd ⟨p.ofBoxProdLeft⟩ ⟨p.ofBoxProdRight⟩
  have h1 : G.dist x.1 y.1 ≤ p.ofBoxProdLeft.length := dist_le p.ofBoxProdLeft
  have h2 : H.dist x.2 y.2 ≤ p.ofBoxProdRight.length := dist_le p.ofBoxProdRight
  omega

/-- The right projection `p.ofBoxProdRight` of a geodesic walk `p` in `G □ H` is a geodesic
walk in `H`. -/
theorem Walk.IsGeodesic.ofBoxProdRight [DecidableEq α] [DecidableRel H.Adj]
    {x y : α × β} {p : (G □ H).Walk x y} (hp : p.IsGeodesic) :
    p.ofBoxProdRight.IsGeodesic := by
  classical
  rw [Walk.isGeodesic_iff] at hp ⊢
  have hlen : p.length = p.ofBoxProdLeft.length + p.ofBoxProdRight.length :=
    Walk.length_boxProd p
  have hdist : (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 :=
    dist_boxProd ⟨p.ofBoxProdLeft⟩ ⟨p.ofBoxProdRight⟩
  have h1 : G.dist x.1 y.1 ≤ p.ofBoxProdLeft.length := dist_le p.ofBoxProdLeft
  have h2 : H.dist x.2 y.2 ≤ p.ofBoxProdRight.length := dist_le p.ofBoxProdRight
  omega

/-- No element of `Sym2 (α × β)` is both a horizontal edge and a vertical edge of `G □ H`. -/
theorem not_isHorizontalEdge_and_isVerticalEdge {e : Sym2 (α × β)}
    (hH : IsHorizontalEdge G H e) (hV : IsVerticalEdge G H e) : False := by
  rw [isHorizontalEdge_def] at hH
  rw [isVerticalEdge_def] at hV
  obtain ⟨a₁, a₂, b, hadj, rfl⟩ := hH
  obtain ⟨a, b₁, b₂, _, heq⟩ := hV
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha1 : a₁ = a := congrArg Prod.fst h1
    have ha2 : a₂ = a := congrArg Prod.fst h2
    exact hadj.ne (ha1.trans ha2.symm)
  · have ha1 : a₁ = a := congrArg Prod.fst h1
    have ha2 : a₂ = a := congrArg Prod.fst h2
    exact hadj.ne (ha1.trans ha2.symm)

private lemma walk_edges_eqRec_left {a a' b : α} (h : a = a') (w : G.Walk a' b) :
    (h ▸ w).edges = w.edges := by
  subst h; rfl

/-- Every horizontal edge of a walk `p` in `G □ H` projects under `Sym2.map Prod.fst` into
the edge list of `p.ofBoxProdLeft`. -/
theorem map_fst_mem_ofBoxProdLeft_edges_of_isHorizontalEdge [DecidableEq β] [DecidableRel G.Adj]
    {x y : α × β} {p : (G □ H).Walk x y} {e : Sym2 (α × β)}
    (hep : e ∈ p.edges) (hH : IsHorizontalEdge G H e) :
    Sym2.map Prod.fst e ∈ p.ofBoxProdLeft.edges := by
  induction p with
  | nil => simp at hep
  | @cons x z y h w ih =>
    rw [Walk.edges_cons, List.mem_cons] at hep
    dsimp only [Walk.ofBoxProdLeft, Or.by_cases]
    split_ifs with hG
    · rw [Walk.edges_cons, List.mem_cons]
      rcases hep with rfl | hew
      · exact Or.inl rfl
      · exact Or.inr (ih hew)
    · have hV : H.Adj x.2 z.2 ∧ x.1 = z.1 := h.resolve_left hG
      change Sym2.map Prod.fst e ∈ (hV.2 ▸ w.ofBoxProdLeft).edges
      rw [walk_edges_eqRec_left hV.2]
      rcases hep with rfl | hew
      · have hz : z = (x.1, z.2) := Prod.ext hV.2.symm rfl
        exact False.elim (not_isHorizontalEdge_and_isVerticalEdge hH
          ((isVerticalEdge_def G H _).mpr ⟨x.1, x.2, z.2, hV.1, by rw [hz]⟩))
      · exact ih hew

/-- Every vertical edge of a walk `p` in `G □ H` projects under `Sym2.map Prod.snd` into
the edge list of `p.ofBoxProdRight`. -/
theorem map_snd_mem_ofBoxProdRight_edges_of_isVerticalEdge [DecidableEq α] [DecidableRel H.Adj]
    {x y : α × β} {p : (G □ H).Walk x y} {e : Sym2 (α × β)}
    (hep : e ∈ p.edges) (hV : IsVerticalEdge G H e) :
    Sym2.map Prod.snd e ∈ p.ofBoxProdRight.edges := by
  induction p with
  | nil => simp at hep
  | @cons x z y h w ih =>
    rw [Walk.edges_cons, List.mem_cons] at hep
    dsimp only [Walk.ofBoxProdRight, Or.by_cases]
    split_ifs with hH
    · rw [Walk.edges_cons, List.mem_cons]
      rcases hep with rfl | hew
      · exact Or.inl rfl
      · exact Or.inr (ih hew)
    · have hG : G.Adj x.1 z.1 ∧ x.2 = z.2 := h.resolve_right hH
      change Sym2.map Prod.snd e ∈ (hG.2 ▸ w.ofBoxProdRight).edges
      rw [walk_edges_eqRec_left hG.2]
      rcases hep with rfl | hew
      · have hz : z = (z.1, x.2) := Prod.ext rfl hG.2.symm
        exact False.elim (not_isHorizontalEdge_and_isVerticalEdge
          ((isHorizontalEdge_def G H _).mpr ⟨x.1, z.1, x.2, hG.1, by rw [hz]⟩) hV)
      · exact ih hew

private lemma not_nodup_ofBoxProdLeft_of_two_horiz [DecidableEq β] [DecidableRel G.Adj]
    {x y : α × β} (p : (G □ H).Walk x y) {e₁ e₂ : Sym2 (α × β)}
    (he₁ : e₁ ∈ p.edges) (he₂ : e₂ ∈ p.edges) (hne : e₁ ≠ e₂)
    (hH₁ : IsHorizontalEdge G H e₁) (hH₂ : IsHorizontalEdge G H e₂)
    (heq : Sym2.map Prod.fst e₁ = Sym2.map Prod.fst e₂) :
    ¬ p.ofBoxProdLeft.edges.Nodup := by
  induction p with
  | nil => simp at he₁
  | @cons x z y h w ih =>
    rw [Walk.edges_cons, List.mem_cons] at he₁ he₂
    dsimp only [Walk.ofBoxProdLeft, Or.by_cases]
    split_ifs with hG
    · rw [Walk.edges_cons, List.nodup_cons]
      rintro ⟨hnotmem, hnodup⟩
      rcases he₁ with rfl | he₁w <;> rcases he₂ with rfl | he₂w
      · exact hne rfl
      · have hmem := map_fst_mem_ofBoxProdLeft_edges_of_isHorizontalEdge he₂w hH₂
        rw [← heq] at hmem
        exact hnotmem hmem
      · have hmem := map_fst_mem_ofBoxProdLeft_edges_of_isHorizontalEdge he₁w hH₁
        rw [heq] at hmem
        exact hnotmem hmem
      · exact ih he₁w he₂w hnodup
    · have hV : H.Adj x.2 z.2 ∧ x.1 = z.1 := h.resolve_left hG
      change ¬ (hV.2 ▸ w.ofBoxProdLeft).edges.Nodup
      rw [walk_edges_eqRec_left hV.2]
      have hz : z = (x.1, z.2) := Prod.ext hV.2.symm rfl
      have hxz : IsVerticalEdge G H s(x, z) :=
        (isVerticalEdge_def G H _).mpr ⟨x.1, x.2, z.2, hV.1, by rw [hz]⟩
      rcases he₁ with rfl | he₁w
      · exact False.elim (not_isHorizontalEdge_and_isVerticalEdge hH₁ hxz)
      · rcases he₂ with rfl | he₂w
        · exact False.elim (not_isHorizontalEdge_and_isVerticalEdge hH₂ hxz)
        · exact ih he₁w he₂w

private lemma not_nodup_ofBoxProdRight_of_two_vert [DecidableEq α] [DecidableRel H.Adj]
    {x y : α × β} (p : (G □ H).Walk x y) {e₁ e₂ : Sym2 (α × β)}
    (he₁ : e₁ ∈ p.edges) (he₂ : e₂ ∈ p.edges) (hne : e₁ ≠ e₂)
    (hV₁ : IsVerticalEdge G H e₁) (hV₂ : IsVerticalEdge G H e₂)
    (heq : Sym2.map Prod.snd e₁ = Sym2.map Prod.snd e₂) :
    ¬ p.ofBoxProdRight.edges.Nodup := by
  induction p with
  | nil => simp at he₁
  | @cons x z y h w ih =>
    rw [Walk.edges_cons, List.mem_cons] at he₁ he₂
    dsimp only [Walk.ofBoxProdRight, Or.by_cases]
    split_ifs with hH
    · rw [Walk.edges_cons, List.nodup_cons]
      rintro ⟨hnotmem, hnodup⟩
      rcases he₁ with rfl | he₁w <;> rcases he₂ with rfl | he₂w
      · exact hne rfl
      · have hmem := map_snd_mem_ofBoxProdRight_edges_of_isVerticalEdge he₂w hV₂
        rw [← heq] at hmem
        exact hnotmem hmem
      · have hmem := map_snd_mem_ofBoxProdRight_edges_of_isVerticalEdge he₁w hV₁
        rw [heq] at hmem
        exact hnotmem hmem
      · exact ih he₁w he₂w hnodup
    · have hG : G.Adj x.1 z.1 ∧ x.2 = z.2 := h.resolve_right hH
      change ¬ (hG.2 ▸ w.ofBoxProdRight).edges.Nodup
      rw [walk_edges_eqRec_left hG.2]
      have hz : z = (z.1, x.2) := Prod.ext rfl hG.2.symm
      have hxz : IsHorizontalEdge G H s(x, z) :=
        (isHorizontalEdge_def G H _).mpr ⟨x.1, z.1, x.2, hG.1, by rw [hz]⟩
      rcases he₁ with rfl | he₁w
      · exact False.elim (not_isHorizontalEdge_and_isVerticalEdge hxz hV₁)
      · rcases he₂ with rfl | he₂w
        · exact False.elim (not_isHorizontalEdge_and_isVerticalEdge hxz hV₂)
        · exact ih he₁w he₂w

/-- On a geodesic walk `p` in `G □ H`, `Sym2.map Prod.fst` is injective on the horizontal edges
of `p`. -/
theorem injOn_map_fst_of_isGeodesic {x y : α × β} {p : (G □ H).Walk x y} (hp : p.IsGeodesic) :
    Set.InjOn (Sym2.map Prod.fst) {e | e ∈ p.edges ∧ IsHorizontalEdge G H e} := by
  classical
  rintro e₁ ⟨he₁p, hH₁⟩ e₂ ⟨he₂p, hH₂⟩ heq
  by_contra hne
  exact not_nodup_ofBoxProdLeft_of_two_horiz p he₁p he₂p hne hH₁ hH₂ heq
    (Walk.IsGeodesic.ofBoxProdLeft hp).isPath.isTrail.edges_nodup

/-- On a geodesic walk `p` in `G □ H`, `Sym2.map Prod.snd` is injective on the vertical edges
of `p`. -/
theorem injOn_map_snd_of_isGeodesic {x y : α × β} {p : (G □ H).Walk x y} (hp : p.IsGeodesic) :
    Set.InjOn (Sym2.map Prod.snd) {e | e ∈ p.edges ∧ IsVerticalEdge G H e} := by
  classical
  rintro e₁ ⟨he₁p, hV₁⟩ e₂ ⟨he₂p, hV₂⟩ heq
  by_contra hne
  exact not_nodup_ofBoxProdRight_of_two_vert p he₁p he₂p hne hV₁ hV₂ heq
    (Walk.IsGeodesic.ofBoxProdRight hp).isPath.isTrail.edges_nodup

end BoxProdProjections

/-! ### 2. Metric Parallel-Edge Exclusion and Torus Parallel Edges -/

section ParallelEdges

private lemma not_mem_edges_both_of_dist_eq_ordered {V : Type*} {G : SimpleGraph V}
    {x₁ x₂ y₁ y₂ u v : V} {p : G.Walk u v} (hp : p.IsGeodesic)
    {i j : ℕ} (hij : i < j) (hj : j < p.length)
    (he₁ : s(p.getVert i, p.getVert (i + 1)) = s(x₁, x₂))
    (he₂ : s(p.getVert j, p.getVert (j + 1)) = s(y₁, y₂))
    (hd1 : G.dist x₁ y₂ = G.dist x₂ y₁) (hd2 : G.dist x₁ y₂ = G.dist x₁ y₁ + 1)
    (hd3 : G.dist x₁ y₁ = G.dist x₂ y₂) : False := by
  have hij1 : i + 1 ≤ j := hij
  have hj1 : j + 1 ≤ p.length := hj
  have h_i_j := hp.dist_getVert (i := i) (j := j) (by omega) (by omega)
  have h_i_j1 := hp.dist_getVert (i := i) (j := j + 1) (by omega) hj1
  have h_i1_j := hp.dist_getVert (i := i + 1) (j := j) hij1 (by omega)
  have h_i1_j1 := hp.dist_getVert (i := i + 1) (j := j + 1) (by omega) hj1
  rcases Sym2.eq_iff.mp he₁ with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases Sym2.eq_iff.mp he₂ with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · rw [hx1, hy2] at h_i_j1
    rw [hx2, hy1] at h_i1_j
    omega
  · rw [hx1, hy1] at h_i_j
    rw [hx1, hy2] at h_i_j1
    omega
  · rw [hx2, hy1] at h_i1_j
    rw [hx1, hy2] at h_i_j1
    omega
  · rw [hx2, hy1] at h_i1_j
    rw [hx1, hy2] at h_i_j1
    omega

/-- **Metric parallel-edge exclusion**: in any simple graph `G`, if two distinct edges
`s(x₁, x₂) ≠ s(y₁, y₂)` satisfy the parallel-edge distance identity
`G.dist x₁ y₂ = G.dist x₂ y₁ = G.dist x₁ y₁ + 1` and `G.dist x₁ y₁ = G.dist x₂ y₂`, then no
geodesic walk of `G` can contain both `s(x₁, x₂)` and `s(y₁, y₂)`. -/
theorem not_mem_edges_both_of_dist_eq {V : Type*} {G : SimpleGraph V}
    {x₁ x₂ y₁ y₂ : V} (hne : s(x₁, x₂) ≠ s(y₁, y₂))
    (hd1 : G.dist x₁ y₂ = G.dist x₂ y₁) (hd2 : G.dist x₁ y₂ = G.dist x₁ y₁ + 1)
    (hd3 : G.dist x₁ y₁ = G.dist x₂ y₂)
    {u v : V} {p : G.Walk u v} (hp : p.IsGeodesic) :
    ¬ (s(x₁, x₂) ∈ p.edges ∧ s(y₁, y₂) ∈ p.edges) := by
  rintro ⟨hmx, hmy⟩
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hmx
  obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hmy
  have hi_p : i < p.length := by simpa [Walk.length_edges] using hi_len
  have hj_p : j < p.length := by simpa [Walk.length_edges] using hj_len
  rw [p.getElem_edges hi_len] at hi_eq
  rw [p.getElem_edges hj_len] at hj_eq
  have hij_ne : i ≠ j := by
    intro h
    subst h
    exact hne (hi_eq.symm.trans hj_eq)
  rcases Nat.lt_or_gt_of_ne hij_ne with hij | hji
  · exact not_mem_edges_both_of_dist_eq_ordered hp hij hj_p hi_eq hj_eq hd1 hd2 hd3
  · have hd1' : G.dist y₁ x₂ = G.dist y₂ x₁ := by
      rw [SimpleGraph.dist_comm (u := y₁) (v := x₂), SimpleGraph.dist_comm (u := y₂) (v := x₁),
        hd1]
    have hd2' : G.dist y₁ x₂ = G.dist y₁ x₁ + 1 := by
      rw [SimpleGraph.dist_comm (u := y₁) (v := x₂), SimpleGraph.dist_comm (u := y₁) (v := x₁),
        ← hd1, hd2]
    have hd3' : G.dist y₁ x₁ = G.dist y₂ x₂ := by
      rw [SimpleGraph.dist_comm (u := y₁) (v := x₁), SimpleGraph.dist_comm (u := y₂) (v := x₂),
        hd3]
    exact not_mem_edges_both_of_dist_eq_ordered hp hji hi_p hj_eq hi_eq hd1' hd2' hd3'

private def torusToBoxProdIso (n m : ℕ) : torusGraph n m ≃g (cycleGraph n □ cycleGraph m) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by simp [torusGraph_adj]

private lemma torusToBoxProdIso_toHom_apply (n m : ℕ) (x : Fin n × Fin m) :
    (torusToBoxProdIso n m).toHom x = x := rfl

private lemma torusToBoxProdIso_apply (n m : ℕ) (x : Fin n × Fin m) :
    (torusToBoxProdIso n m) x = x := rfl

private lemma walk_edges_map_torus {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v : V} (p : G.Walk u v) :
    (p.map f).edges = p.edges.map (Sym2.map f) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.edges_cons, ih]

private lemma walk_edges_copy_torus {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (w : G.Walk u v) (hu : u = u') (hv : v = v') : (w.copy hu hv).edges = w.edges := by
  subst hu hv; rfl

private def boxProdOfTorusWalk {n m : ℕ} {u v : Fin n × Fin m}
    (p : (torusGraph n m).Walk u v) : (cycleGraph n □ cycleGraph m).Walk u v :=
  (p.map (torusToBoxProdIso n m).toHom).copy
    (torusToBoxProdIso_toHom_apply n m u) (torusToBoxProdIso_toHom_apply n m v)

private lemma isGeodesic_boxProdOfTorusWalk {n m : ℕ} {u v : Fin n × Fin m}
    {p : (torusGraph n m).Walk u v} (hp : p.IsGeodesic) :
    (boxProdOfTorusWalk p).IsGeodesic := by
  have hmap : (p.map (torusToBoxProdIso n m).toHom).IsGeodesic :=
    hp.map_iso (torusToBoxProdIso n m)
  rw [Walk.isGeodesic_iff] at hmap ⊢
  rw [boxProdOfTorusWalk, Walk.length_copy, Walk.length_map]
  rwa [Walk.length_map, torusToBoxProdIso_toHom_apply, torusToBoxProdIso_toHom_apply] at hmap

private lemma edges_boxProdOfTorusWalk {n m : ℕ} {u v : Fin n × Fin m}
    (p : (torusGraph n m).Walk u v) :
    (boxProdOfTorusWalk p).edges = p.edges := by
  rw [boxProdOfTorusWalk, walk_edges_copy_torus, walk_edges_map_torus]
  have hfun : (⇑(torusToBoxProdIso n m).toHom) = id := rfl
  rw [hfun]
  simp

private lemma dist_torusGraph {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (x y : Fin n × Fin m) :
    (torusGraph n m).dist x y = (cycleGraph n).dist x.1 y.1 + (cycleGraph m).dist x.2 y.2 := by
  rw [← (torusToBoxProdIso n m).dist_eq x y, torusToBoxProdIso_apply, torusToBoxProdIso_apply,
    dist_boxProd_of_connected (connected_cycleGraph hn) (connected_cycleGraph hm)]

/-- Two aligned horizontal edges `s((a₁, c₁), (a₂, c₁))` and `s((a₁, c₂), (a₂, c₂))` in
`torusGraph n m` are parallel whenever `(cycleGraph n).Adj a₁ a₂`. -/
theorem isParallelTorusEdges_horiz {n m : ℕ} {a₁ a₂ : Fin n} (c₁ c₂ : Fin m)
    (hadj : (cycleGraph n).Adj a₁ a₂) :
    IsParallelTorusEdges s((a₁, c₁), (a₂, c₁)) s((a₁, c₂), (a₂, c₂)) := by
  rw [isParallelTorusEdges_def]
  refine ⟨(mem_edgeSet _).mpr (torusGraph_adj.mpr (Or.inl ⟨hadj, rfl⟩)),
    (mem_edgeSet _).mpr (torusGraph_adj.mpr (Or.inl ⟨hadj, rfl⟩)), Or.inl ⟨rfl, ?_⟩⟩
  simp [Sym2.mk_isDiag_iff, hadj.ne]

/-- Two aligned vertical edges `s((c₁, b₁), (c₁, b₂))` and `s((c₂, b₁), (c₂, b₂))` in
`torusGraph n m` are parallel whenever `(cycleGraph m).Adj b₁ b₂`. -/
theorem isParallelTorusEdges_vert {n m : ℕ} (c₁ c₂ : Fin n) {b₁ b₂ : Fin m}
    (hadj : (cycleGraph m).Adj b₁ b₂) :
    IsParallelTorusEdges s((c₁, b₁), (c₁, b₂)) s((c₂, b₁), (c₂, b₂)) := by
  rw [isParallelTorusEdges_def]
  refine ⟨(mem_edgeSet _).mpr (torusGraph_adj.mpr (Or.inr ⟨hadj, rfl⟩)),
    (mem_edgeSet _).mpr (torusGraph_adj.mpr (Or.inr ⟨hadj, rfl⟩)), Or.inr ⟨rfl, ?_⟩⟩
  simp [Sym2.mk_isDiag_iff, hadj.ne]

/-- Aligned horizontal parallel edges `x₁ x₂` and `y₁ y₂` in `torusGraph n m` (`1 ≤ n, m`)
satisfy `d(x₁, y₂) = d(x₂, y₁) = d(x₁, y₁) + 1 = d(x₂, y₂) + 1`. -/
theorem dist_parallelTorusEdges_horiz {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {a₁ a₂ : Fin n} (c₁ c₂ : Fin m) (hadj : (cycleGraph n).Adj a₁ a₂) :
    let x₁ : Fin n × Fin m := (a₁, c₁)
    let x₂ : Fin n × Fin m := (a₂, c₁)
    let y₁ : Fin n × Fin m := (a₁, c₂)
    let y₂ : Fin n × Fin m := (a₂, c₂)
    (torusGraph n m).dist x₁ y₂ = (torusGraph n m).dist x₂ y₁ ∧
      (torusGraph n m).dist x₁ y₂ = (torusGraph n m).dist x₁ y₁ + 1 ∧
      (torusGraph n m).dist x₁ y₁ = (torusGraph n m).dist x₂ y₂ := by
  have hd12 : (cycleGraph n).dist a₁ a₂ = 1 := dist_eq_one_iff_adj.mpr hadj
  have hd21 : (cycleGraph n).dist a₂ a₁ = 1 := dist_eq_one_iff_adj.mpr hadj.symm
  dsimp only
  rw [dist_torusGraph hn hm, dist_torusGraph hn hm, dist_torusGraph hn hm, dist_torusGraph hn hm]
  dsimp only
  rw [dist_self, dist_self, hd12, hd21]
  omega

/-- Aligned vertical parallel edges `x₁ x₂` and `y₁ y₂` in `torusGraph n m` (`1 ≤ n, m`)
satisfy `d(x₁, y₂) = d(x₂, y₁) = d(x₁, y₁) + 1 = d(x₂, y₂) + 1`. -/
theorem dist_parallelTorusEdges_vert {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (c₁ c₂ : Fin n) {b₁ b₂ : Fin m} (hadj : (cycleGraph m).Adj b₁ b₂) :
    let x₁ : Fin n × Fin m := (c₁, b₁)
    let x₂ : Fin n × Fin m := (c₁, b₂)
    let y₁ : Fin n × Fin m := (c₂, b₁)
    let y₂ : Fin n × Fin m := (c₂, b₂)
    (torusGraph n m).dist x₁ y₂ = (torusGraph n m).dist x₂ y₁ ∧
      (torusGraph n m).dist x₁ y₂ = (torusGraph n m).dist x₁ y₁ + 1 ∧
      (torusGraph n m).dist x₁ y₁ = (torusGraph n m).dist x₂ y₂ := by
  have hd12 : (cycleGraph m).dist b₁ b₂ = 1 := dist_eq_one_iff_adj.mpr hadj
  have hd21 : (cycleGraph m).dist b₂ b₁ = 1 := dist_eq_one_iff_adj.mpr hadj.symm
  dsimp only
  rw [dist_torusGraph hn hm, dist_torusGraph hn hm, dist_torusGraph hn hm, dist_torusGraph hn hm]
  dsimp only
  rw [dist_self, dist_self, hd12, hd21]
  omega

private lemma isHorizontalEdge_of_not_isDiag_fst {n m : ℕ} {e : Sym2 (Fin n × Fin m)}
    (he : e ∈ (torusGraph n m).edgeSet) (hnd : ¬ (Sym2.map Prod.fst e).IsDiag) :
    IsHorizontalEdge (cycleGraph n) (cycleGraph m) e := by
  rw [torusGraph_def] at he
  rcases isHorizontalEdge_or_isVerticalEdge he with hH | hV
  · exact hH
  · rw [isVerticalEdge_def] at hV
    obtain ⟨a, b₁, b₂, _, rfl⟩ := hV
    exact False.elim (hnd (by simp))

private lemma isVerticalEdge_of_not_isDiag_snd {n m : ℕ} {e : Sym2 (Fin n × Fin m)}
    (he : e ∈ (torusGraph n m).edgeSet) (hnd : ¬ (Sym2.map Prod.snd e).IsDiag) :
    IsVerticalEdge (cycleGraph n) (cycleGraph m) e := by
  rw [torusGraph_def] at he
  rcases isHorizontalEdge_or_isVerticalEdge he with hH | hV
  · rw [isHorizontalEdge_def] at hH
    obtain ⟨a₁, a₂, b, _, rfl⟩ := hH
    exact False.elim (hnd (by simp))
  · exact hV

/-- Distinct parallel edges of `torusGraph n m` cannot both lie on a common geodesic walk. -/
theorem not_mem_edges_both_of_isParallelTorusEdges {n m : ℕ}
    {e₁ e₂ : Sym2 (Fin n × Fin m)} (hne : e₁ ≠ e₂) (hpar : IsParallelTorusEdges e₁ e₂)
    {u v : Fin n × Fin m} {p : (torusGraph n m).Walk u v} (hp : p.IsGeodesic) :
    ¬ (e₁ ∈ p.edges ∧ e₂ ∈ p.edges) := by
  classical
  rw [isParallelTorusEdges_def] at hpar
  obtain ⟨he₁, he₂, hcases⟩ := hpar
  rintro ⟨hm₁, hm₂⟩
  have hp' : (boxProdOfTorusWalk p).IsGeodesic := isGeodesic_boxProdOfTorusWalk hp
  rw [← edges_boxProdOfTorusWalk p] at hm₁ hm₂
  rcases hcases with ⟨hfst, hnd⟩ | ⟨hsnd, hnd⟩
  · have hH₁ := isHorizontalEdge_of_not_isDiag_fst he₁ hnd
    have hH₂ := isHorizontalEdge_of_not_isDiag_fst he₂ (hfst ▸ hnd)
    exact hne (injOn_map_fst_of_isGeodesic hp' ⟨hm₁, hH₁⟩ ⟨hm₂, hH₂⟩ hfst)
  · have hV₁ := isVerticalEdge_of_not_isDiag_snd he₁ hnd
    have hV₂ := isVerticalEdge_of_not_isDiag_snd he₂ (hsnd ▸ hnd)
    exact hne (injOn_map_snd_of_isGeodesic hp' ⟨hm₁, hV₁⟩ ⟨hm₂, hV₂⟩ hsnd)

end ParallelEdges

/-! ### 3. Edge $(2^t + 1)$-General Position Number of `C_{2^r} □ C_{2^r}` (`thm:torus-gp_e`) -/

section TorusGeneralPosition

private def liftHorizEdge {n m : ℕ} (e : Sym2 (Fin n)) (y : Fin m) : Sym2 (Fin n × Fin m) :=
  e.map (fun a ↦ (a, y))

private def liftVertEdge {n m : ℕ} (x : Fin n) (e : Sym2 (Fin m)) : Sym2 (Fin n × Fin m) :=
  e.map (fun b ↦ (x, b))

private lemma map_fst_liftHorizEdge {n m : ℕ} (e : Sym2 (Fin n)) (y : Fin m) :
    Sym2.map Prod.fst (liftHorizEdge e y) = e := by
  induction e using Sym2.ind with | _ a₁ a₂ => rfl

private lemma map_snd_liftHorizEdge {n m : ℕ} (e : Sym2 (Fin n)) (y : Fin m) :
    Sym2.map Prod.snd (liftHorizEdge e y) = s(y, y) := by
  induction e using Sym2.ind with | _ a₁ a₂ => rfl

private lemma map_fst_liftVertEdge {n m : ℕ} (x : Fin n) (e : Sym2 (Fin m)) :
    Sym2.map Prod.fst (liftVertEdge x e) = s(x, x) := by
  induction e using Sym2.ind with | _ b₁ b₂ => rfl

private lemma map_snd_liftVertEdge {n m : ℕ} (x : Fin n) (e : Sym2 (Fin m)) :
    Sym2.map Prod.snd (liftVertEdge x e) = e := by
  induction e using Sym2.ind with | _ b₁ b₂ => rfl

private lemma liftHorizEdge_injective {n m : ℕ} :
    Function.Injective (fun p : Sym2 (Fin n) × Fin m ↦ liftHorizEdge p.1 p.2) := by
  rintro ⟨e₁, y₁⟩ ⟨e₂, y₂⟩ heq
  have he : e₁ = e₂ := by
    have h1 := congrArg (Sym2.map Prod.fst) heq
    rwa [map_fst_liftHorizEdge, map_fst_liftHorizEdge] at h1
  have hy : y₁ = y₂ := by
    have h2 := congrArg (Sym2.map Prod.snd) heq
    rw [map_snd_liftHorizEdge, map_snd_liftHorizEdge] at h2
    exact (Sym2.eq_iff.mp h2).elim (fun h ↦ h.1) (fun h ↦ h.1)
  exact Prod.ext he hy

private lemma liftVertEdge_injective {n m : ℕ} :
    Function.Injective (fun p : Fin n × Sym2 (Fin m) ↦ liftVertEdge p.1 p.2) := by
  rintro ⟨x₁, e₁⟩ ⟨x₂, e₂⟩ heq
  have hx : x₁ = x₂ := by
    have h1 := congrArg (Sym2.map Prod.fst) heq
    rw [map_fst_liftVertEdge, map_fst_liftVertEdge] at h1
    exact (Sym2.eq_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ h.1)
  have he : e₁ = e₂ := by
    have h2 := congrArg (Sym2.map Prod.snd) heq
    rwa [map_snd_liftVertEdge, map_snd_liftVertEdge] at h2
  exact Prod.ext hx he

private lemma liftHorizEdge_isHorizontalEdge {n m : ℕ} {e : Sym2 (Fin n)} (y : Fin m)
    (he : e ∈ (cycleGraph n).edgeSet) :
    IsHorizontalEdge (cycleGraph n) (cycleGraph m) (liftHorizEdge e y) := by
  induction e using Sym2.ind with | _ a₁ a₂ =>
  exact (isHorizontalEdge_def _ _ _).mpr ⟨a₁, a₂, y, (mem_edgeSet _).mp he, rfl⟩

private lemma liftVertEdge_isVerticalEdge {n m : ℕ} (x : Fin n) {e : Sym2 (Fin m)}
    (he : e ∈ (cycleGraph m).edgeSet) :
    IsVerticalEdge (cycleGraph n) (cycleGraph m) (liftVertEdge x e) := by
  induction e using Sym2.ind with | _ b₁ b₂ =>
  exact (isVerticalEdge_def _ _ _).mpr ⟨x, b₁, b₂, (mem_edgeSet _).mp he, rfl⟩

private lemma liftHorizEdge_mem_torus {n m : ℕ} {e : Sym2 (Fin n)} (y : Fin m)
    (he : e ∈ (cycleGraph n).edgeSet) :
    liftHorizEdge e y ∈ (torusGraph n m).edgeSet := by
  induction e using Sym2.ind with | _ a₁ a₂ =>
  exact (mem_edgeSet _).mpr (torusGraph_adj.mpr (Or.inl ⟨(mem_edgeSet _).mp he, rfl⟩))

private lemma liftVertEdge_mem_torus {n m : ℕ} (x : Fin n) {e : Sym2 (Fin m)}
    (he : e ∈ (cycleGraph m).edgeSet) :
    liftVertEdge x e ∈ (torusGraph n m).edgeSet := by
  induction e using Sym2.ind with | _ b₁ b₂ =>
  exact (mem_edgeSet _).mpr (torusGraph_adj.mpr (Or.inr ⟨(mem_edgeSet _).mp he, rfl⟩))

private lemma card_le_of_torus_horiz_subset {n m k q h : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hkq : k * q = n) (hdiam : n / 2 ≤ h * q)
    {u v : Fin n × Fin m} {p : (torusGraph n m).Walk u v} (hp : p.IsGeodesic)
    {T : Finset (Sym2 (Fin n × Fin m))}
    (hT_sub : ∀ e ∈ T, ∃ e₀ ∈ equidistantCycleEdgeSet hq hkq, ∃ y : Fin m, e = liftHorizEdge e₀ y)
    (hTp : ∀ e ∈ T, e ∈ p.edges) :
    T.card ≤ h := by
  classical
  let p' := boxProdOfTorusWalk p
  have hp' : p'.IsGeodesic := isGeodesic_boxProdOfTorusWalk hp
  have hp'L : p'.ofBoxProdLeft.IsGeodesic := Walk.IsGeodesic.ofBoxProdLeft hp'
  have hT_edges' : ∀ e ∈ T, e ∈ p'.edges := fun e he ↦
    (edges_boxProdOfTorusWalk p).symm ▸ hTp e he
  have hT_horiz : ∀ e ∈ T, IsHorizontalEdge (cycleGraph n) (cycleGraph m) e := by
    intro e he
    obtain ⟨e₀, he₀, y, rfl⟩ := hT_sub e he
    exact liftHorizEdge_isHorizontalEdge y (equidistantCycleEdgeSet_subset_edgeSet hq hkq he₀)
  have hinj : Set.InjOn (Sym2.map Prod.fst) (T : Set (Sym2 (Fin n × Fin m))) := by
    intro e₁ he₁ e₂ he₂ heq
    exact injOn_map_fst_of_isGeodesic hp'
      ⟨hT_edges' e₁ he₁, hT_horiz e₁ he₁⟩ ⟨hT_edges' e₂ he₂, hT_horiz e₂ he₂⟩ heq
  let T' : Finset (Sym2 (Fin n)) := T.image (Sym2.map Prod.fst)
  have hT'sub : T' ⊆ equidistantCycleEdgeSet hq hkq := by
    intro e₀ he₀
    obtain ⟨e, heT, rfl⟩ := Finset.mem_image.mp he₀
    obtain ⟨e₁, he₁, y, rfl⟩ := hT_sub e heT
    rwa [map_fst_liftHorizEdge]
  have hT'edges : ∀ e₀ ∈ T', e₀ ∈ p'.ofBoxProdLeft.edges := by
    intro e₀ he₀
    obtain ⟨e, heT, rfl⟩ := Finset.mem_image.mp he₀
    exact map_fst_mem_ofBoxProdLeft_edges_of_isHorizontalEdge
      (hT_edges' e heT) (hT_horiz e heT)
  have hconn : (cycleGraph n).Connected := connected_cycleGraph hn
  have : Nonempty (Fin n) := hconn.nonempty
  have hed : (cycleGraph n).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hlen : p'.ofBoxProdLeft.length ≤ h * q := by
    calc
      p'.ofBoxProdLeft.length = (cycleGraph n).dist u.1 v.1 := hp'L
      _ ≤ (cycleGraph n).diam := dist_le_diam hed
      _ = n / 2 := diam_cycleGraph hn
      _ ≤ h * q := hdiam
  calc
    T.card = T'.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ h := card_le_of_isGeodesic_equidistantCycleEdgeSet hq hkq hp'L hlen hT'sub hT'edges

private lemma card_le_of_torus_vert_subset {n m k q h : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (hkq : k * q = m) (hdiam : m / 2 ≤ h * q)
    {u v : Fin n × Fin m} {p : (torusGraph n m).Walk u v} (hp : p.IsGeodesic)
    {T : Finset (Sym2 (Fin n × Fin m))}
    (hT_sub : ∀ e ∈ T, ∃ x : Fin n, ∃ e₀ ∈ equidistantCycleEdgeSet hq hkq, e = liftVertEdge x e₀)
    (hTp : ∀ e ∈ T, e ∈ p.edges) :
    T.card ≤ h := by
  classical
  let p' := boxProdOfTorusWalk p
  have hp' : p'.IsGeodesic := isGeodesic_boxProdOfTorusWalk hp
  have hp'R : p'.ofBoxProdRight.IsGeodesic := Walk.IsGeodesic.ofBoxProdRight hp'
  have hT_edges' : ∀ e ∈ T, e ∈ p'.edges := fun e he ↦
    (edges_boxProdOfTorusWalk p).symm ▸ hTp e he
  have hT_vert : ∀ e ∈ T, IsVerticalEdge (cycleGraph n) (cycleGraph m) e := by
    intro e he
    obtain ⟨x, e₀, he₀, rfl⟩ := hT_sub e he
    exact liftVertEdge_isVerticalEdge x (equidistantCycleEdgeSet_subset_edgeSet hq hkq he₀)
  have hinj : Set.InjOn (Sym2.map Prod.snd) (T : Set (Sym2 (Fin n × Fin m))) := by
    intro e₁ he₁ e₂ he₂ heq
    exact injOn_map_snd_of_isGeodesic hp'
      ⟨hT_edges' e₁ he₁, hT_vert e₁ he₁⟩ ⟨hT_edges' e₂ he₂, hT_vert e₂ he₂⟩ heq
  let T' : Finset (Sym2 (Fin m)) := T.image (Sym2.map Prod.snd)
  have hT'sub : T' ⊆ equidistantCycleEdgeSet hq hkq := by
    intro e₀ he₀
    obtain ⟨e, heT, rfl⟩ := Finset.mem_image.mp he₀
    obtain ⟨x, e₁, he₁, rfl⟩ := hT_sub e heT
    rwa [map_snd_liftVertEdge]
  have hT'edges : ∀ e₀ ∈ T', e₀ ∈ p'.ofBoxProdRight.edges := by
    intro e₀ he₀
    obtain ⟨e, heT, rfl⟩ := Finset.mem_image.mp he₀
    exact map_snd_mem_ofBoxProdRight_edges_of_isVerticalEdge
      (hT_edges' e heT) (hT_vert e heT)
  have hconn : (cycleGraph m).Connected := connected_cycleGraph hm
  have : Nonempty (Fin m) := hconn.nonempty
  have hed : (cycleGraph m).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hlen : p'.ofBoxProdRight.length ≤ h * q := by
    calc
      p'.ofBoxProdRight.length = (cycleGraph m).dist u.2 v.2 := hp'R
      _ ≤ (cycleGraph m).diam := dist_le_diam hed
      _ = m / 2 := diam_cycleGraph hm
      _ ≤ h * q := hdiam
  calc
    T.card = T'.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ h := card_le_of_isGeodesic_equidistantCycleEdgeSet hq hkq hp'R hlen hT'sub hT'edges

/-- **Theorem (`thm:torus-gp_e`)**: For all `r ≥ 3` and `t : ℕ` with `2 ^ t ≤ 2 ^ (r - 1) - 2`
(including `t = 0`), `(2 ^ t + 1)\text{-}\mathrm{gp}_e(C_{2^r} \square C_{2^r}) =
2 ^ (r + t + 1)`. -/
theorem edgeKGeneralPositionNum_torusGraph_pow_two {r t : ℕ} (hr : 3 ≤ r)
    (ht : 2 ^ t ≤ 2 ^ (r - 1) - 2) :
    edgeKGeneralPositionNum (torusGraph (2 ^ r) (2 ^ r)) (2 ^ t + 1) = 2 ^ (r + t + 1) := by
  classical
  have hpow4 : 4 ≤ 2 ^ (r - 1) := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht_lt : 2 ^ t < 2 ^ (r - 1) := by omega
  have ht_exp : t < r - 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht_lt
  have htr : t + 2 ≤ r := by omega
  have hr2 : 2 ≤ 2 ^ (r - 1) := by omega
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hn1 : 1 ≤ 2 ^ r := by omega
  have hup : edgeKGeneralPositionNum (torusGraph (2 ^ r) (2 ^ r)) (2 ^ t + 1) ≤
      2 ^ (r + t + 1) := by
    calc
      edgeKGeneralPositionNum (torusGraph (2 ^ r) (2 ^ r)) (2 ^ t + 1)
          ≤ ((2 ^ t + 1) - 1) * edgeGeodesicCoverNum (torusGraph (2 ^ r) (2 ^ r)) :=
        edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum _ _
      _ = 2 ^ t * (4 * 2 ^ (r - 1)) := by
        have hcov := edgeGeodesicCoverNum_torusGraph_even hr2
        rw [← h2r] at hcov
        rw [hcov]
        simp
      _ = 2 ^ (r + t + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]
        congr 1
        omega
  have hlb : 2 ^ (r + t + 1) ≤
      edgeKGeneralPositionNum (torusGraph (2 ^ r) (2 ^ r)) (2 ^ t + 1) := by
    by_cases ht0 : t = 0
    · subst ht0
      have hq : 2 ≤ 2 ^ (r - 1) := hr2
      have hmq : 2 * 2 ^ (r - 1) = 2 ^ r := h2r.symm
      let S₀ := equidistantCycleEdgeSet hq hmq
      let S : Finset (Sym2 (Fin (2 ^ r) × Fin (2 ^ r))) :=
        (S₀ ×ˢ Finset.univ).image (fun p ↦ liftHorizEdge p.1 p.2)
      have hS_card : S.card = 2 ^ (r + 0 + 1) := by
        rw [Finset.card_image_of_injective _ liftHorizEdge_injective, Finset.card_product,
          Finset.card_univ, Fintype.card_fin, card_equidistantCycleEdgeSet hq hmq,
          show r + 0 + 1 = r + 1 by omega, pow_succ', h2r]
      have hS_gp : IsEdgeKGeneralPositionSet (torusGraph (2 ^ r) (2 ^ r)) (2 ^ 0 + 1)
          (S : Set (Sym2 (Fin (2 ^ r) × Fin (2 ^ r)))) := by
        rw [isEdgeKGeneralPositionSet_iff]
        refine ⟨?_, fun u v p hp T hT hTp ↦ ?_⟩
        · intro e he
          obtain ⟨⟨e₀, y⟩, hmem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
          have he₀ : e₀ ∈ S₀ := (Finset.mem_product.mp hmem).1
          exact liftHorizEdge_mem_torus y (equidistantCycleEdgeSet_subset_edgeSet hq hmq he₀)
        · have hT_sub : ∀ e ∈ T, ∃ e₀ ∈ S₀, ∃ y : Fin (2 ^ r), e = liftHorizEdge e₀ y := by
            intro e heT
            obtain ⟨⟨e₀, y⟩, hmem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT heT))
            exact ⟨e₀, (Finset.mem_product.mp hmem).1, y, rfl⟩
          have hdiam : (2 ^ r) / 2 ≤ 1 * 2 ^ (r - 1) := by
            rw [h2r]
            omega
          have hle := card_le_of_torus_horiz_subset hn1 hq hmq hdiam hp hT_sub hTp
          omega
      simpa [hS_card] using hS_gp.card_le_edgeKGeneralPositionNum
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have hq : 2 ≤ 2 ^ (r - t) := by
        calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (r - t) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmq : 2 ^ t * 2 ^ (r - t) = 2 ^ r := by
        rw [← pow_add]
        congr 1
        omega
      let S₀ := equidistantCycleEdgeSet hq hmq
      let Sh : Finset (Sym2 (Fin (2 ^ r) × Fin (2 ^ r))) :=
        (S₀ ×ˢ Finset.univ).image (fun p ↦ liftHorizEdge p.1 p.2)
      let Sv : Finset (Sym2 (Fin (2 ^ r) × Fin (2 ^ r))) :=
        (Finset.univ ×ˢ S₀).image (fun p ↦ liftVertEdge p.1 p.2)
      have hdisj : Disjoint Sh Sv := by
        rw [Finset.disjoint_left]
        intro e heh hev
        obtain ⟨⟨e₁, y⟩, hm1, rfl⟩ := Finset.mem_image.mp heh
        obtain ⟨⟨x, e₂⟩, hm2, heq⟩ := Finset.mem_image.mp hev
        have hH := liftHorizEdge_isHorizontalEdge y
          (equidistantCycleEdgeSet_subset_edgeSet hq hmq (Finset.mem_product.mp hm1).1)
        have hV := liftVertEdge_isVerticalEdge x
          (equidistantCycleEdgeSet_subset_edgeSet hq hmq (Finset.mem_product.mp hm2).2)
        exact not_isHorizontalEdge_and_isVerticalEdge hH (heq ▸ hV)
      let S := Sh ∪ Sv
      have hS_card : S.card = 2 ^ (r + t + 1) := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ liftHorizEdge_injective,
          Finset.card_image_of_injective _ liftVertEdge_injective,
          Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          card_equidistantCycleEdgeSet hq hmq, ← pow_add, mul_comm (2 ^ r) (2 ^ t),
          ← pow_add, show t + r = r + t by omega, ← two_mul, ← pow_succ']
      have hS_gp : IsEdgeKGeneralPositionSet (torusGraph (2 ^ r) (2 ^ r)) (2 ^ t + 1)
          (S : Set (Sym2 (Fin (2 ^ r) × Fin (2 ^ r)))) := by
        rw [isEdgeKGeneralPositionSet_iff]
        refine ⟨?_, fun u v p hp T hT hTp ↦ ?_⟩
        · intro e he
          rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with heh | hev
          · obtain ⟨⟨e₀, y⟩, hmem, rfl⟩ := Finset.mem_image.mp heh
            exact liftHorizEdge_mem_torus y
              (equidistantCycleEdgeSet_subset_edgeSet hq hmq (Finset.mem_product.mp hmem).1)
          · obtain ⟨⟨x, e₀⟩, hmem, rfl⟩ := Finset.mem_image.mp hev
            exact liftVertEdge_mem_torus x
              (equidistantCycleEdgeSet_subset_edgeSet hq hmq (Finset.mem_product.mp hmem).2)
        · let Th := T ∩ Sh
          let Tv := T ∩ Sv
          have hT_split : T ⊆ Th ∪ Tv := by
            intro e heT
            rcases Finset.mem_union.mp (Finset.mem_coe.mp (hT heT)) with heh | hev
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨heT, heh⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨heT, hev⟩)
          have hTh_sub : ∀ e ∈ Th, ∃ e₀ ∈ S₀, ∃ y : Fin (2 ^ r), e = liftHorizEdge e₀ y := by
            intro e he
            obtain ⟨⟨e₀, y⟩, hmem, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he).2
            exact ⟨e₀, (Finset.mem_product.mp hmem).1, y, rfl⟩
          have hTv_sub : ∀ e ∈ Tv, ∃ x : Fin (2 ^ r), ∃ e₀ ∈ S₀, e = liftVertEdge x e₀ := by
            intro e he
            obtain ⟨⟨x, e₀⟩, hmem, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he).2
            exact ⟨x, e₀, (Finset.mem_product.mp hmem).2, rfl⟩
          have hdiam : (2 ^ r) / 2 ≤ 2 ^ (t - 1) * 2 ^ (r - t) := by
            have hpow : 2 ^ (t - 1) * 2 ^ (r - t) = 2 ^ (r - 1) := by
              rw [← pow_add]
              congr 1
              omega
            rw [h2r, hpow]
            omega
          have hTh_le := card_le_of_torus_horiz_subset hn1 hq hmq hdiam hp hTh_sub
            fun e he ↦ hTp e (Finset.mem_inter.mp he).1
          have hTv_le := card_le_of_torus_vert_subset hn1 hq hmq hdiam hp hTv_sub
            fun e he ↦ hTp e (Finset.mem_inter.mp he).1
          have htwo : 2 ^ (t - 1) + 2 ^ (t - 1) = 2 ^ t := by
            rw [← two_mul, ← pow_succ']
            congr 1
            omega
          calc
            T.card ≤ (Th ∪ Tv).card := Finset.card_le_card hT_split
            _ ≤ Th.card + Tv.card := Finset.card_union_le _ _
            _ ≤ 2 ^ (t - 1) + 2 ^ (t - 1) := add_le_add hTh_le hTv_le
            _ = (2 ^ t + 1) - 1 := by rw [htwo]; omega
      simpa [hS_card] using hS_gp.card_le_edgeKGeneralPositionNum
  exact le_antisymm hup hlb

end TorusGeneralPosition

end Papers.arxiv_2207_07357
