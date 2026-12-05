module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, "On the Wiener Index of
   Orientations of Graphs", arXiv:2209.08946, https://arxiv.org/abs/2209.08946v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08946.ErrataWitnesses

/-!
# Optimality of $D_k$ (Theorem 2) and Disproof of Conjecture 1

This module formalizes Claims 1–5, Theorem 2, and
the unconditional refutation of the Knor–Škrekovski–Tepeh Core-Vertex Conjecture in Section 2 of
Peter Dankelmann, *On the Wiener Index of Orientations of Graphs* (`arXiv:2209.08946v1`,
`main.tex` lines 390–505):

1. **Cut-set disconnection, two-cut partial-orientation inequality, and tree-sink tail reversal**:
   cut-set non-reachability across bridge edges of `treeTk k`, a two-cut extension of Lemma 1(d),
   and Dankelmann's degree-2 sink tail-reversal construction (`main.tex` lines 443–449).
2. **Claims 1, 2, and 3 (`main.tex` lines 422–465)**:
   - `claim1_adj_w0_w3` and `claim1_path_w0_w3` (`12 ≤ k`, `3 ∣ k`):
     $\overrightarrow{w_1 w_2} \in E(D)$ and $W(D) \ge W(D_k)$ force a directed $(w_1, w_4)$-path.
   - `claim2_spine_directed_of_max` (`4 ≤ k`): tail-reversal shows that any Wiener-maximizing
     orientation with a $(w_1, w_4)$-path orients the entire spine $w_1 \to w_2 \to \dots \to w_k$.
   - `claim3_u_directed_to_w0_of_max` (`3 ≤ k`): single-leaf reversal shows that every $u_i \in U$
     is oriented towards $w_1$, embedding $D$ as a partial orientation of $D_k'$
     (`isPartialOrientationOf_partialDkPrime_of_spine_and_u`).
3. **Repaired Claim 4 and Claim 5 (`main.tex` lines 467–499)**:
   - `claim4_adj_w1_x0`, `claim4_x_directed`, and `claim4_isPartialOrientationOf_doublePrime`
     (`27 ≤ k`, `3 ∣ k`): two-cut bounds on $D_k'$ force $w_2 \to x_1 \to \dots \to x_5$, so $D$ is
     a partial orientation of $D_k''$.
   - `claim5_eq_orientDk_of_doublePrime` and `claim5_eq_orientDk` (`33 ≤ k`, `3 ∣ k`): among
     orientations of $D_k''$, $W(D_k''') < W(D_k)$ uniquely selects $D = D_k$.
4. **Theorem 2 and disproof of Conjecture 1 (`main.tex` lines 390–398, 502–505)**:
   - `orientDk_maximal_and_unique`, `claim1_spine_directed_or_reversed`, `claim2_u_directed_to_w0`,
     and `theo_counterexample_to_conjecture1`.
   - `counterexample_fin_160` ($k = 33$, order $160$), `not_knorSkrekovskiTepehConjecture`,
     `not_knorSkrekovskiTepehConjectureUniv`, and `not_knorSkrekovskiTepehZigZagFormulation`.
-/

@[expose] public section

namespace Papers.arxiv_2209_08946

open Finset Function Relation

universe u

/-! ### 1. Cut-Set Disconnection, Two-Cut Partial-Orientation Bound, and Tail Reversal -/

private lemma not_reflTransGen_of_closed_out {V : Type*} {D : Digraph V} {S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y ∉ S, ¬ D.Adj x y) {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    ¬ ReflTransGen D.Adj a b := by
  intro hab
  have hmem : b ∈ S := by
    clear hb
    induction hab with
    | refl => exact ha
    | @tail c d _ hcd ih => exact by_contra fun hd ↦ hclosed c ih d hd hcd
  exact hb hmem

/-- Left component of `treeTk k` after deleting the spine edge `{w m, w (m + 1)}`. -/
private def tkLeftOfSpineEdge (k m : ℕ) (v : TkVert k) : Prop :=
  match v with
  | .u _ => True
  | .w j => j.1 ≤ m
  | .x _ => 1 ≤ m
  | .y => 2 ≤ m

private lemma treeTk_adj_crossing_spine {k m : ℕ} (hm : m + 1 < k) {a b : TkVert k}
    (ha : tkLeftOfSpineEdge k m a) (hb : ¬ tkLeftOfSpineEdge k m b)
    (hadj : (treeTk k).Adj a b) :
    a = .w ⟨m, by omega⟩ ∧ b = .w ⟨m + 1, hm⟩ := by
  rcases (treeTk_adj k a b).mp hadj with h | h <;>
    cases a <;> cases b <;>
    simp only [orientDkAdj_def, tkLeftOfSpineEdge, not_true_eq_false] at h ha hb
  · omega
  · exact ⟨congrArg TkVert.w (Fin.ext (by dsimp; omega)),
      congrArg TkVert.w (Fin.ext (by dsimp; omega))⟩
  all_goals omega

private lemma not_reflTransGen_spine_right_to_left {k m : ℕ} (hm : m + 1 < k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hfwd : D.Adj (.w ⟨m, by omega⟩) (.w ⟨m + 1, hm⟩)) {a b : TkVert k}
    (ha : tkLeftOfSpineEdge k m a) (hb : ¬ tkLeftOfSpineEdge k m b) :
    ¬ ReflTransGen D.Adj b a := by
  refine not_reflTransGen_of_closed_out (S := {v | ¬ tkLeftOfSpineEdge k m v})
    (fun z₁ hz₁ z₂ hz₂ hz ↦ ?_) hb (not_not.mpr ha)
  obtain ⟨rfl, rfl⟩ := treeTk_adj_crossing_spine hm (not_not.mp hz₂) hz₁ ((hDT.adj_of_adj hz).symm)
  exact hDT.isOriented.not_adj_symm hfwd hz

private lemma not_reflTransGen_spine_left_to_right {k m : ℕ} (hm : m + 1 < k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hbwd : D.Adj (.w ⟨m + 1, hm⟩) (.w ⟨m, by omega⟩)) {a b : TkVert k}
    (ha : tkLeftOfSpineEdge k m a) (hb : ¬ tkLeftOfSpineEdge k m b) :
    ¬ ReflTransGen D.Adj a b := by
  refine not_reflTransGen_of_closed_out (S := {v | tkLeftOfSpineEdge k m v})
    (fun z₁ hz₁ z₂ hz₂ hz ↦ ?_) ha hb
  obtain ⟨rfl, rfl⟩ := treeTk_adj_crossing_spine hm hz₁ hz₂ (hDT.adj_of_adj hz)
  exact hDT.isOriented.not_adj_symm hbwd hz

private def tkInBranchX (k : ℕ) (v : TkVert k) : Prop :=
  match v with
  | .x _ => True
  | _ => False

private lemma treeTk_adj_crossing_branchX {k : ℕ} (hk : 2 ≤ k) {a b : TkVert k}
    (ha : ¬ tkInBranchX k a) (hb : tkInBranchX k b) (hadj : (treeTk k).Adj a b) :
    a = .w ⟨1, by omega⟩ ∧ b = .x 0 := by
  rcases (treeTk_adj k a b).mp hadj with h | h <;>
    cases a <;> cases b <;>
    simp only [orientDkAdj_def, tkInBranchX, not_true_eq_false] at h ha hb
  exact ⟨congrArg TkVert.w (Fin.ext h.1), congrArg TkVert.x (Fin.ext h.2)⟩

private lemma not_reflTransGen_to_branchX {k : ℕ} (hk : 2 ≤ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k)) (hxw : D.Adj (.x 0) (.w ⟨1, by omega⟩))
    {a b : TkVert k} (ha : ¬ tkInBranchX k a) (hb : tkInBranchX k b) :
    ¬ ReflTransGen D.Adj a b := by
  refine not_reflTransGen_of_closed_out (S := {v | ¬ tkInBranchX k v})
    (fun z₁ hz₁ z₂ hz₂ hz ↦ ?_) ha (not_not.mpr hb)
  obtain ⟨rfl, rfl⟩ := treeTk_adj_crossing_branchX hk hz₁ (not_not.mp hz₂) (hDT.adj_of_adj hz)
  exact hDT.isOriented.not_adj_symm hxw hz

private lemma not_reflTransGen_from_branchX {k : ℕ} (hk : 2 ≤ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k)) (hwx : D.Adj (.w ⟨1, by omega⟩) (.x 0))
    {a b : TkVert k} (ha : tkInBranchX k a) (hb : ¬ tkInBranchX k b) :
    ¬ ReflTransGen D.Adj a b := by
  refine not_reflTransGen_of_closed_out (S := {v | tkInBranchX k v})
    (fun z₁ hz₁ z₂ hz₂ hz ↦ ?_) ha hb
  obtain ⟨rfl, rfl⟩ := treeTk_adj_crossing_branchX hk hz₂ hz₁ ((hDT.adj_of_adj hz).symm)
  exact hDT.isOriented.not_adj_symm hwx hz

private def tkInBranchXAfter (k m : ℕ) (v : TkVert k) : Prop :=
  match v with
  | .x r => m < r.1
  | _ => False

private lemma treeTk_adj_crossing_branchXAfter {k m : ℕ} (hm : m + 1 < 5) {a b : TkVert k}
    (ha : ¬ tkInBranchXAfter k m a) (hb : tkInBranchXAfter k m b) (hadj : (treeTk k).Adj a b) :
    a = .x ⟨m, by omega⟩ ∧ b = .x ⟨m + 1, hm⟩ := by
  rcases (treeTk_adj k a b).mp hadj with h | h <;>
    cases a <;> cases b <;>
    simp only [orientDkAdj_def, tkInBranchXAfter] at h ha hb
  · omega
  · exact ⟨congrArg TkVert.x (Fin.ext (by dsimp; omega)),
      congrArg TkVert.x (Fin.ext (by dsimp; omega))⟩
  · omega

private lemma not_reflTransGen_to_branchXAfter {k m : ℕ} (hm : m + 1 < 5)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hbwd : D.Adj (.x ⟨m + 1, hm⟩) (.x ⟨m, by omega⟩)) {a b : TkVert k}
    (ha : ¬ tkInBranchXAfter k m a) (hb : tkInBranchXAfter k m b) :
    ¬ ReflTransGen D.Adj a b := by
  refine not_reflTransGen_of_closed_out (S := {v | ¬ tkInBranchXAfter k m v})
    (fun z₁ hz₁ z₂ hz₂ hz ↦ ?_) ha (not_not.mpr hb)
  obtain ⟨rfl, rfl⟩ := treeTk_adj_crossing_branchXAfter hm hz₁ (not_not.mp hz₂) (hDT.adj_of_adj hz)
  exact hDT.isOriented.not_adj_symm hbwd hz

private lemma treeTk_adj_y_iff {k : ℕ} (hk : 3 ≤ k) (v : TkVert k) :
    (treeTk k).Adj .y v ↔ v = .w ⟨2, by omega⟩ := by
  rw [treeTk_adj]; cases v <;> simp [orientDkAdj_def, Fin.ext_iff]

private lemma not_reflTransGen_to_y {k : ℕ} (hk : 3 ≤ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k)) (hyw : D.Adj .y (.w ⟨2, by omega⟩))
    {a : TkVert k} (ha : a ≠ .y) : ¬ ReflTransGen D.Adj a .y := by
  refine not_reflTransGen_of_closed_out (S := {v | v ≠ .y}) (fun z₁ hz₁ z₂ hz₂ hz ↦ ?_) ha
    (not_not.mpr rfl)
  obtain rfl : z₂ = .y := not_not.mp hz₂
  obtain rfl : z₁ = .w ⟨2, by omega⟩ := (treeTk_adj_y_iff hk z₁).mp ((hDT.adj_of_adj hz).symm)
  exact hDT.isOriented.not_adj_symm hyw hz

private lemma not_reflTransGen_from_y {k : ℕ} (hk : 3 ≤ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k)) (hwy : D.Adj (.w ⟨2, by omega⟩) .y)
    {b : TkVert k} (hb : b ≠ .y) : ¬ ReflTransGen D.Adj .y b := by
  refine not_reflTransGen_of_closed_out (S := {v | v = .y}) (fun z₁ hz₁ z₂ hz₂ hz ↦ ?_) rfl hb
  subst hz₁
  obtain rfl : z₂ = .w ⟨2, by omega⟩ := (treeTk_adj_y_iff hk z₂).mp (hDT.adj_of_adj hz)
  exact hDT.isOriented.not_adj_symm hwy hz

/-- Two-cut extension of Lemma 1(d): if `D₂` is a partial orientation of `D₁` on a finite tree `T`,
and `(A₁, B₁)`, `(A₂, B₂)` are cuts whose symmetrized pair sets are disjoint and both have no
directed paths in `D₂`, then
`wienerMax D₂ + wienerMaxBetween D₁ A₁ B₁ + wienerMaxBetween D₁ A₂ B₂ ≤ wienerMax D₁`. -/
private lemma wienerMax_add_two_wienerMaxBetween_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {D₁ D₂ : MixedGraph V}
    (h₁ : D₁.IsPartialOrientationOf (MixedGraph.ofSimpleGraph T))
    (h₂ : D₂.IsPartialOrientationOf D₁) {A₁ B₁ A₂ B₂ : Finset V}
    (hd₁ : Disjoint A₁ B₁) (hd₂ : Disjoint A₂ B₂)
    (hpair : ∀ a₁ ∈ A₁, ∀ b₁ ∈ B₁, ∀ a₂ ∈ A₂, ∀ b₂ ∈ B₂,
      (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (b₂, a₂))
    (hno₁ : ∀ a ∈ A₁, ∀ b ∈ B₁,
      ¬ ReflTransGen D₂.toDigraph.Adj a b ∧ ¬ ReflTransGen D₂.toDigraph.Adj b a)
    (hno₂ : ∀ a ∈ A₂, ∀ b ∈ B₂,
      ¬ ReflTransGen D₂.toDigraph.Adj a b ∧ ¬ ReflTransGen D₂.toDigraph.Adj b a) :
    wienerMax D₂ + wienerMaxBetween D₁ A₁ B₁ + wienerMaxBetween D₁ A₂ B₂ ≤ wienerMax D₁ := by
  classical
  let f₁ : V × V → ℕ := fun p ↦ max (D₁.dist p.1 p.2) (D₁.dist p.2 p.1)
  let f₂ : V × V → ℕ := fun p ↦ max (D₂.dist p.1 p.2) (D₂.dist p.2 p.1)
  let P₁ : Finset (V × V) := A₁ ×ˢ B₁ ∪ B₁ ×ˢ A₁
  let P₂ : Finset (V × V) := A₂ ×ˢ B₂ ∪ B₂ ×ˢ A₂
  have hf_le : ∀ p : V × V, f₂ p ≤ f₁ p := fun ⟨u, v⟩ ↦
    max_le_max (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT h₁ h₂ u v).1
      (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT h₁ h₂ v u).1
  have hdisj1 : Disjoint (A₁ ×ˢ B₁) (B₁ ×ˢ A₁) := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
    exact Finset.disjoint_left.mp hd₁ (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have hdisj2 : Disjoint (A₂ ×ˢ B₂) (B₂ ×ˢ A₂) := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
    exact Finset.disjoint_left.mp hd₂ (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have hdisjP : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ hp₁ hp₂
    simp only [P₁, P₂, Finset.mem_union, Finset.mem_product] at hp₁ hp₂
    rcases hp₁ with ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩ <;> rcases hp₂ with ⟨hx2, hy2⟩ | ⟨hy2, hx2⟩
    · exact (hpair x hx1 y hy1 x hx2 y hy2).1 rfl
    · exact (hpair x hx1 y hy1 y hx2 x hy2).2 rfl
    · exact (hpair y hx1 x hy1 x hx2 y hy2).2 rfl
    · exact (hpair y hx1 x hy1 y hx2 x hy2).1 rfl
  have hsub : P₁ ∪ P₂ ⊆ (Finset.univ : Finset (V × V)) := Finset.subset_univ _
  have hsumP1 : (∑ p ∈ P₁, f₁ p) = 2 * wienerMaxBetween D₁ A₁ B₁ := by
    rw [Finset.sum_union hdisj1, Finset.sum_product, Finset.sum_product,
      ← wienerMaxBetween_def, ← wienerMaxBetween_def,
      wienerMaxBetween_comm D₁ B₁ A₁]; omega
  have hsumP2 : (∑ p ∈ P₂, f₁ p) = 2 * wienerMaxBetween D₁ A₂ B₂ := by
    rw [Finset.sum_union hdisj2, Finset.sum_product, Finset.sum_product,
      ← wienerMaxBetween_def, ← wienerMaxBetween_def,
      wienerMaxBetween_comm D₁ B₂ A₂]; omega
  have hzero1 : (∑ p ∈ P₁, f₂ p) = 0 := by
    rw [Finset.sum_union hdisj1, Finset.sum_product, Finset.sum_product]
    have hz1 : (∑ a ∈ A₁, ∑ b ∈ B₁, f₂ (a, b)) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
        obtain ⟨h1, h2⟩ := hno₁ a ha b hb
        simp [f₂, MixedGraph.dist_eq_zero_of_not_reflTransGen h1,
          MixedGraph.dist_eq_zero_of_not_reflTransGen h2]
    have hz2 : (∑ b ∈ B₁, ∑ a ∈ A₁, f₂ (b, a)) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun a ha ↦ by
        obtain ⟨h1, h2⟩ := hno₁ a ha b hb
        simp [f₂, MixedGraph.dist_eq_zero_of_not_reflTransGen h1,
          MixedGraph.dist_eq_zero_of_not_reflTransGen h2]
    omega
  have hzero2 : (∑ p ∈ P₂, f₂ p) = 0 := by
    rw [Finset.sum_union hdisj2, Finset.sum_product, Finset.sum_product]
    have hz1 : (∑ a ∈ A₂, ∑ b ∈ B₂, f₂ (a, b)) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
        obtain ⟨h1, h2⟩ := hno₂ a ha b hb
        simp [f₂, MixedGraph.dist_eq_zero_of_not_reflTransGen h1,
          MixedGraph.dist_eq_zero_of_not_reflTransGen h2]
    have hz2 : (∑ b ∈ B₂, ∑ a ∈ A₂, f₂ (b, a)) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun a ha ↦ by
        obtain ⟨h1, h2⟩ := hno₂ a ha b hb
        simp [f₂, MixedGraph.dist_eq_zero_of_not_reflTransGen h1,
          MixedGraph.dist_eq_zero_of_not_reflTransGen h2]
    omega
  have h1_tot : 2 * wienerMax D₁ =
      2 * wienerMaxBetween D₁ A₁ B₁ + 2 * wienerMaxBetween D₁ A₂ B₂ +
        ∑ p ∈ (Finset.univ : Finset (V × V)) \ (P₁ ∪ P₂), f₁ p := by
    rw [two_mul_wienerMax, ← Fintype.sum_prod_type f₁, ← Finset.sum_sdiff hsub,
      Finset.sum_union hdisjP, hsumP1, hsumP2]; omega
  have h2_tot : 2 * wienerMax D₂ =
      ∑ p ∈ (Finset.univ : Finset (V × V)) \ (P₁ ∪ P₂), f₂ p := by
    rw [two_mul_wienerMax, ← Fintype.sum_prod_type f₂, ← Finset.sum_sdiff hsub,
      Finset.sum_union hdisjP, hzero1, hzero2]; omega
  have hrest :
      (∑ p ∈ (Finset.univ : Finset (V × V)) \ (P₁ ∪ P₂), f₂ p) ≤
        ∑ p ∈ (Finset.univ : Finset (V × V)) \ (P₁ ∪ P₂), f₁ p :=
    Finset.sum_le_sum fun p _ ↦ hf_le p
  omega

private lemma no_mixed_paths_of_no_paths {V : Type*} {D : Digraph V} (ho : D.IsOriented)
    {A B : Finset V} (h : ∀ a ∈ A, ∀ b ∈ B, ¬ ReflTransGen D.Adj a b ∧ ¬ ReflTransGen D.Adj b a) :
    ∀ a ∈ A, ∀ b ∈ B,
      ¬ ReflTransGen (MixedGraph.ofOrientedDigraph D ho).toDigraph.Adj a b ∧
        ¬ ReflTransGen (MixedGraph.ofOrientedDigraph D ho).toDigraph.Adj b a := by
  simpa only [MixedGraph.toDigraph_ofOrientedDigraph] using h

/-- Dankelmann's tree-sink tail reversal (`main.tex` lines 443–449): in an orientation `D` of a
finite tree `T`, if `S` is separated from `Sᶜ` by a single bridge edge `u — v` (`u ∉ S`, `v ∈ S`),
`u` has only neighbors `z` and `v` in `T` (`z ∉ S`), and both `z → u` and `v → u` are arcs of `D`,
then reversing all arcs inside `insert u S` strictly increases `wienerIndex`. -/
private lemma exists_orientation_gt_of_sink_bridge {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {D : Digraph V} (hDT : D.IsOrientationOf T)
    (S : Set V) {z u v : V}
    (hz : z ∉ S) (hu : u ∉ S) (hv : v ∈ S)
    (hbridge : ∀ x ∉ S, ∀ y ∈ S, T.Adj x y → x = u ∧ y = v)
    (hu_deg : ∀ w, T.Adj u w → w = z ∨ w = v)
    (hzu : D.Adj z u) (hvu : D.Adj v u) :
    ∃ D' : Digraph V, D'.IsOrientationOf T ∧ D.wienerIndex < D'.wienerIndex := by
  classical
  let R : Set V := insert u S
  have hSc_closed : ∀ x ∉ S, ∀ y ∈ S, ¬ D.Adj x y := fun x hx y hy hxy ↦ by
    obtain ⟨rfl, rfl⟩ := hbridge x hx y hy (hDT.adj_of_adj hxy)
    exact hDT.isOriented.not_adj_symm hvu hxy
  have hR_closed : ∀ x ∈ R, ∀ y ∉ R, ¬ D.Adj x y := fun x hx y hy hxy ↦ by
    have hy_notS : y ∉ S := fun hs ↦ hy (Set.mem_insert_of_mem u hs)
    have hy_ne_u : y ≠ u := fun heq ↦ hy (heq ▸ Set.mem_insert u S)
    rcases Set.eq_or_mem_of_mem_insert hx with hxu | hxS
    · rw [hxu] at hxy
      rcases hu_deg y (hDT.adj_of_adj hxy) with rfl | rfl
      · exact hDT.isOriented.not_adj_symm hzu hxy
      · exact hy (Set.mem_insert_of_mem u hv)
    · exact hy_ne_u (hbridge y hy_notS x hxS ((hDT.adj_of_adj hxy).symm)).1
  let D' : Digraph V := ⟨fun a b ↦ if a ∈ R ∧ b ∈ R then D.Adj b a else D.Adj a b⟩
  have hD'T : D'.IsOrientationOf T := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨fun a b hab hba ↦ ?_, ?_⟩
    · dsimp only [D'] at hab hba
      by_cases hR : a ∈ R ∧ b ∈ R
      · have hR' : b ∈ R ∧ a ∈ R := ⟨hR.2, hR.1⟩
        simp only [hR] at hab; simp only [hR'] at hba
        exact hDT.isOriented hab hba
      · have hR' : ¬ (b ∈ R ∧ a ∈ R) := fun h ↦ hR ⟨h.2, h.1⟩
        simp only [hR, ↓reduceIte] at hab; simp only [hR', ↓reduceIte] at hba
        exact hDT.isOriented hab hba
    · ext a b
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ← hDT.2,
        Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      dsimp only [D']
      by_cases hR : a ∈ R ∧ b ∈ R
      · simp only [hR]; tauto
      · have hR' : ¬ (b ∈ R ∧ a ∈ R) := fun h ↦ hR ⟨h.2, h.1⟩
        simp only [hR, hR', ↓reduceIte]
  have hreach_Sc : ∀ {a b : V}, a ∉ S → ReflTransGen D.Adj a b →
      b ∉ S ∧ ReflTransGen D'.Adj a b := by
    intro a b ha hab
    induction hab with
    | refl => exact ⟨ha, .refl⟩
    | @tail c d _ hcd ih =>
      obtain ⟨hc, hreach'⟩ := ih
      have hd : d ∉ S := fun hdS ↦ hSc_closed c hc d hdS hcd
      have hcd_ne : c ≠ d := hDT.isLoopless.ne_of_adj hcd
      have hnotR : ¬ (c ∈ R ∧ d ∈ R) := by
        rintro ⟨hcR, hdR⟩
        rcases Set.eq_or_mem_of_mem_insert hcR with rfl | hcS
        · rcases Set.eq_or_mem_of_mem_insert hdR with rfl | hdS
          · exact hcd_ne rfl
          · exact hd hdS
        · exact hc hcS
      exact ⟨hd, hreach'.tail (by dsimp only [D']; simp only [hnotR, ↓reduceIte]; exact hcd)⟩
  have hreach_R : ∀ {a b : V}, a ∈ R → ReflTransGen D.Adj a b →
      b ∈ R ∧ ReflTransGen D'.Adj b a := by
    intro a b ha hab
    induction hab with
    | refl => exact ⟨ha, .refl⟩
    | @tail c d _ hcd ih =>
      obtain ⟨hc, hreach'⟩ := ih
      have hd : d ∈ R := by_contra fun hdR ↦ hR_closed c hc d hdR hcd
      have hRR : d ∈ R ∧ c ∈ R := ⟨hd, hc⟩
      have hd'c : D'.Adj d c := by dsimp only [D']; simp only [hRR]; exact hcd
      exact ⟨hd, ReflTransGen.head hd'c hreach'⟩
  have hdist_Sc : ∀ {a b : V}, a ∉ S → b ∉ S → D.dist a b ≤ D'.dist a b := fun {a b} ha _ ↦ by
    by_cases hab : ReflTransGen D.Adj a b
    · rw [hDT.dist_eq_dist_of_reflTransGen hT hab,
        hD'T.dist_eq_dist_of_reflTransGen hT (hreach_Sc ha hab).2]
    · rw [Digraph.dist_eq_zero_of_not_reflTransGen hab]; exact Nat.zero_le _
  have hdist_R : ∀ {a b : V}, a ∈ R → b ∈ R → D.dist a b ≤ D'.dist b a := fun {a b} ha _ ↦ by
    by_cases hab : ReflTransGen D.Adj a b
    · rw [hDT.dist_eq_dist_of_reflTransGen hT hab,
        hD'T.dist_eq_dist_of_reflTransGen hT (hreach_R ha hab).2, SimpleGraph.dist_comm]
    · rw [Digraph.dist_eq_zero_of_not_reflTransGen hab]; exact Nat.zero_le _
  have hpair_le : ∀ p : V × V,
      D.dist p.1 p.2 + D.dist p.2 p.1 ≤ D'.dist p.1 p.2 + D'.dist p.2 p.1 := by
    rintro ⟨a, b⟩; dsimp only
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · have haR : a ∈ R := Set.mem_insert_of_mem u haS
      have hbR : b ∈ R := Set.mem_insert_of_mem u hbS
      have h1 := hdist_R haR hbR; have h2 := hdist_R hbR haR; omega
    · by_cases hb_eq : b = u
      · have haR : a ∈ R := Set.mem_insert_of_mem u haS
        have hbR : b ∈ R := hb_eq ▸ Set.mem_insert u S
        have h1 := hdist_R haR hbR; have h2 := hdist_R hbR haR; omega
      · have hbR : b ∉ R := fun h ↦ (Set.eq_or_mem_of_mem_insert h).elim hb_eq hbS
        have h1 : D.dist a b = 0 := Digraph.dist_eq_zero_of_not_reflTransGen
          (not_reflTransGen_of_closed_out hR_closed (Set.mem_insert_of_mem u haS) hbR)
        have h2 : D.dist b a = 0 := Digraph.dist_eq_zero_of_not_reflTransGen
          (not_reflTransGen_of_closed_out (S := Sᶜ)
            (fun x hx y hy ↦ hSc_closed x hx y (not_not.mp hy)) hbS (not_not.mpr haS))
        omega
    · by_cases ha_eq : a = u
      · have haR : a ∈ R := ha_eq ▸ Set.mem_insert u S
        have hbR : b ∈ R := Set.mem_insert_of_mem u hbS
        have h1 := hdist_R haR hbR; have h2 := hdist_R hbR haR; omega
      · have haR : a ∉ R := fun h ↦ (Set.eq_or_mem_of_mem_insert h).elim ha_eq haS
        have h1 : D.dist a b = 0 := Digraph.dist_eq_zero_of_not_reflTransGen
          (not_reflTransGen_of_closed_out (S := Sᶜ)
            (fun x hx y hy ↦ hSc_closed x hx y (not_not.mp hy)) haS (not_not.mpr hbS))
        have h2 : D.dist b a = 0 := Digraph.dist_eq_zero_of_not_reflTransGen
          (not_reflTransGen_of_closed_out hR_closed (Set.mem_insert_of_mem u hbS) haR)
        omega
    · exact Nat.add_le_add (hdist_Sc haS hbS) (hdist_Sc hbS haS)
  have hzv_lt : D.dist z v + D.dist v z < D'.dist z v + D'.dist v z := by
    have hz_ne_u : z ≠ u := hDT.isLoopless.ne_of_adj hzu
    have hzR : z ∉ R := fun h ↦ (Set.eq_or_mem_of_mem_insert h).elim hz_ne_u hz
    have h1 : D.dist z v = 0 := Digraph.dist_eq_zero_of_not_reflTransGen
      (not_reflTransGen_of_closed_out (S := Sᶜ)
        (fun x hx y hy ↦ hSc_closed x hx y (not_not.mp hy)) hz (not_not.mpr hv))
    have h2 : D.dist v z = 0 := Digraph.dist_eq_zero_of_not_reflTransGen
      (not_reflTransGen_of_closed_out hR_closed (Set.mem_insert_of_mem u hv) hzR)
    have hzu_not : ¬ (z ∈ R ∧ u ∈ R) := fun h ↦ hzR h.1
    have hzu' : D'.Adj z u := by dsimp only [D']; simp only [hzu_not, ↓reduceIte]; exact hzu
    have huv_in : u ∈ R ∧ v ∈ R := ⟨Set.mem_insert u S, Set.mem_insert_of_mem u hv⟩
    have huv' : D'.Adj u v := by dsimp only [D']; simp only [huv_in]; exact hvu
    have hpos : 1 ≤ D'.dist z v := Digraph.one_le_dist_of_reflTransGen_of_ne
      (ReflTransGen.head hzu' (.single huv')) (fun heq ↦ hz (heq ▸ hv))
    omega
  have hdouble : ∀ E : Digraph V,
      2 * E.wienerIndex = ∑ p : V × V, (E.dist p.1 p.2 + E.dist p.2 p.1) := fun E ↦ by
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcomm : (∑ x : V, ∑ y : V, E.dist y x) = ∑ x : V, ∑ y : V, E.dist x y := Finset.sum_comm
    rw [hcomm, ← Digraph.wienerIndex_def]; omega
  have hsum_lt :
      (∑ p : V × V, (D.dist p.1 p.2 + D.dist p.2 p.1)) <
        ∑ p : V × V, (D'.dist p.1 p.2 + D'.dist p.2 p.1) :=
    Finset.sum_lt_sum (fun p _ ↦ hpair_le p) ⟨(z, v), Finset.mem_univ _, hzv_lt⟩
  refine ⟨D', hD'T, ?_⟩
  have hd1 := hdouble D; have hd2 := hdouble D'; omega

/-- Every `treeTk k` possesses an orientation maximizing `Digraph.wienerIndex`. -/
private lemma exists_max_wienerIndex_orientation_treeTk (k : ℕ) :
    ∃ D : Digraph (TkVert k), D.IsOrientationOf (treeTk k) ∧
      ∀ D' : Digraph (TkVert k), D'.IsOrientationOf (treeTk k) →
        D'.wienerIndex ≤ D.wienerIndex := by
  classical
  let f : (TkVert k → TkVert k → Bool) → Digraph (TkVert k) :=
    fun b ↦ ⟨fun u v ↦ b u v = true⟩
  let S : Finset (TkVert k → TkVert k → Bool) :=
    Finset.univ.filter fun b ↦ (f b).IsOrientationOf (treeTk k)
  let b₀ : TkVert k → TkVert k → Bool := fun u v ↦ decide ((orientDk k).Adj u v)
  have hb₀_eq : f b₀ = orientDk k := by ext u v; simp [f, b₀]
  have hS_ne : S.Nonempty := ⟨b₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hb₀_eq.symm ▸ orientDk_isOrientationOf k⟩⟩
  obtain ⟨b_max, hb_mem, hb_max⟩ := Finset.exists_max_image S (fun b ↦ (f b).wienerIndex) hS_ne
  refine ⟨f b_max, (Finset.mem_filter.mp hb_mem).2, fun D' hD' ↦ ?_⟩
  let b' : TkVert k → TkVert k → Bool := fun u v ↦ decide (D'.Adj u v)
  have hb'_eq : f b' = D' := by ext u v; simp [f, b']
  have hb'_mem : b' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'_eq.symm ▸ hD'⟩
  simpa only [hb'_eq] using hb_max b' hb'_mem

/-! ### 2. Claims 1, 2, and 3 (`main.tex` lines 422–465) -/

/-- **Claim 1 (arc form)** (`main.tex` lines 422–441): for $k \ge 12$ divisible by $3$, if $D$ is
an orientation of $T_k$ with $\overrightarrow{w_1 w_2} \in E(D)$ and $W(D) \ge W(D_k)$, then
$\overrightarrow{w_2 w_3} \in E(D)$ and $\overrightarrow{w_3 w_4} \in E(D)$. -/
theorem claim1_adj_w0_w3 {k : ℕ} (hk : 12 ≤ k) (hdvd : 3 ∣ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k))
    (hw01 : D.Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩))
    (hW : (orientDk k).wienerIndex ≤ D.wienerIndex) :
    D.Adj (.w ⟨1, by omega⟩) (.w ⟨2, by omega⟩) ∧
      D.Adj (.w ⟨2, by omega⟩) (.w ⟨3, by omega⟩) := by
  by_contra hnot
  have hbwd : D.Adj (.w ⟨2, by omega⟩) (.w ⟨1, by omega⟩) ∨
      D.Adj (.w ⟨3, by omega⟩) (.w ⟨2, by omega⟩) := by
    have hadj12 : (treeTk k).Adj (.w ⟨1, by omega⟩) (.w ⟨2, by omega⟩) := by
      simp [treeTk_adj, orientDkAdj_def]
    have hadj23 : (treeTk k).Adj (.w ⟨2, by omega⟩) (.w ⟨3, by omega⟩) := by
      simp [treeTk_adj, orientDkAdj_def]
    rcases hDT.adj_or_adj_of_adj hadj12 with h12 | h21
    · rcases hDT.adj_or_adj_of_adj hadj23 with h23 | h32
      · exact absurd ⟨h12, h23⟩ hnot
      · exact .inr h32
    · exact .inl h21
  have hT := treeTk_isTree (by omega : 3 ≤ k)
  have hno : ∀ a ∈ tkSetU k, ∀ b ∈ tkSpineTail k,
      ¬ ReflTransGen D.Adj a b ∧ ¬ ReflTransGen D.Adj b a := by
    intro a ha b hb
    rcases mem_tkSetU_iff.mp ha with ⟨i, rfl⟩
    rcases mem_tkSpineTail_iff.mp hb with ⟨j, hj, rfl⟩
    refine ⟨?_, not_reflTransGen_spine_right_to_left (m := 0) (by omega) hDT hw01 trivial
      (by simp only [tkLeftOfSpineEdge]; omega)⟩
    rcases hbwd with h21 | h32
    · exact not_reflTransGen_spine_left_to_right (m := 1) (by omega) hDT h21 trivial
        (by simp only [tkLeftOfSpineEdge]; omega)
    · exact not_reflTransGen_spine_left_to_right (m := 2) (by omega) hDT h32 trivial
        (by simp only [tkLeftOfSpineEdge]; omega)
  have hcut := (wienerMax_le_sub_wienerMaxBetween hT
    (.refl (MixedGraph.ofSimpleGraph (treeTk k)))
    (MixedGraph.ofOrientedDigraph_isPartialOrientationOf_ofSimpleGraph D hDT)
    (disjoint_tkSetU_tkSpineTail k) (no_mixed_paths_of_no_paths hDT.isOriented hno)).1
  rw [wienerMax_orientation_eq_wienerIndex hT hDT, wienerMax_ofSimpleGraph (treeTk k)] at hcut
  have hWT := wienerIndex_treeTk (by omega) hdvd
  have hWU := wienerMaxBetween_tkSetU_tkSpineTail (by omega) hdvd
  have hWDk := wienerIndex_orientDk (by omega) hdvd
  have hk2 : 144 ≤ k ^ 2 := by nlinarith
  have hk4 : 144 * k ^ 2 ≤ k ^ 4 := by nlinarith
  nlinarith

/-- **Claim 1** (`main.tex` lines 422–441): for $k \ge 12$ divisible by $3$, every orientation $D$
of $T_k$ with $\overrightarrow{w_1 w_2} \in E(D)$ and $W(D) \ge W(D_k)$ contains a directed
$(w_1, w_4)$-path. -/
theorem claim1_path_w0_w3 {k : ℕ} (hk : 12 ≤ k) (hdvd : 3 ∣ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k))
    (hw01 : D.Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩))
    (hW : (orientDk k).wienerIndex ≤ D.wienerIndex) :
    ReflTransGen D.Adj (.w ⟨0, by omega⟩) (.w ⟨3, by omega⟩) := by
  obtain ⟨hw12, hw23⟩ := claim1_adj_w0_w3 hk hdvd hDT hw01 hW
  exact ReflTransGen.head hw01 (ReflTransGen.head hw12 (.single hw23))

private lemma first_bwd_spine_edge {k : ℕ} {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k))
    (hnot : ¬ ∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → D.Adj (.w j₁) (.w j₂)) :
    ∃ r : ℕ, ∃ hr : r + 1 < k,
      (∀ m : ℕ, (hm : m + 1 < k) → m < r → D.Adj (.w ⟨m, by omega⟩) (.w ⟨m + 1, hm⟩)) ∧
      D.Adj (.w ⟨r + 1, hr⟩) (.w ⟨r, by omega⟩) := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n + 1 < k, ¬ D.Adj (.w ⟨n, by omega⟩) (.w ⟨n + 1, hn⟩) := by
    by_contra hall
    push Not at hall
    exact hnot fun j₁ j₂ hj ↦ by
      have hlt : j₁.1 + 1 < k := hj ▸ j₂.2
      have heq2 : (⟨j₁.1 + 1, hlt⟩ : Fin k) = j₂ := Fin.ext hj
      exact heq2 ▸ hall j₁.1 hlt
  let r := Nat.find hex
  obtain ⟨hr, hnr⟩ := Nat.find_spec hex
  have hadj : (treeTk k).Adj (.w ⟨r, by omega⟩) (.w ⟨r + 1, hr⟩) := by
    simp [treeTk_adj, orientDkAdj_def]
  have hbwd : D.Adj (.w ⟨r + 1, hr⟩) (.w ⟨r, by omega⟩) :=
    (hDT.adj_or_adj_of_adj hadj).resolve_left hnr
  refine ⟨r, hr, fun m hm hmr ↦ ?_, hbwd⟩
  by_contra hnm
  exact Nat.find_min hex hmr ⟨hm, hnm⟩

/-- **Claim 2** (`main.tex` lines 442–449): for $k \ge 4$, if an orientation $D$ of $T_k$ maximizes
`wienerIndex` among orientations of $T_k$ and contains $\overrightarrow{w_1 w_2}$,
$\overrightarrow{w_2 w_3}$, $\overrightarrow{w_3 w_4}$, then the entire spine
$w_1 \to w_2 \to \dots \to w_k$ is a directed path in $D$. -/
theorem claim2_spine_directed_of_max {k : ℕ} (hk : 4 ≤ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k))
    (hmax : ∀ D' : Digraph (TkVert k), D'.IsOrientationOf (treeTk k) →
      D'.wienerIndex ≤ D.wienerIndex)
    (hw01 : D.Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩))
    (hw12 : D.Adj (.w ⟨1, by omega⟩) (.w ⟨2, by omega⟩))
    (hw23 : D.Adj (.w ⟨2, by omega⟩) (.w ⟨3, by omega⟩)) :
    ∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → D.Adj (.w j₁) (.w j₂) := by
  by_contra hnot
  obtain ⟨r, hr, hprev, hbwd⟩ := first_bwd_spine_edge hDT hnot
  have hr3 : 3 ≤ r := by
    by_contra hlt3
    interval_cases r
    · exact hDT.isOriented.not_adj_symm hw01 hbwd
    · exact hDT.isOriented.not_adj_symm hw12 hbwd
    · exact hDT.isOriented.not_adj_symm hw23 hbwd
  let S : Set (TkVert k) := {v | ¬ tkLeftOfSpineEdge k r v}
  have hz_adj : D.Adj (.w ⟨r - 1, by omega⟩) (.w ⟨r, by omega⟩) := by
    have hp := hprev (r - 1) (by omega) (by omega)
    have heq : (⟨r - 1 + 1, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
    exact heq ▸ hp
  have hbridge : ∀ z₁ ∉ S, ∀ z₂ ∈ S, (treeTk k).Adj z₁ z₂ →
      z₁ = .w ⟨r, by omega⟩ ∧ z₂ = .w ⟨r + 1, hr⟩ :=
    fun z₁ hz₁ z₂ hz₂ hz ↦ treeTk_adj_crossing_spine hr (not_not.mp hz₁) hz₂ hz
  have hu_deg : ∀ v : TkVert k, (treeTk k).Adj (.w ⟨r, by omega⟩) v →
      v = .w ⟨r - 1, by omega⟩ ∨ v = .w ⟨r + 1, hr⟩ := by
    intro v hv
    rcases (treeTk_adj k (.w ⟨r, by omega⟩) v).mp hv with h | h <;>
      rcases v with i | j | s | _ <;> simp only [orientDkAdj_def] at h
    · exact .inr (congrArg TkVert.w (Fin.ext (by dsimp; omega)))
    · omega
    · omega
    · exact .inl (congrArg TkVert.w (Fin.ext (by dsimp; omega)))
    · omega
  obtain ⟨D', hD'T, hlt⟩ := exists_orientation_gt_of_sink_bridge
    (treeTk_isTree (by omega)) hDT S
    (hz := fun h : ¬ tkLeftOfSpineEdge k r (.w ⟨r - 1, by omega⟩) ↦
      h (by simp only [tkLeftOfSpineEdge]; omega))
    (hu := fun h : ¬ tkLeftOfSpineEdge k r (.w ⟨r, by omega⟩) ↦
      h (by simp only [tkLeftOfSpineEdge]; omega))
    (hv := by
      change ¬ tkLeftOfSpineEdge k r (.w ⟨r + 1, hr⟩)
      simp only [tkLeftOfSpineEdge]; omega)
    hbridge hu_deg hz_adj hbwd
  exact absurd (hmax D' hD'T) (not_le.mpr hlt)

private lemma wienerIndex_split_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (E : Digraph V) (u₀ : V) :
    E.wienerIndex =
      (∑ a ∈ Finset.univ.erase u₀, ∑ b ∈ Finset.univ.erase u₀, E.dist a b) +
        (∑ v : V, E.dist u₀ v) + (∑ v : V, E.dist v u₀) := by
  rw [Digraph.wienerIndex_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
  have hinner : ∀ a ∈ Finset.univ.erase u₀,
      (∑ b : V, E.dist a b) = E.dist a u₀ + ∑ b ∈ Finset.univ.erase u₀, E.dist a b :=
    fun a _ ↦ (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)).symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hin : (∑ v : V, E.dist v u₀) =
      E.dist u₀ u₀ + ∑ a ∈ Finset.univ.erase u₀, E.dist a u₀ :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)).symm
  rw [hin, E.dist_self u₀, zero_add]; omega

private lemma reflTransGen_spine_step_local {k : ℕ} {R : TkVert k → TkVert k → Prop}
    (hw : ∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → R (.w j₁) (.w j₂)) :
    ∀ (d a : ℕ) (ha : a < k) (hb : a + d < k),
      ReflTransGen R (.w ⟨a, ha⟩) (.w ⟨a + d, hb⟩)
  | 0, _, _, _ => .refl
  | d + 1, a, ha, hb =>
    (reflTransGen_spine_step_local hw d a ha (by omega)).tail (hw _ _ (by dsimp; omega))

private lemma two_mul_sum_fin_val_local (k : ℕ) :
    2 * (∑ j : Fin k, j.1) + k = k ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith [ih]

private lemma sum_fin_ite_eq_local {k a : ℕ} (ha : a < k) :
    (∑ j : Fin k, if j.1 = a then (1 : ℕ) else 0) = 1 := by
  have heq : (fun j : Fin k ↦ if j.1 = a then (1 : ℕ) else 0) =
      fun j : Fin k ↦ if j = ⟨a, ha⟩ then 1 else 0 := by ext j; simp [Fin.ext_iff]
  rw [heq]; simp

/-- **Claim 3** (`main.tex` lines 450–459): for $k \ge 3$, if an orientation $D$ of $T_k$ maximizes
`wienerIndex` among orientations of $T_k$ and orients the spine $w_1 \to w_2 \to \dots \to w_k$,
then $\overrightarrow{u_i w_1} \in E(D)$ for all $i \in \{1, \dots, k^2 / 9\}$. -/
theorem claim3_u_directed_to_w0_of_max {k : ℕ} (hk : 3 ≤ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k))
    (hmax : ∀ D' : Digraph (TkVert k), D'.IsOrientationOf (treeTk k) →
      D'.wienerIndex ≤ D.wienerIndex)
    (hspine : ∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → D.Adj (.w j₁) (.w j₂)) :
    ∀ i : Fin (k ^ 2 / 9), D.Adj (.u i) (.w ⟨0, by omega⟩) := by
  intro i₀
  by_contra hnot
  have hT := treeTk_isTree hk
  let w₀ : TkVert k := .w ⟨0, by omega⟩
  have hadj_uw0 : (treeTk k).Adj (.u i₀) w₀ := by simp [w₀, treeTk_adj, orientDkAdj_def]
  have hw0u : D.Adj w₀ (.u i₀) := (hDT.adj_or_adj_of_adj hadj_uw0).resolve_left hnot
  let D' : Digraph (TkVert k) :=
    ⟨fun a b ↦ if a = .u i₀ ∧ b = w₀ then True
      else if a = w₀ ∧ b = .u i₀ then False else D.Adj a b⟩
  have hD'T : D'.IsOrientationOf (treeTk k) := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨fun a b hab hba ↦ ?_, ?_⟩
    · dsimp only [D'] at hab hba
      by_cases h1 : a = .u i₀ ∧ b = w₀
      · rcases h1 with ⟨rfl, rfl⟩
        simp [w₀] at hba
      · by_cases h2 : a = w₀ ∧ b = .u i₀
        · simp [h2] at hab
        · by_cases h1' : b = .u i₀ ∧ a = w₀
          · exact h2 ⟨h1'.2, h1'.1⟩
          · by_cases h2' : b = w₀ ∧ a = .u i₀
            · exact h1 ⟨h2'.2, h2'.1⟩
            · simp only [h1, h2, ↓reduceIte] at hab
              simp only [h1', h2', ↓reduceIte] at hba
              exact hDT.isOriented hab hba
    · ext a b
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ← hDT.2,
        Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      dsimp only [D']
      by_cases h1 : a = .u i₀ ∧ b = w₀
      · rcases h1 with ⟨rfl, rfl⟩; simp [hw0u]
      · by_cases h2 : a = w₀ ∧ b = .u i₀
        · rcases h2 with ⟨rfl, rfl⟩; simp [hw0u]
        · have h1' : ¬ (b = .u i₀ ∧ a = w₀) := fun h ↦ h2 ⟨h.2, h.1⟩
          have h2' : ¬ (b = w₀ ∧ a = .u i₀) := fun h ↦ h1 ⟨h.2, h.1⟩
          simp [h1, h2, h1', h2']
  have hu0_closed : ∀ z₁ ∈ ({.u i₀} : Set (TkVert k)), ∀ z₂ ∉ ({.u i₀} : Set (TkVert k)),
      ¬ D.Adj z₁ z₂ := by
    intro z₁ hz₁ z₂ _ hz
    rw [Set.mem_singleton_iff] at hz₁; subst hz₁
    have hz₂_w0 : z₂ = w₀ := by
      have hadj := hDT.adj_of_adj hz
      rw [treeTk_adj] at hadj
      rcases z₂ with i | j | s | _ <;> simp only [orientDkAdj_def, or_false] at hadj
      exact congrArg TkVert.w (Fin.ext hadj)
    subst hz₂_w0
    exact hDT.isOriented.not_adj_symm hw0u hz
  have hreach_non_u0 : ∀ {a b : TkVert k}, ReflTransGen D.Adj a b → b ≠ .u i₀ →
      a ≠ .u i₀ ∧ ReflTransGen D'.Adj a b := by
    intro a b hab
    induction hab with
    | refl => exact fun hb ↦ ⟨hb, .refl⟩
    | @tail c d _ hcd ih =>
      intro hd
      have hc : c ≠ .u i₀ := fun hce ↦ hu0_closed c hce d hd hcd
      obtain ⟨ha, hreach'⟩ := ih hc
      have h1 : ¬ (c = .u i₀ ∧ d = w₀) := fun h ↦ hc h.1
      have h2 : ¬ (c = w₀ ∧ d = .u i₀) := fun h ↦ hd h.2
      have hcd' : D'.Adj c d := by dsimp only [D']; simp only [h1, h2, ↓reduceIte]; exact hcd
      exact ⟨ha, hreach'.tail hcd'⟩
  have hnon_le :
      (∑ a ∈ Finset.univ.erase (.u i₀), ∑ b ∈ Finset.univ.erase (.u i₀), D.dist a b) ≤
        ∑ a ∈ Finset.univ.erase (.u i₀), ∑ b ∈ Finset.univ.erase (.u i₀), D'.dist a b := by
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b hb ↦ ?_
    by_cases hab : ReflTransGen D.Adj a b
    · rw [hDT.dist_eq_dist_of_reflTransGen hT hab,
        hD'T.dist_eq_dist_of_reflTransGen hT (hreach_non_u0 hab (Finset.mem_erase.mp hb).1).2]
    · rw [Digraph.dist_eq_zero_of_not_reflTransGen hab]; exact Nat.zero_le _
  have hout_D : (∑ v : TkVert k, D.dist (.u i₀) v) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by
      rcases eq_or_ne v (.u i₀) with rfl | hne
      · exact D.dist_self _
      · exact Digraph.dist_eq_zero_of_not_reflTransGen
          (not_reflTransGen_of_closed_out hu0_closed rfl hne)
  have hin_D : (∑ v : TkVert k, D.dist v (.u i₀)) + 1 ≤ 2 * (k ^ 2 / 9) := by
    rw [sum_tkVert]
    have hw01 : D.Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩) := hspine _ _ rfl
    have hdist_le_T : ∀ v : TkVert k, D.dist v (.u i₀) ≤ (treeTk k).dist v (.u i₀) := fun v ↦ by
      by_cases h : ReflTransGen D.Adj v (.u i₀)
      · exact (hDT.dist_eq_dist_of_reflTransGen hT h).le
      · rw [Digraph.dist_eq_zero_of_not_reflTransGen h]; exact Nat.zero_le _
    have hu_sum : (∑ i : Fin (k ^ 2 / 9), D.dist (.u i) (.u i₀)) + 2 ≤ 2 * (k ^ 2 / 9) := by
      have hle : (∑ i : Fin (k ^ 2 / 9), D.dist (.u i) (.u i₀)) ≤
          ∑ i : Fin (k ^ 2 / 9), if i = i₀ then 0 else 2 :=
        Finset.sum_le_sum fun i _ ↦ (hdist_le_T (.u i)).trans_eq (treeTk_dist_u_u hk i i₀)
      have htot : (∑ i : Fin (k ^ 2 / 9), (if i = i₀ then 0 else 2)) + 2 = 2 * (k ^ 2 / 9) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte, zero_add]
        have her : ∀ i ∈ Finset.univ.erase i₀, (if i = i₀ then 0 else 2) = 2 := fun i hi ↦ by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [hne]
        rw [Finset.sum_congr rfl her, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        have hm_pos : 1 ≤ k ^ 2 / 9 := by have := i₀.2; omega
        omega
      omega
    have hw_sum : (∑ j : Fin k, D.dist (.w j) (.u i₀)) ≤ 1 := by
      have hle : (∑ j : Fin k, D.dist (.w j) (.u i₀)) ≤
          ∑ j : Fin k, if j.1 = 0 then 1 else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceIte]
          exact (hdist_le_T (.w j)).trans_eq (by
            rw [SimpleGraph.dist_comm, treeTk_dist_u_w hk, hj0])
        · simp only [hj0, ↓reduceIte]
          have hno : ¬ ReflTransGen D.Adj (.w j) (.u i₀) :=
            not_reflTransGen_spine_right_to_left (m := 0) (by omega) hDT hw01
              (a := .u i₀) (b := .w j) trivial (by simp only [tkLeftOfSpineEdge]; omega)
          rw [Digraph.dist_eq_zero_of_not_reflTransGen hno]
      exact hle.trans_eq (sum_fin_ite_eq_local (by omega : 0 < k))
    have hx_sum : (∑ r : Fin 5, D.dist (.x r) (.u i₀)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ Digraph.dist_eq_zero_of_not_reflTransGen
        (not_reflTransGen_spine_right_to_left (m := 0) (by omega) hDT hw01
          (a := .u i₀) (b := .x r) trivial (by simp [tkLeftOfSpineEdge]))
    have hy_zero : D.dist .y (.u i₀) = 0 :=
      Digraph.dist_eq_zero_of_not_reflTransGen
        (not_reflTransGen_spine_right_to_left (m := 0) (by omega) hDT hw01
          (a := .u i₀) (b := .y) trivial (by simp [tkLeftOfSpineEdge]))
    omega
  have hout_D' : 2 * (∑ v : TkVert k, D'.dist (.u i₀) v) ≥ k ^ 2 + k := by
    have hspine' : ∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → D'.Adj (.w j₁) (.w j₂) := fun j₁ j₂ hj ↦ by
      have h1 : ¬ ((.w j₁ : TkVert k) = .u i₀ ∧ (.w j₂ : TkVert k) = w₀) := by simp
      have h2 : ¬ ((.w j₁ : TkVert k) = w₀ ∧ (.w j₂ : TkVert k) = .u i₀) := by simp
      dsimp only [D']; simp only [h1, h2, ↓reduceIte]; exact hspine j₁ j₂ hj
    have hu0_w0' : D'.Adj (.u i₀) w₀ := by dsimp only [D']; simp
    have hreach_w : ∀ j : Fin k, ReflTransGen D'.Adj (.u i₀) (.w j) := fun j ↦ by
      have hwj := reflTransGen_spine_step_local hspine' j.1 0 (by omega) (by simp [j.2])
      have heq : (⟨0 + j.1, by simp [j.2]⟩ : Fin k) = j := Fin.ext (by simp)
      exact ReflTransGen.head hu0_w0' (heq ▸ hwj)
    have hdist_w : ∀ j : Fin k, D'.dist (.u i₀) (.w j) = j.1 + 1 := fun j ↦ by
      rw [hD'T.dist_eq_dist_of_reflTransGen hT (hreach_w j), treeTk_dist_u_w hk]
    rw [sum_tkVert]; simp_rw [hdist_w]
    have hsum_j : 2 * (∑ j : Fin k, (j.1 + 1)) = k ^ 2 + k := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      linarith [two_mul_sum_fin_val_local k]
    omega
  have hspD := wienerIndex_split_vertex D (.u i₀)
  have hspD' := wienerIndex_split_vertex D' (.u i₀)
  have hm_le : 9 * (k ^ 2 / 9) ≤ k ^ 2 := Nat.mul_div_le (k ^ 2) 9
  have hlt : D.wienerIndex < D'.wienerIndex := by omega
  exact absurd (hmax D' hD'T) (not_le.mpr hlt)

/-- Combining Claims 2 and 3 embeds $D$ as a partial orientation of `partialDkPrime k` ($D_k'$,
`main.tex` lines 464–465). -/
theorem isPartialOrientationOf_partialDkPrime_of_spine_and_u {k : ℕ} (hk : 1 ≤ k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hspine : ∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → D.Adj (.w j₁) (.w j₂))
    (hu : ∀ i : Fin (k ^ 2 / 9), D.Adj (.u i) (.w ⟨0, by omega⟩)) :
    (MixedGraph.ofOrientedDigraph D hDT.isOriented).IsPartialOrientationOf (partialDkPrime k) := by
  rw [MixedGraph.isPartialOrientationOf_iff, MixedGraph.underlyingGraph_ofOrientedDigraph, hDT.2,
    partialDkPrime_underlyingGraph]
  refine ⟨rfl, fun _ _ hd ↦ False.elim hd, fun a b ha ↦ ?_⟩
  cases a <;> cases b <;> simp only [partialDkPrime_arc, partialDkPrimeArc_def] at ha
  · rename_i i j
    rw [MixedGraph.ofOrientedDigraph_arc, show j = ⟨0, by omega⟩ from Fin.ext ha]
    exact hu i
  · rename_i j₁ j₂
    exact hspine j₁ j₂ ha

/-! ### 3. Repaired Claim 4 and Claim 5 (`main.tex` lines 467–499) -/

private lemma partialOrientation_max_dist_eq_treeTk {k : ℕ} (hk : 3 ≤ k) {a b : TkVert k}
    (hreach : ReflTransGen (partialDkPrime k).toDigraph.Adj a b ∨
      ReflTransGen (partialDkPrime k).toDigraph.Adj b a) :
    max ((partialDkPrime k).dist a b) ((partialDkPrime k).dist b a) = (treeTk k).dist a b := by
  have hT := treeTk_isTree hk
  have hP := partialDkPrime_isPartialOrientationOf k
  have hXT : ∀ ⦃z₁ z₂ : TkVert k⦄, (partialDkPrime k).toDigraph.Adj z₁ z₂ →
      (treeTk k).Adj z₁ z₂ := fun z₁ z₂ hz ↦ by
    have hne : z₁ ≠ z₂ := fun h ↦ (partialDkPrime k).isLoopless_toDigraph z₂ (h ▸ hz)
    have hu : (partialDkPrime k).underlyingGraph.Adj z₁ z₂ := by
      rw [← (partialDkPrime k).toSimpleGraphInclusive_toDigraph]; exact ⟨hne, .inl hz⟩
    rwa [partialDkPrime_underlyingGraph] at hu
  have heq_of_reach : ∀ {c d : TkVert k}, ReflTransGen (partialDkPrime k).toDigraph.Adj c d →
      (partialDkPrime k).dist c d = (treeTk k).dist c d := fun {c d} hcd ↦ by
    have hle := (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT hP (.refl _) c d).2
    have hed : (partialDkPrime k).toDigraph.edist c d ≠ ⊤ :=
      Digraph.edist_ne_top_iff_reflTransGen.mpr hcd
    have hcast : ((partialDkPrime k).dist c d : ℕ∞) = (partialDkPrime k).toDigraph.edist c d := by
      rw [MixedGraph.dist_def, Digraph.dist_def, ENat.natCast_toNat hed]
    obtain ⟨p, _, hlen⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hcast.symm
    have hw_walk : ∀ {z₁ z₂ : TkVert k}
        (q : TauCeti.ArrowWalk (partialDkPrime k).toDigraph.AdjHom z₁ z₂),
        ∃ p' : (treeTk k).Walk z₁ z₂, p'.length = q.length := by
      intro z₁ z₂ q; induction q with
      | nil => exact ⟨.nil, rfl⟩
      | @cons _ _ r e ih =>
        obtain ⟨p', hp'⟩ := ih
        exact ⟨p'.concat (hXT e.down), by rw [SimpleGraph.Walk.length_concat, hp']; rfl⟩
    obtain ⟨p', hp'⟩ := hw_walk p
    exact le_antisymm hle ((SimpleGraph.dist_le p').trans_eq (hp'.trans hlen))
  have hle1 := (MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT hP (.refl _) a b).2
  have hle2 := ((MixedGraph.IsTree.dist_le_of_isPartialOrientationOf hT hP (.refl _) b a).2)
    |>.trans_eq SimpleGraph.dist_comm
  rcases hreach with h1 | h2
  · rw [heq_of_reach h1]; exact max_eq_left hle2
  · rw [heq_of_reach h2, SimpleGraph.dist_comm (u := b) (v := a)]; exact max_eq_right hle1

private lemma partialDkPrime_reach_x_step {k : ℕ} :
    ∀ (d a : ℕ) (ha : a < 5) (hb : a + d < 5),
      ReflTransGen (partialDkPrime k).toDigraph.Adj (.x ⟨a, ha⟩) (.x ⟨a + d, hb⟩)
  | 0, _, _, _ => .refl
  | d + 1, a, ha, hb =>
    (partialDkPrime_reach_x_step d a ha (by omega)).tail (.inl (by
      simp only [partialDkPrime_digon_adj, ne_eq, TkVert.x.injEq, Fin.ext_iff,
        partialDkPrimeDigonRel_def]
      omega))

private lemma partialDkPrime_reach_x_bwd {k : ℕ} :
    ∀ (d a : ℕ) (hb : a + d < 5),
      ReflTransGen (partialDkPrime k).toDigraph.Adj (.x ⟨a + d, hb⟩) (.x ⟨a, by omega⟩)
  | 0, _, _ => .refl
  | d + 1, a, hb =>
    ReflTransGen.head (.inl (by
      simp only [partialDkPrime_digon_adj, ne_eq, TkVert.x.injEq, Fin.ext_iff,
        partialDkPrimeDigonRel_def]
      omega))
      (partialDkPrime_reach_x_bwd d a (by omega))

private lemma wienerMaxBetween_partialDkPrime_insert_w0_tkSetU_tkSetX {k : ℕ} (hk : 3 ≤ k)
    (hdvd : 3 ∣ k) :
    9 * wienerMaxBetween (partialDkPrime k)
      (insert (.w ⟨0, by omega⟩) (tkSetU k)) (tkSetX k) = 25 * k ^ 2 + 180 := by
  have hw0_not : (.w ⟨0, by omega⟩ : TkVert k) ∉ tkSetU k := by simp
  rw [wienerMaxBetween_def, Finset.sum_insert hw0_not, ← wienerMaxBetween_def]
  have hw0X : (∑ b ∈ tkSetX k,
      max ((partialDkPrime k).dist (.w ⟨0, by omega⟩) b)
        ((partialDkPrime k).dist b (.w ⟨0, by omega⟩))) = 20 := by
    rw [tkSetX_def, Finset.sum_image (fun _ _ _ _ h ↦ TkVert.x.inj h)]
    have hpt : ∀ r : Fin 5,
        max ((partialDkPrime k).dist (.w ⟨0, by omega⟩) (.x r))
          ((partialDkPrime k).dist (.x r) (.w ⟨0, by omega⟩)) = r.1 + 2 := fun r ↦ by
      have hw01 : (partialDkPrime k).toDigraph.Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩) :=
        .inr (by simp [partialDkPrimeArc_def])
      have hw1x0 : (partialDkPrime k).toDigraph.Adj (.w ⟨1, by omega⟩) (.x 0) :=
        .inl (by simp [partialDkPrimeDigonRel_def])
      have hx0r := partialDkPrime_reach_x_step (k := k) r.1 0 (by omega) (by simp [r.2])
      have heq : (⟨0 + r.1, by simp [r.2]⟩ : Fin 5) = r := Fin.ext (by simp)
      have hrch : ReflTransGen (partialDkPrime k).toDigraph.Adj (.w ⟨0, by omega⟩) (.x r) :=
        ReflTransGen.head hw01 (ReflTransGen.head hw1x0 (heq ▸ hx0r))
      rw [partialOrientation_max_dist_eq_treeTk hk (.inl hrch), treeTk_dist_w_x hk, natDist_def]
      dsimp; omega
    simp_rw [hpt]; decide
  rw [hw0X]
  have hUX := wienerMaxBetween_partialDkPrime_tkSetU_tkSetX hk hdvd
  omega

private lemma wienerMaxBetween_partialDkPrime_tkSetU_tkSetY {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    9 * wienerMaxBetween (partialDkPrime k) (tkSetU k) (tkSetY k) = 4 * k ^ 2 := by
  rw [wienerMaxBetween_def, tkSetU_def, tkSetY_def,
    Finset.sum_image (fun _ _ _ _ h ↦ TkVert.u.inj h)]
  have hpt : ∀ i : Fin (k ^ 2 / 9),
      (∑ b ∈ ({.y} : Finset (TkVert k)),
        max ((partialDkPrime k).dist (.u i) b) ((partialDkPrime k).dist b (.u i))) = 4 := fun i ↦ by
    rw [Finset.sum_singleton]
    have huw0 : (partialDkPrime k).toDigraph.Adj (.u i) (.w ⟨0, by omega⟩) :=
      .inr (by simp [partialDkPrimeArc_def])
    have hw02 := reflTransGen_spine_step_local
      (R := (partialDkPrime k).toDigraph.Adj)
      (fun _ _ h ↦ .inr h) 2 0 (by omega) (by omega)
    have hw2y : (partialDkPrime k).toDigraph.Adj (.w ⟨2, by omega⟩) .y :=
      .inl (by simp [partialDkPrimeDigonRel_def])
    have hrch : ReflTransGen (partialDkPrime k).toDigraph.Adj (.u i) .y :=
      ReflTransGen.head huw0 (hw02.tail hw2y)
    rw [partialOrientation_max_dist_eq_treeTk hk (.inl hrch), treeTk_dist_u_y hk]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨q, rfl⟩ := hdvd
  have hm : (3 * q) ^ 2 / 9 = q ^ 2 := by
    rw [show (3 * q) ^ 2 = q ^ 2 * 9 by ring, Nat.mul_div_cancel _ (by positivity)]
  rw [hm]; ring

private lemma wienerMaxBetween_partialDkPrime_tkSetY_tkSpineTail {k : ℕ} (hk : 3 ≤ k) :
    2 * wienerMaxBetween (partialDkPrime k) (tkSetY k) (tkSpineTail k) + 3 * k = k ^ 2 := by
  rw [wienerMaxBetween_def, tkSetY_def, Finset.sum_singleton, tkSpineTail_def,
    Finset.sum_image (fun _ _ _ _ h ↦ TkVert.w.inj h), Finset.sum_filter]
  have hpt : ∀ j : Fin k,
      (if 3 ≤ j.1 then
        max ((partialDkPrime k).dist .y (.w j)) ((partialDkPrime k).dist (.w j) .y) else 0) =
      if 3 ≤ j.1 then j.1 - 1 else 0 := fun j ↦ by
    split_ifs with hj
    · have hyw2 : (partialDkPrime k).toDigraph.Adj .y (.w ⟨2, by omega⟩) :=
        .inl (by simp [partialDkPrimeDigonRel_def])
      have hw2j := reflTransGen_spine_step_local (R := (partialDkPrime k).toDigraph.Adj)
        (fun _ _ h ↦ .inr h) (j.1 - 2) 2 (by omega) (by omega)
      have heq : (⟨2 + (j.1 - 2), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      have hrch : ReflTransGen (partialDkPrime k).toDigraph.Adj .y (.w j) :=
        ReflTransGen.head hyw2 (heq ▸ hw2j)
      rw [partialOrientation_max_dist_eq_treeTk hk (.inl hrch), SimpleGraph.dist_comm,
        treeTk_dist_w_y hk, natDist_def]
      omega
    · rfl
  simp_rw [hpt]
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
    fun j _ ↦ (by split_ifs <;> omega :
      (if 3 ≤ j.1 then j.1 - 1 else 0) + 1 + (if j.1 = 2 then 1 else 0) =
        j.1 + (if j.1 = 0 then 1 else 0))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_fin_ite_eq_local (by omega : 2 < k), sum_fin_ite_eq_local (by omega : 0 < k)] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  linarith [two_mul_sum_fin_val_local k]

private lemma wienerMaxBetween_partialDkPrime_tkSetX_tkSpineTail {k : ℕ} (hk : 3 ≤ k) :
    2 * wienerMaxBetween (partialDkPrime k) (tkSetX k) (tkSpineTail k) + 90 =
      5 * k ^ 2 + 15 * k := by
  rw [wienerMaxBetween_comm, wienerMaxBetween_def, tkSpineTail_def,
    Finset.sum_image (fun _ _ _ _ h ↦ TkVert.w.inj h), Finset.sum_filter]
  have hpt : ∀ j : Fin k,
      (if 3 ≤ j.1 then
        ∑ b ∈ tkSetX k,
          max ((partialDkPrime k).dist (.w j) b) ((partialDkPrime k).dist b (.w j)) else 0) =
      if 3 ≤ j.1 then 5 * j.1 + 10 else 0 := fun j ↦ by
    split_ifs with hj
    · rw [tkSetX_def, Finset.sum_image (fun _ _ _ _ h ↦ TkVert.x.inj h)]
      have hxr : ∀ r : Fin 5,
          max ((partialDkPrime k).dist (.w j) (.x r))
            ((partialDkPrime k).dist (.x r) (.w j)) = j.1 + r.1 := fun r ↦ by
        have hrx0 := partialDkPrime_reach_x_bwd (k := k) r.1 0 (by simp [r.2])
        have heq_r : (⟨0 + r.1, by simp [r.2]⟩ : Fin 5) = r := Fin.ext (by simp)
        have hx0w1 : (partialDkPrime k).toDigraph.Adj (.x 0) (.w ⟨1, by omega⟩) :=
          .inl (by simp [partialDkPrimeDigonRel_def])
        have hw1j := reflTransGen_spine_step_local (R := (partialDkPrime k).toDigraph.Adj)
          (fun _ _ h ↦ .inr h) (j.1 - 1) 1 (by omega) (by omega)
        have heq_j : (⟨1 + (j.1 - 1), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
        have hrch : ReflTransGen (partialDkPrime k).toDigraph.Adj (.x r) (.w j) :=
          (heq_r ▸ hrx0).trans (ReflTransGen.head hx0w1 (heq_j ▸ hw1j))
        rw [partialOrientation_max_dist_eq_treeTk hk (.inr hrch), treeTk_dist_w_x hk, natDist_def]
        omega
      simp_rw [hxr]; rw [Fin.sum_univ_five]; dsimp; omega
    · rfl
  simp_rw [hpt]
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
    fun j _ ↦ (by split_ifs <;> omega :
      (if 3 ≤ j.1 then 5 * j.1 + 10 else 0) +
        (10 * (if j.1 = 0 then 1 else 0) + 15 * (if j.1 = 1 then 1 else 0) +
          20 * (if j.1 = 2 then 1 else 0)) = 5 * j.1 + 10)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_fin_ite_eq_local (by omega : 0 < k),
    sum_fin_ite_eq_local (by omega : 1 < k), sum_fin_ite_eq_local (by omega : 2 < k)] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  linarith [two_mul_sum_fin_val_local k]

private lemma wienerMaxBetween_partialDkPrime_tkSetU_x4 {k : ℕ} (hk : 3 ≤ k) (hdvd : 3 ∣ k) :
    9 * wienerMaxBetween (partialDkPrime k) (tkSetU k) {.x 4} = 7 * k ^ 2 := by
  rw [wienerMaxBetween_def, tkSetU_def,
    Finset.sum_image (fun _ _ _ _ h ↦ TkVert.u.inj h)]
  have hpt : ∀ i : Fin (k ^ 2 / 9),
      (∑ b ∈ ({.x 4} : Finset (TkVert k)),
        max ((partialDkPrime k).dist (.u i) b) ((partialDkPrime k).dist b (.u i))) = 7 := fun i ↦ by
    rw [Finset.sum_singleton, partialDkPrime_dist_u_x hk, partialDkPrime_dist_x_u,
      max_eq_left (Nat.zero_le _)]; rfl
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨q, rfl⟩ := hdvd
  have hm : (3 * q) ^ 2 / 9 = q ^ 2 := by
    rw [show (3 * q) ^ 2 = q ^ 2 * 9 by ring, Nat.mul_div_cancel _ (by positivity)]
  rw [hm]; ring

/-- **Claim 4 (first edge, repaired for $k \ge 27$)** (`main.tex` lines 468–480): for $k \ge 27$
divisible by $3$, every orientation $D$ of $T_k$ extending $D_k'$ with $W(D) \ge W(D_k)$ satisfies
$\overrightarrow{w_2 x_1} \in E(D)$. -/
theorem claim4_adj_w1_x0 {k : ℕ} (hk : 27 ≤ k) (hdvd : 3 ∣ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k))
    (hD : (MixedGraph.ofOrientedDigraph D hDT.isOriented).IsPartialOrientationOf
      (partialDkPrime k))
    (hW : (orientDk k).wienerIndex ≤ D.wienerIndex) :
    D.Adj (.w ⟨1, by omega⟩) (.x 0) := by
  by_contra hnot
  have hadj_w1x0 : (treeTk k).Adj (.w ⟨1, by omega⟩) (.x 0) := by
    simp [treeTk_adj, orientDkAdj_def]
  have hxw : D.Adj (.x 0) (.w ⟨1, by omega⟩) := (hDT.adj_or_adj_of_adj hadj_w1x0).resolve_left hnot
  have hw01 : D.Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩) :=
    hD.arc_of_arc (by simp [partialDkPrimeArc_def])
  have hw23 : D.Adj (.w ⟨2, by omega⟩) (.w ⟨3, by omega⟩) :=
    hD.arc_of_arc (by simp [partialDkPrimeArc_def])
  have hT := treeTk_isTree (by omega : 3 ≤ k)
  have hP1 := partialDkPrime_isPartialOrientationOf k
  let A₁ : Finset (TkVert k) := insert (.w ⟨0, by omega⟩) (tkSetU k)
  have hd₁ : Disjoint A₁ (tkSetX k) :=
    Finset.disjoint_insert_left.mpr ⟨by simp, disjoint_tkSetU_tkSetX k⟩
  have hno₁ : ∀ a ∈ A₁, ∀ b ∈ tkSetX k,
      ¬ ReflTransGen D.Adj a b ∧ ¬ ReflTransGen D.Adj b a := by
    intro a ha b hb
    rcases mem_tkSetX_iff.mp hb with ⟨r, rfl⟩
    have ha_notX : ¬ tkInBranchX k a := by
      rcases Finset.mem_insert.mp ha with rfl | haU
      · simp [tkInBranchX]
      · rcases mem_tkSetU_iff.mp haU with ⟨i, rfl⟩; simp [tkInBranchX]
    have ha_left0 : tkLeftOfSpineEdge k 0 a := by
      rcases Finset.mem_insert.mp ha with rfl | haU
      · simp [tkLeftOfSpineEdge]
      · rcases mem_tkSetU_iff.mp haU with ⟨i, rfl⟩; trivial
    exact ⟨not_reflTransGen_to_branchX (by omega) hDT hxw ha_notX trivial,
      not_reflTransGen_spine_right_to_left (m := 0) (by omega) hDT hw01 ha_left0
        (by simp [tkLeftOfSpineEdge])⟩
  have hadj_yw2 : (treeTk k).Adj .y (.w ⟨2, by omega⟩) := by simp [treeTk_adj, orientDkAdj_def]
  have hWP := wienerMax_partialDkPrime (by omega) hdvd
  have hWDk := wienerIndex_orientDk (by omega) hdvd
  have hcut1 := wienerMaxBetween_partialDkPrime_insert_w0_tkSetU_tkSetX (by omega) hdvd
  rcases hDT.adj_or_adj_of_adj hadj_yw2 with hyw | hwy
  · -- Subcase 4a(i): `y → w 2` disconnects `tkSetU k` from `{y}`.
    have hno₂ : ∀ a ∈ tkSetU k, ∀ b ∈ tkSetY k,
        ¬ ReflTransGen D.Adj a b ∧ ¬ ReflTransGen D.Adj b a := by
      intro a ha b hb
      rcases mem_tkSetU_iff.mp ha with ⟨i, rfl⟩
      rcases mem_tkSetY_iff.mp hb with rfl
      exact ⟨not_reflTransGen_to_y (by omega) hDT hyw (by simp),
        not_reflTransGen_spine_right_to_left (m := 0) (by omega) hDT hw01 trivial
          (by simp [tkLeftOfSpineEdge])⟩
    have hpair : ∀ a₁ ∈ A₁, ∀ b₁ ∈ tkSetX k, ∀ a₂ ∈ tkSetU k, ∀ b₂ ∈ tkSetY k,
        (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (b₂, a₂) := by
      intro a₁ ha₁ b₁ hb₁ a₂ _ b₂ hb₂
      rcases mem_tkSetY_iff.mp hb₂ with rfl
      have hb₁_ne : b₁ ≠ .y := fun h ↦ Finset.disjoint_left.mp (disjoint_tkSetX_tkSetY k) hb₁
        (mem_tkSetY_iff.mpr h)
      have ha₁_ne : a₁ ≠ .y := by
        rcases Finset.mem_insert.mp ha₁ with rfl | haU
        · simp
        · rcases mem_tkSetU_iff.mp haU with ⟨i, rfl⟩; simp
      exact ⟨fun h ↦ hb₁_ne (Prod.mk.inj h).2, fun h ↦ ha₁_ne (Prod.mk.inj h).1⟩
    have hbound := wienerMax_add_two_wienerMaxBetween_le hT hP1 hD hd₁ (disjoint_tkSetU_tkSetY k)
      hpair (no_mixed_paths_of_no_paths hDT.isOriented hno₁)
      (no_mixed_paths_of_no_paths hDT.isOriented hno₂)
    rw [wienerMax_orientation_eq_wienerIndex hT hDT] at hbound
    have hcut2 := wienerMaxBetween_partialDkPrime_tkSetU_tkSetY (by omega) hdvd
    have hk27 : 27 * k ≤ k ^ 2 := by nlinarith
    nlinarith
  · -- Subcase 4a(ii): `w 2 → y` disconnects `{y}` from `tkSpineTail k`.
    have hd₂ : Disjoint (tkSetY k) (tkSpineTail k) := by
      rw [tkSetY_def, Finset.disjoint_singleton_left]; simp
    have hno₂ : ∀ a ∈ tkSetY k, ∀ b ∈ tkSpineTail k,
        ¬ ReflTransGen D.Adj a b ∧ ¬ ReflTransGen D.Adj b a := by
      intro a ha b hb
      rcases mem_tkSetY_iff.mp ha with rfl
      rcases mem_tkSpineTail_iff.mp hb with ⟨j, hj, rfl⟩
      exact ⟨not_reflTransGen_from_y (by omega) hDT hwy (by simp),
        not_reflTransGen_spine_right_to_left (m := 2) (by omega) hDT hw23
          (by simp [tkLeftOfSpineEdge]) (by simp only [tkLeftOfSpineEdge]; omega)⟩
    have hpair : ∀ a₁ ∈ A₁, ∀ b₁ ∈ tkSetX k, ∀ a₂ ∈ tkSetY k, ∀ b₂ ∈ tkSpineTail k,
        (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (b₂, a₂) := by
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ _ _
      rcases mem_tkSetY_iff.mp ha₂ with rfl
      have hb₁_ne : b₁ ≠ .y := fun h ↦ Finset.disjoint_left.mp (disjoint_tkSetX_tkSetY k) hb₁
        (mem_tkSetY_iff.mpr h)
      have ha₁_ne : a₁ ≠ .y := by
        rcases Finset.mem_insert.mp ha₁ with rfl | haU
        · simp
        · rcases mem_tkSetU_iff.mp haU with ⟨i, rfl⟩; simp
      exact ⟨fun h ↦ ha₁_ne (Prod.mk.inj h).1, fun h ↦ hb₁_ne (Prod.mk.inj h).2⟩
    have hbound := wienerMax_add_two_wienerMaxBetween_le hT hP1 hD hd₁ hd₂ hpair
      (no_mixed_paths_of_no_paths hDT.isOriented hno₁)
      (no_mixed_paths_of_no_paths hDT.isOriented hno₂)
    rw [wienerMax_orientation_eq_wienerIndex hT hDT] at hbound
    have hcut2 := wienerMaxBetween_partialDkPrime_tkSetY_tkSpineTail (by omega : 3 ≤ k)
    have hk27 : 27 * k ≤ k ^ 2 := by nlinarith
    nlinarith

/-- **Claim 4 (pendant path $X$)** (`main.tex` lines 480–481): for $k \ge 27$ divisible by $3$,
every orientation $D$ of $T_k$ extending $D_k'$ with $W(D) \ge W(D_k)$ orients
$w_2 \to x_1 \to x_2 \to x_3 \to x_4 \to x_5$ and contains a directed $(w_2, x_5)$-path. -/
theorem claim4_x_directed {k : ℕ} (hk : 27 ≤ k) (hdvd : 3 ∣ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k))
    (hD : (MixedGraph.ofOrientedDigraph D hDT.isOriented).IsPartialOrientationOf
      (partialDkPrime k))
    (hW : (orientDk k).wienerIndex ≤ D.wienerIndex) :
    (∀ r₁ r₂ : Fin 5, r₁.1 + 1 = r₂.1 → D.Adj (.x r₁) (.x r₂)) ∧
      ReflTransGen D.Adj (.w ⟨1, by omega⟩) (.x 4) := by
  have hwx : D.Adj (.w ⟨1, by omega⟩) (.x 0) := claim4_adj_w1_x0 hk hdvd hDT hD hW
  have hall : ∀ r₁ r₂ : Fin 5, r₁.1 + 1 = r₂.1 → D.Adj (.x r₁) (.x r₂) := by
    intro r₁ r₂ hr
    by_contra hnot
    have hadj : (treeTk k).Adj (.x r₁) (.x r₂) := by simp [treeTk_adj, orientDkAdj_def, hr]
    have hbwd : D.Adj (.x r₂) (.x r₁) := (hDT.adj_or_adj_of_adj hadj).resolve_left hnot
    have hm : r₁.1 + 1 < 5 := hr ▸ r₂.2
    have hbwd' : D.Adj (.x ⟨r₁.1 + 1, hm⟩) (.x ⟨r₁.1, r₁.2⟩) := by
      have heq2 : (⟨r₁.1 + 1, hm⟩ : Fin 5) = r₂ := Fin.ext hr
      exact heq2 ▸ hbwd
    have hw01 : D.Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩) :=
      hD.arc_of_arc (by simp [partialDkPrimeArc_def])
    have hw12 : D.Adj (.w ⟨1, by omega⟩) (.w ⟨2, by omega⟩) :=
      hD.arc_of_arc (by simp [partialDkPrimeArc_def])
    have hT := treeTk_isTree (by omega : 3 ≤ k)
    have hP1 := partialDkPrime_isPartialOrientationOf k
    have hd₁ : Disjoint (tkSetX k) (tkSpineTail k) := by
      refine Disjoint.mono_right (fun v hv ↦ ?_) (disjoint_tkSetW_tkSetX k).symm
      rcases mem_tkSpineTail_iff.mp hv with ⟨j, _, rfl⟩
      exact mem_tkSetW_iff.mpr ⟨j, rfl⟩
    have hd₂ : Disjoint (tkSetU k) ({.x 4} : Finset (TkVert k)) := by
      rw [Finset.disjoint_singleton_right]; simp
    have hno₁ : ∀ a ∈ tkSetX k, ∀ b ∈ tkSpineTail k,
        ¬ ReflTransGen D.Adj a b ∧ ¬ ReflTransGen D.Adj b a := by
      intro a ha b hb
      rcases mem_tkSetX_iff.mp ha with ⟨r, rfl⟩
      rcases mem_tkSpineTail_iff.mp hb with ⟨j, hj, rfl⟩
      exact ⟨not_reflTransGen_from_branchX (by omega) hDT hwx trivial (by simp [tkInBranchX]),
        not_reflTransGen_spine_right_to_left (m := 1) (by omega) hDT hw12
          (by simp [tkLeftOfSpineEdge]) (by simp only [tkLeftOfSpineEdge]; omega)⟩
    have hno₂ : ∀ a ∈ tkSetU k, ∀ b ∈ ({.x 4} : Finset (TkVert k)),
        ¬ ReflTransGen D.Adj a b ∧ ¬ ReflTransGen D.Adj b a := by
      intro a ha b hb
      rcases mem_tkSetU_iff.mp ha with ⟨i, rfl⟩
      rcases Finset.mem_singleton.mp hb with rfl
      exact ⟨not_reflTransGen_to_branchXAfter hm hDT hbwd' (by simp [tkInBranchXAfter])
          (by simp only [tkInBranchXAfter]; change r₁.1 < 4; omega),
        not_reflTransGen_spine_right_to_left (m := 0) (by omega) hDT hw01 trivial
          (by simp [tkLeftOfSpineEdge])⟩
    have hpair : ∀ a₁ ∈ tkSetX k, ∀ b₁ ∈ tkSpineTail k, ∀ a₂ ∈ tkSetU k,
        ∀ b₂ ∈ ({.x 4} : Finset (TkVert k)),
        (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁, b₁) ≠ (b₂, a₂) := by
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ _ _
      have ha₂_notX : a₂ ∉ tkSetX k := Finset.disjoint_left.mp (disjoint_tkSetU_tkSetX k) ha₂
      have ha₂_notT : a₂ ∉ tkSpineTail k :=
        Finset.disjoint_left.mp (disjoint_tkSetU_tkSpineTail k) ha₂
      exact ⟨fun h ↦ ha₂_notX ((Prod.mk.inj h).1 ▸ ha₁),
        fun h ↦ ha₂_notT ((Prod.mk.inj h).2 ▸ hb₁)⟩
    have hbound := wienerMax_add_two_wienerMaxBetween_le hT hP1 hD hd₁ hd₂ hpair
      (no_mixed_paths_of_no_paths hDT.isOriented hno₁)
      (no_mixed_paths_of_no_paths hDT.isOriented hno₂)
    rw [wienerMax_orientation_eq_wienerIndex hT hDT] at hbound
    have hWP := wienerMax_partialDkPrime (by omega) hdvd
    have hWDk := wienerIndex_orientDk (by omega) hdvd
    have hcut1 := wienerMaxBetween_partialDkPrime_tkSetX_tkSpineTail (by omega : 3 ≤ k)
    have hcut2 := wienerMaxBetween_partialDkPrime_tkSetU_x4 (by omega) hdvd
    have hk2 : 27 ^ 2 ≤ k ^ 2 := by nlinarith
    nlinarith
  refine ⟨hall, ?_⟩
  exact ReflTransGen.head hwx
    (ReflTransGen.head (hall 0 1 rfl)
      (ReflTransGen.head (hall 1 2 rfl)
        (ReflTransGen.head (hall 2 3 rfl) (.single (hall 3 4 rfl)))))

/-- **Claim 4 ($D_k''$ reduction)** (`main.tex` line 484): for $k \ge 27$ divisible by $3$, every
orientation $D$ of $T_k$ extending $D_k'$ with $W(D) \ge W(D_k)$ embeds as a partial orientation of
`partialDkDoublePrime k` ($D_k''$). -/
theorem claim4_isPartialOrientationOf_doublePrime {k : ℕ} (hk : 27 ≤ k) (hdvd : 3 ∣ k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hD : (MixedGraph.ofOrientedDigraph D hDT.isOriented).IsPartialOrientationOf
      (partialDkPrime k))
    (hW : (orientDk k).wienerIndex ≤ D.wienerIndex) :
    (MixedGraph.ofOrientedDigraph D hDT.isOriented).IsPartialOrientationOf
      (partialDkDoublePrime k) := by
  have hwx := claim4_adj_w1_x0 hk hdvd hDT hD hW
  have hx := (claim4_x_directed hk hdvd hDT hD hW).1
  rw [MixedGraph.isPartialOrientationOf_iff, MixedGraph.underlyingGraph_ofOrientedDigraph, hDT.2,
    partialDkDoublePrime_underlyingGraph]
  refine ⟨rfl, fun _ _ hd ↦ False.elim hd, fun a b ha ↦ ?_⟩
  cases a <;> cases b <;> simp only [partialDkDoublePrime_arc, partialDkDoublePrimeArc_def] at ha
  · exact hD.arc_of_arc (by simp [partialDkPrimeArc_def, ha])
  · exact hD.arc_of_arc (by simp [partialDkPrimeArc_def, ha])
  · rename_i j r
    rw [MixedGraph.ofOrientedDigraph_arc, show j = ⟨1, by omega⟩ from Fin.ext ha.1,
      show r = 0 from Fin.ext ha.2]
    exact hwx
  · rename_i r₁ r₂
    exact hx r₁ r₂ ha

/-- **Claim 5 (from $D_k''$)** (`main.tex` lines 485–499): for $k \ge 33$ divisible by $3$, every
orientation $D$ of $T_k$ extending $D_k''$ with $W(D) \ge W(D_k)$ equals `orientDk k`. -/
theorem claim5_eq_orientDk_of_doublePrime {k : ℕ} (hk : 33 ≤ k) (hdvd : 3 ∣ k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hD : (MixedGraph.ofOrientedDigraph D hDT.isOriented).IsPartialOrientationOf
      (partialDkDoublePrime k))
    (hW : (orientDk k).wienerIndex ≤ D.wienerIndex) :
    D = orientDk k := by
  rcases eq_orientDk_or_orientDkTriplePrime_of_partialDkDoublePrime (by omega) hDT hD with rfl | rfl
  · rfl
  · exact absurd hW (not_le.mpr (wienerIndex_orientDkTriplePrime_lt_orientDk hk hdvd))

/-- **Claim 5** (`main.tex` lines 482–499): for $k \ge 33$ divisible by $3$, every orientation $D$
of $T_k$ extending $D_k'$ with $W(D) \ge W(D_k)$ equals `orientDk k`. -/
theorem claim5_eq_orientDk {k : ℕ} (hk : 33 ≤ k) (hdvd : 3 ∣ k) {D : Digraph (TkVert k)}
    (hDT : D.IsOrientationOf (treeTk k))
    (hD : (MixedGraph.ofOrientedDigraph D hDT.isOriented).IsPartialOrientationOf
      (partialDkPrime k))
    (hW : (orientDk k).wienerIndex ≤ D.wienerIndex) :
    D = orientDk k :=
  claim5_eq_orientDk_of_doublePrime hk hdvd hDT
    (claim4_isPartialOrientationOf_doublePrime (by omega) hdvd hDT hD hW) hW

/-! ### 4. Theorem 2 (`theo:counter-example-to-Conjecture1`) and Corollaries -/

private lemma eq_orientDk_of_max_and_adj_w0_w1 {k : ℕ} (hk : 33 ≤ k) (hdvd : 3 ∣ k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hmax : ∀ D' : Digraph (TkVert k), D'.IsOrientationOf (treeTk k) →
      D'.wienerIndex ≤ D.wienerIndex)
    (hw01 : D.Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩)) :
    D = orientDk k := by
  have hW : (orientDk k).wienerIndex ≤ D.wienerIndex :=
    hmax (orientDk k) (orientDk_isOrientationOf k)
  obtain ⟨hw12, hw23⟩ := claim1_adj_w0_w3 (by omega) hdvd hDT hw01 hW
  have hspine := claim2_spine_directed_of_max (by omega) hDT hmax hw01 hw12 hw23
  have hu := claim3_u_directed_to_w0_of_max (by omega) hDT hmax hspine
  have hP := isPartialOrientationOf_partialDkPrime_of_spine_and_u (by omega) hDT hspine hu
  exact claim5_eq_orientDk hk hdvd hDT hP hW

private lemma eq_orientDk_or_reverse_of_max {k : ℕ} (hk : 33 ≤ k) (hdvd : 3 ∣ k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hmax : ∀ D' : Digraph (TkVert k), D'.IsOrientationOf (treeTk k) →
      D'.wienerIndex ≤ D.wienerIndex) :
    D = orientDk k ∨ D = (orientDk k).reverse := by
  have hadj01 : (treeTk k).Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩) := by
    simp [treeTk_adj, orientDkAdj_def]
  rcases hDT.adj_or_adj_of_adj hadj01 with hw01 | hw10
  · exact .inl (eq_orientDk_of_max_and_adj_w0_w1 hk hdvd hDT hmax hw01)
  · right
    have hrevT : D.reverse.IsOrientationOf (treeTk k) :=
      Digraph.isOrientationOf_reverse_iff.mpr hDT
    have hrev_max : ∀ D' : Digraph (TkVert k), D'.IsOrientationOf (treeTk k) →
        D'.wienerIndex ≤ D.reverse.wienerIndex := by
      rw [Digraph.wienerIndex_reverse]; exact hmax
    have heq := eq_orientDk_of_max_and_adj_w0_w1 hk hdvd hrevT hrev_max hw10
    exact Digraph.reverse_injective (by rw [Digraph.reverse_reverse, heq])

/-- **Theorem 2 (explicit $k \ge 33$ form)** (`main.tex` lines 390–398): for every multiple $k$
of $3$ with $k \ge 33$ and
every orientation $D$ of $T_k$, $W(D) \le W(D_k)$, with equality if and only if $D = D_k$ or
$D = D_k^{\mathrm{rev}}$. -/
theorem orientDk_maximal_and_unique {k : ℕ} (hk : 33 ≤ k) (hdvd : 3 ∣ k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k)) :
    D.wienerIndex ≤ (orientDk k).wienerIndex ∧
      (D.wienerIndex = (orientDk k).wienerIndex ↔
        D = orientDk k ∨ D = (orientDk k).reverse) := by
  obtain ⟨D_max, hD_maxT, hmax⟩ := exists_max_wienerIndex_orientation_treeTk k
  have hmax_eq : D_max.wienerIndex = (orientDk k).wienerIndex := by
    rcases eq_orientDk_or_reverse_of_max hk hdvd hD_maxT hmax with rfl | rfl
    · rfl
    · exact Digraph.wienerIndex_reverse _
  have hle : D.wienerIndex ≤ (orientDk k).wienerIndex := hmax_eq ▸ hmax D hDT
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hor ↦ ?_⟩⟩
  · refine eq_orientDk_or_reverse_of_max hk hdvd hDT fun D' hD' ↦ ?_
    rw [heq, ← hmax_eq]; exact hmax D' hD'
  · rcases hor with rfl | rfl
    · rfl
    · exact Digraph.wienerIndex_reverse _

/-- Unconditional spine-direction corollary of Claims 1–2 for $k \ge 33$ divisible by $3$: any
orientation $D$ of $T_k$ with $W(D) \ge W(D_k)$ orients the spine monotonically in one of the two
directions. -/
theorem claim1_spine_directed_or_reversed {k : ℕ} (hk : 33 ≤ k) (hdvd : 3 ∣ k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hW : (orientDk k).wienerIndex ≤ D.wienerIndex) :
    (∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → D.Adj (.w j₁) (.w j₂)) ∨
      (∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → D.Adj (.w j₂) (.w j₁)) := by
  obtain ⟨hle, hiff⟩ := orientDk_maximal_and_unique hk hdvd hDT
  rcases hiff.mp (le_antisymm hle hW) with rfl | rfl
  · exact .inl fun _ _ h ↦ h
  · exact .inr fun _ _ h ↦ h

/-- Unconditional leaf-orientation corollary of Claim 3 for $k \ge 33$ divisible by $3$: any
orientation $D$ of $T_k$ with forward spine and $W(D) \ge W(D_k)$ orients every $u_i \in U$ into
$w_1$. -/
theorem claim2_u_directed_to_w0 {k : ℕ} (hk : 33 ≤ k) (hdvd : 3 ∣ k)
    {D : Digraph (TkVert k)} (hDT : D.IsOrientationOf (treeTk k))
    (hspine : ∀ j₁ j₂ : Fin k, j₁.1 + 1 = j₂.1 → D.Adj (.w j₁) (.w j₂))
    (hW : (orientDk k).wienerIndex ≤ D.wienerIndex) :
    ∀ i : Fin (k ^ 2 / 9), D.Adj (.u i) (.w ⟨0, by omega⟩) := by
  obtain ⟨hle, hiff⟩ := orientDk_maximal_and_unique hk hdvd hDT
  rcases hiff.mp (le_antisymm hle hW) with rfl | rfl
  · exact fun _ ↦ rfl
  · have hw01 : (orientDk k).reverse.Adj (.w ⟨0, by omega⟩) (.w ⟨1, by omega⟩) :=
      hspine _ _ rfl
    rw [Digraph.reverse_adj] at hw01
    simp [orientDkAdj_def] at hw01

/-- **Theorem 2** (`main.tex` lines 390–398):
there exists $K_0 \in \mathbb{N}$ (specifically $K_0 = 33$) such that for every multiple $k \ge K_0$
of $3$ and every orientation $D$ of $T_k$, $W(D) \le W(D_k)$, with equality if and only if
$D = D_k$ or $D$ is the converse of $D_k$. -/
theorem theo_counterexample_to_conjecture1 :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → 3 ∣ k → ∀ D : Digraph (TkVert k),
      D.IsOrientationOf (treeTk k) →
        D.wienerIndex ≤ (orientDk k).wienerIndex ∧
          (D.wienerIndex = (orientDk k).wienerIndex ↔
            D = orientDk k ∨ D = (orientDk k).reverse) :=
  ⟨33, fun _ hk hdvd _ hDT ↦ orientDk_maximal_and_unique hk hdvd hDT⟩

/-! ### 5. Explicit 160-Vertex Counterexample ($k = 33$) and Disproof of Conjecture 1 -/

private def digraphMapEquiv {V W : Type*} (e : V ≃ W) (D : Digraph V) : Digraph W where
  Adj x y := D.Adj (e.symm x) (e.symm y)

private def digraphIsoMapEquiv {V W : Type*} (e : V ≃ W) (D : Digraph V) :
    D.Iso (digraphMapEquiv e D) where
  toEquiv := e
  map_rel_iff' := by simp [digraphMapEquiv]

private lemma isTree_comap_equiv {V W : Type*} [Finite V] [Finite W] {T : SimpleGraph V}
    (hT : T.IsTree) (e : V ≃ W) : (T.comap e.symm).IsTree := by
  let φ : T ≃g T.comap e.symm := ⟨e, by simp⟩
  rw [SimpleGraph.isTree_iff_connected_and_card] at hT ⊢
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable] at hT ⊢
    obtain ⟨v₀, hv₀⟩ := hT.1
    refine ⟨e v₀, fun w ↦ ?_⟩
    obtain ⟨p⟩ := hv₀ (e.symm w)
    exact ⟨(p.map φ.toHom).copy (show φ.toHom v₀ = e v₀ from rfl)
      (show φ.toHom (e.symm w) = w from e.apply_symm_apply w)⟩
  · rw [Nat.card_congr e.symm, Nat.card_congr φ.symm.mapEdgeSet]
    exact hT.2

private lemma isOrientationOf_digraphMapEquiv {V W : Type*} {T : SimpleGraph V} {D : Digraph V}
    (hDT : D.IsOrientationOf T) (e : V ≃ W) :
    (digraphMapEquiv e D).IsOrientationOf (T.comap e.symm) := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨(digraphIsoMapEquiv e D).isOriented_iff.mp hDT.isOriented, ?_⟩
  ext x y
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.comap_adj, ← hDT.2,
    Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, e.symm.injective.ne_iff]
  rfl

private lemma transport_counterexample {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} (hT : T.IsTree) {D : Digraph V} (hDT : D.IsOrientationOf T)
    (hmax : ∀ D' : Digraph V, D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex)
    (hcore : ¬ D.HasCoreVertex) (e : V ≃ W) :
    (T.comap e.symm).IsTree ∧
      (digraphMapEquiv e D).IsOrientationOf (T.comap e.symm) ∧
      (∀ D' : Digraph W, D'.IsOrientationOf (T.comap e.symm) →
        D'.wienerIndex ≤ (digraphMapEquiv e D).wienerIndex) ∧
      ¬ (digraphMapEquiv e D).HasCoreVertex := by
  refine ⟨isTree_comap_equiv hT e, isOrientationOf_digraphMapEquiv hDT e, fun D' hD' ↦ ?_,
    fun hc ↦ hcore ((digraphIsoMapEquiv e D).hasCoreVertex_iff.mpr hc)⟩
  have hD₀ : (digraphMapEquiv e.symm D').IsOrientationOf T := by
    have h := isOrientationOf_digraphMapEquiv hD' e.symm
    have hG : (T.comap e.symm).comap e.symm.symm = T := by ext u v; simp
    rwa [hG] at h
  rw [(digraphIsoMapEquiv e.symm D').wienerIndex_eq, ← (digraphIsoMapEquiv e D).wienerIndex_eq]
  exact hmax _ hD₀

/-- At $k = 33$, the counterexample tree $T_{33}$ has $33^2 / 9 + 33 + 6 = 160$ vertices. -/
theorem card_tkVert_33 : Fintype.card (TkVert 33) = 160 := by
  rw [card_tkVert]; norm_num

/-- Explicit $160$-vertex counterexample (`k = 33`) on `Fin 160` refuting the Knor–Škrekovski–Tepeh
Core-Vertex Conjecture (`main.tex` lines 502–505). -/
theorem counterexample_fin_160 :
    ∃ (T : SimpleGraph (Fin 160)) (D : Digraph (Fin 160)),
      T.IsTree ∧ D.IsOrientationOf T ∧
        (∀ D' : Digraph (Fin 160), D'.IsOrientationOf T → D'.wienerIndex ≤ D.wienerIndex) ∧
        ¬ D.HasCoreVertex := by
  let e : TkVert 33 ≃ Fin 160 := Fintype.equivFinOfCardEq card_tkVert_33
  obtain ⟨hT, hDT, hmax, hcore⟩ := transport_counterexample
    (treeTk_isTree (by omega : 3 ≤ 33))
    (orientDk_isOrientationOf 33)
    (fun D' hD' ↦ (orientDk_maximal_and_unique (le_refl 33) ⟨11, rfl⟩ hD').1)
    (orientDk_not_hasCoreVertex (by omega : 3 ≤ 33)) e
  exact ⟨_, _, hT, hDT, hmax, hcore⟩

/-- **Disproof of Conjecture 1** (`knorSkrekovskiTepehConjecture`, `main.tex` lines 126–130,
502–505): there exists a finite nonempty tree possessing a Wiener-index-maximizing orientation with
no core vertex. -/
theorem not_knorSkrekovskiTepehConjecture : ¬ knorSkrekovskiTepehConjecture := by
  intro hconj
  obtain ⟨T, D, hT, hDT, hmax, hcore⟩ := counterexample_fin_160
  exact hcore (hconj 160 T hT ⟨0⟩ D hDT hmax)

/-- Universe-polymorphic disproof of Conjecture 1 (`knorSkrekovskiTepehConjectureUniv`) in every
universe `u`, witnessed on `ULift.{u} (TkVert 33)`. -/
theorem not_knorSkrekovskiTepehConjectureUniv : ¬ knorSkrekovskiTepehConjectureUniv.{u} := by
  intro hconj
  let e : TkVert 33 ≃ ULift.{u} (TkVert 33) := Equiv.ulift.symm
  obtain ⟨hT, hDT, hmax, hcore⟩ := transport_counterexample
    (treeTk_isTree (by omega : 3 ≤ 33))
    (orientDk_isOrientationOf 33)
    (fun D' hD' ↦ (orientDk_maximal_and_unique (le_refl 33) ⟨11, rfl⟩ hD').1)
    (orientDk_not_hasCoreVertex (by omega : 3 ≤ 33)) e
  exact hcore (hconj (ULift.{u} (TkVert 33)) _ hT _ hDT hmax)

/-- Disproof of the equivalent zig-zag formulation of Conjecture 1
(`knorSkrekovskiTepehZigZagFormulation`, `main.tex` lines 180–187, 502–505). -/
theorem not_knorSkrekovskiTepehZigZagFormulation : ¬ knorSkrekovskiTepehZigZagFormulation :=
  knorSkrekovskiTepehConjecture_iff_zigZag.not.mp not_knorSkrekovskiTepehConjecture

end Papers.arxiv_2209_08946
