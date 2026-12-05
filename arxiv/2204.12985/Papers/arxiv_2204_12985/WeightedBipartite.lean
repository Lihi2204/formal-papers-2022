module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Weighted Bipartite Graphs, Perfect Matchings, and Permanents (Section 4)

This module formalizes the weighted bipartite graphs $G_d = (N, E, w)$, their perfect matchings
(via Mathlib's `SimpleGraph.Subgraph.IsPerfectMatching`), and the graph-theoretic identity equating
the sum of perfect-matching edge-weight products to the matrix permanent from Section 4 of de
Felice and Coecke (`main.tex`, lines 578–624).

## Main definitions

* `Papers.arxiv_2204_12985.WeightedBipartiteGraph`: complex-weighted undirected bipartite graph
  $G = (N, E, w)$ on $\mathrm{Fin}\,p \oplus \mathrm{Fin}\,q$, with underlying simple graph
  `WeightedBipartiteGraph.graph` and edge weight `WeightedBipartiteGraph.edgeWeight`.
* `Papers.arxiv_2204_12985.PerfectMatching`: subtype of perfect matchings
  `SimpleGraph.Subgraph.IsPerfectMatching` of `G.graph`.
* `Papers.arxiv_2204_12985.matchingWeight`, `perfectMatchingWeightSum`: product of edge weights
  $\prod_{e \in M} w_e$ and sum over all perfect matchings $\sum_M \prod_{e \in M} w_e$.
* `Papers.arxiv_2204_12985.perfectMatchingEquivPerm`: bijection between perfect matchings of a
  square weighted bipartite graph and support permutations $\sigma \in S_p$.

## Main results

* `Papers.arxiv_2204_12985.isEmpty_perfectMatching_of_ne`,
  `Papers.arxiv_2204_12985.perfectMatchingWeightSum_eq_zero_of_ne`: unbalanced bipartite graphs
  ($p \ne q$) admit no perfect matchings.
* `Papers.arxiv_2204_12985.perfectMatchingWeightSum_eq_permanent`: for any square $p \times p$
  weighted bipartite graph $G$, $\sum_M \prod_{e \in M} w_e = \mathrm{perm}(w)$
  (`main.tex:622-624`).

## References

* Giovanni de Felice, Bob Coecke, *Quantum Linear Optics via String Diagrams*, QPL 2022,
  arXiv:2204.12985, DOI:10.4204/EPTCS.394.6.
-/

open scoped Matrix

namespace Papers.arxiv_2204_12985

public section

/-- A complex-weighted bipartite graph $G = (N, E, w)$ with left part $\mathrm{Fin}\,p$, right part
$\mathrm{Fin}\,q$, and edge weights $w(i, j) \in \mathbb{C}$ (`main.tex:578-581`). Nonzero weights
determine the undirected edge set $E$. -/
@[ext]
structure WeightedBipartiteGraph (p q : ℕ) where
  /-- Complex weight matrix on $\mathrm{Fin}\,p \times \mathrm{Fin}\,q$. -/
  weight : Matrix (Fin p) (Fin q) ℂ

namespace WeightedBipartiteGraph

/-- Underlying undirected simple graph on $\mathrm{Fin}\,p \oplus \mathrm{Fin}\,q$ whose edges are
the pairs $(i, j)$ with nonzero weight $w(i, j) \ne 0$. -/
def graph {p q : ℕ} (G : WeightedBipartiteGraph p q) : SimpleGraph (Fin p ⊕ Fin q) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => G.weight i j ≠ 0
    | Sum.inr j, Sum.inl i => G.weight i j ≠ 0
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Symmetric edge-weight map on unordered vertex pairs `Sym2 (Fin p ⊕ Fin q)`. -/
@[expose] def edgeWeight {p q : ℕ} (G : WeightedBipartiteGraph p q) :
    Sym2 (Fin p ⊕ Fin q) → ℂ :=
  Sym2.lift ⟨fun u v ↦ match u, v with
    | Sum.inl i, Sum.inr j => G.weight i j
    | Sum.inr j, Sum.inl i => G.weight i j
    | _, _ => 0,
    fun u v ↦ by cases u <;> cases v <;> rfl⟩

@[simp]
theorem edgeWeight_inl_inr {p q : ℕ} (G : WeightedBipartiteGraph p q) (i : Fin p) (j : Fin q) :
    G.edgeWeight s(Sum.inl i, Sum.inr j) = G.weight i j := rfl

@[simp]
theorem edgeWeight_inr_inl {p q : ℕ} (G : WeightedBipartiteGraph p q) (i : Fin p) (j : Fin q) :
    G.edgeWeight s(Sum.inr j, Sum.inl i) = G.weight i j := rfl

end WeightedBipartiteGraph

/-- The type of perfect matchings of a weighted bipartite graph $G$, expressed directly via
Mathlib's `SimpleGraph.Subgraph.IsPerfectMatching` (`main.tex:598-601`). -/
abbrev PerfectMatching {p q : ℕ} (G : WeightedBipartiteGraph p q) : Type :=
  { M : G.graph.Subgraph // M.IsPerfectMatching }

/-- Product of edge weights $\prod_{e \in M} w_e$ over the edges of a subgraph $M$. -/
noncomputable def matchingWeight {p q : ℕ} (G : WeightedBipartiteGraph p q)
    (M : G.graph.Subgraph) : ℂ := by
  classical
  exact ∏ e ∈ M.edgeSet.toFinset, G.edgeWeight e

private lemma finite_subgraph_bipartite {p q : ℕ} (G : WeightedBipartiteGraph p q) :
    Finite G.graph.Subgraph := by
  let emb : G.graph.Subgraph →
      Set (Fin p ⊕ Fin q) × ((Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → Prop) :=
    fun M ↦ (M.verts, M.Adj)
  have hinj : Function.Injective emb := fun _ _ h ↦
    SimpleGraph.Subgraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Finite.of_injective emb hinj

/-- Sum of edge-weight products $\sum_M \prod_{e \in M} w_e$ over all perfect matchings $M$ of the
weighted bipartite graph $G$ (`main.tex:608`). -/
noncomputable def perfectMatchingWeightSum {p q : ℕ} (G : WeightedBipartiteGraph p q) : ℂ :=
  @Finset.sum (PerfectMatching G) ℂ _
    (@Finset.univ (PerfectMatching G)
      (@Fintype.ofFinite _ (@Subtype.finite _ (finite_subgraph_bipartite G) _)))
    (fun M ↦ matchingWeight G M.1)

private lemma perfectMatching_adj_inl_exists {p q : ℕ} {G : WeightedBipartiteGraph p q}
    {M : G.graph.Subgraph} (hM : M.IsPerfectMatching) (i : Fin p) :
    ∃! j : Fin q, M.Adj (Sum.inl i) (Sum.inr j) := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  obtain ⟨w, hw, huniq⟩ := hM (Sum.inl i)
  cases w with
  | inl _ => exact False.elim (M.adj_sub hw)
  | inr j => exact ⟨j, hw, fun j' hj' ↦ Sum.inr.inj (huniq (Sum.inr j') hj')⟩

private lemma perfectMatching_adj_inr_exists {p q : ℕ} {G : WeightedBipartiteGraph p q}
    {M : G.graph.Subgraph} (hM : M.IsPerfectMatching) (j : Fin q) :
    ∃! i : Fin p, M.Adj (Sum.inl i) (Sum.inr j) := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  obtain ⟨w, hw, huniq⟩ := hM (Sum.inr j)
  cases w with
  | inr _ => exact False.elim (M.adj_sub hw)
  | inl i => exact ⟨i, hw.symm, fun i' hi' ↦ Sum.inl.inj (huniq (Sum.inl i') hi'.symm)⟩

/-- A bipartite graph with unequal part sizes $p \ne q$ has no perfect matchings. -/
theorem isEmpty_perfectMatching_of_ne {p q : ℕ} (G : WeightedBipartiteGraph p q) (h : p ≠ q) :
    IsEmpty (PerfectMatching G) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_⟩
  let toFun : Fin p → Fin q := fun i ↦ (perfectMatching_adj_inl_exists hM i).choose
  let invFun : Fin q → Fin p := fun j ↦ (perfectMatching_adj_inr_exists hM j).choose
  have hL : Function.LeftInverse invFun toFun := fun i ↦ by
    have h1 : M.Adj (Sum.inl i) (Sum.inr (toFun i)) :=
      (perfectMatching_adj_inl_exists hM i).choose_spec.1
    exact ((perfectMatching_adj_inr_exists hM (toFun i)).choose_spec.2 i h1).symm
  have hR : Function.RightInverse invFun toFun := fun j ↦ by
    have h1 : M.Adj (Sum.inl (invFun j)) (Sum.inr j) :=
      (perfectMatching_adj_inr_exists hM j).choose_spec.1
    exact ((perfectMatching_adj_inl_exists hM (invFun j)).choose_spec.2 j h1).symm
  have hc := Fintype.card_congr (⟨toFun, invFun, hL, hR⟩ : Fin p ≃ Fin q)
  simp only [Fintype.card_fin] at hc
  exact h hc

/-- For $p \ne q$, the perfect-matching weight sum of a $p \times q$ bipartite graph is zero. -/
theorem perfectMatchingWeightSum_eq_zero_of_ne {p q : ℕ} (G : WeightedBipartiteGraph p q)
    (h : p ≠ q) : perfectMatchingWeightSum G = 0 := by
  unfold perfectMatchingWeightSum
  exact Finset.sum_eq_zero fun M _ ↦ ((isEmpty_perfectMatching_of_ne G h).false M).elim

private def subgraphOfPerm {p : ℕ} (G : WeightedBipartiteGraph p p) (σ : Equiv.Perm (Fin p))
    (hσ : ∀ i, G.weight i (σ i) ≠ 0) : G.graph.Subgraph where
  verts := Set.univ
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => σ i = j
    | Sum.inr j, Sum.inl i => σ i = j
    | _, _ => False
  adj_sub {u v} h := by
    cases u with
    | inl i =>
      cases v with
      | inl _ => exact False.elim h
      | inr j => subst h; exact hσ i
    | inr j =>
      cases v with
      | inl i => subst h; exact hσ i
      | inr _ => exact False.elim h
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩

private lemma subgraphOfPerm_isPerfectMatching {p : ℕ} (G : WeightedBipartiteGraph p p)
    (σ : Equiv.Perm (Fin p)) (hσ : ∀ i, G.weight i (σ i) ≠ 0) :
    (subgraphOfPerm G σ hσ).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  cases v with
  | inl i =>
    refine ⟨Sum.inr (σ i), rfl, fun w hw ↦ ?_⟩
    cases w with
    | inl _ => exact False.elim hw
    | inr j => exact congrArg Sum.inr (Eq.symm hw)
  | inr j =>
    refine ⟨Sum.inl (σ.symm j), σ.apply_symm_apply j, fun w hw ↦ ?_⟩
    cases w with
    | inr _ => exact False.elim hw
    | inl i => exact congrArg Sum.inl ((σ.eq_symm_apply).mpr hw)

/-- Bijection between perfect matchings of a square $p \times p$ weighted bipartite graph and
support permutations $\sigma \in S_p$ with $w(i, \sigma(i)) \ne 0$ for all $i$. -/
noncomputable def perfectMatchingEquivPerm {p : ℕ} (G : WeightedBipartiteGraph p p) :
    PerfectMatching G ≃ { σ : Equiv.Perm (Fin p) // ∀ i, G.weight i (σ i) ≠ 0 } where
  toFun M :=
    let toFun : Fin p → Fin p := fun i ↦ (perfectMatching_adj_inl_exists M.2 i).choose
    let invFun : Fin p → Fin p := fun j ↦ (perfectMatching_adj_inr_exists M.2 j).choose
    let σ : Equiv.Perm (Fin p) :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun i ↦ by
          have h1 : M.1.Adj (Sum.inl i) (Sum.inr (toFun i)) :=
            (perfectMatching_adj_inl_exists M.2 i).choose_spec.1
          exact ((perfectMatching_adj_inr_exists M.2 (toFun i)).choose_spec.2 i h1).symm
        right_inv := fun j ↦ by
          have h1 : M.1.Adj (Sum.inl (invFun j)) (Sum.inr j) :=
            (perfectMatching_adj_inr_exists M.2 j).choose_spec.1
          exact ((perfectMatching_adj_inl_exists M.2 (invFun j)).choose_spec.2 j h1).symm }
    ⟨σ, fun i ↦ M.1.adj_sub (perfectMatching_adj_inl_exists M.2 i).choose_spec.1⟩
  invFun s := ⟨subgraphOfPerm G s.1 s.2, subgraphOfPerm_isPerfectMatching G s.1 s.2⟩
  left_inv M := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · ext v
      simp only [subgraphOfPerm, Set.mem_univ, true_iff]
      exact M.2.2 v
    · funext u v
      apply propext
      cases u with
      | inl i =>
        cases v with
        | inl _ =>
          simp only [subgraphOfPerm, false_iff]
          exact fun h ↦ M.1.adj_sub h
        | inr j =>
          change ((perfectMatching_adj_inl_exists M.2 i).choose = j) ↔
            M.1.Adj (Sum.inl i) (Sum.inr j)
          constructor
          · rintro rfl
            exact (perfectMatching_adj_inl_exists M.2 i).choose_spec.1
          · intro h
            exact ((perfectMatching_adj_inl_exists M.2 i).choose_spec.2 j h).symm
      | inr j =>
        cases v with
        | inr _ =>
          simp only [subgraphOfPerm, false_iff]
          exact fun h ↦ M.1.adj_sub h
        | inl i =>
          change ((perfectMatching_adj_inl_exists M.2 i).choose = j) ↔
            M.1.Adj (Sum.inr j) (Sum.inl i)
          constructor
          · rintro rfl
            exact (perfectMatching_adj_inl_exists M.2 i).choose_spec.1.symm
          · intro h
            exact ((perfectMatching_adj_inl_exists M.2 i).choose_spec.2 j h.symm).symm
  right_inv s := by
    apply Subtype.ext
    ext i
    dsimp only
    have h1 : (subgraphOfPerm G s.1 s.2).Adj (Sum.inl i) (Sum.inr (s.1 i)) := rfl
    exact congrArg Fin.val
      (((perfectMatching_adj_inl_exists (subgraphOfPerm_isPerfectMatching G s.1 s.2) i)
        |>.choose_spec.2 (s.1 i) h1).symm)

private lemma matchingWeight_subgraphOfPerm {p : ℕ} (G : WeightedBipartiteGraph p p)
    (σ : Equiv.Perm (Fin p)) (hσ : ∀ i, G.weight i (σ i) ≠ 0) :
    matchingWeight G (subgraphOfPerm G σ hσ) = ∏ i : Fin p, G.weight i (σ i) := by
  unfold matchingWeight
  classical
  let f : Fin p → Sym2 (Fin p ⊕ Fin p) := fun i ↦ s(Sum.inl i, Sum.inr (σ i))
  have hinj : Function.Injective f := by
    intro i₁ i₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · cases h1
  have hset : (subgraphOfPerm G σ hσ).edgeSet.toFinset = Finset.univ.image f := by
    ext e
    simp only [Set.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    induction e using Sym2.ind with
    | _ u v =>
      change (subgraphOfPerm G σ hσ).Adj u v ↔ ∃ i, s(Sum.inl i, Sum.inr (σ i)) = s(u, v)
      cases u with
      | inl i =>
        cases v with
        | inl _ =>
          simp only [subgraphOfPerm, false_iff, not_exists]
          intro k hk
          rw [Sym2.eq_iff] at hk
          rcases hk with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
        | inr j =>
          simp only [subgraphOfPerm]
          constructor
          · rintro rfl; exact ⟨i, rfl⟩
          · rintro ⟨k, hk⟩
            rw [Sym2.eq_iff] at hk
            rcases hk with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases Sum.inl.inj h1; exact Sum.inr.inj h2
            · cases h1
      | inr j =>
        cases v with
        | inr _ =>
          simp only [subgraphOfPerm, false_iff, not_exists]
          intro k hk
          rw [Sym2.eq_iff] at hk
          rcases hk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        | inl i =>
          simp only [subgraphOfPerm]
          constructor
          · rintro rfl; exact ⟨i, Sym2.eq_swap⟩
          · rintro ⟨k, hk⟩
            rw [Sym2.eq_iff] at hk
            rcases hk with ⟨h1, _⟩ | ⟨h1, h2⟩
            · cases h1
            · cases Sum.inl.inj h1; exact Sum.inr.inj h2
  rw [hset, Finset.prod_image (fun a _ b _ hab ↦ hinj hab)]
  rfl

/-- **Graph-theoretic permanent identity (`main.tex:622-624`)**: the sum of edge-weight products
over all perfect matchings of a square $p \times p$ weighted bipartite graph equals the permanent of
its weight matrix. -/
theorem perfectMatchingWeightSum_eq_permanent {p : ℕ} (G : WeightedBipartiteGraph p p) :
    perfectMatchingWeightSum G = G.weight.permanent := by
  unfold perfectMatchingWeightSum
  classical
  have h1 : @Finset.sum (PerfectMatching G) ℂ _
        (@Finset.univ (PerfectMatching G)
          (@Fintype.ofFinite _ (@Subtype.finite _ (finite_subgraph_bipartite G) _)))
        (fun M ↦ matchingWeight G M.1) =
      ∑ s : { σ : Equiv.Perm (Fin p) // ∀ i, G.weight i (σ i) ≠ 0 },
        ∏ i : Fin p, G.weight i (s.1 i) := by
    refine Finset.sum_equiv (perfectMatchingEquivPerm G)
      (fun _ ↦ by simp only [Finset.mem_univ]) fun M _ ↦ ?_
    have hM : M = (perfectMatchingEquivPerm G).symm (perfectMatchingEquivPerm G M) :=
      ((perfectMatchingEquivPerm G).symm_apply_apply M).symm
    conv_lhs => rw [hM]
    exact matchingWeight_subgraphOfPerm G (perfectMatchingEquivPerm G M).1
      (perfectMatchingEquivPerm G M).2
  have h2 : (∑ s : { σ : Equiv.Perm (Fin p) // ∀ i, G.weight i (σ i) ≠ 0 },
        ∏ i : Fin p, G.weight i (s.1 i)) =
      ∑ σ : Equiv.Perm (Fin p), ∏ i : Fin p, G.weight i (σ i) := by
    have hsub : (∑ s : { σ : Equiv.Perm (Fin p) // ∀ i, G.weight i (σ i) ≠ 0 },
          ∏ i : Fin p, G.weight i (s.1 i)) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦ ∀ i, G.weight i (σ i) ≠ 0),
          ∏ i : Fin p, G.weight i (σ i) :=
      (Finset.sum_subtype
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦ ∀ i, G.weight i (σ i) ≠ 0))
        (fun _ ↦ by simp)
        (fun σ : Equiv.Perm (Fin p) ↦ ∏ i : Fin p, G.weight i (σ i))).symm
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
  have h3 : (∑ σ : Equiv.Perm (Fin p), ∏ i : Fin p, G.weight i (σ i)) = G.weight.permanent := by
    rw [Matrix.permanent]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin p))) _ _ fun σ ↦ ?_
    refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
    rw [Equiv.inv_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact h1.trans (h2.trans h3)

end

end Papers.arxiv_2204_12985
