module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Wang, Zuozheng Zhang, Yuanqiu Huang,
   "The generalized 3-connectivity of burnt pancake graphs and godan graphs", arXiv:2211.05619
   (arXiv:2211.05619v1), https://arxiv.org/abs/2211.05619. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05619.BurntPancake.Defs
public import Papers.arxiv_2211_05619.TreeGlue

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Vertex Connectivity of Burnt Pancake Graphs and Cluster-Deleted Burnt Pancake Graphs

This module establishes the exact classical vertex connectivity of the burnt pancake graph $BP_n$
and of the cluster-deleted subgraph $BP_{n+1} \setminus V(BP_{n+1}^j)$, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cluster-deleted connectivity** (`burntPancakeComplementCluster_isVertexConnected`,
   `burntPancakeComplementCluster_connected`, `vertexConnectivity_burntPancakeComplementCluster`):
   for $1 \le n$ and every cluster label `j : ClusterLabel (n + 1)`, the induced subgraph
   `(burntPancakeGraph (n + 1)).induce (clusterVerts n j)ᶜ` is $n$-vertex-connected and has exact
   vertex connectivity $n$, proved by constructing $n$ internally disjoint paths via same-cluster
   isomorphism, two-fan gluing across non-opposite clusters, and Menger-routed two-fan gluing
   through an auxiliary cluster for opposite clusters.
2. **Burnt pancake graph connectivity** (`burntPancakeGraph_isVertexConnected_of_one_le`,
   `burntPancakeGraph_isVertexConnected`, `burntPancakeGraph_connected`,
   `vertexConnectivity_burntPancakeGraph`): `burntPancakeGraph n` is $n$-vertex-connected for
   $1 \le n$ and satisfies `(burntPancakeGraph n).vertexConnectivity = n` for $2 \le n$.

## Source correspondence

Corresponds to `arXiv:2211.05619` (`arXiv:2211.05619`,
`the_generalized_3-connectivity_of_burnt_pancake_graphs_and_godan_graphs.tex`):
- `\label{lemBPn1}` part (2): `burntPancakeGraph_isVertexConnected`,
  `burntPancakeGraph_isVertexConnected_of_one_le`, `burntPancakeGraph_connected`,
  `vertexConnectivity_burntPancakeGraph`.
- `\label{lemBPn2}`: `burntPancakeComplementCluster_isVertexConnected`,
  `burntPancakeComplementCluster_connected`, `vertexConnectivity_burntPancakeComplementCluster`.
-/

public section

namespace Papers.arxiv_2211_05619

open SignedPerm SimpleGraph Finset

/-! ### 1. Arithmetic and Induced-Walk Helpers -/

private lemma add_one_le_factorial_mul_two_pow (k : ℕ) :
    k + 1 ≤ k.factorial * 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc
      m + 1 + 1 ≤ 2 * (m + 1) := by omega
      _ = 2 * (m + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 * (m + 1) * (m.factorial * 2 ^ m) :=
        Nat.mul_le_mul_left (2 * (m + 1)) (Nat.le_trans (by omega) ih)
      _ = (m + 1).factorial * 2 ^ (m + 1) := by rw [Nat.factorial_succ, pow_succ']; ring

private lemma lt_natCard_compl_clusterVerts (m : ℕ) (j : ClusterLabel (m + 1)) :
    m < Nat.card ((clusterVerts m j)ᶜ : Set (SignedPerm (m + 1))) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, card_verts_burntPancakeGraph (m + 1),
    card_clusterVerts m j]
  have hk : m + 1 ≤ 2 ^ m * m.factorial := by
    rw [mul_comm]; exact add_one_le_factorial_mul_two_pow m
  have hexpand : 2 ^ (m + 1) * (m + 1).factorial =
      (2 * m + 1) * (2 ^ m * m.factorial) + 2 ^ m * m.factorial := by
    rw [pow_succ', Nat.factorial_succ]; ring
  rw [hexpand, Nat.add_sub_cancel]
  have hle : 2 ^ m * m.factorial ≤ (2 * m + 1) * (2 ^ m * m.factorial) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

private lemma exists_injective_of_le_card {α : Type*} {F : Finset α} {k : ℕ} (hk : k ≤ #F) :
    ∃ u : Fin k → α, Function.Injective u ∧ ∀ r, u r ∈ F := by
  let e : F ≃ Fin #F := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  refine ⟨fun r ↦ (e.symm (Fin.castLE hk r)).1,
    Subtype.val_injective.comp (e.symm.injective.comp (Fin.castLE_injective hk)),
    fun r ↦ (e.symm (Fin.castLE hk r)).2⟩

private lemma exists_cross_endpoints {m₀ : ℕ} {l k : ClusterLabel (m₀ + 2)}
    (hlk : l ≠ k) (hlneg : l ≠ negClusterLabel k) :
    ∃ u : Fin (m₀ + 1) → SignedPerm (m₀ + 2),
      Function.Injective u ∧
      (∀ r, u r ∈ clusterVerts (m₀ + 1) l) ∧
      (∀ r, outNeighbor (u r) ∈ clusterVerts (m₀ + 1) k) := by
  let F : Finset (SignedPerm (m₀ + 2)) :=
    Finset.univ.filter fun u ↦ clusterLabel u = l ∧ clusterLabel (outNeighbor u) = k
  have hcard : #F = m₀.factorial * 2 ^ m₀ := by
    dsimp only [F]
    rw [card_filter_clusterLabel_outNeighbor hlk, ite_eq_right_iff.mpr fun h ↦ absurd h hlneg]
  obtain ⟨u, hu_inj, huF⟩ :=
    exists_injective_of_le_card (hcard ▸ add_one_le_factorial_mul_two_pow m₀)
  exact ⟨u, hu_inj, fun r ↦ mem_clusterVerts_iff.mpr (Finset.mem_filter.mp (huF r)).2.1,
    fun r ↦ mem_clusterVerts_iff.mpr (Finset.mem_filter.mp (huF r)).2.2⟩

private def liftWalkInduce {V : Type*} {G : SimpleGraph V} {A : Set V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ A) (hv : v ∈ A)
    (hp : ∀ w ∈ p.support, w ∈ A) : (G.induce A).Walk ⟨u, hu⟩ ⟨v, hv⟩ :=
  match u, v, p, hu, hv, hp with
  | _, _, .nil, _, _, _ => .nil
  | u, _, .cons (v := w) hadj q, _, hv, hp =>
    have hw : w ∈ A := hp w (List.mem_cons_of_mem u q.start_mem_support)
    Walk.cons (v := ⟨w, hw⟩) (SimpleGraph.induce_adj.mpr hadj)
      (liftWalkInduce q hw hv fun z hz ↦ hp z (List.mem_cons_of_mem u hz))

private lemma map_walk_induce_liftWalkInduce {V : Type*} {G : SimpleGraph V} {A : Set V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ A) (hv : v ∈ A)
    (hp : ∀ w ∈ p.support, w ∈ A) :
    map_walk_induce (liftWalkInduce p hu hv hp) = p := by
  induction p with
  | nil => rw [liftWalkInduce, map_walk_induce_apply]; rfl
  | cons hadj q ih =>
    rw [liftWalkInduce, map_walk_induce_apply, Walk.map_cons, ← map_walk_induce_apply]
    exact congrArg (Walk.cons hadj) (ih _ hv _)

private lemma isVertexConnected_induce_of_exists_paths {V : Type*} {G : SimpleGraph V}
    {A : Set V} {k : ℕ} (hk : k < Nat.card A)
    (hpaths : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      ∃ P : Fin k → G.Walk x y, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ v ∈ (P i).support, v ∈ A) ∧
        Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    (G.induce A).IsVertexConnected k := by
  refine ((G.induce A).isVertexConnected_iff_forall_exists_paths hk).mpr fun x' y' hxy' ↦ ?_
  obtain ⟨P, hPinj, hPpath, hPA, hPdisj⟩ :=
    hpaths x'.1 x'.2 y'.1 y'.2 (fun h ↦ hxy' (Subtype.ext h))
  let Q : Fin k → (G.induce A).Walk x' y' :=
    fun i ↦ liftWalkInduce (P i) x'.2 y'.2 (hPA i)
  have hmap : ∀ i, map_walk_induce (Q i) = P i :=
    fun i ↦ map_walk_induce_liftWalkInduce (P i) x'.2 y'.2 (hPA i)
  refine ⟨Q, fun i j h ↦ hPinj ((hmap i).symm.trans ((congrArg map_walk_induce h).trans (hmap j))),
    fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine Walk.IsPath.mk' ?_
    have hsup : (P i).support = (Q i).support.map Subtype.val := by
      rw [← hmap i, support_map_walk_induce]
    exact (List.nodup_map_iff Subtype.val_injective).mp (hsup ▸ (hPpath i).support_nodup)
  · dsimp only; rw [Walk.internallyDisjoint_def]; intro w hwi hwj
    have hwi' : w.1 ∈ (P i).support := by
      rw [← hmap i, support_map_walk_induce]; exact List.mem_map_of_mem hwi
    have hwj' : w.1 ∈ (P j).support := by
      rw [← hmap j, support_map_walk_induce]; exact List.mem_map_of_mem hwj
    exact (Walk.internallyDisjoint_def.mp (hPdisj hij) w.1 hwi' hwj').imp
      Subtype.ext Subtype.ext

/-! ### 2. Disjoint Path Gluing Across Clusters -/

private lemma support_append_cons {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (p : G.Walk a b) (h : G.Adj b c) (r : G.Walk c d) :
    (p.append (Walk.cons h r)).support = p.support ++ r.support := by
  rw [Walk.support_append, Walk.support_cons, List.tail_cons]

private lemma glue_two_fans {V : Type*} {G : SimpleGraph V} {C₁ C₂ : Set V}
    (hC₁₂ : Disjoint C₁ C₂) {x y : V} (hy : y ∈ C₂) {k : ℕ}
    {u v : Fin k → V} (hu : Function.Injective u) (hadj : ∀ i, G.Adj (u i) (v i))
    {L : ∀ i : Fin k, G.Walk x (u i)} {Q : ∀ i : Fin k, G.Walk y (v i)}
    (hLpath : ∀ i, (L i).IsPath) (hQpath : ∀ i, (Q i).IsPath)
    (hLC₁ : ∀ i, ∀ z ∈ (L i).support, z ∈ C₁)
    (hQC₂ : ∀ i, ∀ z ∈ (Q i).support, z ∈ C₂)
    (hLdisj : Pairwise fun i j ↦ ∀ z ∈ (L i).support, z ∈ (L j).support → z = x)
    (hQdisj : Pairwise fun i j ↦ ∀ z ∈ (Q i).support, z ∈ (Q j).support → z = y) :
    ∃ P : Fin k → G.Walk x y, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ z ∈ (P i).support, z ∈ C₁ ∪ C₂) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  let P : Fin k → G.Walk x y := fun i ↦ (L i).append (Walk.cons (hadj i) (Q i).reverse)
  have hsup : ∀ i, (P i).support = (L i).support ++ (Q i).support.reverse := fun i ↦ by
    dsimp only [P]; rw [support_append_cons, Walk.support_reverse]
  have hPdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
    intro i j hij; rw [Walk.internallyDisjoint_def]; intro z hzi hzj
    rw [hsup i, List.mem_append, List.mem_reverse] at hzi
    rw [hsup j, List.mem_append, List.mem_reverse] at hzj
    rcases hzi with hziL | hziQ
    · rcases hzj with hzjL | hzjQ
      · exact Or.inl (hLdisj hij z hziL hzjL)
      · exact absurd (hQC₂ j z hzjQ) (hC₁₂.notMem_of_mem_left (hLC₁ i z hziL))
    · rcases hzj with hzjL | hzjQ
      · exact absurd (hQC₂ i z hziQ) (hC₁₂.notMem_of_mem_left (hLC₁ j z hzjL))
      · exact Or.inr (hQdisj hij z hziQ hzjQ)
  refine ⟨P, fun i j hPeq ↦ ?_, fun i ↦ ?_, fun i z hz ↦ ?_, hPdisj⟩
  · by_contra hij
    have hui : u i ∈ (P i).support := by
      rw [hsup i]; exact List.mem_append_left _ (L i).end_mem_support
    have huj : u j ∈ (P j).support := by
      rw [hsup j]; exact List.mem_append_left _ (L j).end_mem_support
    have hui_ne_y : u i ≠ y :=
      fun h ↦ hC₁₂.notMem_of_mem_left (hLC₁ i (u i) (L i).end_mem_support) (h ▸ hy)
    have huj_ne_y : u j ≠ y :=
      fun h ↦ hC₁₂.notMem_of_mem_left (hLC₁ j (u j) (L j).end_mem_support) (h ▸ hy)
    have hui_x : u i = x :=
      (Walk.internallyDisjoint_def.mp (hPdisj hij) (u i) hui (hPeq ▸ hui)).resolve_right hui_ne_y
    have huj_x : u j = x :=
      (Walk.internallyDisjoint_def.mp (hPdisj hij) (u j) (hPeq.symm ▸ huj) huj).resolve_right
        huj_ne_y
    exact hij (hu (hui_x.trans huj_x.symm))
  · refine Walk.IsPath.mk' ?_
    rw [hsup i, List.nodup_append]
    refine ⟨(hLpath i).support_nodup, List.nodup_reverse.mpr (hQpath i).support_nodup, ?_⟩
    rintro z hzL _ hzQ rfl
    exact hC₁₂.notMem_of_mem_left (hLC₁ i z hzL) (hQC₂ i z (List.mem_reverse.mp hzQ))
  · rw [hsup i, List.mem_append, List.mem_reverse] at hz
    exact hz.imp (hLC₁ i z) (hQC₂ i z)

private lemma glue_two_fans_through_middle {V : Type*} {G : SimpleGraph V} {C₁ M C₂ : Set V}
    (hC₁M : Disjoint C₁ M) (hC₁₂ : Disjoint C₁ C₂) (hMC₂ : Disjoint M C₂)
    {x y : V} (hx : x ∈ C₁) (hy : y ∈ C₂) {k : ℕ}
    {u uhat what w : Fin k → V}
    (hadj₁ : ∀ i, G.Adj (u i) (uhat i)) (hadj₂ : ∀ i, G.Adj (what i) (w i))
    {L : ∀ i : Fin k, G.Walk x (u i)}
    {R : ∀ i : Fin k, G.Walk (uhat i) (what i)}
    {Q : ∀ i : Fin k, G.Walk y (w i)}
    (hLpath : ∀ i, (L i).IsPath) (hRpath : ∀ i, (R i).IsPath) (hQpath : ∀ i, (Q i).IsPath)
    (hLC₁ : ∀ i, ∀ z ∈ (L i).support, z ∈ C₁)
    (hRM : ∀ i, ∀ z ∈ (R i).support, z ∈ M)
    (hQC₂ : ∀ i, ∀ z ∈ (Q i).support, z ∈ C₂)
    (hLdisj : Pairwise fun i j ↦ ∀ z ∈ (L i).support, z ∈ (L j).support → z = x)
    (hRdisj : Pairwise fun i j ↦ (R i).support.Disjoint (R j).support)
    (hQdisj : Pairwise fun i j ↦ ∀ z ∈ (Q i).support, z ∈ (Q j).support → z = y) :
    ∃ P : Fin k → G.Walk x y, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ z ∈ (P i).support, z ∈ C₁ ∪ M ∪ C₂) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  let P : Fin k → G.Walk x y := fun i ↦
    (L i).append (Walk.cons (hadj₁ i) ((R i).append (Walk.cons (hadj₂ i) (Q i).reverse)))
  have hsup : ∀ i,
      (P i).support = (L i).support ++ ((R i).support ++ (Q i).support.reverse) := fun i ↦ by
    dsimp only [P]
    rw [support_append_cons, support_append_cons, Walk.support_reverse]
  have hPdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
    intro i j hij
    rw [Walk.internallyDisjoint_def]
    intro z hzi hzj
    rw [hsup i, List.mem_append, List.mem_append, List.mem_reverse] at hzi
    rw [hsup j, List.mem_append, List.mem_append, List.mem_reverse] at hzj
    rcases hzi with hziL | hziR | hziQ
    · have hzC₁ : z ∈ C₁ := hLC₁ i z hziL
      rcases hzj with hzjL | hzjR | hzjQ
      · exact Or.inl (hLdisj hij z hziL hzjL)
      · exact absurd (hRM j z hzjR) (hC₁M.notMem_of_mem_left hzC₁)
      · exact absurd (hQC₂ j z hzjQ) (hC₁₂.notMem_of_mem_left hzC₁)
    · have hzM : z ∈ M := hRM i z hziR
      rcases hzj with hzjL | hzjR | hzjQ
      · exact absurd hzM (hC₁M.notMem_of_mem_left (hLC₁ j z hzjL))
      · exact absurd hzjR (hRdisj hij hziR)
      · exact absurd (hQC₂ j z hzjQ) (hMC₂.notMem_of_mem_left hzM)
    · have hzC₂ : z ∈ C₂ := hQC₂ i z hziQ
      rcases hzj with hzjL | hzjR | hzjQ
      · exact absurd hzC₂ (hC₁₂.notMem_of_mem_left (hLC₁ j z hzjL))
      · exact absurd hzC₂ (hMC₂.notMem_of_mem_left (hRM j z hzjR))
      · exact Or.inr (hQdisj hij z hziQ hzjQ)
  refine ⟨P, fun i j hPeq ↦ ?_, fun i ↦ ?_, fun i z hz ↦ ?_, hPdisj⟩
  · by_contra hij
    have huhat : uhat i ∈ (P i).support := by
      rw [hsup i]
      exact List.mem_append_right _ (List.mem_append_left _ (R i).start_mem_support)
    have huhatM : uhat i ∈ M := hRM i (uhat i) (R i).start_mem_support
    rcases Walk.internallyDisjoint_def.mp (hPdisj hij) (uhat i) huhat (hPeq ▸ huhat) with h | h
    · exact hC₁M.notMem_of_mem_left (h ▸ hx) huhatM
    · exact hMC₂.notMem_of_mem_left huhatM (h ▸ hy)
  · refine Walk.IsPath.mk' ?_
    rw [hsup i, List.nodup_append]
    refine ⟨(hLpath i).support_nodup, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨(hRpath i).support_nodup, List.nodup_reverse.mpr (hQpath i).support_nodup, ?_⟩
      rintro z hzR _ hzQ rfl
      exact hMC₂.notMem_of_mem_left (hRM i z hzR) (hQC₂ i z (List.mem_reverse.mp hzQ))
    · rintro z hzL _ hzRQ rfl
      rw [List.mem_append, List.mem_reverse] at hzRQ
      exact hzRQ.elim
        (fun hzR ↦ hC₁M.notMem_of_mem_left (hLC₁ i z hzL) (hRM i z hzR))
        (fun hzQ ↦ hC₁₂.notMem_of_mem_left (hLC₁ i z hzL) (hQC₂ i z hzQ))
  · rw [hsup i, List.mem_append, List.mem_append, List.mem_reverse] at hz
    rcases hz with hzL | hzR | hzQ
    · exact Or.inl (Or.inl (hLC₁ i z hzL))
    · exact Or.inl (Or.inr (hRM i z hzR))
    · exact Or.inr (hQC₂ i z hzQ)

/-! ### 3. Base Case and Inductive Steps -/

private lemma burntPancakeGraph_one_isVertexConnected :
    (burntPancakeGraph 1).IsVertexConnected 1 := by
  let a : SignedPerm 1 := 1
  let b : SignedPerm 1 := a.reverseInterval 0 0
  have hba : b ≠ a := reverseInterval_zero_ne a 0
  have hadj : (burntPancakeGraph 1).Adj a b :=
    (burntPancakeGraph_adj_iff 1 a b).mpr ⟨0, rfl⟩
  have huniv : ({a, b} : Finset (SignedPerm 1)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair hba.symm, card_verts_burntPancakeGraph 1]
    rfl
  have hmem : ∀ u : SignedPerm 1, u = a ∨ u = b := by
    intro u
    have hu : u ∈ ({a, b} : Finset (SignedPerm 1)) := huniv ▸ Finset.mem_univ u
    simpa [Finset.mem_insert, Finset.mem_singleton] using hu
  refine SimpleGraph.isVertexConnected_one.mpr ⟨⟨?_⟩, ⟨a, b, hba.symm⟩⟩
  intro u v
  rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl
  · exact Reachable.rfl
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact Reachable.rfl

private lemma complementCluster_isVertexConnected_of_prev {m : ℕ} (hm : 1 ≤ m)
    (ih : (burntPancakeGraph m).IsVertexConnected m) (j : ClusterLabel (m + 1)) :
    ((burntPancakeGraph (m + 1)).induce (clusterVerts m j)ᶜ).IsVertexConnected m := by
  have hcluster : ∀ c : ClusterLabel (m + 1),
      ((burntPancakeGraph (m + 1)).induce (clusterVerts m c)).IsVertexConnected m :=
    fun c ↦ (clusterIso m c).isVertexConnected_iff.mp ih
  refine isVertexConnected_induce_of_exists_paths (lt_natCard_compl_clusterVerts m j) ?_
  intro x hx y hy hxy
  have hxj : clusterLabel x ≠ j := fun h ↦ hx (mem_clusterVerts_iff.mpr h)
  have hyj : clusterLabel y ≠ j := fun h ↦ hy (mem_clusterVerts_iff.mpr h)
  let l := clusterLabel x
  let k := clusterLabel y
  by_cases hlk : l = k
  · -- Same cluster
    have hx_l : x ∈ clusterVerts m l := mem_clusterVerts_self x
    have hy_l : y ∈ clusterVerts m l := mem_clusterVerts_iff.mpr hlk.symm
    obtain ⟨P, hPinj, hPpath, hPl, hPdisj⟩ :=
      exists_internallyDisjoint_xy_paths_in (hcluster l) hx_l hy_l hxy
    refine ⟨P, hPinj, hPpath, fun i z hz ↦ ?_, hPdisj⟩
    intro hzj
    exact hxj ((mem_clusterVerts_iff.mp (hPl i z hz)).symm.trans (mem_clusterVerts_iff.mp hzj))
  · obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hm
    -- Different clusters in `burntPancakeGraph (m₀ + 2)`
    by_cases hlneg : l = negClusterLabel k
    · -- Case 2: opposite clusters `l = negClusterLabel k`
      have hbad_lt : #({l, k, j} : Finset (ClusterLabel (m₀ + 2))) <
          #(Finset.univ : Finset (ClusterLabel (m₀ + 2))) := by
        have hle3 : #({l, k, j} : Finset (ClusterLabel (m₀ + 2))) ≤ 3 :=
          (Finset.card_insert_le l {k, j}).trans (Nat.add_le_add_right Finset.card_le_two 1)
        rw [Finset.card_univ, card_clusterLabel (m₀ + 2)]; omega
      obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
      rcases hc_not with ⟨hcl, hck, hcj⟩
      have hl_not_negc : l ≠ negClusterLabel c := fun h ↦
        hck (negClusterLabel_injective (m₀ + 2) (hlneg.symm.trans h)).symm
      have hk_not_negc : k ≠ negClusterLabel c := fun h ↦
        hcl (hlneg.trans (by rw [h, negClusterLabel_negClusterLabel])).symm
      obtain ⟨u, hu_inj, hu_l, huhat_c⟩ := exists_cross_endpoints (Ne.symm hcl) hl_not_negc
      obtain ⟨w, hw_inj, hw_k, hwhat_c⟩ := exists_cross_endpoints (Ne.symm hck) hk_not_negc
      obtain ⟨σ, R, hRpath, hRc, hRdisj⟩ :=
        exists_disjoint_XY_paths_indexed_in (hcluster c)
          (fun r ↦ outNeighbor (u r)) (fun r ↦ outNeighbor (w r))
          huhat_c hwhat_c
          ((outNeighbor_injective (m₀ + 1)).comp hu_inj)
          ((outNeighbor_injective (m₀ + 1)).comp hw_inj)
      obtain ⟨L, hLpath, hLl, _, hLdisj⟩ :=
        exists_fan_indexed_in (hcluster l) (mem_clusterVerts_self x) u hu_l hu_inj
      obtain ⟨Q, hQpath, hQk, _, hQdisj⟩ :=
        exists_fan_indexed_in (hcluster k) (mem_clusterVerts_self y) w hw_k hw_inj
      obtain ⟨P, hPinj, hPpath, hPsupp, hPdisj⟩ :=
        glue_two_fans_through_middle
          (clusterVerts_disjoint (Ne.symm hcl)) (clusterVerts_disjoint hlk)
          (clusterVerts_disjoint hck) (mem_clusterVerts_self x) (mem_clusterVerts_self y)
          (fun r ↦ outNeighbor_adj (u r)) (fun r ↦ (outNeighbor_adj (w (σ r))).symm)
          hLpath hRpath (fun r ↦ hQpath (σ r)) hLl hRc (fun r ↦ hQk (σ r))
          hLdisj hRdisj (fun r₁ r₂ hr ↦ hQdisj (σ.injective.ne hr))
      refine ⟨P, hPinj, hPpath, fun i z hz hzj ↦ ?_, hPdisj⟩
      have hzj' : clusterLabel z = j := mem_clusterVerts_iff.mp hzj
      rcases hPsupp i z hz with (hzl | hzc) | hzk
      · exact hxj ((mem_clusterVerts_iff.mp hzl).symm.trans hzj')
      · exact hcj ((mem_clusterVerts_iff.mp hzc).symm.trans hzj')
      · exact hyj ((mem_clusterVerts_iff.mp hzk).symm.trans hzj')
    · -- Case 1: non-opposite clusters `l ≠ negClusterLabel k`
      obtain ⟨u, hu_inj, hu_l, huhat_k⟩ := exists_cross_endpoints hlk hlneg
      obtain ⟨L, hLpath, hLl, _, hLdisj⟩ :=
        exists_fan_indexed_in (hcluster l) (mem_clusterVerts_self x) u hu_l hu_inj
      obtain ⟨Q, hQpath, hQk, _, hQdisj⟩ :=
        exists_fan_indexed_in (hcluster k) (mem_clusterVerts_self y)
          (fun r ↦ outNeighbor (u r)) huhat_k ((outNeighbor_injective (m₀ + 1)).comp hu_inj)
      obtain ⟨P, hPinj, hPpath, hPsupp, hPdisj⟩ :=
        glue_two_fans (clusterVerts_disjoint hlk) (mem_clusterVerts_self y)
          hu_inj (fun r ↦ outNeighbor_adj (u r)) hLpath hQpath hLl hQk hLdisj hQdisj
      refine ⟨P, hPinj, hPpath, fun i z hz hzj ↦ ?_, hPdisj⟩
      have hzj' : clusterLabel z = j := mem_clusterVerts_iff.mp hzj
      rcases hPsupp i z hz with hzl | hzk
      · exact hxj ((mem_clusterVerts_iff.mp hzl).symm.trans hzj')
      · exact hyj ((mem_clusterVerts_iff.mp hzk).symm.trans hzj')

private lemma burntPancakeGraph_succ_isVertexConnected {m : ℕ} (hm : 1 ≤ m)
    (ih : (burntPancakeGraph m).IsVertexConnected m) :
    (burntPancakeGraph (m + 1)).IsVertexConnected (m + 1) := by
  classical
  let G := burntPancakeGraph (m + 1)
  have hcard : ((m + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card (SignedPerm (m + 1)) := by
    rw [ENat.card_eq_coe_fintype_card, card_verts_burntPancakeGraph (m + 1), mul_comm]
    exact_mod_cast add_one_le_factorial_mul_two_pow (m + 1)
  refine SimpleGraph.isVertexConnected_iff.mpr ⟨hcard, fun S hS ↦ ?_⟩
  let SF : Finset (SignedPerm (m + 1)) := S.toFinset
  have hSF_mem : ∀ z, z ∈ SF ↔ z ∈ S := fun _ ↦ Set.mem_toFinset
  have hSF_card : #SF ≤ m := by
    have henc : (SF.card : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by
      rwa [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    have hlt : #SF < m + 1 := Nat.cast_lt.mp henc
    omega
  by_cases hone : ∃ j : ClusterLabel (m + 1), ∀ s ∈ S, clusterLabel s = j
  · -- Subcase A: `S` is contained in a single cluster `j`
    obtain ⟨j, hj⟩ := hone
    have hsub : (clusterVerts m j)ᶜ ⊆ Sᶜ :=
      fun z hz hzS ↦ hz (mem_clusterVerts_iff.mpr (hj z hzS))
    have hcomp_pre : (G.induce (clusterVerts m j)ᶜ).Preconnected :=
      (complementCluster_isVertexConnected_of_prev hm ih j).preconnected
        (by exact_mod_cast Nat.ne_of_gt hm)
    have hto_compl : ∀ z : ↥Sᶜ, ∃ w : ↥(clusterVerts m j)ᶜ,
        (G.induce Sᶜ).Reachable z ⟨w.1, hsub w.2⟩ := by
      intro ⟨z, hz⟩
      by_cases hzj : z ∈ clusterVerts m j
      · have hout : outNeighbor z ∈ (clusterVerts m j)ᶜ := outNeighbor_notMem_clusterVerts hzj
        exact ⟨⟨outNeighbor z, hout⟩, Adj.reachable (outNeighbor_adj z)⟩
      · exact ⟨⟨z, hzj⟩, Reachable.rfl⟩
    intro x' y'
    obtain ⟨w₁, hw₁⟩ := hto_compl x'
    obtain ⟨w₂, hw₂⟩ := hto_compl y'
    let incHom : G.induce (clusterVerts m j)ᶜ →g G.induce Sᶜ :=
      { toFun := fun z ↦ ⟨z.1, hsub z.2⟩, map_rel' := fun h ↦ h }
    have hw₁₂ : (G.induce Sᶜ).Reachable ⟨w₁.1, hsub w₁.2⟩ ⟨w₂.1, hsub w₂.2⟩ :=
      (hcomp_pre w₁ w₂).map incHom
    exact hw₁.trans (hw₁₂.trans hw₂.symm)
  · -- Subcase B: `S` meets at least two distinct clusters
    have hm2 : 2 ≤ m := by
      by_contra hlt2
      have hm1 : m = 1 := by omega
      have hle1 : #SF ≤ 1 := hm1 ▸ hSF_card
      rcases Finset.eq_empty_or_nonempty SF with hSF0 | ⟨s₀, hs₀⟩
      · exact hone ⟨(0, false),
          fun s hs ↦ absurd ((hSF_mem s).mpr hs) (hSF0 ▸ Finset.notMem_empty s)⟩
      · refine hone ⟨clusterLabel s₀, fun s hs ↦ ?_⟩
        have hs_eq : s = s₀ := Finset.card_le_one_iff.mp hle1 ((hSF_mem s).mpr hs) hs₀
        rw [hs_eq]
    have hlt_m : ∀ c : ClusterLabel (m + 1), #(SF.filter (clusterLabel · = c)) < m := by
      intro c
      by_contra hge
      have heq : SF.filter (clusterLabel · = c) = SF :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ SF) (by omega)
      refine hone ⟨c, fun s hs ↦ ?_⟩
      have hsF : s ∈ SF := (hSF_mem s).mpr hs
      rw [← heq] at hsF
      exact (Finset.mem_filter.mp hsF).2
    have hcluster_reach : ∀ (c : ClusterLabel (m + 1)) {a b : SignedPerm (m + 1)}
        (ha_c : a ∈ clusterVerts m c) (hb_c : b ∈ clusterVerts m c)
        (ha_s : a ∉ S) (hb_s : b ∉ S),
        (G.induce Sᶜ).Reachable ⟨a, ha_s⟩ ⟨b, hb_s⟩ := by
      intro c a b ha_c hb_c ha_s hb_s
      have hc_conn : (G.induce (clusterVerts m c)).IsVertexConnected m :=
        (clusterIso m c).isVertexConnected_iff.mp ih
      let Sc : Set (clusterVerts m c) := {z | z.1 ∈ S}
      have hSc_lt : Sc.encard < (m : ℕ∞) := by
        have himg_sub : Subtype.val '' Sc ⊆ (SF.filter (clusterLabel · = c) : Set _) := by
          rintro _ ⟨⟨z, hz_c⟩, hz_S, rfl⟩
          exact Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨(hSF_mem z).mpr hz_S, mem_clusterVerts_iff.mp hz_c⟩)
        calc
          Sc.encard = (Subtype.val '' Sc).encard :=
            (Subtype.val_injective.encard_image Sc).symm
          _ ≤ ((SF.filter (clusterLabel · = c) : Finset _) : Set _).encard :=
            Set.encard_le_encard himg_sub
          _ = (#(SF.filter (clusterLabel · = c)) : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
          _ < (m : ℕ∞) := by exact_mod_cast hlt_m c
      have hpre := (SimpleGraph.isVertexConnected_iff.mp hc_conn).2 hSc_lt
      let liftHom : (G.induce (clusterVerts m c)).induce Scᶜ →g G.induce Sᶜ :=
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := fun h ↦ h }
      exact (hpre ⟨⟨a, ha_c⟩, ha_s⟩ ⟨⟨b, hb_c⟩, hb_s⟩).map liftHom
    have himg_lt : #(SF.image fun s ↦ (clusterLabel s).1) <
        #(Finset.univ : Finset (Fin (m + 1))) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_of_le_of_lt (Finset.card_image_le.trans hSF_card) (Nat.lt_succ_self m)
    obtain ⟨i₀, _, hi₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
    have hi₀_disj : ∀ z : SignedPerm (m + 1), (clusterLabel z).1 = i₀ → z ∉ S := by
      intro z hzf hzS
      exact hi₀_not (Finset.mem_image.mpr ⟨z, (hSF_mem z).mpr hzS, hzf⟩)
    obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hcross : ∀ (c : ClusterLabel (m₀ + 2)) (_ : c.1 ≠ i₀) (b : Bool),
        ∃ u : SignedPerm (m₀ + 2),
          clusterLabel u = c ∧ u ∉ S ∧
          clusterLabel (outNeighbor u) = (i₀, b) ∧ outNeighbor u ∉ S := by
      intro c hc_ne b
      have hcb_ne : c ≠ (i₀, b) := fun h ↦ hc_ne (congrArg Prod.fst h)
      have hcb_neg : c ≠ negClusterLabel (i₀, b) :=
        fun h ↦ hc_ne ((congrArg Prod.fst h).trans (negClusterLabel_fst (i₀, b)))
      let F : Finset (SignedPerm (m₀ + 2)) :=
        Finset.univ.filter fun u ↦ clusterLabel u = c ∧ clusterLabel (outNeighbor u) = (i₀, b)
      have hFcard : #F = m₀.factorial * 2 ^ m₀ := by
        dsimp only [F]
        rw [card_filter_clusterLabel_outNeighbor hcb_ne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hcb_neg]
      have hlt_F : #(SF.filter (clusterLabel · = c)) < #F :=
        Nat.lt_of_lt_of_le (hlt_m c) (hFcard ▸ add_one_le_factorial_mul_two_pow m₀)
      obtain ⟨u, huF, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_F
      obtain ⟨hu_c, hu_out⟩ := (Finset.mem_filter.mp huF).2
      have hu_nS : u ∉ S := fun huS ↦
        hu_not (Finset.mem_filter.mpr ⟨(hSF_mem u).mpr huS, hu_c⟩)
      have huout_nS : outNeighbor u ∉ S :=
        hi₀_disj (outNeighbor u) (congrArg Prod.fst hu_out)
      exact ⟨u, hu_c, hu_nS, hu_out, huout_nS⟩
    obtain ⟨v₀, hv₀_c⟩ := clusterVerts_nonempty (m₀ + 1) (i₀, true)
    have hv₀_nS : v₀ ∉ S := hi₀_disj v₀ (congrArg Prod.fst (mem_clusterVerts_iff.mp hv₀_c))
    have hreach_ne : ∀ (z : SignedPerm (m₀ + 2)) (hz : z ∉ S),
        (clusterLabel z).1 ≠ i₀ → (G.induce Sᶜ).Reachable ⟨z, hz⟩ ⟨v₀, hv₀_nS⟩ := by
      intro z hz hzne
      obtain ⟨u, hu_c, hu_nS, hu_out, huout_nS⟩ := hcross (clusterLabel z) hzne true
      have hr₁ := hcluster_reach (clusterLabel z) (mem_clusterVerts_self z)
        (mem_clusterVerts_iff.mpr hu_c) hz hu_nS
      have hr₂ : (G.induce Sᶜ).Reachable ⟨u, hu_nS⟩ ⟨outNeighbor u, huout_nS⟩ :=
        Adj.reachable (outNeighbor_adj u)
      have hr₃ := hcluster_reach (i₀, true) (mem_clusterVerts_iff.mpr hu_out) hv₀_c huout_nS hv₀_nS
      exact hr₁.trans (hr₂.trans hr₃)
    have hi₁_lt : #({i₀} : Finset (Fin (m₀ + 2))) < #(Finset.univ : Finset (Fin (m₀ + 2))) := by
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i₁, _, hi₁_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hi₁_lt
    have hi₁_ne' : i₁ ≠ i₀ := Finset.notMem_singleton.mp hi₁_ne
    have hreach_all : ∀ x' : ↥Sᶜ, (G.induce Sᶜ).Reachable x' ⟨v₀, hv₀_nS⟩ := by
      intro ⟨z, hz⟩
      by_cases hzne : (clusterLabel z).1 = i₀
      · cases hb : (clusterLabel z).2 with
        | true =>
          have hz_c0 : z ∈ clusterVerts (m₀ + 1) (i₀, true) :=
            mem_clusterVerts_iff.mpr (Prod.ext hzne hb)
          exact hcluster_reach (i₀, true) hz_c0 hv₀_c hz hv₀_nS
        | false =>
          have hz_c0' : z ∈ clusterVerts (m₀ + 1) (i₀, false) :=
            mem_clusterVerts_iff.mpr (Prod.ext hzne hb)
          obtain ⟨u', hu'_c, hu'_nS, hu'_out, hu'out_nS⟩ := hcross (i₁, true) hi₁_ne' false
          have hr₁ := hcluster_reach (i₀, false) hz_c0'
            (mem_clusterVerts_iff.mpr hu'_out) hz hu'out_nS
          have hr₂ : (G.induce Sᶜ).Reachable ⟨outNeighbor u', hu'out_nS⟩ ⟨u', hu'_nS⟩ :=
            Adj.reachable (outNeighbor_adj u').symm
          have hr₃ := hreach_ne u' hu'_nS (by rw [hu'_c]; exact hi₁_ne')
          exact hr₁.trans (hr₂.trans hr₃)
      · exact hreach_ne z hz hzne
    intro x' y'
    exact (hreach_all x').trans (hreach_all y').symm

/-! ### 4. Public Connectivity Theorems -/

/-- For `1 ≤ n`, the burnt pancake graph `burntPancakeGraph n` is `n`-vertex-connected. -/
theorem burntPancakeGraph_isVertexConnected_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (burntPancakeGraph n).IsVertexConnected n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact burntPancakeGraph_one_isVertexConnected
  | succ m ih => exact burntPancakeGraph_succ_isVertexConnected (by omega) ih

/-- For `2 ≤ n`, the burnt pancake graph `burntPancakeGraph n` is `n`-vertex-connected. -/
theorem burntPancakeGraph_isVertexConnected {n : ℕ} (hn : 2 ≤ n) :
    (burntPancakeGraph n).IsVertexConnected n :=
  burntPancakeGraph_isVertexConnected_of_one_le (by omega)

/-- For `1 ≤ n`, the burnt pancake graph `burntPancakeGraph n` is connected. -/
theorem burntPancakeGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (burntPancakeGraph n).Connected :=
  (burntPancakeGraph_isVertexConnected_of_one_le hn).connected
    (by exact_mod_cast Nat.ne_of_gt hn)

/-- For `2 ≤ n`, the burnt pancake graph `burntPancakeGraph n` has exact vertex connectivity `n`. -/
theorem vertexConnectivity_burntPancakeGraph {n : ℕ} (hn : 2 ≤ n) :
    (burntPancakeGraph n).vertexConnectivity = n := by
  have : Nonempty (SignedPerm n) := ⟨1⟩
  refine le_antisymm ?_ ?_
  · calc
      (burntPancakeGraph n).vertexConnectivity ≤
          (burntPancakeGraph n).degree (1 : SignedPerm n) :=
        vertexConnectivity_le_degree (1 : SignedPerm n)
      _ = n := by exact_mod_cast burntPancakeGraph_isRegularOfDegree n 1
  · exact ((burntPancakeGraph n).isVertexConnected_iff_le_vertexConnectivity n).mp
      (burntPancakeGraph_isVertexConnected hn)

/-- For `1 ≤ n` and any cluster `j`, the cluster-deleted subgraph
`(burntPancakeGraph (n + 1)).induce (clusterVerts n j)ᶜ` is `n`-vertex-connected. -/
theorem burntPancakeComplementCluster_isVertexConnected {n : ℕ} (hn : 1 ≤ n)
    (j : ClusterLabel (n + 1)) :
    ((burntPancakeGraph (n + 1)).induce (clusterVerts n j)ᶜ).IsVertexConnected n :=
  complementCluster_isVertexConnected_of_prev hn
    (burntPancakeGraph_isVertexConnected_of_one_le hn) j

/-- For `1 ≤ n` and any cluster `j`, the cluster-deleted subgraph
`(burntPancakeGraph (n + 1)).induce (clusterVerts n j)ᶜ` is connected. -/
theorem burntPancakeComplementCluster_connected {n : ℕ} (hn : 1 ≤ n)
    (j : ClusterLabel (n + 1)) :
    ((burntPancakeGraph (n + 1)).induce (clusterVerts n j)ᶜ).Connected :=
  (burntPancakeComplementCluster_isVertexConnected hn j).connected
    (by exact_mod_cast Nat.ne_of_gt hn)

/-- For `1 ≤ n` and any cluster `j`, the cluster-deleted subgraph
`(burntPancakeGraph (n + 1)).induce (clusterVerts n j)ᶜ` has exact vertex connectivity `n`. -/
theorem vertexConnectivity_burntPancakeComplementCluster {n : ℕ} (hn : 1 ≤ n)
    (j : ClusterLabel (n + 1)) :
    ((burntPancakeGraph (n + 1)).induce (clusterVerts n j)ᶜ).vertexConnectivity = n := by
  let G := burntPancakeGraph (n + 1)
  let H := G.induce (clusterVerts n j)ᶜ
  obtain ⟨w, hw⟩ := clusterVerts_nonempty n j
  let v : SignedPerm (n + 1) := outNeighbor w
  have hv : v ∈ (clusterVerts n j)ᶜ := outNeighbor_notMem_clusterVerts hw
  have hv_out : outNeighbor v = w := outNeighbor_outNeighbor w
  let _ : DecidableRel H.Adj := fun a b ↦ inferInstanceAs (Decidable (G.Adj a.1 b.1))
  have hdeg : H.degree ⟨v, hv⟩ = n := by
    rw [← H.card_neighborFinset_eq_degree]
    have hbij : #(H.neighborFinset ⟨v, hv⟩) = #((G.neighborFinset v).erase w) := by
      refine Finset.card_bij (fun u' _ ↦ u'.1) ?_ ?_ ?_
      · intro u' hu'
        have hadj : G.Adj v u'.1 := (H.mem_neighborFinset ⟨v, hv⟩ u').mp hu'
        have hne : u'.1 ≠ w := fun h ↦ u'.2 (h ▸ hw)
        exact Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset v u'.1).mpr hadj⟩
      · intro u₁ _ u₂ _ h
        exact Subtype.ext h
      · intro u hu
        obtain ⟨hne, hu_mem⟩ := Finset.mem_erase.mp hu
        have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu_mem
        have hu_compl : u ∈ (clusterVerts n j)ᶜ := by
          intro huj
          have hv_ne_u : clusterLabel v ≠ clusterLabel u :=
            fun h ↦ hv (mem_clusterVerts_iff.mpr (h.trans (mem_clusterVerts_iff.mp huj)))
          exact hne ((adj_and_clusterLabel_ne_iff.mp ⟨hadj, hv_ne_u⟩).trans hv_out)
        exact ⟨⟨u, hu_compl⟩, (H.mem_neighborFinset ⟨v, hv⟩ ⟨u, hu_compl⟩).mpr hadj, rfl⟩
    have hw_mem : w ∈ G.neighborFinset v :=
      (G.mem_neighborFinset v w).mpr (hv_out ▸ outNeighbor_adj v)
    rw [hbij, Finset.card_erase_of_mem hw_mem, G.card_neighborFinset_eq_degree,
      burntPancakeGraph_isRegularOfDegree (n + 1) v]
    omega
  have : Nonempty ↥(clusterVerts n j)ᶜ := ⟨⟨v, hv⟩⟩
  refine le_antisymm ?_ ?_
  · have hle := vertexConnectivity_le_degree (G := H) ⟨v, hv⟩
    have hdeg_eq : (by exact H.degree ⟨v, hv⟩) = n := by
      convert hdeg
    exact hle.trans (by exact_mod_cast hdeg_eq.le)
  · exact (H.isVertexConnected_iff_le_vertexConnectivity n).mp
      (burntPancakeComplementCluster_isVertexConnected hn j)

end Papers.arxiv_2211_05619
