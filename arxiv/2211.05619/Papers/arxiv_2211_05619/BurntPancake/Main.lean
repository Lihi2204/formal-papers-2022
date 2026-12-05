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

public import Papers.arxiv_2211_05619.BurntPancake.Connectivity
public import Papers.arxiv_2211_05619.TreeGlue

import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity.LiLiZhou
import Mathlib.Tactic.FinCases

/-!
# Generalized 3-Connectivity of Burnt Pancake Graphs

This module completes the determination of the generalized $3$-connectivity of the
$n$-dimensional burnt pancake graph $BP_n$ for $2 \le n$, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Three-cluster connectivity and outward-deleted repair in $BP_3$**
   (`burntPancakeThreeClusters_connected`, `burntPancakeThreeClusters_compl_connected`,
   `not_burntPancakeThreeClusters_connected_delete_three`,
   `burntPancakeThreeClusters_delete_outward_connected`):
   - For any three pairwise distinct clusters $j_1, j_2, j_3$ of $BP_3$, both the induced union
     $H = BP_3^{j_1} \oplus BP_3^{j_2} \oplus BP_3^{j_3}$ and its complement $BP_3 \setminus V(H)$
     are connected.
   - Deleting three unconstrained vertices $a_i \in V(BP_3^{j_i})$ need not leave $H$ connected
     (`not_burntPancakeThreeClusters_connected_delete_three`); however, deleting at most one vertex
     per cluster whose out-neighbors lie outside $V(H)$ always preserves connectivity of $H$
     (`burntPancakeThreeClusters_delete_outward_connected`), which is the exact property needed for
     constructing internally edge-disjoint trees in $BP_3$.
2. **Three-cluster tree-packing lemma** (`burntPancakeGraph_exists_trees_three_clusters`,
   `burntPancakeGraph_exists_trees_of_clusterLabel_ne`):
   for $2 \le n$ and any vertices $x, y, z$ in three pairwise distinct clusters of
   `burntPancakeGraph (n + 1)`, there exist $n$ internally edge-disjoint $\{x, y, z\}$-trees.
3. **Exact generalized $3$-connectivity** (`genConnectivity_three_burntPancakeGraph`):
   for $2 \le n$, `(burntPancakeGraph n).genConnectivity 3 = (n - 1 : ℕ)`.

## Source correspondence

Corresponds to `arXiv:2211.05619` (`arXiv:2211.05619`,
`the_generalized_3-connectivity_of_burnt_pancake_graphs_and_godan_graphs.tex`):
- `\label{claimBP1}`: `burntPancakeThreeClusters_connected`,
  `burntPancakeThreeClusters_compl_connected`.
- `\label{claimBP2}` (counterexample and sharp outward-deleted repair):
  `not_burntPancakeThreeClusters_connected_delete_three`,
  `burntPancakeThreeClusters_delete_outward_connected`.
- `\label{lemBPn4}`: `burntPancakeGraph_exists_trees_three_clusters`,
  `burntPancakeGraph_exists_trees_of_clusterLabel_ne`.
- `\label{thmBPn}`: `genConnectivity_three_burntPancakeGraph`.
-/

public section

namespace Papers.arxiv_2211_05619

open SignedPerm SimpleGraph Finset

/-! ### 1. Cluster Cross-Edge and Induced-Connectivity Helpers -/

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

private lemma exists_injective_of_le_card {α : Type*} {F : Finset α} {k : ℕ} (hk : k ≤ #F) :
    ∃ u : Fin k → α, Function.Injective u ∧ ∀ r, u r ∈ F := by
  let e : F ≃ Fin #F := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  refine ⟨fun r ↦ (e.symm (Fin.castLE hk r)).1,
    Subtype.val_injective.comp (e.symm.injective.comp (Fin.castLE_injective hk)),
    fun r ↦ (e.symm (Fin.castLE hk r)).2⟩

private lemma ne_and_ne_negClusterLabel_of_fst_ne {N : ℕ} {a b : ClusterLabel N}
    (h : a.1 ≠ b.1) : a ≠ b ∧ a ≠ negClusterLabel b :=
  ⟨fun heq ↦ h (congrArg Prod.fst heq),
   fun heq ↦ h ((congrArg Prod.fst heq).trans (negClusterLabel_fst b))⟩

private lemma fst_ne_of_three_distinct {N : ℕ} {j₁ j₂ j₃ : ClusterLabel N}
    (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃) (heq : j₁.1 = j₂.1) :
    j₃.1 ≠ j₁.1 ∧ j₃.1 ≠ j₂.1 := by
  have h₃₁ : j₃.1 ≠ j₁.1 := by
    intro h31
    cases hb₁ : j₁.2 <;> cases hb₂ : j₂.2 <;> cases hb₃ : j₃.2 <;>
      first
      | exact h₁₂ (Prod.ext heq (hb₁.trans hb₂.symm))
      | exact h₁₃ (Prod.ext h31.symm (hb₁.trans hb₃.symm))
      | exact h₂₃ (Prod.ext (heq.symm.trans h31.symm) (hb₂.trans hb₃.symm))
  exact ⟨h₃₁, fun h32 ↦ h₃₁ (h32.trans heq.symm)⟩

private lemma exists_cross_edge_of_fst_ne {n : ℕ} (hn : 1 ≤ n)
    {a b : ClusterLabel (n + 1)} (hab : a.1 ≠ b.1) :
    ∃ u ∈ clusterVerts n a, outNeighbor u ∈ clusterVerts n b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨hne, hneg⟩ := ne_and_ne_negClusterLabel_of_fst_ne hab
  let F : Finset (SignedPerm (m + 2)) :=
    Finset.univ.filter fun u ↦ clusterLabel u = a ∧ clusterLabel (outNeighbor u) = b
  have hcard : 0 < #F := by
    dsimp only [F]
    rw [card_filter_clusterLabel_outNeighbor hne, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
    exact Nat.lt_of_lt_of_le (Nat.succ_pos m) (add_one_le_factorial_mul_two_pow m)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard
  exact ⟨u, mem_clusterVerts_iff.mpr (Finset.mem_filter.mp hu).2.1,
    mem_clusterVerts_iff.mpr (Finset.mem_filter.mp hu).2.2⟩

private lemma clusterVerts_connected {n : ℕ} (hn : 1 ≤ n) (c : ClusterLabel (n + 1)) :
    ((burntPancakeGraph (n + 1)).induce (clusterVerts n c)).Connected :=
  (clusterIso n c).connected_iff.mpr (burntPancakeGraph_connected hn)

private lemma twoClusters_connected {n : ℕ} (hn : 1 ≤ n) {a b : ClusterLabel (n + 1)}
    (hab : a.1 ≠ b.1) :
    ((burntPancakeGraph (n + 1)).induce (clusterVerts n a ∪ clusterVerts n b)).Connected := by
  let G := burntPancakeGraph (n + 1)
  let A := clusterVerts n a ∪ clusterVerts n b
  obtain ⟨u, hua, hub⟩ := exists_cross_edge_of_fst_ne hn hab
  have huA : u ∈ A := Or.inl hua
  have houtA : outNeighbor u ∈ A := Or.inr hub
  have hreach_in : ∀ (c : ClusterLabel (n + 1)) (hc : clusterVerts n c ⊆ A)
      {x y : SignedPerm (n + 1)} (hx : x ∈ clusterVerts n c) (hy : y ∈ clusterVerts n c),
      (G.induce A).Reachable ⟨x, hc hx⟩ ⟨y, hc hy⟩ := fun c hc _ _ hx hy ↦
    ((clusterVerts_connected hn c).preconnected ⟨_, hx⟩ ⟨_, hy⟩).map
      (show G.induce (clusterVerts n c) →g G.induce A from
        { toFun := fun z ↦ ⟨z.1, hc z.2⟩, map_rel' := fun h ↦ h })
  have hto_u : ∀ z : ↥A, (G.induce A).Reachable z ⟨u, huA⟩ := by
    intro ⟨z, hz⟩
    rcases hz with hza | hzb
    · exact hreach_in a Set.subset_union_left hza hua
    · exact (hreach_in b Set.subset_union_right hzb hub).trans
        (Adj.reachable (outNeighbor_adj u).symm)
  exact { preconnected := fun x y ↦ (hto_u x).trans (hto_u y).symm, nonempty := ⟨⟨u, huA⟩⟩ }

/-! ### 2. Three-Cluster Connectivity, Outward-Deleted Repair, and Counterexample in $BP_3$ -/

private lemma puncturedCluster_connected (c : ClusterLabel 3) {D : Set (SignedPerm 3)}
    (hDc : (D ∩ clusterVerts 2 c).Subsingleton) :
    ((burntPancakeGraph 3).induce (clusterVerts 2 c \ D)).Connected := by
  let G := burntPancakeGraph 3
  let x₀ : SignedPerm 3 := ((clusterIso 2 c).symm 1).1
  have hx₀ : x₀ ∈ clusterVerts 2 c := ((clusterIso 2 c).symm 1).2
  let x₁ : SignedPerm 3 := ((clusterIso 2 c).symm ((1 : SignedPerm 2).reverseInterval 0 0)).1
  have hx₁ : x₁ ∈ clusterVerts 2 c :=
    ((clusterIso 2 c).symm ((1 : SignedPerm 2).reverseInterval 0 0)).2
  have hx₁₀ : x₁ ≠ x₀ := fun h ↦
    reverseInterval_zero_ne (1 : SignedPerm 2) 0
      ((clusterIso 2 c).symm.injective (Subtype.ext h))
  have hne : Nonempty ↥(clusterVerts 2 c \ D) := by
    by_cases hx₀D : x₀ ∈ D
    · exact ⟨⟨x₁, hx₁, fun hx₁D ↦ hx₁₀ (hDc ⟨hx₁D, hx₁⟩ ⟨hx₀D, hx₀⟩)⟩⟩
    · exact ⟨⟨x₀, hx₀, hx₀D⟩⟩
  have hc_vc : (G.induce (clusterVerts 2 c)).IsVertexConnected 2 :=
    (clusterIso 2 c).isVertexConnected_iff.mp (burntPancakeGraph_isVertexConnected (le_refl 2))
  let Sc : Set (clusterVerts 2 c) := {z | z.1 ∈ D}
  have hSc_lt : Sc.encard < (2 : ℕ∞) := by
    by_cases hSc : Sc.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hSc
      have hSc_eq : Sc = {z₀} := Set.ext fun z ↦
        ⟨fun hz ↦ Set.mem_singleton_iff.mpr (Subtype.ext (hDc ⟨hz, z.2⟩ ⟨hz₀, z₀.2⟩)),
         fun hz ↦ (Set.mem_singleton_iff.mp hz).symm ▸ hz₀⟩
      rw [hSc_eq, Set.encard_singleton]
      exact_mod_cast (by decide : 1 < 2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hSc, Set.encard_empty]
      exact_mod_cast (by decide : 0 < 2)
  have hpre := (SimpleGraph.isVertexConnected_iff.mp hc_vc).2 hSc_lt
  let liftHom : (G.induce (clusterVerts 2 c)).induce Scᶜ →g G.induce (clusterVerts 2 c \ D) :=
    { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩, map_rel' := fun h ↦ h }
  exact
    { preconnected := fun u v ↦ (hpre ⟨⟨u.1, u.2.1⟩, u.2.2⟩ ⟨⟨v.1, v.2.1⟩, v.2.2⟩).map liftHom
      nonempty := hne }

/-- Deleting at most one vertex per cluster from three pairwise distinct clusters of
`burntPancakeGraph 3` leaves their induced union connected provided every deleted vertex has its
out-neighbor outside that three-cluster union. -/
theorem burntPancakeThreeClusters_delete_outward_connected
    {j₁ j₂ j₃ : ClusterLabel 3} (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃)
    {D : Set (SignedPerm 3)}
    (hD₁ : (D ∩ clusterVerts 2 j₁).Subsingleton)
    (hD₂ : (D ∩ clusterVerts 2 j₂).Subsingleton)
    (hD₃ : (D ∩ clusterVerts 2 j₃).Subsingleton)
    (hout : ∀ u ∈ D,
      outNeighbor u ∉ clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃) :
    ((burntPancakeGraph 3).induce
      ((clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃) \ D)).Connected := by
  let G := burntPancakeGraph 3
  let H_verts := clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃
  let A := H_verts \ D
  have hsub₁ : clusterVerts 2 j₁ ⊆ H_verts := fun _ h ↦ Or.inl (Or.inl h)
  have hsub₂ : clusterVerts 2 j₂ ⊆ H_verts := fun _ h ↦ Or.inl (Or.inr h)
  have hsub₃ : clusterVerts 2 j₃ ⊆ H_verts := fun _ h ↦ Or.inr h
  have hconn₁ := puncturedCluster_connected j₁ hD₁
  have hconn₂ := puncturedCluster_connected j₂ hD₂
  have hconn₃ := puncturedCluster_connected j₃ hD₃
  obtain ⟨⟨v₁, hv₁c, hv₁D⟩⟩ := hconn₁.nonempty
  obtain ⟨⟨v₂, hv₂c, hv₂D⟩⟩ := hconn₂.nonempty
  obtain ⟨⟨v₃, hv₃c, hv₃D⟩⟩ := hconn₃.nonempty
  have hv₁A : v₁ ∈ A := ⟨hsub₁ hv₁c, hv₁D⟩
  have hv₂A : v₂ ∈ A := ⟨hsub₂ hv₂c, hv₂D⟩
  have hv₃A : v₃ ∈ A := ⟨hsub₃ hv₃c, hv₃D⟩
  have hreach_in : ∀ {c : ClusterLabel 3} (hc_conn : (G.induce (clusterVerts 2 c \ D)).Connected)
      (hcH : clusterVerts 2 c ⊆ H_verts) {x y : SignedPerm 3}
      (hx : x ∈ clusterVerts 2 c \ D) (hy : y ∈ clusterVerts 2 c \ D),
      (G.induce A).Reachable ⟨x, hcH hx.1, hx.2⟩ ⟨y, hcH hy.1, hy.2⟩ :=
    fun {c} hc_conn hcH _ _ hx hy ↦
      (hc_conn.preconnected ⟨_, hx⟩ ⟨_, hy⟩).map
        (show G.induce (clusterVerts 2 c \ D) →g G.induce A from
          { toFun := fun z ↦ ⟨z.1, hcH z.2.1, z.2.2⟩, map_rel' := fun h ↦ h })
  have hlink : ∀ {a b : ClusterLabel 3} (hab : a.1 ≠ b.1)
      (ha_conn : (G.induce (clusterVerts 2 a \ D)).Connected)
      (hb_conn : (G.induce (clusterVerts 2 b \ D)).Connected)
      (haH : clusterVerts 2 a ⊆ H_verts) (hbH : clusterVerts 2 b ⊆ H_verts)
      {va vb : SignedPerm 3} (hva : va ∈ clusterVerts 2 a \ D) (hvb : vb ∈ clusterVerts 2 b \ D),
      (G.induce A).Reachable ⟨va, haH hva.1, hva.2⟩ ⟨vb, hbH hvb.1, hvb.2⟩ := by
    intro a b hab ha_conn hb_conn haH hbH va vb hva hvb
    obtain ⟨u, hua, hub⟩ := exists_cross_edge_of_fst_ne (by omega) hab
    have huD : u ∉ D := fun h ↦ hout u h (hbH hub)
    have huoutD : outNeighbor u ∉ D := fun h ↦
      hout (outNeighbor u) h (by rw [outNeighbor_outNeighbor]; exact haH hua)
    have hr₁ := hreach_in ha_conn haH hva ⟨hua, huD⟩
    have hr₂ : (G.induce A).Reachable ⟨u, haH hua, huD⟩ ⟨outNeighbor u, hbH hub, huoutD⟩ :=
      Adj.reachable (outNeighbor_adj u)
    have hr₃ := hreach_in hb_conn hbH ⟨hub, huoutD⟩ hvb
    exact hr₁.trans (hr₂.trans hr₃)
  have hto_v₁ : (G.induce A).Reachable ⟨v₂, hv₂A⟩ ⟨v₁, hv₁A⟩ ∧
      (G.induce A).Reachable ⟨v₃, hv₃A⟩ ⟨v₁, hv₁A⟩ := by
    by_cases h12 : j₁.1 = j₂.1
    · obtain ⟨h31, h32⟩ := fst_ne_of_three_distinct h₁₂ h₁₃ h₂₃ h12
      have hr₃₁ := hlink h31 hconn₃ hconn₁ hsub₃ hsub₁ ⟨hv₃c, hv₃D⟩ ⟨hv₁c, hv₁D⟩
      have hr₃₂ := hlink h32 hconn₃ hconn₂ hsub₃ hsub₂ ⟨hv₃c, hv₃D⟩ ⟨hv₂c, hv₂D⟩
      exact ⟨hr₃₂.symm.trans hr₃₁, hr₃₁⟩
    · by_cases h13 : j₁.1 = j₃.1
      · obtain ⟨h21, h23⟩ := fst_ne_of_three_distinct h₁₃ h₁₂ h₂₃.symm h13
        have hr₂₁ := hlink h21 hconn₂ hconn₁ hsub₂ hsub₁ ⟨hv₂c, hv₂D⟩ ⟨hv₁c, hv₁D⟩
        have hr₂₃ := hlink h23 hconn₂ hconn₃ hsub₂ hsub₃ ⟨hv₂c, hv₂D⟩ ⟨hv₃c, hv₃D⟩
        exact ⟨hr₂₁, hr₂₃.symm.trans hr₂₁⟩
      · exact ⟨hlink (Ne.symm h12) hconn₂ hconn₁ hsub₂ hsub₁ ⟨hv₂c, hv₂D⟩ ⟨hv₁c, hv₁D⟩,
          hlink (Ne.symm h13) hconn₃ hconn₁ hsub₃ hsub₁ ⟨hv₃c, hv₃D⟩ ⟨hv₁c, hv₁D⟩⟩
  have hall : ∀ z : ↥A, (G.induce A).Reachable z ⟨v₁, hv₁A⟩ := by
    intro ⟨z, hzH, hzD⟩
    rcases hzH with (hz₁ | hz₂) | hz₃
    · exact hreach_in hconn₁ hsub₁ ⟨hz₁, hzD⟩ ⟨hv₁c, hv₁D⟩
    · exact (hreach_in hconn₂ hsub₂ ⟨hz₂, hzD⟩ ⟨hv₂c, hv₂D⟩).trans hto_v₁.1
    · exact (hreach_in hconn₃ hsub₃ ⟨hz₃, hzD⟩ ⟨hv₃c, hv₃D⟩).trans hto_v₁.2
  exact { preconnected := fun x y ↦ (hall x).trans (hall y).symm, nonempty := ⟨⟨v₁, hv₁A⟩⟩ }

/-- For any three pairwise distinct clusters `j₁, j₂, j₃` of `burntPancakeGraph 3`, their induced
union is connected. -/
theorem burntPancakeThreeClusters_connected
    {j₁ j₂ j₃ : ClusterLabel 3} (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃) :
    ((burntPancakeGraph 3).induce
      (clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃)).Connected := by
  rw [← Set.sdiff_empty (s := clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃)]
  exact burntPancakeThreeClusters_delete_outward_connected h₁₂ h₁₃ h₂₃
    (by simp) (by simp) (by simp) (by simp)

/-- For any three pairwise distinct clusters `j₁, j₂, j₃` of `burntPancakeGraph 3`, the complement
of their union induces a connected subgraph of `burntPancakeGraph 3`. -/
theorem burntPancakeThreeClusters_compl_connected
    {j₁ j₂ j₃ : ClusterLabel 3} (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃) :
    ((burntPancakeGraph 3).induce
      (clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃)ᶜ).Connected := by
  classical
  let S : Finset (ClusterLabel 3) := {j₁, j₂, j₃}
  have hS_card : #S = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]),
      Finset.card_insert_of_notMem (by simp [h₂₃]), Finset.card_singleton]
  have hSc_card : #(Sᶜ) = 3 := by
    rw [Finset.card_compl, card_clusterLabel 3, hS_card]
  obtain ⟨k₁, k₂, k₃, hk₁₂, hk₁₃, hk₂₃, hSc_eq⟩ := Finset.card_eq_three.mp hSc_card
  have hcompl_eq : (clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃)ᶜ =
      clusterVerts 2 k₁ ∪ clusterVerts 2 k₂ ∪ clusterVerts 2 k₃ := by
    ext u
    have hmem :
        clusterLabel u ∉ S ↔ clusterLabel u ∈ ({k₁, k₂, k₃} : Finset (ClusterLabel 3)) := by
      rw [← Finset.mem_compl, hSc_eq]
    simp only [Set.mem_compl_iff, Set.mem_union, mem_clusterVerts_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
    tauto
  rw [hcompl_eq]
  exact burntPancakeThreeClusters_connected hk₁₂ hk₁₃ hk₂₃

/-- There exist three pairwise distinct clusters `j₁, j₂, j₃` of `burntPancakeGraph 3` and
vertices `a₁ ∈ clusterVerts 2 j₁`, `a₂ ∈ clusterVerts 2 j₂`, `a₃ ∈ clusterVerts 2 j₃` whose
deletion disconnects the three-cluster union. -/
theorem not_burntPancakeThreeClusters_connected_delete_three :
    ∃ (j₁ j₂ j₃ : ClusterLabel 3), j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      ∃ a₁ ∈ clusterVerts 2 j₁, ∃ a₂ ∈ clusterVerts 2 j₂, ∃ a₃ ∈ clusterVerts 2 j₃,
        ¬((burntPancakeGraph 3).induce
          ((clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃) \
            {a₁, a₂, a₃})).Connected := by
  let j₁ : ClusterLabel 3 := (0, true)
  let j₂ : ClusterLabel 3 := (0, false)
  let j₃ : ClusterLabel 3 := (1, true)
  have h₁₂ : j₁ ≠ j₂ := by decide
  have h₁₃ : j₁ ≠ j₃ := by decide
  have h₂₃ : j₂ ≠ j₃ := by decide
  have hj₁₂_neg : j₁ = negClusterLabel j₂ := by rw [negClusterLabel_def]; decide
  have hj₁₃_neg : j₁ ≠ negClusterLabel j₃ := by rw [negClusterLabel_def]; decide
  let F : Finset (SignedPerm 3) :=
    Finset.univ.filter fun u ↦ clusterLabel u = j₁ ∧ clusterLabel (outNeighbor u) = j₃
  have hF_card : #F = 2 := by
    dsimp only [F]
    rw [card_filter_clusterLabel_outNeighbor h₁₃,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj₁₃_neg]
    rfl
  obtain ⟨u₁, u₂, hu₁₂, hF_eq⟩ := Finset.card_eq_two.mp hF_card
  have hu₁F : u₁ ∈ F := hF_eq ▸ Finset.mem_insert_self u₁ {u₂}
  have hu₂F : u₂ ∈ F := hF_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
  obtain ⟨hu₁_j₁, _⟩ := (Finset.mem_filter.mp hu₁F).2
  obtain ⟨hu₂_j₁, hu₂_out⟩ := (Finset.mem_filter.mp hu₂F).2
  let a₁ : SignedPerm 3 := u₁
  let a₂ : SignedPerm 3 := ((clusterIso 2 j₂).symm 1).1
  let y : SignedPerm 3 := ((clusterIso 2 j₂).symm ((1 : SignedPerm 2).reverseInterval 0 0)).1
  let a₃ : SignedPerm 3 := outNeighbor u₂
  have ha₁ : a₁ ∈ clusterVerts 2 j₁ := mem_clusterVerts_iff.mpr hu₁_j₁
  have ha₂ : a₂ ∈ clusterVerts 2 j₂ := ((clusterIso 2 j₂).symm 1).2
  have hy_j₂ : y ∈ clusterVerts 2 j₂ :=
    ((clusterIso 2 j₂).symm ((1 : SignedPerm 2).reverseInterval 0 0)).2
  have ha₃ : a₃ ∈ clusterVerts 2 j₃ := mem_clusterVerts_iff.mpr hu₂_out
  have hy_ne_a₂ : y ≠ a₂ := fun h ↦
    reverseInterval_zero_ne (1 : SignedPerm 2) 0
      ((clusterIso 2 j₂).symm.injective (Subtype.ext h))
  refine ⟨j₁, j₂, j₃, h₁₂, h₁₃, h₂₃, a₁, ha₁, a₂, ha₂, a₃, ha₃, fun hconn ↦ ?_⟩
  let H_keep := (clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃) \ {a₁, a₂, a₃}
  have hu₂_keep : u₂ ∈ H_keep := by
    refine ⟨Or.inl (Or.inl (mem_clusterVerts_iff.mpr hu₂_j₁)), ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hu₁₂.symm,
      fun h ↦ h₁₂ (hu₂_j₁.symm.trans (h ▸ mem_clusterVerts_iff.mp ha₂)),
      fun h ↦ h₁₃ (hu₂_j₁.symm.trans (h ▸ hu₂_out))⟩
  have hy_keep : y ∈ H_keep := by
    refine ⟨Or.inl (Or.inr hy_j₂), ?_⟩
    have hy_lbl : clusterLabel y = j₂ := mem_clusterVerts_iff.mp hy_j₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ h₁₂ ((h ▸ hy_lbl).symm.trans hu₁_j₁).symm, hy_ne_a₂,
      fun h ↦ h₂₃ (hy_lbl.symm.trans (h ▸ hu₂_out))⟩
  have htrap : ∀ {v w : ↥H_keep}, ((burntPancakeGraph 3).induce H_keep).Walk v w →
      clusterLabel v.1 = j₁ → clusterLabel w.1 = j₁ := by
    intro v w p
    induction p with
    | nil => exact id
    | @cons v z w hadj q ih =>
      intro hv_j₁
      refine ih ?_
      by_contra hz_ne
      have hz_eq : z.1 = outNeighbor v.1 :=
        adj_and_clusterLabel_ne_iff.mp ⟨hadj, hv_j₁ ▸ Ne.symm hz_ne⟩
      have hv_not_del : v.1 ∉ ({a₁, a₂, a₃} : Set (SignedPerm 3)) := v.2.2
      have hz_not_del : z.1 ∉ ({a₁, a₂, a₃} : Set (SignedPerm 3)) := z.2.2
      rcases z.2.1 with (hz₁ | hz₂) | hz₃
      · exact hz_ne (mem_clusterVerts_iff.mp hz₁)
      · have hz_lbl : clusterLabel (outNeighbor v.1) = j₂ :=
          hz_eq ▸ mem_clusterVerts_iff.mp hz₂
        let F₁₂ : Finset (SignedPerm 3) :=
          Finset.univ.filter fun u ↦ clusterLabel u = j₁ ∧ clusterLabel (outNeighbor u) = j₂
        have hF₁₂_zero : #F₁₂ = 0 := by
          dsimp only [F₁₂]
          rw [card_filter_clusterLabel_outNeighbor h₁₂,
            ite_eq_left_iff.mpr fun h ↦ absurd hj₁₂_neg h]
        have hv_mem : v.1 ∈ F₁₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_j₁, hz_lbl⟩
        rw [Finset.card_eq_zero.mp hF₁₂_zero] at hv_mem
        exact (Finset.notMem_empty _ hv_mem).elim
      · have hv_mem : v.1 ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_j₁, hz_eq ▸ mem_clusterVerts_iff.mp hz₃⟩
        rw [hF_eq, Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with hv_eq | hv_eq
        · exact hv_not_del (by simp [a₁, hv_eq])
        · exact hz_not_del (by simp [a₃, hz_eq, hv_eq])
  obtain ⟨p⟩ := hconn.preconnected ⟨u₂, hu₂_keep⟩ ⟨y, hy_keep⟩
  exact h₁₂ ((htrap p hu₂_j₁).symm.trans (mem_clusterVerts_iff.mp hy_j₂))

/-! ### 3. Three-Cluster Tree Packing in $BP_{n+1}$ -/

private lemma injective_of_outNeighbor_mem {n k : ℕ} {l : Fin k → ClusterLabel (n + 1)}
    (hl : Function.Injective l) {u : Fin k → SignedPerm (n + 1)}
    (hu : ∀ i, outNeighbor (u i) ∈ clusterVerts n (l i)) : Function.Injective u :=
  fun i₁ i₂ heq ↦ hl ((mem_clusterVerts_iff.mp (hu i₁)).symm.trans
    ((congrArg (fun q ↦ clusterLabel (outNeighbor q)) heq).trans
      (mem_clusterVerts_iff.mp (hu i₂))))

private lemma exists_trees_of_card_good_clusters {n : ℕ} (hn : 2 ≤ n)
    {j₁ j₂ j₃ : ClusterLabel (n + 1)} (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃)
    {x y z : SignedPerm (n + 1)} (hx : x ∈ clusterVerts n j₁)
    (hy : y ∈ clusterVerts n j₂) (hz : z ∈ clusterVerts n j₃)
    (hcard : n ≤ #(((({j₁.1, j₂.1, j₃.1} : Finset (Fin (n + 1)))ᶜ) ×ˢ
      (Finset.univ : Finset Bool)))) :
    ∃ T : Fin n → (burntPancakeGraph (n + 1)).Subgraph,
      (burntPancakeGraph (n + 1)).InternallyEdgeDisjointTrees {x, y, z} T := by
  let Good : Finset (ClusterLabel (n + 1)) :=
    (({j₁.1, j₂.1, j₃.1} : Finset (Fin (n + 1)))ᶜ) ×ˢ (Finset.univ : Finset Bool)
  obtain ⟨l, hl_inj, hl_mem⟩ := exists_injective_of_le_card (F := Good) hcard
  have hl_ne : ∀ i : Fin n,
      (l i).1 ≠ j₁.1 ∧ (l i).1 ≠ j₂.1 ∧ (l i).1 ≠ j₃.1 := by
    intro i
    have hi := (Finset.mem_product.mp (hl_mem i)).1
    simpa [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using hi
  have hn1 : 1 ≤ n := by omega
  choose u hu_c hu_out using fun i : Fin n ↦
    exists_cross_edge_of_fst_ne hn1 (hl_ne i).1.symm
  choose v hv_c hv_out using fun i : Fin n ↦
    exists_cross_edge_of_fst_ne hn1 (hl_ne i).2.1.symm
  choose w hw_c hw_out using fun i : Fin n ↦
    exists_cross_edge_of_fst_ne hn1 (hl_ne i).2.2.symm
  have hvc := burntPancakeGraph_isVertexConnected hn
  exact exists_trees_of_three_clusters_of_isVertexConnected
    (clusterVerts_disjoint h₁₂) (clusterVerts_disjoint h₁₃) (clusterVerts_disjoint h₂₃)
    ((clusterIso n j₁).isVertexConnected_iff.mp hvc)
    ((clusterIso n j₂).isVertexConnected_iff.mp hvc)
    ((clusterIso n j₃).isVertexConnected_iff.mp hvc)
    (D := fun i ↦ clusterVerts n (l i))
    (fun i₁ i₂ hne ↦ clusterVerts_disjoint (hl_inj.ne hne))
    (fun i ↦ clusterVerts_disjoint fun h ↦ (hl_ne i).1 (congrArg Prod.fst h.symm))
    (fun i ↦ clusterVerts_disjoint fun h ↦ (hl_ne i).2.1 (congrArg Prod.fst h.symm))
    (fun i ↦ clusterVerts_disjoint fun h ↦ (hl_ne i).2.2 (congrArg Prod.fst h.symm))
    (fun i ↦ clusterVerts_connected hn1 (l i))
    hx hy hz hu_c hv_c hw_c
    (injective_of_outNeighbor_mem hl_inj hu_out)
    (injective_of_outNeighbor_mem hl_inj hv_out)
    (injective_of_outNeighbor_mem hl_inj hw_out)
    hu_out hv_out hw_out
    (fun i ↦ outNeighbor_adj (u i))
    (fun i ↦ outNeighbor_adj (v i))
    (fun i ↦ outNeighbor_adj (w i))

private lemma burntPancakeFour_three_clusters_non_opposite
    {j₁ j₂ j₃ : ClusterLabel 4}
    (hf₁₂ : j₁.1 ≠ j₂.1) (hf₁₃ : j₁.1 ≠ j₃.1) (hf₂₃ : j₂.1 ≠ j₃.1)
    {x y z : SignedPerm 4} (hx : x ∈ clusterVerts 3 j₁)
    (hy : y ∈ clusterVerts 3 j₂) (hz : z ∈ clusterVerts 3 j₃) :
    ∃ T : Fin 3 → (burntPancakeGraph 4).Subgraph,
      (burntPancakeGraph 4).InternallyEdgeDisjointTrees {x, y, z} T := by
  have h₁₂ : j₁ ≠ j₂ := fun h ↦ hf₁₂ (congrArg Prod.fst h)
  have h₁₃ : j₁ ≠ j₃ := fun h ↦ hf₁₃ (congrArg Prod.fst h)
  have h₂₃ : j₂ ≠ j₃ := fun h ↦ hf₂₃ (congrArg Prod.fst h)
  have hlt : #({j₁.1, j₂.1, j₃.1} : Finset (Fin 4)) < #(Finset.univ : Finset (Fin 4)) := by
    have hle3 : #({j₁.1, j₂.1, j₃.1} : Finset (Fin 4)) ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₄, _, hi₄_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hi₄₁ : i₄ ≠ j₁.1 := fun h ↦ hi₄_not (by simp [h])
  have hi₄₂ : i₄ ≠ j₂.1 := fun h ↦ hi₄_not (by simp [h])
  have hi₄₃ : i₄ ≠ j₃.1 := fun h ↦ hi₄_not (by simp [h])
  let l₀ : ClusterLabel 4 := (i₄, true)
  let l₁ : ClusterLabel 4 := (i₄, false)
  let D : Fin 3 → Set (SignedPerm 4) :=
    ![clusterVerts 3 l₀, clusterVerts 3 l₁,
      clusterVerts 3 (negClusterLabel j₂) ∪ clusterVerts 3 (negClusterLabel j₃)]
  have hl₀₁ : l₀ ≠ l₁ := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  have hl₀_n₂ : l₀ ≠ negClusterLabel j₂ :=
    fun h ↦ hi₄₂ ((congrArg Prod.fst h).trans (negClusterLabel_fst j₂))
  have hl₀_n₃ : l₀ ≠ negClusterLabel j₃ :=
    fun h ↦ hi₄₃ ((congrArg Prod.fst h).trans (negClusterLabel_fst j₃))
  have hl₁_n₂ : l₁ ≠ negClusterLabel j₂ :=
    fun h ↦ hi₄₂ ((congrArg Prod.fst h).trans (negClusterLabel_fst j₂))
  have hl₁_n₃ : l₁ ≠ negClusterLabel j₃ :=
    fun h ↦ hi₄₃ ((congrArg Prod.fst h).trans (negClusterLabel_fst j₃))
  have hd₀₂ := (clusterVerts_disjoint hl₀_n₂).sup_right (clusterVerts_disjoint hl₀_n₃)
  have hd₁₂ := (clusterVerts_disjoint hl₁_n₂).sup_right (clusterVerts_disjoint hl₁_n₃)
  have hDdisj : Pairwise fun a b ↦ Disjoint (D a) (D b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | exact clusterVerts_disjoint hl₀₁ |
        exact (clusterVerts_disjoint hl₀₁).symm | exact hd₀₂ | exact hd₀₂.symm |
        exact hd₁₂ | exact hd₁₂.symm
  have hdisj_of : ∀ {c : ClusterLabel 4},
      c ≠ l₀ → c ≠ l₁ → c ≠ negClusterLabel j₂ → c ≠ negClusterLabel j₃ →
      ∀ r : Fin 3, Disjoint (clusterVerts 3 c) (D r) := by
    intro c hc₀ hc₁ hc₂ hc₃ r
    fin_cases r
    exacts [clusterVerts_disjoint hc₀, clusterVerts_disjoint hc₁,
      (clusterVerts_disjoint hc₂).sup_right (clusterVerts_disjoint hc₃)]
  have hC₁D := hdisj_of (fun h ↦ hi₄₁ (congrArg Prod.fst h).symm)
    (fun h ↦ hi₄₁ (congrArg Prod.fst h).symm)
    (fun h ↦ hf₁₂ ((congrArg Prod.fst h).trans (negClusterLabel_fst j₂)))
    (fun h ↦ hf₁₃ ((congrArg Prod.fst h).trans (negClusterLabel_fst j₃)))
  have hC₂D := hdisj_of (fun h ↦ hi₄₂ (congrArg Prod.fst h).symm)
    (fun h ↦ hi₄₂ (congrArg Prod.fst h).symm)
    (negClusterLabel_ne j₂).symm
    (fun h ↦ hf₂₃ ((congrArg Prod.fst h).trans (negClusterLabel_fst j₃)))
  have hC₃D := hdisj_of (fun h ↦ hi₄₃ (congrArg Prod.fst h).symm)
    (fun h ↦ hi₄₃ (congrArg Prod.fst h).symm)
    (fun h ↦ hf₂₃ (((congrArg Prod.fst h).trans (negClusterLabel_fst j₂)).symm))
    (negClusterLabel_ne j₃).symm
  have hDconn : ∀ r : Fin 3, ((burntPancakeGraph 4).induce (D r)).Connected := by
    intro r; fin_cases r
    exacts [clusterVerts_connected (by omega) l₀, clusterVerts_connected (by omega) l₁,
      twoClusters_connected (by omega) (by simpa using hf₂₃)]
  let tu : Fin 3 → ClusterLabel 4 := ![l₀, l₁, negClusterLabel j₂]
  let tv : Fin 3 → ClusterLabel 4 := ![l₀, l₁, negClusterLabel j₃]
  have htu_inj : Function.Injective tu := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab hl₀₁ | exact absurd hab hl₀₁.symm |
        exact absurd hab hl₀_n₂ | exact absurd hab hl₀_n₂.symm |
        exact absurd hab hl₁_n₂ | exact absurd hab hl₁_n₂.symm
  have htv_inj : Function.Injective tv := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab hl₀₁ | exact absurd hab hl₀₁.symm |
        exact absurd hab hl₀_n₃ | exact absurd hab hl₀_n₃.symm |
        exact absurd hab hl₁_n₃ | exact absurd hab hl₁_n₃.symm
  have hj₁_tu : ∀ r : Fin 3, j₁.1 ≠ (tu r).1 := by
    intro r; fin_cases r <;> simp [tu, l₀, l₁, hi₄₁.symm, hf₁₂]
  have hj₂_tv : ∀ r : Fin 3, j₂.1 ≠ (tv r).1 := by
    intro r; fin_cases r <;> simp [tv, l₀, l₁, hi₄₂.symm, hf₂₃]
  have hj₃_tu : ∀ r : Fin 3, j₃.1 ≠ (tu r).1 := by
    intro r; fin_cases r <;> simp [tu, l₀, l₁, hi₄₃.symm, hf₂₃.symm]
  choose u hu_c hu_out using fun r ↦ exists_cross_edge_of_fst_ne (by omega) (hj₁_tu r)
  choose v hv_c hv_out using fun r ↦ exists_cross_edge_of_fst_ne (by omega) (hj₂_tv r)
  choose w hw_c hw_out using fun r ↦ exists_cross_edge_of_fst_ne (by omega) (hj₃_tu r)
  have hu_D : ∀ r, outNeighbor (u r) ∈ D r := by
    intro r; fin_cases r; exacts [hu_out 0, hu_out 1, Or.inl (hu_out 2)]
  have hv_D : ∀ r, outNeighbor (v r) ∈ D r := by
    intro r; fin_cases r; exacts [hv_out 0, hv_out 1, Or.inr (hv_out 2)]
  have hw_D : ∀ r, outNeighbor (w r) ∈ D r := by
    intro r; fin_cases r; exacts [hw_out 0, hw_out 1, Or.inl (hw_out 2)]
  have hvc := burntPancakeGraph_isVertexConnected (show 2 ≤ 3 by omega)
  exact exists_trees_of_three_clusters_of_isVertexConnected
    (clusterVerts_disjoint h₁₂) (clusterVerts_disjoint h₁₃) (clusterVerts_disjoint h₂₃)
    ((clusterIso 3 j₁).isVertexConnected_iff.mp hvc)
    ((clusterIso 3 j₂).isVertexConnected_iff.mp hvc)
    ((clusterIso 3 j₃).isVertexConnected_iff.mp hvc)
    hDdisj hC₁D hC₂D hC₃D hDconn hx hy hz hu_c hv_c hw_c
    (injective_of_outNeighbor_mem htu_inj hu_out)
    (injective_of_outNeighbor_mem htv_inj hv_out)
    (injective_of_outNeighbor_mem htu_inj hw_out)
    hu_D hv_D hw_D
    (fun r ↦ outNeighbor_adj (u r))
    (fun r ↦ outNeighbor_adj (v r))
    (fun r ↦ outNeighbor_adj (w r))

private lemma exists_outward_step_bp3 {j₁ j₂ j₃ c : ClusterLabel 3}
    (hc : c = j₁ ∨ c = j₂ ∨ c = j₃) {q : SignedPerm 3} (hq : q ∈ clusterVerts 2 c) :
    let H_verts := clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃
    ∃ (u : SignedPerm 3) (Dq : Set (SignedPerm 3)) (p : (burntPancakeGraph 3).Walk q u),
      p.IsPath ∧
      (∀ v ∈ p.support, v ∈ clusterVerts 2 c) ∧
      (∀ v ∈ p.support, v ≠ q → v ∈ Dq) ∧
      Dq ⊆ clusterVerts 2 c \ {q} ∧
      Dq.Subsingleton ∧
      (∀ d ∈ Dq, outNeighbor d ∉ H_verts) ∧
      outNeighbor u ∉ H_verts := by
  classical
  intro H_verts
  by_cases hq_out : outNeighbor q ∉ H_verts
  · refine ⟨q, ∅, Walk.nil, Walk.IsPath.nil, ?_, ?_, Set.empty_subset _,
      Set.subsingleton_empty, fun _ hd ↦ hd.elim, hq_out⟩
    · intro v hv
      rw [Walk.support_nil, List.mem_singleton] at hv
      exact hv ▸ hq
    · intro v hv hvq
      rw [Walk.support_nil, List.mem_singleton] at hv
      exact absurd hv hvq
  · push Not at hq_out
    have hex : ∃ i : Fin 2, outNeighbor (q.reverseInterval 0 i.castSucc) ∉ H_verts := by
      by_contra hall
      push Not at hall
      let f : Option (Fin 2) → ClusterLabel 3 := fun o ↦
        o.elim (clusterLabel (outNeighbor q))
          fun i ↦ clusterLabel (outNeighbor (q.reverseInterval 0 i.castSucc))
      let S : Finset (ClusterLabel 3) := ({j₁, j₂, j₃} : Finset (ClusterLabel 3)).erase c
      have hmem_H : ∀ w : SignedPerm 3,
          w ∈ H_verts → clusterLabel w ∈ ({j₁, j₂, j₃} : Finset (ClusterLabel 3)) := by
        intro w hw
        rcases hw with (hw₁ | hw₂) | hw₃ <;>
          simp [mem_clusterVerts_iff.mp ‹_›]
      have hf_S : ∀ o : Option (Fin 2), f o ∈ S := by
        intro o
        cases o with
        | none =>
          refine Finset.mem_erase.mpr ⟨?_, hmem_H _ hq_out⟩
          exact fun h ↦ outNeighbor_notMem_clusterVerts hq (mem_clusterVerts_iff.mpr h)
        | some i =>
          refine Finset.mem_erase.mpr ⟨?_, hmem_H _ (hall i)⟩
          exact fun h ↦ outNeighbor_notMem_clusterVerts
            (reverseInterval_castSucc_mem_clusterVerts hq i) (mem_clusterVerts_iff.mpr h)
      have himg_sub : Finset.univ.image f ⊆ S := by
        intro c' hc'
        obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hc'
        exact hf_S o
      have himg_card : #(Finset.univ.image f) = 3 := by
        rw [Finset.card_image_of_injective _ (clusterLabel_outNeighbor_injective q),
          Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      have hc_mem : c ∈ ({j₁, j₂, j₃} : Finset (ClusterLabel 3)) := by
        rcases hc with rfl | rfl | rfl <;> simp
      have hS_lt : #S < 3 := by
        calc
          #S < #({j₁, j₂, j₃} : Finset (ClusterLabel 3)) := Finset.card_erase_lt_of_mem hc_mem
          _ ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      have hle := Finset.card_le_card himg_sub
      omega
    obtain ⟨i, hi_out⟩ := hex
    let u := q.reverseInterval 0 i.castSucc
    have hu_c : u ∈ clusterVerts 2 c := reverseInterval_castSucc_mem_clusterVerts hq i
    have hu_ne : u ≠ q := reverseInterval_zero_ne q i.castSucc
    have hadj : (burntPancakeGraph 3).Adj q u :=
      (burntPancakeGraph_adj_iff 3 q u).mpr ⟨i.castSucc, rfl⟩
    refine ⟨u, {u}, hadj.toWalk, ?_, ?_, ?_, ?_, Set.subsingleton_singleton, ?_, hi_out⟩
    · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hu_ne.symm])
    · intro v hv
      simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      exact hv.elim (fun h ↦ h ▸ hq) (fun h ↦ h ▸ hu_c)
    · intro v hv hvq
      simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      exact Set.mem_singleton_iff.mpr (hv.resolve_left hvq)
    · intro d hd
      rw [Set.mem_singleton_iff.mp hd]
      exact ⟨hu_c, hu_ne⟩
    · intro d hd
      rwa [Set.mem_singleton_iff.mp hd]

private lemma burntPancakeThree_three_clusters
    {j₁ j₂ j₃ : ClusterLabel 3} (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃)
    {x y z : SignedPerm 3} (hx : x ∈ clusterVerts 2 j₁)
    (hy : y ∈ clusterVerts 2 j₂) (hz : z ∈ clusterVerts 2 j₃) :
    ∃ T : Fin 2 → (burntPancakeGraph 3).Subgraph,
      (burntPancakeGraph 3).InternallyEdgeDisjointTrees {x, y, z} T := by
  let G := burntPancakeGraph 3
  let H_verts := clusterVerts 2 j₁ ∪ clusterVerts 2 j₂ ∪ clusterVerts 2 j₃
  obtain ⟨ux, Dx, px, hpx_path, hpx_c, hpx_D, hDx_sub, hDx_ss, hDx_out, hux_out⟩ :=
    exists_outward_step_bp3 (j₁ := j₁) (j₂ := j₂) (j₃ := j₃) (Or.inl rfl) hx
  obtain ⟨uy, Dy, py, hpy_path, hpy_c, hpy_D, hDy_sub, hDy_ss, hDy_out, huy_out⟩ :=
    exists_outward_step_bp3 (j₁ := j₁) (j₂ := j₂) (j₃ := j₃) (Or.inr (Or.inl rfl)) hy
  obtain ⟨uz, Dz, pz, hpz_path, hpz_c, hpz_D, hDz_sub, hDz_ss, hDz_out, huz_out⟩ :=
    exists_outward_step_bp3 (j₁ := j₁) (j₂ := j₂) (j₃ := j₃) (Or.inr (Or.inr rfl)) hz
  let D := Dx ∪ Dy ∪ Dz
  have hDx_D : Dx ⊆ D := fun _ h ↦ Or.inl (Or.inl h)
  have hDy_D : Dy ⊆ D := fun _ h ↦ Or.inl (Or.inr h)
  have hDz_D : Dz ⊆ D := fun _ h ↦ Or.inr h
  have hC₁₂ := clusterVerts_disjoint h₁₂
  have hC₁₃ := clusterVerts_disjoint h₁₃
  have hC₂₃ := clusterVerts_disjoint h₂₃
  have hD₁ : D ∩ clusterVerts 2 j₁ = Dx := by
    ext w; refine ⟨fun ⟨hwD, hwc⟩ ↦ ?_, fun hw ↦ ⟨hDx_D hw, (hDx_sub hw).1⟩⟩
    rcases hwD with (hwx | hwy) | hwz
    exacts [hwx, absurd (hDy_sub hwy).1 (hC₁₂.notMem_of_mem_left hwc),
      absurd (hDz_sub hwz).1 (hC₁₃.notMem_of_mem_left hwc)]
  have hD₂ : D ∩ clusterVerts 2 j₂ = Dy := by
    ext w; refine ⟨fun ⟨hwD, hwc⟩ ↦ ?_, fun hw ↦ ⟨hDy_D hw, (hDy_sub hw).1⟩⟩
    rcases hwD with (hwx | hwy) | hwz
    exacts [absurd (hDx_sub hwx).1 (hC₁₂.symm.notMem_of_mem_left hwc), hwy,
      absurd (hDz_sub hwz).1 (hC₂₃.notMem_of_mem_left hwc)]
  have hD₃ : D ∩ clusterVerts 2 j₃ = Dz := by
    ext w; refine ⟨fun ⟨hwD, hwc⟩ ↦ ?_, fun hw ↦ ⟨hDz_D hw, (hDz_sub hw).1⟩⟩
    rcases hwD with (hwx | hwy) | hwz
    exacts [absurd (hDx_sub hwx).1 (hC₁₃.symm.notMem_of_mem_left hwc),
      absurd (hDy_sub hwy).1 (hC₂₃.symm.notMem_of_mem_left hwc), hwz]
  have hD_out : ∀ d ∈ D, outNeighbor d ∉ H_verts := fun d hd ↦ by
    rcases hd with (hdx | hdy) | hdz
    exacts [hDx_out d hdx, hDy_out d hdy, hDz_out d hdz]
  have hHD_conn := burntPancakeThreeClusters_delete_outward_connected h₁₂ h₁₃ h₂₃
    (hD₁.symm ▸ hDx_ss) (hD₂.symm ▸ hDy_ss) (hD₃.symm ▸ hDz_ss) hD_out
  have hx_HD : x ∈ H_verts \ D := ⟨Or.inl (Or.inl hx),
    fun hxD ↦ (hDx_sub (hD₁ ▸ ⟨hxD, hx⟩)).2 rfl⟩
  have hy_HD : y ∈ H_verts \ D := ⟨Or.inl (Or.inr hy),
    fun hyD ↦ (hDy_sub (hD₂ ▸ ⟨hyD, hy⟩)).2 rfl⟩
  have hz_HD : z ∈ H_verts \ D := ⟨Or.inr hz,
    fun hzD ↦ (hDz_sub (hD₃ ▸ ⟨hzD, hz⟩)).2 rfl⟩
  obtain ⟨T₁, hT₁_sub, hT₁_S, hT₁_verts⟩ := exists_isSubtree_in_set hHD_conn
    (show ({x, y, z} : Set (SignedPerm 3)) ⊆ H_verts \ D by
      intro w hw; rcases hw with rfl | rfl | rfl; exacts [hx_HD, hy_HD, hz_HD])
  obtain ⟨T₀, hT₀_sub, ha_mem, hT₀_verts⟩ := exists_isSubtree_in_set
    (burntPancakeThreeClusters_compl_connected h₁₂ h₁₃ h₂₃)
    (show ({outNeighbor ux, outNeighbor uy, outNeighbor uz} : Set (SignedPerm 3)) ⊆ H_vertsᶜ by
      intro w hw; rcases hw with rfl | rfl | rfl; exacts [hux_out, huy_out, huz_out])
  have hHc_C₁ : Disjoint H_vertsᶜ (clusterVerts 2 j₁) :=
    Set.disjoint_left.mpr fun _ hnc hc ↦ hnc (Or.inl (Or.inl hc))
  have hHc_C₂ : Disjoint H_vertsᶜ (clusterVerts 2 j₂) :=
    Set.disjoint_left.mpr fun _ hnc hc ↦ hnc (Or.inl (Or.inr hc))
  have hHc_C₃ : Disjoint H_vertsᶜ (clusterVerts 2 j₃) :=
    Set.disjoint_left.mpr fun _ hnc hc ↦ hnc (Or.inr hc)
  obtain ⟨T₂, hT₂_sub, hT₂_verts, hT₂_edges⟩ := attach_three_paths_isSubtree
    hT₀_sub hT₀_verts hHc_C₁ hHc_C₂ hHc_C₃ hC₁₂ hC₁₃ hC₂₃
    hpx_path hpy_path hpz_path hpx_c hpy_c hpz_c
    (ha_mem (by simp)) (ha_mem (by simp)) (ha_mem (by simp))
    (outNeighbor_adj ux) (outNeighbor_adj uy) (outNeighbor_adj uz)
  have hT₂_S : ({x, y, z} : Set (SignedPerm 3)) ⊆ T₂.verts := by
    intro w hw; rw [hT₂_verts]
    rcases hw with rfl | rfl | rfl
    exacts [Or.inl (Or.inl (Or.inr px.start_mem_support)),
      Or.inl (Or.inr py.start_mem_support), Or.inr pz.start_mem_support]
  have hp_eq : ∀ {q u : SignedPerm 3} {Dq : Set (SignedPerm 3)} {p : G.Walk q u},
      (∀ v ∈ p.support, v ≠ q → v ∈ Dq) → Dq ⊆ D → ∀ {v}, v ∉ D → v ∈ p.support → v = q :=
    fun hpD hsub _ hvD hvp ↦ Classical.byContradiction fun hne ↦ hvD (hsub (hpD _ hvp hne))
  have hinter : T₁.verts ∩ T₂.verts = {x, y, z} := by
    ext w; refine ⟨fun ⟨hw₁, hw₂⟩ ↦ ?_, fun hw ↦ ⟨hT₁_S hw, hT₂_S hw⟩⟩
    obtain ⟨hwH, hw_notD⟩ := hT₁_verts hw₁
    rw [hT₂_verts] at hw₂
    rcases hw₂ with ((hw₀ | hwx) | hwy) | hwz
    exacts [absurd hwH (hT₀_verts hw₀), Or.inl (hp_eq hpx_D hDx_D hw_notD hwx),
      Or.inr (Or.inl (hp_eq hpy_D hDy_D hw_notD hwy)),
      Or.inr (Or.inr (hp_eq hpz_D hDz_D hw_notD hwz))]
  have hdisj_edges : Disjoint T₁.edgeSet T₂.edgeSet := by
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ a b =>
      rw [Subgraph.mem_edgeSet] at he₁
      have hab_ne : a ≠ b := (T₁.adj_sub he₁).ne
      obtain ⟨haH, ha_notD⟩ := hT₁_verts (T₁.edge_vert he₁)
      obtain ⟨hbH, hb_notD⟩ := hT₁_verts (T₁.edge_vert he₁.symm)
      rcases hT₂_edges s(a, b) he₂ with he₀ | hex | hey | hez | hecx | hecy | hecz
      · rw [Subgraph.mem_edgeSet] at he₀
        exact hT₀_verts (T₀.edge_vert he₀) haH
      · exact hab_ne ((hp_eq hpx_D hDx_D ha_notD (px.fst_mem_support_of_mem_edges hex)).trans
          (hp_eq hpx_D hDx_D hb_notD (px.snd_mem_support_of_mem_edges hex)).symm)
      · exact hab_ne ((hp_eq hpy_D hDy_D ha_notD (py.fst_mem_support_of_mem_edges hey)).trans
          (hp_eq hpy_D hDy_D hb_notD (py.snd_mem_support_of_mem_edges hey)).symm)
      · exact hab_ne ((hp_eq hpz_D hDz_D ha_notD (pz.fst_mem_support_of_mem_edges hez)).trans
          (hp_eq hpz_D hDz_D hb_notD (pz.snd_mem_support_of_mem_edges hez)).symm)
      · exact (Sym2.eq_iff.mp hecx).elim
          (fun ⟨_, h⟩ ↦ hux_out (h ▸ hbH)) (fun ⟨h, _⟩ ↦ hux_out (h ▸ haH))
      · exact (Sym2.eq_iff.mp hecy).elim
          (fun ⟨_, h⟩ ↦ huy_out (h ▸ hbH)) (fun ⟨h, _⟩ ↦ huy_out (h ▸ haH))
      · exact (Sym2.eq_iff.mp hecz).elim
          (fun ⟨_, h⟩ ↦ huz_out (h ▸ hbH)) (fun ⟨h, _⟩ ↦ huz_out (h ▸ haH))
  refine ⟨![T₁, T₂], fun i ↦ by fin_cases i <;> assumption,
    fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hinter, Set.inter_comm T₂.verts T₁.verts ▸ hinter, absurd rfl hij]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hdisj_edges, hdisj_edges.symm, absurd rfl hij]

/-- For `2 ≤ n` and any vertices `x, y, z` belonging to three pairwise distinct clusters of
`burntPancakeGraph (n + 1)`, there exist `n` internally edge-disjoint `{x, y, z}`-trees in
`burntPancakeGraph (n + 1)`. -/
theorem burntPancakeGraph_exists_trees_three_clusters {n : ℕ} (hn : 2 ≤ n)
    {j₁ j₂ j₃ : ClusterLabel (n + 1)} (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃)
    {x y z : SignedPerm (n + 1)} (hx : x ∈ clusterVerts n j₁)
    (hy : y ∈ clusterVerts n j₂) (hz : z ∈ clusterVerts n j₃) :
    ∃ T : Fin n → (burntPancakeGraph (n + 1)).Subgraph,
      (burntPancakeGraph (n + 1)).InternallyEdgeDisjointTrees {x, y, z} T := by
  by_cases hn2 : n = 2
  · subst hn2
    exact burntPancakeThree_three_clusters h₁₂ h₁₃ h₂₃ hx hy hz
  · by_cases hn3 : n = 3
    · subst hn3
      by_cases hopp : j₁.1 = j₂.1 ∨ j₁.1 = j₃.1 ∨ j₂.1 = j₃.1
      · refine exists_trees_of_card_good_clusters (by omega) h₁₂ h₁₃ h₂₃ hx hy hz ?_
        have hle2 : #({j₁.1, j₂.1, j₃.1} : Finset (Fin 4)) ≤ 2 := by
          rcases hopp with h | h | h
          · rw [show ({j₁.1, j₂.1, j₃.1} : Finset (Fin 4)) = {j₂.1, j₃.1} by ext a; simp [h]]
            exact Finset.card_le_two
          · rw [show ({j₁.1, j₂.1, j₃.1} : Finset (Fin 4)) = {j₂.1, j₃.1} by ext a; simp [h]]
            exact Finset.card_le_two
          · rw [show ({j₁.1, j₂.1, j₃.1} : Finset (Fin 4)) = {j₁.1, j₃.1} by ext a; simp [h]]
            exact Finset.card_le_two
        rw [Finset.card_product, Finset.card_compl, Finset.card_univ,
          Fintype.card_fin, Fintype.card_bool]
        omega
      · push Not at hopp
        exact burntPancakeFour_three_clusters_non_opposite
          hopp.1 hopp.2.1 hopp.2.2 hx hy hz
    · refine exists_trees_of_card_good_clusters hn h₁₂ h₁₃ h₂₃ hx hy hz ?_
      have hle3 : #({j₁.1, j₂.1, j₃.1} : Finset (Fin (n + 1))) ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      rw [Finset.card_product, Finset.card_compl, Finset.card_univ,
        Fintype.card_fin, Fintype.card_bool]
      omega

/-- Cluster-label form of `burntPancakeGraph_exists_trees_three_clusters` for vertices with
pairwise distinct `clusterLabel`s in `burntPancakeGraph (n + 1)` (`2 ≤ n`). -/
theorem burntPancakeGraph_exists_trees_of_clusterLabel_ne {n : ℕ} (hn : 2 ≤ n)
    {x y z : SignedPerm (n + 1)}
    (hxy : clusterLabel x ≠ clusterLabel y)
    (hxz : clusterLabel x ≠ clusterLabel z)
    (hyz : clusterLabel y ≠ clusterLabel z) :
    ∃ T : Fin n → (burntPancakeGraph (n + 1)).Subgraph,
      (burntPancakeGraph (n + 1)).InternallyEdgeDisjointTrees {x, y, z} T :=
  burntPancakeGraph_exists_trees_three_clusters hn hxy hxz hyz
    (mem_clusterVerts_self x) (mem_clusterVerts_self y) (mem_clusterVerts_self z)

/-! ### 4. Generalized 3-Connectivity of Burnt Pancake Graphs -/

private lemma burntPancakeGraph_exists_trees_two_clusters {m : ℕ} (hm : 2 ≤ m)
    {a b c : SignedPerm (m + 1)} (hab_ne : a ≠ b)
    (hab_cl : clusterLabel a = clusterLabel b) (hac_cl : clusterLabel a ≠ clusterLabel c) :
    ∃ T : Fin m → (burntPancakeGraph (m + 1)).Subgraph,
      (burntPancakeGraph (m + 1)).InternallyEdgeDisjointTrees {a, b, c} T := by
  let j := clusterLabel a
  have ha : a ∈ clusterVerts m j := mem_clusterVerts_self a
  have hb : b ∈ clusterVerts m j := mem_clusterVerts_iff.mpr hab_cl.symm
  have hc : c ∉ clusterVerts m j := fun h ↦ hac_cl (mem_clusterVerts_iff.mp h).symm
  exact exists_trees_of_two_clusters_of_isVertexConnected
    ((clusterIso m j).isVertexConnected_iff.mp (burntPancakeGraph_isVertexConnected hm))
    (burntPancakeComplementCluster_isVertexConnected (by omega) j)
    ha hb hc hab_ne
    (fun _ hv ↦ outNeighbor_notMem_clusterVerts hv)
    (fun v _ ↦ outNeighbor_adj v)
    (outNeighbor_injective m).injOn

private lemma le_genConnectivity_three_burntPancakeGraph {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℕ∞) ≤ (burntPancakeGraph n).genConnectivity 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    have : Nonempty (SignedPerm 2) := ⟨1⟩
    have hκ : (burntPancakeGraph 2).vertexConnectivity = ((4 * 0 + 2 : ℕ) : ℕ∞) := by
      simpa using vertexConnectivity_burntPancakeGraph (le_refl 2)
    simpa using SimpleGraph.le_genConnectivity_three_of_vertexConnectivity_eq (k := 0) (r := 2)
      (by decide) hκ
  | succ k₀ ih =>
    let m := k₀ + 2
    have hm : 2 ≤ m := by omega
    have ih' : ((m - 1 : ℕ) : ℕ∞) ≤ (burntPancakeGraph m).genConnectivity 3 := ih
    change ((m : ℕ) : ℕ∞) ≤ (burntPancakeGraph (m + 1)).genConnectivity 3
    rw [SimpleGraph.le_genConnectivity_iff]
    intro S hS_card
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS_card
    have hcoe : (({x, y, z} : Finset (SignedPerm (m + 1))) : Set (SignedPerm (m + 1))) =
        {x, y, z} := by simp
    rw [hcoe]
    by_cases hxy_cl : clusterLabel x = clusterLabel y
    · by_cases hxz_cl : clusterLabel x = clusterLabel z
      · -- Case 1: `x, y, z` belong to the same cluster
        let j := clusterLabel x
        let A := clusterVerts m j
        have hx : x ∈ A := mem_clusterVerts_self x
        have hy : y ∈ A := mem_clusterVerts_iff.mpr hxy_cl.symm
        have hz : z ∈ A := mem_clusterVerts_iff.mpr hxz_cl.symm
        let SA : Finset ↥A := {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩}
        have hSA_card : #SA = 3 := by
          dsimp only [SA]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Subtype.ext_iff, hyz]
          · simp [Subtype.ext_iff, hxy, hxz]
        have hSA_coe : (SA : Set ↥A) = {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} := by simp [SA]
        have hlocA : ((m - 1 : ℕ) : ℕ∞) ≤
            ((burntPancakeGraph (m + 1)).induce A).localGenConnectivity
              ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Set ↥A) := by
          rw [← hSA_coe]
          calc
            ((m - 1 : ℕ) : ℕ∞) ≤ (burntPancakeGraph m).genConnectivity 3 := ih'
            _ = ((burntPancakeGraph (m + 1)).induce A).genConnectivity 3 :=
              (clusterIso m j).genConnectivity_eq 3
            _ ≤ ((burntPancakeGraph (m + 1)).induce A).localGenConnectivity (SA : Set ↥A) :=
              SimpleGraph.genConnectivity_le_localGenConnectivity _ hSA_card
        have hstep := localGenConnectivity_of_same_cluster_plus_one hx hy hz hxy hxz hyz hlocA
          (burntPancakeComplementCluster_connected (by omega) j)
          (outNeighbor_notMem_clusterVerts hx)
          (outNeighbor_notMem_clusterVerts hy)
          (outNeighbor_notMem_clusterVerts hz)
          (outNeighbor_adj x) (outNeighbor_adj y) (outNeighbor_adj z)
        simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using hstep
      · -- Case 2a: `clusterLabel x = clusterLabel y ≠ clusterLabel z`
        rw [SimpleGraph.natCast_le_localGenConnectivity_iff]
        exact burntPancakeGraph_exists_trees_two_clusters hm hxy hxy_cl hxz_cl
    · by_cases hxz_cl : clusterLabel x = clusterLabel z
      · -- Case 2b: `clusterLabel x = clusterLabel z ≠ clusterLabel y`
        rw [SimpleGraph.natCast_le_localGenConnectivity_iff]
        have hset : ({x, y, z} : Set (SignedPerm (m + 1))) = {x, z, y} := by
          ext w; simp; tauto
        rw [hset]
        exact burntPancakeGraph_exists_trees_two_clusters hm hxz hxz_cl hxy_cl
      · by_cases hyz_cl : clusterLabel y = clusterLabel z
        · -- Case 2c: `clusterLabel y = clusterLabel z ≠ clusterLabel x`
          rw [SimpleGraph.natCast_le_localGenConnectivity_iff]
          have hset : ({x, y, z} : Set (SignedPerm (m + 1))) = {y, z, x} := by
            ext w; simp; tauto
          rw [hset]
          exact burntPancakeGraph_exists_trees_two_clusters hm hyz hyz_cl (Ne.symm hxy_cl)
        · -- Case 3: `x, y, z` belong to three pairwise distinct clusters
          rw [SimpleGraph.natCast_le_localGenConnectivity_iff]
          exact burntPancakeGraph_exists_trees_of_clusterLabel_ne hm hxy_cl hxz_cl hyz_cl

/-- For `2 ≤ n`, the generalized `3`-connectivity of the burnt pancake graph `burntPancakeGraph n`
equals `n - 1`. -/
theorem genConnectivity_three_burntPancakeGraph {n : ℕ} (hn : 2 ≤ n) :
    (burntPancakeGraph n).genConnectivity 3 = (n - 1 : ℕ) := by
  refine le_antisymm ?_ (le_genConnectivity_three_burntPancakeGraph hn)
  have hcard : 3 ≤ Fintype.card (SignedPerm n) := by
    rw [card_verts_burntPancakeGraph n, mul_comm]
    exact Nat.le_trans (by omega) (add_one_le_factorial_mul_two_pow n)
  exact genConnectivity_three_le_sub_one_of_isRegularOfDegree
    (burntPancakeGraph_isRegularOfDegree n) (by omega) hcard

end Papers.arxiv_2211_05619
