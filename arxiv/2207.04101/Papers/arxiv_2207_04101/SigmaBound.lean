module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akbar Ali, Abeer M. Albalahi, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "On the Maximum Sigma Index of k-Cyclic Graphs",
   arXiv:2207.04101, https://arxiv.org/abs/2207.04101. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04101.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sigma Irregularity Upper Bound for Sparse Graphs (`arXiv:2207.04101`)

Proves the edge-deletion difference formula for the $\sigma$-irregularity and establishes the
sharp upper bound $\sigma(G) \le m(m - 1)^2$ for every finite simple graph $G$ of order $n$ and
size $m \le n - 1$, together with the full equality characterization (edgeless when $m = 0$, or
isomorphic to $S_{m+1}$ plus $n - m - 1$ isolated vertices when $m \ge 1$). All results rely only
on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2207_04101

open SimpleGraph Finset

section EdgeDeletion

variable {V : Type*} [Fintype V]

/-- Deleting an existing edge `s(u, v)` removes it from `edgeFinset`. -/
theorem edgeFinset_deleteEdge [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).edgeFinset = G.edgeFinset.erase s(u, v) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp [SimpleGraph.mem_edgeFinset, and_comm]

/-- Deleting an existing edge `s(u, v)` decreases the number of edges by `1`. -/
theorem card_edgeFinset_deleteEdge_add_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    #(G.deleteEdges {s(u, v)}).edgeFinset + 1 = #G.edgeFinset := by
  have : DecidableEq V := Classical.decEq V
  rw [edgeFinset_deleteEdge, Finset.card_erase_add_one (G.mem_edgeFinset.mpr huv)]

/-- Deleting an existing edge `s(u, v)` removes `v` from the neighborhood of `u`. -/
theorem neighborFinset_deleteEdge_left [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).neighborFinset u = (G.neighborFinset u).erase v := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Finset.mem_erase]
  constructor
  · rintro ⟨huw, hne⟩
    refine ⟨?_, huw⟩
    rintro rfl
    exact hne rfl
  · rintro ⟨hwv, huw⟩
    refine ⟨huw, ?_⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨huv', _⟩
    · exact hwv rfl
    · exact huv.ne huv'

/-- Deleting an existing edge `s(u, v)` removes `u` from the neighborhood of `v`. -/
theorem neighborFinset_deleteEdge_right [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).neighborFinset v = (G.neighborFinset v).erase u := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Finset.mem_erase]
  constructor
  · rintro ⟨hvw, hne⟩
    refine ⟨?_, hvw⟩
    rintro rfl
    exact hne Sym2.eq_swap
  · rintro ⟨hwu, hvw⟩
    refine ⟨hvw, ?_⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hvu, _⟩ | ⟨_, rfl⟩
    · exact huv.ne hvu.symm
    · exact hwu rfl

/-- Deleting an edge `s(u, v)` leaves the neighborhood of every vertex `w ∉ {u, v}` unchanged. -/
theorem neighborFinset_deleteEdge_of_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).neighborFinset w = G.neighborFinset w := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    and_iff_left_iff_imp]
  intro _ heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hwu rfl
  · exact hwv rfl

/-- Deleting an existing edge `s(u, v)` decreases the degree of `u` by `1`. -/
theorem degree_deleteEdge_left_add_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).degree u + 1 = G.degree u := by
  have : DecidableEq V := Classical.decEq V
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_deleteEdge_left huv,
    Finset.card_erase_add_one ((G.mem_neighborFinset u v).mpr huv)]

/-- Deleting an existing edge `s(u, v)` decreases the degree of `v` by `1`. -/
theorem degree_deleteEdge_right_add_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).degree v + 1 = G.degree v := by
  have : DecidableEq V := Classical.decEq V
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_deleteEdge_right huv,
    Finset.card_erase_add_one ((G.mem_neighborFinset v u).mpr huv.symm)]

/-- Deleting an edge `s(u, v)` preserves the degree of every vertex `w ∉ {u, v}`. -/
theorem degree_deleteEdge_of_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).degree w = G.degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_deleteEdge_of_ne hwu hwv]

private lemma erase_eq_sdiff_erase_union_inter [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} :
    let Z := G.neighborFinset u ∩ G.neighborFinset v
    let X := (G.neighborFinset u \ Z).erase v
    (G.neighborFinset u).erase v = X ∪ Z ∧ Disjoint X Z := by
  intro Z X
  have hvZ : v ∉ Z := by
    simp [Z, SimpleGraph.mem_neighborFinset]
  constructor
  · ext w
    simp only [Finset.mem_erase, Finset.mem_union, X, Finset.mem_sdiff, Z, Finset.mem_inter]
    constructor
    · rintro ⟨hwv, hwu⟩
      by_cases hwv' : w ∈ G.neighborFinset v
      · exact Or.inr ⟨hwu, hwv'⟩
      · exact Or.inl ⟨hwv, hwu, fun h => hwv' h.2⟩
    · rintro (⟨hwv, hwu, _⟩ | ⟨hwu, hwv'⟩)
      · exact ⟨hwv, hwu⟩
      · refine ⟨?_, hwu⟩
        rintro rfl
        exact hvZ (Finset.mem_inter.mpr ⟨hwu, hwv'⟩)
  · rw [Finset.disjoint_left]
    intro w hwX hwZ
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hwX)).2 hwZ

private lemma erase_right_eq_sdiff_erase_union_inter [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} :
    let Z := G.neighborFinset u ∩ G.neighborFinset v
    let Y := (G.neighborFinset v \ Z).erase u
    (G.neighborFinset v).erase u = Y ∪ Z ∧ Disjoint Y Z := by
  intro Z Y
  have hcomm : Z = G.neighborFinset v ∩ G.neighborFinset u := Finset.inter_comm _ _
  have h := erase_eq_sdiff_erase_union_inter (G := G) (u := v) (v := u)
  dsimp only [Y]
  rw [hcomm]
  exact h

/-- Cardinality identity for the neighborhood partition of an adjacent pair `u`, `v`. -/
theorem card_neighbor_partition_add_two [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    let Z := G.neighborFinset u ∩ G.neighborFinset v
    let X := (G.neighborFinset u \ Z).erase v
    let Y := (G.neighborFinset v \ Z).erase u
    X.card + Y.card + 2 * Z.card + 2 = G.degree u + G.degree v := by
  intro Z X Y
  obtain ⟨hXu, hXd⟩ := erase_eq_sdiff_erase_union_inter (G := G) (u := u) (v := v)
  obtain ⟨hYv, hYd⟩ := erase_right_eq_sdiff_erase_union_inter (G := G) (u := u) (v := v)
  have h1 : #X + #Z + 1 = G.degree u := by
    rw [← Finset.card_union_of_disjoint hXd, ← hXu,
      Finset.card_erase_add_one ((G.mem_neighborFinset u v).mpr huv),
      card_neighborFinset_eq_degree]
  have h2 : #Y + #Z + 1 = G.degree v := by
    rw [← Finset.card_union_of_disjoint hYd, ← hYv,
      Finset.card_erase_add_one ((G.mem_neighborFinset v u).mpr huv.symm),
      card_neighborFinset_eq_degree]
  omega

/-- Edge-deletion difference formula for the $\sigma$-irregularity: deleting an edge `s(u, v)`
changes `sigmaIrregularity` by `(d_u - d_v)^2` plus linear contributions over the exclusive
neighbors `X`, `Y` and common neighbors `Z` of `u` and `v`. -/
theorem sigmaIrregularity_sub_deleteEdge [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    let G' := G.deleteEdges {s(u, v)}
    let Z := G.neighborFinset u ∩ G.neighborFinset v
    let X := (G.neighborFinset u \ Z).erase v
    let Y := (G.neighborFinset v \ Z).erase u
    G.sigmaIrregularity - G'.sigmaIrregularity =
      ((G.degree u : ℝ) - G.degree v) ^ 2 +
        ∑ x ∈ X, (2 * ((G.degree u : ℝ) - G.degree x) - 1) +
        ∑ y ∈ Y, (2 * ((G.degree v : ℝ) - G.degree y) - 1) +
        2 * ∑ z ∈ Z, (((G.degree u : ℝ) - G.degree z) + ((G.degree v : ℝ) - G.degree z) - 1) := by
  intro G' Z X Y
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b => ((G.degree a : ℝ) - G.degree b) ^ 2, fun _ _ => by ring⟩
  let f' : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b => ((G'.degree a : ℝ) - G'.degree b) ^ 2, fun _ _ => by ring⟩
  have hsigG : G.sigmaIrregularity = ∑ e ∈ G.edgeFinset, f e :=
    SimpleGraph.sigmaIrregularity_eq_sum_edgeFinset G
  have hsigG' : G'.sigmaIrregularity = ∑ e ∈ G'.edgeFinset, f' e :=
    SimpleGraph.sigmaIrregularity_eq_sum_edgeFinset G'
  have hE' : G'.edgeFinset = G.edgeFinset.erase s(u, v) := edgeFinset_deleteEdge
  have hdiff : G.sigmaIrregularity - G'.sigmaIrregularity =
      ((G.degree u : ℝ) - G.degree v) ^ 2 + ∑ e ∈ G'.edgeFinset, (f e - f' e) := by
    have huv_mem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
    rw [hsigG, hsigG', ← Finset.add_sum_erase _ _ huv_mem, ← hE', Finset.sum_sub_distrib]
    have hfu : f s(u, v) = ((G.degree u : ℝ) - G.degree v) ^ 2 := rfl
    linarith
  let Eu : Finset (Sym2 V) := (G'.neighborFinset u).image (fun w => s(u, w))
  let Ev : Finset (Sym2 V) := (G'.neighborFinset v).image (fun w => s(v, w))
  have hEu_sub : Eu ⊆ G'.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact G'.mem_edgeFinset.mpr ((G'.mem_neighborFinset u w).mp hw)
  have hEv_sub : Ev ⊆ G'.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact G'.mem_edgeFinset.mpr ((G'.mem_neighborFinset v w).mp hw)
  have hEuv_sub : Eu ∪ Ev ⊆ G'.edgeFinset := Finset.union_subset hEu_sub hEv_sub
  have hEuv_disj : Disjoint Eu Ev := by
    rw [Finset.disjoint_left]
    intro e heu hev
    rcases Finset.mem_image.mp heu with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hev with ⟨w₂, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨hvu, _⟩ | ⟨hvw₁, _⟩
    · exact huv.ne hvu.symm
    · have hadj : G'.Adj u v := (G'.mem_neighborFinset u v).mp (hvw₁ ▸ hw₁)
      exact (SimpleGraph.deleteEdges_adj.mp hadj).2 rfl
  have hzero : ∀ e ∈ G'.edgeFinset, e ∉ Eu ∪ Ev → f e - f' e = 0 := by
    intro e he hnot
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G'.Adj a b := G'.mem_edgeFinset.mp he
      have hau : a ≠ u := by
        rintro rfl
        exact hnot (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨b, (G'.mem_neighborFinset a b).mpr hab, rfl⟩))
      have hbu : b ≠ u := by
        rintro rfl
        exact hnot (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨a, (G'.mem_neighborFinset b a).mpr hab.symm, Sym2.eq_swap⟩))
      have hav : a ≠ v := by
        rintro rfl
        exact hnot (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨b, (G'.mem_neighborFinset a b).mpr hab, rfl⟩))
      have hbv : b ≠ v := by
        rintro rfl
        exact hnot (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, (G'.mem_neighborFinset b a).mpr hab.symm, Sym2.eq_swap⟩))
      change ((G.degree a : ℝ) - G.degree b) ^ 2 - ((G'.degree a : ℝ) - G'.degree b) ^ 2 = 0
      rw [degree_deleteEdge_of_ne hau hav, degree_deleteEdge_of_ne hbu hbv, sub_self]
  have hsum_split : ∑ e ∈ G'.edgeFinset, (f e - f' e) =
      ∑ e ∈ Eu, (f e - f' e) + ∑ e ∈ Ev, (f e - f' e) := by
    rw [← Finset.sum_subset hEuv_sub hzero, Finset.sum_union hEuv_disj]
  have hinj_pair : ∀ c : V, Function.Injective (fun w : V => s(c, w)) := by
    intro c w₁ w₂ h
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hdu : (G'.degree u : ℝ) = (G.degree u : ℝ) - 1 := by
    have h := degree_deleteEdge_left_add_one huv
    have h' : ((G'.degree u : ℝ) + 1) = (G.degree u : ℝ) := by exact_mod_cast h
    linarith
  have hdv : (G'.degree v : ℝ) = (G.degree v : ℝ) - 1 := by
    have h := degree_deleteEdge_right_add_one huv
    have h' : ((G'.degree v : ℝ) + 1) = (G.degree v : ℝ) := by exact_mod_cast h
    linarith
  have hsumEu : ∑ e ∈ Eu, (f e - f' e) =
      ∑ w ∈ (G.neighborFinset u).erase v, (2 * ((G.degree u : ℝ) - G.degree w) - 1) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj_pair u h), neighborFinset_deleteEdge_left huv]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := ((G.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hw)).ne.symm
    change ((G.degree u : ℝ) - G.degree w) ^ 2 - ((G'.degree u : ℝ) - G'.degree w) ^ 2 = _
    rw [hdu, degree_deleteEdge_of_ne hwu hwv]
    ring
  have hsumEv : ∑ e ∈ Ev, (f e - f' e) =
      ∑ w ∈ (G.neighborFinset v).erase u, (2 * ((G.degree v : ℝ) - G.degree w) - 1) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj_pair v h), neighborFinset_deleteEdge_right huv]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    have hwv : w ≠ v := ((G.mem_neighborFinset v w).mp (Finset.mem_of_mem_erase hw)).ne.symm
    change ((G.degree v : ℝ) - G.degree w) ^ 2 - ((G'.degree v : ℝ) - G'.degree w) ^ 2 = _
    rw [hdv, degree_deleteEdge_of_ne hwu hwv]
    ring
  obtain ⟨hXu, hXd⟩ := erase_eq_sdiff_erase_union_inter (G := G) (u := u) (v := v)
  obtain ⟨hYv, hYd⟩ := erase_right_eq_sdiff_erase_union_inter (G := G) (u := u) (v := v)
  rw [hXu, Finset.sum_union hXd] at hsumEu
  rw [hYv, Finset.sum_union hYd] at hsumEv
  have hZ : ∑ z ∈ Z, (2 * ((G.degree u : ℝ) - G.degree z) - 1) +
      ∑ z ∈ Z, (2 * ((G.degree v : ℝ) - G.degree z) - 1) =
      2 * ∑ z ∈ Z, (((G.degree u : ℝ) - G.degree z) + ((G.degree v : ℝ) - G.degree z) - 1) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

end EdgeDeletion

section PhiMonotonicity

private def sigmaPhi (t₁ t₂ : ℝ) : ℝ :=
  (t₁ - t₂) ^ 2 + (t₁ + t₂ - 2) * (2 * (t₁ - t₂) - 1)

private lemma sigmaPhi_sub_identity (k t₁ t₂ : ℝ) :
    sigmaPhi k 1 - sigmaPhi t₁ t₂ =
      (k - t₁) * (3 * k + 3 * t₁ - 7) + (t₂ - 1) * (2 * t₁ + t₂ - 2) := by
  dsimp only [sigmaPhi]
  ring

private lemma sigmaPhi_le {k t₁ t₂ : ℝ} (ht₁ : 2 ≤ t₁) (ht₁k : t₁ ≤ k)
    (ht₂ : 1 ≤ t₂) :
    sigmaPhi t₁ t₂ ≤ sigmaPhi k 1 := by
  have h := sigmaPhi_sub_identity k t₁ t₂
  nlinarith

private lemma sigmaPhi_eq_iff {k t₁ t₂ : ℝ} (ht₁ : 2 ≤ t₁) (ht₁k : t₁ ≤ k)
    (ht₂ : 1 ≤ t₂) :
    sigmaPhi t₁ t₂ = sigmaPhi k 1 ↔ t₁ = k ∧ t₂ = 1 := by
  have h := sigmaPhi_sub_identity k t₁ t₂
  constructor
  · intro heq
    have h1 : 0 ≤ (k - t₁) * (3 * k + 3 * t₁ - 7) := by nlinarith
    have h2 : 0 ≤ (t₂ - 1) * (2 * t₁ + t₂ - 2) := by nlinarith
    have hzero1 : (k - t₁) * (3 * k + 3 * t₁ - 7) = 0 := by linarith
    have hzero2 : (t₂ - 1) * (2 * t₁ + t₂ - 2) = 0 := by linarith
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma sigmaPhi_add_prev (k : ℝ) :
    sigmaPhi (k + 1) 1 + k * (k - 1) ^ 2 = (k + 1) * k ^ 2 := by
  dsimp only [sigmaPhi]
  ring

end PhiMonotonicity

section MainBound

variable {V : Type*} [Fintype V]

private lemma degree_le_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degree u ≤ #G.edgeFinset := by
  have : DecidableEq V := Classical.decEq V
  let S : Finset (Sym2 V) := (G.neighborFinset u).image (fun w => s(u, w))
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset u w).mp hw)
  have hcard : #S = G.degree u := by
    rw [Finset.card_image_of_injective]
    · exact card_neighborFinset_eq_degree G u
    · intro w₁ w₂ h
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
  rw [← hcard]
  exact Finset.card_le_card hsub

private lemma eq_bot_of_card_edgeFinset_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : #G.edgeFinset = 0) : G = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro huv
  have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  rw [Finset.card_eq_zero.mp h0] at hmem
  exact Finset.notMem_empty _ hmem

private lemma iso_starPlusIsolated_zero_of_card_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : #G.edgeFinset = 0) :
    Nonempty (G ≃g starPlusIsolated (Fintype.card V) 0) := by
  have hbot : G = ⊥ := eq_bot_of_card_edgeFinset_zero G h0
  refine ⟨⟨Fintype.equivFin V, ?_⟩⟩
  intro a b
  rw [hbot, starPlusIsolated_zero]
  simp

private lemma exists_max_degree_diff_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) :
    ∃ u v : V, G.Adj u v ∧ G.degree v ≤ G.degree u ∧
      ∀ a b : V, G.Adj a b →
        |(G.degree a : ℝ) - G.degree b| ≤ (G.degree u : ℝ) - G.degree v := by
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b => |(G.degree a : ℝ) - G.degree b|, fun _ _ => abs_sub_comm _ _⟩
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image G.edgeFinset g hne
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he₀
    by_cases hle : G.degree v₀ ≤ G.degree u₀
    · refine ⟨u₀, v₀, huv₀, hle, fun a b hab => ?_⟩
      have h1 : g s(a, b) ≤ g s(u₀, v₀) := hmax s(a, b) (G.mem_edgeFinset.mpr hab)
      have h2 : 0 ≤ (G.degree u₀ : ℝ) - G.degree v₀ := by
        have : (G.degree v₀ : ℝ) ≤ (G.degree u₀ : ℝ) := by exact_mod_cast hle
        linarith
      simpa only [g, Sym2.lift_mk, abs_of_nonneg h2] using h1
    · refine ⟨v₀, u₀, huv₀.symm, by omega, fun a b hab => ?_⟩
      have h1 : g s(a, b) ≤ g s(u₀, v₀) := hmax s(a, b) (G.mem_edgeFinset.mpr hab)
      have h2 : 0 ≤ (G.degree v₀ : ℝ) - G.degree u₀ := by
        have : (G.degree u₀ : ℝ) ≤ (G.degree v₀ : ℝ) := by
          have : G.degree u₀ ≤ G.degree v₀ := by omega
          exact_mod_cast this
        linarith
      have hswap : g s(u₀, v₀) = (G.degree v₀ : ℝ) - G.degree u₀ := by
        simp only [g, Sym2.lift_mk]
        rw [abs_sub_comm, abs_of_nonneg h2]
      simpa only [g, Sym2.lift_mk, hswap] using h1

private lemma sigmaIrregularity_sub_deleteEdge_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj]
    (hmax : ∀ a b : V, G.Adj a b →
      |(G.degree a : ℝ) - G.degree b| ≤ (G.degree u : ℝ) - G.degree v) :
    G.sigmaIrregularity - (G.deleteEdges {s(u, v)}).sigmaIrregularity ≤
      sigmaPhi (G.degree u : ℝ) (G.degree v : ℝ) := by
  classical
  let Z := G.neighborFinset u ∩ G.neighborFinset v
  let X := (G.neighborFinset u \ Z).erase v
  let Y := (G.neighborFinset v \ Z).erase u
  let D : ℝ := (G.degree u : ℝ) - G.degree v
  have hdiff := sigmaIrregularity_sub_deleteEdge huv
  dsimp only at hdiff
  have hX : ∑ x ∈ X, (2 * ((G.degree u : ℝ) - G.degree x) - 1) ≤ (#X : ℝ) * (2 * D - 1) := by
    calc ∑ x ∈ X, (2 * ((G.degree u : ℝ) - G.degree x) - 1)
        ≤ ∑ _x ∈ X, (2 * D - 1) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hux : G.Adj u x :=
            (G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1
          have hle := (le_abs_self _).trans (hmax u x hux)
          linarith
      _ = (#X : ℝ) * (2 * D - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hY : ∑ y ∈ Y, (2 * ((G.degree v : ℝ) - G.degree y) - 1) ≤ (#Y : ℝ) * (2 * D - 1) := by
    calc ∑ y ∈ Y, (2 * ((G.degree v : ℝ) - G.degree y) - 1)
        ≤ ∑ _y ∈ Y, (2 * D - 1) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hvy : G.Adj v y :=
            (G.mem_neighborFinset v y).mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hy)).1
          have hle := (le_abs_self _).trans (hmax v y hvy)
          linarith
      _ = (#Y : ℝ) * (2 * D - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hZ : 2 * ∑ z ∈ Z, (((G.degree u : ℝ) - G.degree z) +
      ((G.degree v : ℝ) - G.degree z) - 1) ≤ 2 * (#Z : ℝ) * (2 * D - 1) := by
    have hZ' : ∑ z ∈ Z, (((G.degree u : ℝ) - G.degree z) +
        ((G.degree v : ℝ) - G.degree z) - 1) ≤ (#Z : ℝ) * (2 * D - 1) := by
      calc ∑ z ∈ Z, (((G.degree u : ℝ) - G.degree z) + ((G.degree v : ℝ) - G.degree z) - 1)
          ≤ ∑ _z ∈ Z, (2 * D - 1) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have huz : G.Adj u z := (G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hz).1
            have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).2
            have h1 := (le_abs_self _).trans (hmax u z huz)
            have h2 := (le_abs_self _).trans (hmax v z hvz)
            linarith
        _ = (#Z : ℝ) * (2 * D - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hcard_nat := card_neighbor_partition_add_two huv
  dsimp only at hcard_nat
  have hcard_real : (#X : ℝ) + (#Y : ℝ) + 2 * (#Z : ℝ) = (G.degree u : ℝ) + G.degree v - 2 := by
    have hcast : ((#X + #Y + 2 * #Z + 2 : ℕ) : ℝ) = ((G.degree u + G.degree v : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    push_cast at hcast
    linarith
  have hphi_eq : sigmaPhi (G.degree u : ℝ) (G.degree v : ℝ) =
      D ^ 2 + (#X : ℝ) * (2 * D - 1) + (#Y : ℝ) * (2 * D - 1) + 2 * (#Z : ℝ) * (2 * D - 1) := by
    dsimp only [sigmaPhi, D]
    rw [← hcard_real]
    ring
  linarith

private lemma sigma_upper_bound_and_eq :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      #G.edgeFinset = m → m ≤ Fintype.card V - 1 →
      G.sigmaIrregularity ≤ (m : ℝ) * ((m : ℝ) - 1) ^ 2 ∧
      (G.sigmaIrregularity = (m : ℝ) * ((m : ℝ) - 1) ^ 2 →
        Nonempty (G ≃g starPlusIsolated (Fintype.card V) m)) := by
  intro m
  induction m with
  | zero =>
    intro G _ hcard hm
    obtain ⟨e⟩ := iso_starPlusIsolated_zero_of_card_zero G hcard
    have hsig : G.sigmaIrregularity = ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) ^ 2 := by
      rw [SimpleGraph.Iso.sigmaIrregularity_eq e, sigmaIrregularity_starPlusIsolated hm]
    exact ⟨le_of_eq hsig, fun _ => ⟨e⟩⟩
  | succ k ih =>
    intro G _ hcard hm
    by_cases hk : k = 0
    · subst hk
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard
      induction e₀ using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v :=
          G.mem_edgeFinset.mp (by rw [he₀]; exact Finset.mem_singleton_self _)
        have hdu : G.degree u = 1 := by
          have : DecidableEq V := Classical.decEq V
          rw [← card_neighborFinset_eq_degree]
          have hN : G.neighborFinset u = {v} := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro huw
              have hmem : s(u, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huw
              rw [he₀, Finset.mem_singleton] at hmem
              rcases Sym2.eq_iff.mp hmem with ⟨_, rfl⟩ | ⟨huv', _⟩
              · rfl
              · exact False.elim (huv.ne huv')
            · rintro rfl
              exact huv
          rw [hN, Finset.card_singleton]
        obtain ⟨e⟩ := (iso_starPlusIsolated_iff G le_rfl hm hcard).mpr ⟨u, hdu⟩
        have hsig : G.sigmaIrregularity = ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) ^ 2 := by
          rw [SimpleGraph.Iso.sigmaIrregularity_eq e, sigmaIrregularity_starPlusIsolated hm]
        exact ⟨le_of_eq hsig, fun _ => ⟨e⟩⟩
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, v, huv, hduv, hmax⟩ := exists_max_degree_diff_edge G hne
      by_cases hdeq : G.degree u = G.degree v
      · have hsig0 : G.sigmaIrregularity = 0 := by
          rw [SimpleGraph.sigmaIrregularity_eq_zero_iff]
          intro a b hab
          have habs : |(G.degree a : ℝ) - G.degree b| ≤ 0 := by
            have := hmax a b hab
            rw [hdeq, sub_self] at this
            exact this
          have hsub0 : (G.degree a : ℝ) - G.degree b = 0 :=
            abs_nonpos_iff.mp habs
          exact Nat.cast_injective (by linarith : (G.degree a : ℝ) = (G.degree b : ℝ))
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) ^ 2 := by
          have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          push_cast
          nlinarith
        exact ⟨by linarith, fun heq => False.elim (by linarith)⟩
      · classical
        let G' := G.deleteEdges {s(u, v)}
        have hcard' : #G'.edgeFinset = k := by
          have hadd := card_edgeFinset_deleteEdge_add_one huv
          change #G'.edgeFinset + 1 = #G.edgeFinset at hadd
          omega
        have hih : G'.sigmaIrregularity ≤ (k : ℝ) * ((k : ℝ) - 1) ^ 2 :=
          (ih G' hcard' (by omega)).1
        have hdiff : G.sigmaIrregularity - G'.sigmaIrregularity ≤
            sigmaPhi (G.degree u : ℝ) (G.degree v : ℝ) :=
          sigmaIrregularity_sub_deleteEdge_le huv hmax
        have hdv1 : 1 ≤ G.degree v := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
        have hdu2 : 2 ≤ G.degree u := by omega
        have hduk : G.degree u ≤ k + 1 := hcard ▸ degree_le_card_edgeFinset G u
        have hdu2_r : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdu2
        have hduk_r : (G.degree u : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hduk
        have hdv1_r : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hdv1
        have hphi : sigmaPhi (G.degree u : ℝ) (G.degree v : ℝ) ≤
            sigmaPhi ((k + 1 : ℕ) : ℝ) 1 :=
          sigmaPhi_le hdu2_r hduk_r hdv1_r
        have hstep : sigmaPhi ((k + 1 : ℕ) : ℝ) 1 + (k : ℝ) * ((k : ℝ) - 1) ^ 2 =
            ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) ^ 2 := by
          have h := sigmaPhi_add_prev (k : ℝ)
          push_cast at h ⊢
          linarith
        refine ⟨by linarith, fun heq => ?_⟩
        have hphi_eq : sigmaPhi (G.degree u : ℝ) (G.degree v : ℝ) =
            sigmaPhi ((k + 1 : ℕ) : ℝ) 1 := by
          linarith
        have hdu_real : (G.degree u : ℝ) = ((k + 1 : ℕ) : ℝ) :=
          ((sigmaPhi_eq_iff hdu2_r hduk_r hdv1_r).mp hphi_eq).1
        have hdu_eq : G.degree u = k + 1 := Nat.cast_injective hdu_real
        exact (iso_starPlusIsolated_iff G (by omega) hm hcard).mpr ⟨u, hdu_eq⟩

/-- Every finite simple graph `G` of order `n` and size `m ≤ n - 1` satisfies
`G.sigmaIrregularity ≤ m * (m - 1) ^ 2`. -/
theorem lemma_sigma_upper_bound (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : #G.edgeFinset ≤ Fintype.card V - 1) :
    G.sigmaIrregularity ≤ (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) - 1) ^ 2 :=
  (sigma_upper_bound_and_eq #G.edgeFinset G rfl hm).1

/-- Equality holds in the $\sigma$-irregularity upper bound `G.sigmaIrregularity ≤ m * (m - 1) ^ 2`
(for `m ≤ n - 1`) if and only if `G` is isomorphic to `starPlusIsolated n m`. -/
theorem lemma_sigma_upper_bound_eq_iff_iso (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : #G.edgeFinset ≤ Fintype.card V - 1) :
    G.sigmaIrregularity = (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) - 1) ^ 2 ↔
      Nonempty (G ≃g starPlusIsolated (Fintype.card V) #G.edgeFinset) := by
  constructor
  · exact (sigma_upper_bound_and_eq #G.edgeFinset G rfl hm).2
  · rintro ⟨e⟩
    rw [SimpleGraph.Iso.sigmaIrregularity_eq e, sigmaIrregularity_starPlusIsolated hm]

/-- Equality holds in the $\sigma$-irregularity upper bound `G.sigmaIrregularity ≤ m * (m - 1) ^ 2`
(for `m ≤ n - 1`) if and only if either `m = 0` and `G` is edgeless, or `1 ≤ m` and `G` is
isomorphic to `starPlusIsolated n m`. -/
theorem lemma_sigma_upper_bound_eq_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : #G.edgeFinset ≤ Fintype.card V - 1) :
    G.sigmaIrregularity = (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) - 1) ^ 2 ↔
      (#G.edgeFinset = 0 ∧ G = ⊥) ∨
      (1 ≤ #G.edgeFinset ∧ Nonempty (G ≃g starPlusIsolated (Fintype.card V) #G.edgeFinset)) := by
  rw [lemma_sigma_upper_bound_eq_iff_iso G hm]
  constructor
  · intro hiso
    by_cases h0 : #G.edgeFinset = 0
    · exact Or.inl ⟨h0, eq_bot_of_card_edgeFinset_zero G h0⟩
    · exact Or.inr ⟨Nat.one_le_iff_ne_zero.mpr h0, hiso⟩
  · rintro (⟨h0, _⟩ | ⟨_, hiso⟩)
    · rw [h0]
      exact iso_starPlusIsolated_zero_of_card_zero G h0
    · exact hiso

end MainBound

end Papers.arxiv_2207_04101

end
