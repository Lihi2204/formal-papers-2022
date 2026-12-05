module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zikai Tang and Hanyuan Deng,
"Molecular trees with extremal values of the second Sombor index",
arXiv:2208.09154 (v1), https://arxiv.org/abs/2208.09154.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.SecondSombor

import Mathlib.Data.Fintype.EquivFin

/-!
# Molecular Trees and Extremal Tree Classes for the Second Sombor Index

Core graph-theoretic definitions, handshaking and incidence-counting identities, dual
edge-degree-count and vertex-adjacency characterizations, and constructive realizations for every
order $n \ge 5$ (under standard Lean axioms) for Zikai Tang and Hanyuan Deng, *Molecular trees
with extremal values of the second Sombor index* (`arXiv:2208.09154v1`), formalized on canonical
`SimpleGraph V` carriers:

1. **Molecular trees (`IsMolecularTree`)**: trees of maximum degree at most `4`,
   projection and isomorphism-invariance APIs, and realizations on `pathGraph n` (`1 ≤ n`) and
   `starGraph c` (`Fintype.card V ≤ 5`).
2. **Handshaking and incidence equations on molecular trees**: expansions of `degreeCount T i`
   (`i ∈ {1, 2, 3, 4}`) and `edgeDegreeCount T i j` (`1 ≤ i ≤ j ≤ 4`), plus cleared-denominator
   elimination formulas for `edgeDegreeCount T 1 4`, `edgeDegreeCount T 2 4`, and `degreeCount T 4`.
3. **Extremal molecular tree classes (`IsExtremalMolecularTree0`..`3`,
   `IsExtremalMolecularTree`)**: edge-degree-count definitions of
   $\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2, \mathcal{T}_3$, isomorphism invariance, modulo-`4`
   dispatch equivalences, and equivalences with the structural vertex-adjacency characterizations.
4. **Constructive inhabitation for all $n \ge 5$**: realizations on `SimpleGraph (Fin n)` for every
   congruence class modulo `4` via leaf-bundle attachments from `starGraph (0 : Fin 5)`.

## Main declarations

- `IsMolecularTree`, `isMolecularTree_def`,
  `isMolecularTree_pathGraph`, `isMolecularTree_starGraph_of_card_le_five`.
- `IsMolecularTree.sum_degreeCount_eq_card`,
  `IsMolecularTree.sum_mul_degreeCount_eq`,
  `IsMolecularTree.sum_edgeDegreeCount_eq`,
  `IsMolecularTree.edgeDegreeCount_sum_one`,
  `IsMolecularTree.edgeDegreeCount_sum_two`,
  `IsMolecularTree.edgeDegreeCount_sum_three`,
  `IsMolecularTree.edgeDegreeCount_sum_four`,
  `IsMolecularTree.six_mul_edgeDegreeCount_one_four_eq`,
  `IsMolecularTree.six_mul_edgeDegreeCount_two_four_eq`,
  `IsMolecularTree.four_mul_degreeCount_four_eq`.
- `IsExtremalMolecularTree0`, `IsExtremalMolecularTree1`,
  `IsExtremalMolecularTree2`, `IsExtremalMolecularTree3`,
  `IsExtremalMolecularTree`,
  `isExtremalMolecularTree0_iff_structural`,
  `isExtremalMolecularTree1_iff_structural`,
  `isExtremalMolecularTree2_iff_structural`,
  `isExtremalMolecularTree3_iff_structural`.
- `exists_isExtremalMolecularTree0`, `exists_isExtremalMolecularTree1`,
  `exists_isExtremalMolecularTree2`, `exists_isExtremalMolecularTree3`,
  `exists_isExtremalMolecularTree`.

## Source correspondence

Corresponds to `the_second_Sombor_index.tex` (`arXiv:2208.09154v1`):
- Section 1 (`line 87`) & Section 3 (`line 224`, $\mathcal{C}T_n$): `IsMolecularTree`,
  `isMolecularTree_pathGraph`.
- Section 3 (`lines 233–239`, $\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2, \mathcal{T}_3$):
  `IsExtremalMolecularTree0`..`3`, `IsExtremalMolecularTree`,
  `isExtremalMolecularTree0_iff_structural`..`isExtremalMolecularTree3_iff_structural`,
  `exists_isExtremalMolecularTree`.
- Section 3 (`lines 262–285`, handshaking/incidence system and `\label{eqt-5}`):
  `IsMolecularTree.sum_degreeCount_eq_card`, `IsMolecularTree.sum_mul_degreeCount_eq`,
  `IsMolecularTree.edgeDegreeCount_sum_one`..`four`,
  `IsMolecularTree.six_mul_edgeDegreeCount_one_four_eq`,
  `IsMolecularTree.six_mul_edgeDegreeCount_two_four_eq`,
  `IsMolecularTree.four_mul_degreeCount_four_eq`.

-/

@[expose] public section

namespace Papers.arxiv_2208_09154

open SimpleGraph
open scoped Finset

/-! ### 1. Molecular Trees -/

section MolecularTrees
variable {V W : Type*} [Fintype V]

/-- A finite simple graph `T` is a **molecular tree** if `T` is a tree and every vertex of `T` has
degree at most `4`. -/
def IsMolecularTree (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  T.IsTree ∧ ∀ v, T.degree v ≤ 4

theorem isMolecularTree_def (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsMolecularTree T ↔ T.IsTree ∧ ∀ v, T.degree v ≤ 4 := Iff.rfl
@[grind =] theorem isMolecularTree_iff {T : SimpleGraph V} [DecidableRel T.Adj] :
    IsMolecularTree T ↔ T.IsTree ∧ ∀ v, T.degree v ≤ 4 := Iff.rfl

/-- Every molecular tree is a tree. -/
theorem IsMolecularTree.isTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsMolecularTree T) : T.IsTree := hT.1
/-- Every vertex of a molecular tree has degree at most `4`. -/
theorem IsMolecularTree.degree_le_four {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsMolecularTree T) (v : V) : T.degree v ≤ 4 := hT.2 v
/-- Every vertex of a molecular tree on at least two vertices has degree at least `1`. -/
theorem IsMolecularTree.one_le_degree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsMolecularTree T) (hcard : 2 ≤ Fintype.card V) (v : V) : 1 ≤ T.degree v :=
  hT.isTree.one_le_degree hcard v

/-- Graph isomorphisms preserve `IsMolecularTree`. -/
theorem isMolecularTree_iff_of_iso [Fintype W] {T : SimpleGraph V} [DecidableRel T.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : T ≃g H) :
    IsMolecularTree T ↔ IsMolecularTree H :=
  ⟨fun ⟨ht, hd⟩ ↦ ⟨e.isTree_iff.mp ht, fun w ↦ by simpa [e.degree_eq] using hd (e.symm w)⟩,
   fun ⟨ht, hd⟩ ↦ ⟨e.isTree_iff.mpr ht, fun v ↦ by simpa [e.degree_eq] using hd (e v)⟩⟩

/-- Every vertex of `pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le_two (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_le_card_of_injOn (fun w ↦ decide (v.val < w.val))
    (fun _ _ ↦ Finset.mem_univ _) fun w₁ hw₁ w₂ hw₂ heq ↦ ?_).trans_eq rfl
  have h₁ := pathGraph_adj.mp ((mem_neighborFinset _ v w₁).mp hw₁)
  have h₂ := pathGraph_adj.mp ((mem_neighborFinset _ v w₂).mp hw₂)
  simp only [decide_eq_decide] at heq; ext; omega

/-- For every `n ≥ 1`, the path graph `pathGraph n` is a molecular tree. -/
theorem isMolecularTree_pathGraph {n : ℕ} (hn : 1 ≤ n) : IsMolecularTree (pathGraph n) :=
  ⟨isTree_pathGraph.mpr (by omega), fun v ↦ (degree_pathGraph_le_two n v).trans (by omega)⟩

/-- Any star graph on at most `5` vertices is a molecular tree. -/
theorem isMolecularTree_starGraph_of_card_le_five [DecidableEq V] (c : V)
    (hcard : Fintype.card V ≤ 5) : IsMolecularTree (starGraph c) := by
  refine ⟨isTree_starGraph c, fun v ↦ ?_⟩
  by_cases hvc : v = c <;> [subst hvc; skip]
  · rw [degree_starGraph_center]; omega
  · rw [degree_starGraph_of_ne_center hvc]; omega

end MolecularTrees

/-! ### 2. Degree-Count and Edge-Degree-Count Identities on Molecular Trees -/

section DegreeAndEdgeDegreeIdentities
variable {V : Type*} [Fintype V]

/-- The number of vertices of degree `i` in `G`. -/
def degreeCount (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) : ℕ :=
  (Finset.univ.filter fun v ↦ G.degree v = i).card

theorem degreeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    degreeCount G i = (Finset.univ.filter fun v ↦ G.degree v = i).card := rfl

private lemma sum_degreeCount_eq_card_of_le (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}
    (hK : ∀ v, G.degree v ≤ K) :
    ∑ i ∈ Finset.range (K + 1), degreeCount G i = Fintype.card V := by
  classical
  have h1 : Fintype.card V = ∑ _v : V, 1 := by simp
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun v : V ↦ G.degree v)
    (t := Finset.range (K + 1)) (fun v _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hK v)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, degreeCount_def]

private lemma sum_mul_degreeCount_eq_twice_card_edges_of_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {K : ℕ} (hK : ∀ v, G.degree v ≤ K) :
    ∑ i ∈ Finset.range (K + 1), i * degreeCount G i = 2 * #G.edgeFinset := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges,
    ← Finset.sum_fiberwise_of_maps_to (g := fun v : V ↦ G.degree v)
      (t := Finset.range (K + 1)) (fun v _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hK v)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2), Finset.sum_const,
    smul_eq_mul, mul_comm, degreeCount_def]

private lemma one_le_degree_of_mem_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (h : s(u, v) ∈ G.edgeFinset) : 1 ≤ G.degree u ∧ 1 ≤ G.degree v := by
  have huv := G.mem_edgeFinset.mp h
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  exact ⟨Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩,
    Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩⟩

private lemma dart_edge_fiber_eq_pair (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {u v : V} (huv : G.Adj u v) :
    (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
      {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rintro (h | h) <;> cases h <;> [rfl; exact Sym2.eq_swap]

/-- The number of edges of `G` whose endpoints have degrees `i` and `j` (as an unordered pair). -/
def edgeDegreeCount (G : SimpleGraph V) [DecidableRel G.Adj] (i j : ℕ) : ℕ :=
  (G.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)).card

theorem edgeDegreeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (i j : ℕ) :
    edgeDegreeCount G i j =
      (G.edgeFinset.filter fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)).card := rfl

theorem edgeDegreeCount_comm (G : SimpleGraph V) [DecidableRel G.Adj] (i j : ℕ) :
    edgeDegreeCount G i j = edgeDegreeCount G j i := by
  simp only [edgeDegreeCount_def, Sym2.eq_swap]

theorem edgeDegreeCount_one_one_eq_zero_of_isTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) : edgeDegreeCount T 1 1 = 0 := by
  classical
  rw [edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hed
  induction e using Sym2.ind with | _ u v =>
  have huv : T.Adj u v := T.mem_edgeFinset.mp he
  simp only [Sym2.map_mk, Sym2.eq_iff, or_self] at hed
  obtain ⟨hu1, hv1⟩ := hed
  have hne : u ≠ v := huv.ne
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair hne, Finset.card_univ]; omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hwu, hwv⟩ := not_or.mp (Finset.mem_insert.not.mp hw)
  have hwu' : w ≠ u := hwu
  have hwv' : w ≠ v := Finset.mem_singleton.not.mp hwv
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u w
  have hpne : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hwu')
  have hsnd : T.Adj u p.snd := p.adj_snd hpne
  obtain ⟨_, -, huniq_u⟩ := degree_eq_one_iff_existsUnique_adj.mp hu1
  have hp_snd : p.snd = v := (huniq_u p.snd hsnd).trans (huniq_u v huv).symm
  have htne : ¬p.tail.Nil := Walk.not_nil_of_ne (hp_snd ▸ hwv'.symm)
  have htsnd : T.Adj p.snd p.tail.snd := p.tail.adj_snd htne
  obtain ⟨_, -, huniq_v⟩ := degree_eq_one_iff_existsUnique_adj.mp hv1
  have htail_snd : p.tail.snd = u :=
    (huniq_v p.tail.snd (hp_snd ▸ htsnd)).trans (huniq_v u huv.symm).symm
  have hnodup := hp.support_nodup
  rw [← Walk.cons_tail_eq p hpne, Walk.support_cons, List.nodup_cons] at hnodup
  have hmem : p.tail.snd ∈ p.tail.support := p.tail.getVert_mem_support 1
  rw [htail_snd] at hmem
  exact hnodup.1 hmem

theorem edgeDegreeCount_eq_of_iso {W : Type*} [Fintype W] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] (e : T ≃g H) (i j : ℕ) :
    edgeDegreeCount T i j = edgeDegreeCount H i j := by
  classical
  simp only [edgeDegreeCount_def]
  refine Finset.card_bij (fun x _ ↦ x.map e) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
    (fun y hy ↦ ?_)
  · obtain ⟨hxE, hxd⟩ := Finset.mem_filter.mp hx
    induction x using Sym2.ind with | _ u v =>
    refine Finset.mem_filter.mpr
      ⟨H.mem_edgeFinset.mpr (e.map_adj_iff.mpr (T.mem_edgeFinset.mp hxE)), ?_⟩
    simpa [Sym2.map_mk, e.degree_eq] using hxd
  · have h' := congrArg (Sym2.map e.symm) h
    simpa [Sym2.map_map] using h'
  · obtain ⟨hyE, hyd⟩ := Finset.mem_filter.mp hy
    induction y using Sym2.ind with | _ a b =>
    refine ⟨s(e.symm a, e.symm b), Finset.mem_filter.mpr
      ⟨T.mem_edgeFinset.mpr (e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hyE)), ?_⟩, ?_⟩
    · simpa [Sym2.map_mk, e.symm.degree_eq] using hyd
    · simp [Sym2.map_mk]

theorem secondSomborIndex_eq_edgeDegreeCount_linear_of_degree_le_four
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 4) :
    G.secondSomborIndex =
      (3 / 5 : ℝ) * edgeDegreeCount G 1 2 + (4 / 5 : ℝ) * edgeDegreeCount G 1 3 +
        (15 / 17 : ℝ) * edgeDegreeCount G 1 4 + (5 / 13 : ℝ) * edgeDegreeCount G 2 3 +
        (3 / 5 : ℝ) * edgeDegreeCount G 2 4 + (7 / 25 : ℝ) * edgeDegreeCount G 3 4 := by
  classical
  rw [G.secondSomborIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]
  let S : Finset (Sym2 ℕ) :=
    {s(1, 1), s(1, 2), s(1, 3), s(1, 4), s(2, 2), s(2, 3), s(2, 4), s(3, 3), s(3, 4), s(4, 4)}
  have hmaps : ∀ e ∈ G.edgeFinset, Sym2.map (fun v ↦ G.degree v) e ∈ S := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu1, hv1⟩ := one_le_degree_of_mem_edgeFinset G he
    have hu4 := hdeg u
    have hv4 := hdeg v
    simp only [Sym2.map_mk, S, Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : G.degree u = 1 ∨ G.degree u = 2 ∨ G.degree u = 3 ∨ G.degree u = 4) with
      hu | hu | hu | hu <;>
    rcases (by omega : G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4) with
      hv | hv | hv | hv <;>
    simp [hu, hv, Sym2.eq_swap]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ i j : ℕ,
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ Sym2.map (fun v ↦ G.degree v) e = s(i, j)),
        Sym2.lift ⟨fun u v ↦ secondSomborWeight (G.degree u) (G.degree v),
          fun _ _ ↦ secondSomborWeight_comm _ _⟩ e) =
      (edgeDegreeCount G i j : ℝ) * secondSomborWeight i j := by
    intro i j
    rw [edgeDegreeCount_def, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨_, hed⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ u v =>
    rcases Sym2.eq_iff.mp (Sym2.map_mk (fun w ↦ G.degree w) u v ▸ hed) with
      ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [Sym2.lift_mk, hu, hv]
    · simp [Sym2.lift_mk, hu, hv, secondSomborWeight_comm]
  dsimp only [S]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hfib 1 1, hfib 1 2, hfib 1 3, hfib 1 4, hfib 2 2, hfib 2 3, hfib 2 4, hfib 3 3, hfib 3 4,
    hfib 4 4]
  simp only [secondSomborWeight_self, mul_zero, zero_add, add_zero]
  simp_rw [secondSomborWeight_def]
  norm_num
  ring

private lemma degree_mul_degreeCount_eq_sum_edgeDegreeCount_of_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {K : ℕ} (i : ℕ) (hK : ∀ v, G.degree v ≤ K) :
    i * degreeCount G i =
      2 * edgeDegreeCount G i i + ∑ j ∈ (Finset.Icc 1 K).erase i, edgeDegreeCount G i j := by
  classical
  have h1 : i * degreeCount G i =
      ∑ d : G.Dart, if G.degree d.fst = i then 1 else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hpt : ∀ u : V, (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u),
        (if G.degree d.fst = i then 1 else 0)) = if G.degree u = i then G.degree u else 0 := by
      intro u
      rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2])]
      split_ifs with h
      · rw [Finset.sum_const, smul_eq_mul, mul_one, ← G.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun d _ ↦ d.snd)
          (fun d hd ↦ (G.mem_neighborFinset u d.snd).mpr <| by
            have hf : d.fst = u := (Finset.mem_filter.mp hd).2; simpa [hf] using d.adj)
          (fun d₁ hd₁ d₂ hd₂ hsnd ↦ by
            have hf₁ : d₁.fst = u := (Finset.mem_filter.mp hd₁).2
            have hf₂ : d₂.fst = u := (Finset.mem_filter.mp hd₂).2
            rcases d₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases d₂ with ⟨⟨a₂, b₂⟩, _⟩
            change a₁ = u at hf₁; change a₂ = u at hf₂; change b₁ = b₂ at hsnd
            subst hf₁ hf₂ hsnd; rfl)
          (fun v hv ↦ ⟨⟨(u, v), (G.mem_neighborFinset u v).mp hv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      · simp
    rw [Finset.sum_congr rfl (fun u _ ↦ hpt u), ← Finset.sum_filter,
      Finset.sum_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
      Finset.sum_const, smul_eq_mul, mul_comm, degreeCount_def]
  have h2 : ∑ d : G.Dart, (if G.degree d.fst = i then 1 else 0) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
        (if G.degree u = i then 1 else 0) + (if G.degree v = i then 1 else 0),
        fun _ _ ↦ add_comm _ _⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
      (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
      G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
    rw [dart_edge_fiber_eq_pair G huv, Finset.sum_pair hne]; rfl
  have h3 : ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
        (if G.degree u = i then 1 else 0) + (if G.degree v = i then 1 else 0),
        fun _ _ ↦ add_comm _ _⟩ e =
      2 * edgeDegreeCount G i i + ∑ j ∈ (Finset.Icc 1 K).erase i, edgeDegreeCount G i j := by
    have hsplit : ∀ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
          (if G.degree u = i then 1 else 0) + (if G.degree v = i then 1 else 0),
          fun _ _ ↦ add_comm _ _⟩ e =
        (if Sym2.map (fun v ↦ G.degree v) e = s(i, i) then 2 else 0) +
          ∑ j ∈ (Finset.Icc 1 K).erase i,
            if Sym2.map (fun v ↦ G.degree v) e = s(i, j) then 1 else 0 := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      obtain ⟨hu1, hv1⟩ := one_le_degree_of_mem_edgeFinset G he
      have huK := hK u; have hvK := hK v
      simp only [Sym2.lift_mk, Sym2.map_mk, Sym2.eq_iff]
      by_cases hu : G.degree u = i <;> by_cases hv : G.degree v = i
      · have hzero : ∑ j ∈ (Finset.Icc 1 K).erase i,
            (if (G.degree u = i ∧ G.degree v = j) ∨
                (G.degree u = j ∧ G.degree v = i) then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [hu, hv, hji.symm]
        rw [hzero]; simp [hu, hv]
      · have hmem : G.degree v ∈ (Finset.Icc 1 K).erase i :=
          Finset.mem_erase.mpr ⟨hv, Finset.mem_Icc.mpr ⟨hv1, hvK⟩⟩
        have huniq : ∀ j ∈ (Finset.Icc 1 K).erase i,
            (if (G.degree u = i ∧ G.degree v = j) ∨
                (G.degree u = j ∧ G.degree v = i) then 1 else 0) =
              if j = G.degree v then 1 else 0 := fun j _ ↦ by
          by_cases hj : j = G.degree v <;> simp [hu, hv, hj, eq_comm]
        rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' _ _ (fun _ ↦ 1),
          ite_eq_left hmem]
        simp [hu, hv]
      · have hmem : G.degree u ∈ (Finset.Icc 1 K).erase i :=
          Finset.mem_erase.mpr ⟨hu, Finset.mem_Icc.mpr ⟨hu1, huK⟩⟩
        have huniq : ∀ j ∈ (Finset.Icc 1 K).erase i,
            (if (G.degree u = i ∧ G.degree v = j) ∨
                (G.degree u = j ∧ G.degree v = i) then 1 else 0) =
              if j = G.degree u then 1 else 0 := fun j _ ↦ by
          by_cases hj : j = G.degree u <;> simp [hu, hv, hj, eq_comm]
        rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' _ _ (fun _ ↦ 1),
          ite_eq_left hmem]
        simp [hu, hv]
      · have hzero : ∑ j ∈ (Finset.Icc 1 K).erase i,
            (if (G.degree u = i ∧ G.degree v = j) ∨
                (G.degree u = j ∧ G.degree v = i) then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hu, hv]
        rw [hzero]; simp [hu, hv]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, edgeDegreeCount_def]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, edgeDegreeCount_def]
  exact h1.trans (h2.trans h3)

theorem degreeCount_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    degreeCount G i = 0 ↔ ∀ v, G.degree v ≠ i := by
  rw [degreeCount_def G, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

theorem degreeCount_eq_one_iff (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    degreeCount G i = 1 ↔ ∃! v, G.degree v = i := by
  rw [degreeCount_def G, Finset.card_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha, huniq⟩ ↦ ⟨a, ?_⟩⟩
  · have hm : a ∈ Finset.univ.filter (fun v ↦ G.degree v = i) := ha ▸ Finset.mem_singleton_self a
    exact ⟨a, (Finset.mem_filter.mp hm).2, fun b hb ↦ Finset.mem_singleton.mp
      (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)⟩
  · ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hv ↦ huniq v hv, fun h ↦ h ▸ ha⟩

theorem edgeDegreeCount_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (i j : ℕ) :
    edgeDegreeCount G i j = 0 ↔ ∀ u v, G.Adj u v → ¬(G.degree u = i ∧ G.degree v = j) := by
  rw [edgeDegreeCount_def G, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h u v huv ⟨hu, hv⟩ ↦ @h s(u, v) (G.mem_edgeFinset.mpr huv)
    (by rw [Sym2.map_mk, hu, hv]), fun h e he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeFinset.mp he
  rw [Sym2.map_mk, Sym2.eq_iff]
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
  · exact h u v huv ⟨hu, hv⟩
  · exact h v u huv.symm ⟨hv, hu⟩

theorem edgeDegreeCount_self_eq_one_iff (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    edgeDegreeCount G i i = 1 ↔ ∃! e, e ∈ G.edgeFinset ∧ ∀ v ∈ e, G.degree v = i := by
  have hpred : ∀ e : Sym2 V,
      (Sym2.map (fun v ↦ G.degree v) e = s(i, i)) ↔ ∀ v ∈ e, G.degree v = i := fun e ↦ by
    induction e using Sym2.ind with | _ u v => simp
  rw [edgeDegreeCount_def G, Finset.card_eq_one]
  refine ⟨fun ⟨e₀, he₀⟩ ↦ ?_, fun ⟨e₀, ⟨heE, hed⟩, huniq⟩ ↦ ⟨e₀, ?_⟩⟩
  · obtain ⟨heE, hed⟩ := Finset.mem_filter.mp (he₀ ▸ Finset.mem_singleton_self e₀)
    exact ⟨e₀, ⟨heE, (hpred e₀).mp hed⟩, fun e ⟨hE, hd⟩ ↦ Finset.mem_singleton.mp
      (he₀ ▸ Finset.mem_filter.mpr ⟨hE, (hpred e).mpr hd⟩)⟩
  · ext e; simp only [Finset.mem_filter, Finset.mem_singleton, hpred]
    exact ⟨fun he ↦ huniq e he, fun h ↦ h ▸ ⟨heE, hed⟩⟩

/-- Any simple graph containing a vertex of degree `4` has at least `5` vertices. -/
theorem five_le_card_of_degree_eq_four {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hv : G.degree v = 4) : 5 ≤ Fintype.card V := by have := G.degree_lt_card_verts v; omega

/-- Any simple graph with `0 < edgeDegreeCount G i 4` has at least `5` vertices. -/
theorem five_le_card_of_edgeDegreeCount_four_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {i : ℕ} (h : 0 < edgeDegreeCount G i 4) : 5 ≤ Fintype.card V := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (edgeDegreeCount_def G i 4 ▸ h)
  obtain ⟨-, hed⟩ := Finset.mem_filter.mp he
  induction e using Sym2.ind with | _ u v =>
  rcases Sym2.eq_iff.mp (Sym2.map_mk (fun w ↦ G.degree w) u v ▸ hed) with ⟨_, hv⟩ | ⟨hu, _⟩
  · exact five_le_card_of_degree_eq_four hv
  · exact five_le_card_of_degree_eq_four hu

section MolecularTreeEquations
variable {T : SimpleGraph V} [DecidableRel T.Adj]

/-- A molecular tree on at least two vertices has no isolated vertices (`degreeCount 0 = 0`). -/
theorem IsMolecularTree.degreeCount_zero_eq_zero (hT : IsMolecularTree T)
    (hn : 2 ≤ Fintype.card V) : degreeCount T 0 = 0 :=
  (degreeCount_eq_zero_iff T 0).mpr fun v ↦ by have := hT.one_le_degree hn v; omega

/-- Vertex-count partition $n_1 + n_2 + n_3 + n_4 = n$ for molecular trees on $n \ge 2$ vertices. -/
theorem IsMolecularTree.sum_degreeCount_eq_card (hT : IsMolecularTree T)
    (hn : 2 ≤ Fintype.card V) :
    degreeCount T 1 + degreeCount T 2 + degreeCount T 3 + degreeCount T 4 = Fintype.card V := by
  have hsum := sum_degreeCount_eq_card_of_le T hT.degree_le_four
  have h0 := hT.degreeCount_zero_eq_zero hn
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum; omega

/-- Handshaking identity $n_1 + 2 n_2 + 3 n_3 + 4 n_4 = 2 n - 2$ for molecular trees. -/
theorem IsMolecularTree.sum_mul_degreeCount_eq (hT : IsMolecularTree T) :
    degreeCount T 1 + 2 * degreeCount T 2 + 3 * degreeCount T 3 + 4 * degreeCount T 4 =
      2 * Fintype.card V - 2 := by
  have hsum := sum_mul_degreeCount_eq_twice_card_edges_of_le T hT.degree_le_four
  have hedges := hT.isTree.card_edgeFinset
  have hne : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.isTree.connected.nonempty
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_mul, one_mul,
    zero_add] at hsum; omega

/-- Edge-count partition $\sum_{1 \le i \le j \le 4, (i,j) \ne (1,1)} m_{ij} = n - 1$ for molecular
trees on $n \ge 3$ vertices. -/
theorem IsMolecularTree.sum_edgeDegreeCount_eq (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    edgeDegreeCount T 1 2 + edgeDegreeCount T 1 3 + edgeDegreeCount T 1 4 +
      edgeDegreeCount T 2 2 + edgeDegreeCount T 2 3 + edgeDegreeCount T 2 4 +
      edgeDegreeCount T 3 3 + edgeDegreeCount T 3 4 + edgeDegreeCount T 4 4 =
      Fintype.card V - 1 := by
  classical
  let S : Finset (Sym2 ℕ) :=
    {s(1, 1), s(1, 2), s(1, 3), s(1, 4), s(2, 2), s(2, 3), s(2, 4), s(3, 3), s(3, 4), s(4, 4)}
  have hmaps : ∀ e ∈ T.edgeFinset, Sym2.map (fun v ↦ T.degree v) e ∈ S := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu1, hv1⟩ := one_le_degree_of_mem_edgeFinset T he
    have hu4 := hT.degree_le_four u
    have hv4 := hT.degree_le_four v
    simp only [Sym2.map_mk, S, Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : T.degree u = 1 ∨ T.degree u = 2 ∨ T.degree u = 3 ∨ T.degree u = 4) with
      hu | hu | hu | hu <;>
    rcases (by omega : T.degree v = 1 ∨ T.degree v = 2 ∨ T.degree v = 3 ∨ T.degree v = 4) with
      hv | hv | hv | hv <;>
    simp [hu, hv, Sym2.eq_swap]
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  dsimp only [S] at hcard
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hcard
  simp only [← edgeDegreeCount_def] at hcard
  have h11 := edgeDegreeCount_one_one_eq_zero_of_isTree hT.isTree hn
  have hedges := hT.isTree.card_edgeFinset
  omega

/-- Incidence identity $m_{12} + m_{13} + m_{14} = n_1$ for molecular trees on $n \ge 3$
vertices. -/
theorem IsMolecularTree.edgeDegreeCount_sum_one (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    edgeDegreeCount T 1 2 + edgeDegreeCount T 1 3 + edgeDegreeCount T 1 4 = degreeCount T 1 := by
  have h := degree_mul_degreeCount_eq_sum_edgeDegreeCount_of_le T 1 hT.degree_le_four
  have h11 := edgeDegreeCount_one_one_eq_zero_of_isTree hT.isTree hn
  rw [one_mul, h11, (by decide : (Finset.Icc 1 4).erase 1 = {2, 3, 4})] at h
  simp only [mul_zero, zero_add, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton] at h; omega

/-- Incidence identity $m_{12} + 2 m_{22} + m_{23} + m_{24} = 2 n_2$ for molecular trees. -/
theorem IsMolecularTree.edgeDegreeCount_sum_two (hT : IsMolecularTree T) :
    edgeDegreeCount T 1 2 + 2 * edgeDegreeCount T 2 2 + edgeDegreeCount T 2 3 +
      edgeDegreeCount T 2 4 = 2 * degreeCount T 2 := by
  have h := degree_mul_degreeCount_eq_sum_edgeDegreeCount_of_le T 2 hT.degree_le_four
  rw [(by decide : (Finset.Icc 1 4).erase 2 = {1, 3, 4})] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    edgeDegreeCount_comm T 2 1] at h; omega

/-- Incidence identity $m_{13} + m_{23} + 2 m_{33} + m_{34} = 3 n_3$ for molecular trees. -/
theorem IsMolecularTree.edgeDegreeCount_sum_three (hT : IsMolecularTree T) :
    edgeDegreeCount T 1 3 + edgeDegreeCount T 2 3 + 2 * edgeDegreeCount T 3 3 +
      edgeDegreeCount T 3 4 = 3 * degreeCount T 3 := by
  have h := degree_mul_degreeCount_eq_sum_edgeDegreeCount_of_le T 3 hT.degree_le_four
  rw [(by decide : (Finset.Icc 1 4).erase 3 = {1, 2, 4})] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    edgeDegreeCount_comm T 3 1, edgeDegreeCount_comm T 3 2] at h; omega

/-- Incidence identity $m_{14} + m_{24} + m_{34} + 2 m_{44} = 4 n_4$ for molecular trees. -/
theorem IsMolecularTree.edgeDegreeCount_sum_four (hT : IsMolecularTree T) :
    edgeDegreeCount T 1 4 + edgeDegreeCount T 2 4 + edgeDegreeCount T 3 4 +
      2 * edgeDegreeCount T 4 4 = 4 * degreeCount T 4 := by
  have h := degree_mul_degreeCount_eq_sum_edgeDegreeCount_of_le T 4 hT.degree_le_four
  rw [(by decide : (Finset.Icc 1 4).erase 4 = {1, 2, 3})] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    edgeDegreeCount_comm T 4 1, edgeDegreeCount_comm T 4 2, edgeDegreeCount_comm T 4 3] at h
  omega

private lemma linear_system (hT : IsMolecularTree T) (hn : 3 ≤ Fintype.card V) :
    (degreeCount T 1 + degreeCount T 2 + degreeCount T 3 + degreeCount T 4 = Fintype.card V) ∧
    (degreeCount T 1 + 2 * degreeCount T 2 + 3 * degreeCount T 3 + 4 * degreeCount T 4 =
      2 * Fintype.card V - 2) ∧
    (edgeDegreeCount T 1 2 + edgeDegreeCount T 1 3 + edgeDegreeCount T 1 4 = degreeCount T 1) ∧
    (edgeDegreeCount T 1 2 + 2 * edgeDegreeCount T 2 2 + edgeDegreeCount T 2 3 +
      edgeDegreeCount T 2 4 = 2 * degreeCount T 2) ∧
    (edgeDegreeCount T 1 3 + edgeDegreeCount T 2 3 + 2 * edgeDegreeCount T 3 3 +
      edgeDegreeCount T 3 4 = 3 * degreeCount T 3) ∧
    (edgeDegreeCount T 1 4 + edgeDegreeCount T 2 4 + edgeDegreeCount T 3 4 +
      2 * edgeDegreeCount T 4 4 = 4 * degreeCount T 4) :=
  ⟨hT.sum_degreeCount_eq_card (by omega), hT.sum_mul_degreeCount_eq,
    hT.edgeDegreeCount_sum_one hn, hT.edgeDegreeCount_sum_two,
    hT.edgeDegreeCount_sum_three, hT.edgeDegreeCount_sum_four⟩

/-- Cleared-denominator elimination identity for $6 m_{14}$ on molecular trees with $n \ge 3$
vertices:
$6 m_{14} + 9 m_{12} + 7 m_{13} + 3 m_{22} + m_{23} = 3 n + 9 + m_{33} + 2 m_{34} + 3 m_{44}$. -/
theorem IsMolecularTree.six_mul_edgeDegreeCount_one_four_eq (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    6 * edgeDegreeCount T 1 4 + 9 * edgeDegreeCount T 1 2 + 7 * edgeDegreeCount T 1 3 +
      3 * edgeDegreeCount T 2 2 + edgeDegreeCount T 2 3 =
      3 * Fintype.card V + 9 + edgeDegreeCount T 3 3 + 2 * edgeDegreeCount T 3 4 +
        3 * edgeDegreeCount T 4 4 := by obtain ⟨_, _, _, _, _, _⟩ := linear_system hT hn; omega

/-- Cleared-denominator elimination identity for $6 m_{24}$ on molecular trees with $n \ge 3$
vertices:
$6 m_{24} + 15 + 3 m_{22} + 5 m_{23} + 7 m_{33} + 8 m_{34} + 9 m_{44} = 3 n + 3 m_{12} + m_{13}$. -/
theorem IsMolecularTree.six_mul_edgeDegreeCount_two_four_eq (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    6 * edgeDegreeCount T 2 4 + 15 + 3 * edgeDegreeCount T 2 2 + 5 * edgeDegreeCount T 2 3 +
      7 * edgeDegreeCount T 3 3 + 8 * edgeDegreeCount T 3 4 + 9 * edgeDegreeCount T 4 4 =
      3 * Fintype.card V + 3 * edgeDegreeCount T 1 2 + edgeDegreeCount T 1 3 := by
  obtain ⟨_, _, _, _, _, _⟩ := linear_system hT hn; omega

/-- Cleared-denominator elimination identity for $4 n_4$ on molecular trees with $n \ge 3$
vertices: $4 n_4 + 1 + m_{12} + m_{13} + m_{22} + m_{23} + m_{33} = n + m_{44}$. -/
theorem IsMolecularTree.four_mul_degreeCount_four_eq (hT : IsMolecularTree T)
    (hn : 3 ≤ Fintype.card V) :
    4 * degreeCount T 4 + 1 + edgeDegreeCount T 1 2 + edgeDegreeCount T 1 3 +
      edgeDegreeCount T 2 2 + edgeDegreeCount T 2 3 + edgeDegreeCount T 3 3 =
      Fintype.card V + edgeDegreeCount T 4 4 := by
  obtain ⟨_, _, _, _, _, _⟩ := linear_system hT hn; omega

end MolecularTreeEquations
end DegreeAndEdgeDegreeIdentities

/-! ### 3. The Four Extremal Molecular Tree Classes $\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2,
\mathcal{T}_3$ -/

section ExtremalMolecularTreeClasses
variable {V W : Type*} [Fintype V]

/-- Membership in the extremal molecular tree class $\mathcal{T}_0$ ($n \equiv 0 \pmod 4$):
`T` is a molecular tree on `n` vertices with $m_{14} = (n + 4) / 2$, $m_{24} = (n - 8) / 2$,
$m_{44} = 1$, and $m_{12} = m_{13} = m_{22} = m_{23} = m_{33} = m_{34} = 0$. -/
def IsExtremalMolecularTree0 (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  IsMolecularTree T ∧ Fintype.card V % 4 = 0 ∧ edgeDegreeCount T 1 4 = (Fintype.card V + 4) / 2 ∧
    edgeDegreeCount T 2 4 = (Fintype.card V - 8) / 2 ∧ edgeDegreeCount T 4 4 = 1 ∧
    edgeDegreeCount T 1 2 = 0 ∧ edgeDegreeCount T 1 3 = 0 ∧ edgeDegreeCount T 2 2 = 0 ∧
    edgeDegreeCount T 2 3 = 0 ∧ edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 0

/-- Membership in the extremal molecular tree class $\mathcal{T}_1$ ($n \equiv 1 \pmod 4$):
`T` is a molecular tree on `n` vertices with $m_{14} = (n + 3) / 2$, $m_{24} = (n - 5) / 2$, and
$m_{12} = m_{13} = m_{22} = m_{23} = m_{33} = m_{34} = m_{44} = 0$. -/
def IsExtremalMolecularTree1 (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  IsMolecularTree T ∧ Fintype.card V % 4 = 1 ∧ edgeDegreeCount T 1 4 = (Fintype.card V + 3) / 2 ∧
    edgeDegreeCount T 2 4 = (Fintype.card V - 5) / 2 ∧ edgeDegreeCount T 1 2 = 0 ∧
    edgeDegreeCount T 1 3 = 0 ∧ edgeDegreeCount T 2 2 = 0 ∧ edgeDegreeCount T 2 3 = 0 ∧
    edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 0 ∧ edgeDegreeCount T 4 4 = 0

/-- Membership in the extremal molecular tree class $\mathcal{T}_2$ ($n \equiv 2 \pmod 4$):
`T` is a molecular tree on `n` vertices with $m_{14} = n / 2$, $m_{24} = (n - 4) / 2$,
$m_{12} = 1$, and $m_{13} = m_{22} = m_{23} = m_{33} = m_{34} = m_{44} = 0$. -/
def IsExtremalMolecularTree2 (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  IsMolecularTree T ∧ Fintype.card V % 4 = 2 ∧ edgeDegreeCount T 1 4 = Fintype.card V / 2 ∧
    edgeDegreeCount T 2 4 = (Fintype.card V - 4) / 2 ∧ edgeDegreeCount T 1 2 = 1 ∧
    edgeDegreeCount T 1 3 = 0 ∧ edgeDegreeCount T 2 2 = 0 ∧ edgeDegreeCount T 2 3 = 0 ∧
    edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 0 ∧ edgeDegreeCount T 4 4 = 0

/-- Membership in the extremal molecular tree class $\mathcal{T}_3$ ($n \equiv 3 \pmod 4$):
`T` is a molecular tree on `n` vertices with $m_{14} = (n - 1) / 2$, $m_{24} = (n - 7) / 2$,
$m_{13} = 2$, $m_{34} = 1$, and $m_{12} = m_{22} = m_{23} = m_{33} = m_{44} = 0$. -/
def IsExtremalMolecularTree3 (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  IsMolecularTree T ∧ Fintype.card V % 4 = 3 ∧ edgeDegreeCount T 1 4 = (Fintype.card V - 1) / 2 ∧
    edgeDegreeCount T 2 4 = (Fintype.card V - 7) / 2 ∧ edgeDegreeCount T 1 3 = 2 ∧
    edgeDegreeCount T 3 4 = 1 ∧ edgeDegreeCount T 1 2 = 0 ∧ edgeDegreeCount T 2 2 = 0 ∧
    edgeDegreeCount T 2 3 = 0 ∧ edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 4 4 = 0

/-- Unified extremal molecular tree predicate dispatching across
$\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2, \mathcal{T}_3$ by `Fintype.card V % 4`. -/
def IsExtremalMolecularTree (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  IsExtremalMolecularTree0 T ∨ IsExtremalMolecularTree1 T ∨
    IsExtremalMolecularTree2 T ∨ IsExtremalMolecularTree3 T

theorem isExtremalMolecularTree0_def (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsExtremalMolecularTree0 T ↔
      IsMolecularTree T ∧ Fintype.card V % 4 = 0 ∧
        edgeDegreeCount T 1 4 = (Fintype.card V + 4) / 2 ∧
        edgeDegreeCount T 2 4 = (Fintype.card V - 8) / 2 ∧ edgeDegreeCount T 4 4 = 1 ∧
        edgeDegreeCount T 1 2 = 0 ∧ edgeDegreeCount T 1 3 = 0 ∧ edgeDegreeCount T 2 2 = 0 ∧
        edgeDegreeCount T 2 3 = 0 ∧ edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 0 := Iff.rfl
theorem isExtremalMolecularTree1_def (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsExtremalMolecularTree1 T ↔
      IsMolecularTree T ∧ Fintype.card V % 4 = 1 ∧
        edgeDegreeCount T 1 4 = (Fintype.card V + 3) / 2 ∧
        edgeDegreeCount T 2 4 = (Fintype.card V - 5) / 2 ∧ edgeDegreeCount T 1 2 = 0 ∧
        edgeDegreeCount T 1 3 = 0 ∧ edgeDegreeCount T 2 2 = 0 ∧ edgeDegreeCount T 2 3 = 0 ∧
        edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 0 ∧ edgeDegreeCount T 4 4 = 0 := Iff.rfl
theorem isExtremalMolecularTree2_def (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsExtremalMolecularTree2 T ↔
      IsMolecularTree T ∧ Fintype.card V % 4 = 2 ∧ edgeDegreeCount T 1 4 = Fintype.card V / 2 ∧
        edgeDegreeCount T 2 4 = (Fintype.card V - 4) / 2 ∧ edgeDegreeCount T 1 2 = 1 ∧
        edgeDegreeCount T 1 3 = 0 ∧ edgeDegreeCount T 2 2 = 0 ∧ edgeDegreeCount T 2 3 = 0 ∧
        edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 0 ∧ edgeDegreeCount T 4 4 = 0 := Iff.rfl
theorem isExtremalMolecularTree3_def (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsExtremalMolecularTree3 T ↔
      IsMolecularTree T ∧ Fintype.card V % 4 = 3 ∧
        edgeDegreeCount T 1 4 = (Fintype.card V - 1) / 2 ∧
        edgeDegreeCount T 2 4 = (Fintype.card V - 7) / 2 ∧ edgeDegreeCount T 1 3 = 2 ∧
        edgeDegreeCount T 3 4 = 1 ∧ edgeDegreeCount T 1 2 = 0 ∧ edgeDegreeCount T 2 2 = 0 ∧
        edgeDegreeCount T 2 3 = 0 ∧ edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 4 4 = 0 := Iff.rfl
theorem isExtremalMolecularTree_def (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsExtremalMolecularTree T ↔
      IsExtremalMolecularTree0 T ∨ IsExtremalMolecularTree1 T ∨
        IsExtremalMolecularTree2 T ∨ IsExtremalMolecularTree3 T := Iff.rfl

section ExtremalBasicAPI
variable {T : SimpleGraph V} [DecidableRel T.Adj]

/-- Every member of $\mathcal{T}_0$ has at least `8` vertices. -/
theorem IsExtremalMolecularTree0.eight_le_card (h : IsExtremalMolecularTree0 T) :
    8 ≤ Fintype.card V := by
  obtain ⟨_, hmod, _, _, hm44, _⟩ := h
  have := five_le_card_of_edgeDegreeCount_four_pos T (i := 4) (by omega); omega
/-- Every member of $\mathcal{T}_1$ has at least `5` vertices. -/
theorem IsExtremalMolecularTree1.five_le_card (h : IsExtremalMolecularTree1 T) :
    5 ≤ Fintype.card V := by
  obtain ⟨hT, _, hm14, _⟩ := h
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.isTree.connected.nonempty
  exact five_le_card_of_edgeDegreeCount_four_pos T (i := 1) (by omega)
/-- Every member of $\mathcal{T}_2$ has at least `6` vertices. -/
theorem IsExtremalMolecularTree2.six_le_card (h : IsExtremalMolecularTree2 T) :
    6 ≤ Fintype.card V := by
  obtain ⟨hT, hmod, hm14, _⟩ := h
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.isTree.connected.nonempty
  have := five_le_card_of_edgeDegreeCount_four_pos T (i := 1) (by omega); omega
/-- Every member of $\mathcal{T}_3$ has at least `7` vertices. -/
theorem IsExtremalMolecularTree3.seven_le_card (h : IsExtremalMolecularTree3 T) :
    7 ≤ Fintype.card V := by
  obtain ⟨_, hmod, _, _, _, hm34, _⟩ := h
  have := five_le_card_of_edgeDegreeCount_four_pos T (i := 3) (by omega); omega
/-- Every extremal molecular tree is a molecular tree. -/
theorem IsExtremalMolecularTree.isMolecularTree (h : IsExtremalMolecularTree T) :
    IsMolecularTree T := by
  rcases h with h0 | h1 | h2 | h3 <;> [exact h0.1; exact h1.1; exact h2.1; exact h3.1]
/-- Every extremal molecular tree has at least `5` vertices. -/
theorem IsExtremalMolecularTree.five_le_card (h : IsExtremalMolecularTree T) :
    5 ≤ Fintype.card V := by
  rcases h with h0 | h1 | h2 | h3
  · exact le_trans (by omega) h0.eight_le_card
  · exact h1.five_le_card
  · exact le_trans (by omega) h2.six_le_card
  · exact le_trans (by omega) h3.seven_le_card

theorem isExtremalMolecularTree_iff_of_mod_eq_zero (hmod : Fintype.card V % 4 = 0) :
    IsExtremalMolecularTree T ↔ IsExtremalMolecularTree0 T :=
  ⟨fun | .inl h0 => h0 | .inr (.inl h1) => by have := h1.2.1; omega
       | .inr (.inr (.inl h2)) => by have := h2.2.1; omega
       | .inr (.inr (.inr h3)) => by have := h3.2.1; omega, Or.inl⟩
theorem isExtremalMolecularTree_iff_of_mod_eq_one (hmod : Fintype.card V % 4 = 1) :
    IsExtremalMolecularTree T ↔ IsExtremalMolecularTree1 T :=
  ⟨fun | .inl h0 => by have := h0.2.1; omega | .inr (.inl h1) => h1
       | .inr (.inr (.inl h2)) => by have := h2.2.1; omega
       | .inr (.inr (.inr h3)) => by have := h3.2.1; omega, fun h1 ↦ .inr (.inl h1)⟩
theorem isExtremalMolecularTree_iff_of_mod_eq_two (hmod : Fintype.card V % 4 = 2) :
    IsExtremalMolecularTree T ↔ IsExtremalMolecularTree2 T :=
  ⟨fun | .inl h0 => by have := h0.2.1; omega | .inr (.inl h1) => by have := h1.2.1; omega
       | .inr (.inr (.inl h2)) => h2
       | .inr (.inr (.inr h3)) => by have := h3.2.1; omega, fun h2 ↦ .inr (.inr (.inl h2))⟩
theorem isExtremalMolecularTree_iff_of_mod_eq_three (hmod : Fintype.card V % 4 = 3) :
    IsExtremalMolecularTree T ↔ IsExtremalMolecularTree3 T :=
  ⟨fun | .inl h0 => by have := h0.2.1; omega | .inr (.inl h1) => by have := h1.2.1; omega
       | .inr (.inr (.inl h2)) => by have := h2.2.1; omega
       | .inr (.inr (.inr h3)) => h3, fun h3 ↦ .inr (.inr (.inr h3))⟩

theorem isExtremalMolecularTree0_iff_of_iso [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : T ≃g H) :
    IsExtremalMolecularTree0 T ↔ IsExtremalMolecularTree0 H := by
  simp only [isExtremalMolecularTree0_def, (isMolecularTree_iff_of_iso e),
    Fintype.card_congr e.toEquiv, edgeDegreeCount_eq_of_iso e]
theorem isExtremalMolecularTree1_iff_of_iso [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : T ≃g H) :
    IsExtremalMolecularTree1 T ↔ IsExtremalMolecularTree1 H := by
  simp only [isExtremalMolecularTree1_def, (isMolecularTree_iff_of_iso e),
    Fintype.card_congr e.toEquiv, edgeDegreeCount_eq_of_iso e]
theorem isExtremalMolecularTree2_iff_of_iso [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : T ≃g H) :
    IsExtremalMolecularTree2 T ↔ IsExtremalMolecularTree2 H := by
  simp only [isExtremalMolecularTree2_def, (isMolecularTree_iff_of_iso e),
    Fintype.card_congr e.toEquiv, edgeDegreeCount_eq_of_iso e]
theorem isExtremalMolecularTree3_iff_of_iso [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : T ≃g H) :
    IsExtremalMolecularTree3 T ↔ IsExtremalMolecularTree3 H := by
  simp only [isExtremalMolecularTree3_def, (isMolecularTree_iff_of_iso e),
    Fintype.card_congr e.toEquiv, edgeDegreeCount_eq_of_iso e]
theorem isExtremalMolecularTree_iff_of_iso [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : T ≃g H) :
    IsExtremalMolecularTree T ↔ IsExtremalMolecularTree H := by
  simp only [isExtremalMolecularTree_def, isExtremalMolecularTree0_iff_of_iso e,
    isExtremalMolecularTree1_iff_of_iso e, isExtremalMolecularTree2_iff_of_iso e,
    isExtremalMolecularTree3_iff_of_iso e]

end ExtremalBasicAPI

section StructuralCharacterizations
variable {T : SimpleGraph V} [DecidableRel T.Adj]

private lemma edgeDegreeCount_three_eq_zero_iff_no_deg_three (hT : IsMolecularTree T) :
    (∀ v, T.degree v ≠ 3) ↔
      edgeDegreeCount T 1 3 = 0 ∧ edgeDegreeCount T 2 3 = 0 ∧
        edgeDegreeCount T 3 3 = 0 ∧ edgeDegreeCount T 3 4 = 0 := by
  rw [← degreeCount_eq_zero_iff T 3]; have := hT.edgeDegreeCount_sum_three; omega

private lemma deg_two_neighbors_four_iff (hT : IsMolecularTree T) (hn : 2 ≤ Fintype.card V)
    (hm23 : edgeDegreeCount T 2 3 = 0) :
    (∀ v, T.degree v = 2 → ∀ u, T.Adj v u → T.degree u = 4) ↔
      edgeDegreeCount T 1 2 = 0 ∧ edgeDegreeCount T 2 2 = 0 := by
  rw [edgeDegreeCount_eq_zero_iff T 1 2, edgeDegreeCount_eq_zero_iff T 2 2]
  have hm23' := (edgeDegreeCount_eq_zero_iff T 2 3).mp hm23
  refine ⟨fun h ↦ ⟨fun u v huv ⟨hu, hv⟩ ↦ ?_, fun u v huv ⟨hu, hv⟩ ↦ ?_⟩,
    fun ⟨h12, h22⟩ v hv u huv ↦ ?_⟩
  · have := h v hv u huv.symm; omega
  · have := h u hu v huv; omega
  · have := hT.one_le_degree hn u; have := hT.degree_le_four u
    have : T.degree u ≠ 1 := fun hu ↦ h12 u v huv.symm ⟨hu, hv⟩
    have : T.degree u ≠ 2 := fun hu ↦ h22 v u huv ⟨hv, hu⟩
    have : T.degree u ≠ 3 := fun hu ↦ hm23' v u huv ⟨hv, hu⟩
    omega

private lemma edgeDegreeCount_three_eq_card_neighbor_filter {v₀ : V}
    (hv₀ : ∀ v, T.degree v = 3 ↔ v = v₀) {j : ℕ} (hj : j ≠ 3) :
    edgeDegreeCount T 3 j = #{u ∈ T.neighborFinset v₀ | T.degree u = j} := by
  classical
  rw [edgeDegreeCount_def T]; symm
  refine Finset.card_bij (fun u _ ↦ s(v₀, u)) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ _ heq ↦ ?_)
    (fun e he ↦ ?_)
  · obtain ⟨hun, hud⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr ((T.mem_neighborFinset v₀ u).mp hun),
      by rw [Sym2.map_mk, (hv₀ v₀).mpr rfl, hud]⟩
  · have hdeg₁ : T.degree u₁ = j := (Finset.mem_filter.mp hu₁).2
    have hdeg₀ : T.degree v₀ = 3 := (hv₀ v₀).mpr rfl
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, h2⟩
    · rfl
    · rw [h2] at hdeg₁; exact (hj (hdeg₁.symm.trans hdeg₀)).elim
  · obtain ⟨heE, hed⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ a b =>
    have hab : T.Adj a b := T.mem_edgeFinset.mp heE
    rcases Sym2.eq_iff.mp (Sym2.map_mk (fun w ↦ T.degree w) a b ▸ hed) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain rfl := (hv₀ a).mp ha
      exact ⟨b, Finset.mem_filter.mpr ⟨(T.mem_neighborFinset a b).mpr hab, hb⟩, rfl⟩
    · obtain rfl := (hv₀ b).mp hb
      exact ⟨a, Finset.mem_filter.mpr ⟨(T.mem_neighborFinset b a).mpr hab.symm, ha⟩, Sym2.eq_swap⟩

/-- Equivalence between `IsExtremalMolecularTree0` and the structural vertex-adjacency
characterization of $\mathcal{T}_0$: no vertex has degree `3`, every vertex of degree `2` is
adjacent only to vertices of degree `4`, and there is a unique edge whose endpoints both have
degree `4`. -/
theorem isExtremalMolecularTree0_iff_structural :
    IsExtremalMolecularTree0 T ↔
      IsMolecularTree T ∧ Fintype.card V % 4 = 0 ∧ (∀ v, T.degree v ≠ 3) ∧
        (∀ v, T.degree v = 2 → ∀ u, T.Adj v u → T.degree u = 4) ∧
        ∃! e, e ∈ T.edgeFinset ∧ ∀ v ∈ e, T.degree v = 4 := by
  rw [← edgeDegreeCount_self_eq_one_iff T 4]
  refine ⟨fun h ↦ ?_, fun ⟨hT, hmod, hno3, hdeg2, hm44⟩ ↦ ?_⟩
  · have hn8 := h.eight_le_card
    obtain ⟨hT, hmod, _, _, hm44, hm12, hm13, hm22, hm23, hm33, hm34⟩ := h
    exact ⟨hT, hmod,
      (edgeDegreeCount_three_eq_zero_iff_no_deg_three hT).mpr ⟨hm13, hm23, hm33, hm34⟩,
      (deg_two_neighbors_four_iff hT (by omega) hm23).mpr ⟨hm12, hm22⟩, hm44⟩
  · have hn5 := five_le_card_of_edgeDegreeCount_four_pos T (i := 4) (by omega)
    obtain ⟨hm13, hm23, hm33, hm34⟩ := (edgeDegreeCount_three_eq_zero_iff_no_deg_three hT).mp hno3
    obtain ⟨hm12, hm22⟩ := (deg_two_neighbors_four_iff hT (by omega) hm23).mp hdeg2
    have := hT.six_mul_edgeDegreeCount_one_four_eq (by omega)
    have := hT.six_mul_edgeDegreeCount_two_four_eq (by omega)
    exact ⟨hT, hmod, by omega, by omega, hm44, hm12, hm13, hm22, hm23, hm33, hm34⟩

/-- For `5 ≤ Fintype.card V`, equivalence between `IsExtremalMolecularTree1` and the structural
vertex-adjacency characterization of $\mathcal{T}_1$: no vertex has degree `3`, every vertex of
degree `2` is adjacent only to vertices of degree `4`, and no two vertices of degree `4` are
adjacent. -/
theorem isExtremalMolecularTree1_iff_structural (hn : 5 ≤ Fintype.card V) :
    IsExtremalMolecularTree1 T ↔
      IsMolecularTree T ∧ Fintype.card V % 4 = 1 ∧ (∀ v, T.degree v ≠ 3) ∧
        (∀ v, T.degree v = 2 → ∀ u, T.Adj v u → T.degree u = 4) ∧
        (∀ u v, T.Adj u v → ¬(T.degree u = 4 ∧ T.degree v = 4)) := by
  rw [← edgeDegreeCount_eq_zero_iff T 4 4]
  refine ⟨fun ⟨hT, hmod, _, _, hm12, hm13, hm22, hm23, hm33, hm34, hm44⟩ ↦ ⟨hT, hmod,
    (edgeDegreeCount_three_eq_zero_iff_no_deg_three hT).mpr ⟨hm13, hm23, hm33, hm34⟩,
    (deg_two_neighbors_four_iff hT (by omega) hm23).mpr ⟨hm12, hm22⟩, hm44⟩,
    fun ⟨hT, hmod, hno3, hdeg2, hm44⟩ ↦ ?_⟩
  obtain ⟨hm13, hm23, hm33, hm34⟩ := (edgeDegreeCount_three_eq_zero_iff_no_deg_three hT).mp hno3
  obtain ⟨hm12, hm22⟩ := (deg_two_neighbors_four_iff hT (by omega) hm23).mp hdeg2
  have := hT.six_mul_edgeDegreeCount_one_four_eq (by omega)
  have := hT.six_mul_edgeDegreeCount_two_four_eq (by omega)
  exact ⟨hT, hmod, by omega, by omega, hm12, hm13, hm22, hm23, hm33, hm34, hm44⟩

/-- Equivalence between `IsExtremalMolecularTree2` and the structural vertex-adjacency
characterization of $\mathcal{T}_2$: no vertex has degree `3`, a unique vertex of degree `2` has a
neighbor of degree `4` and a neighbor of degree `1`, every other vertex of degree `2` is adjacent
only to vertices of degree `4`, and no two vertices of degree `4` are adjacent. -/
theorem isExtremalMolecularTree2_iff_structural :
    IsExtremalMolecularTree2 T ↔
      IsMolecularTree T ∧ Fintype.card V % 4 = 2 ∧ (∀ v, T.degree v ≠ 3) ∧
        (∃! v, T.degree v = 2 ∧ (∃ u, T.Adj v u ∧ T.degree u = 4) ∧
          (∃ w, T.Adj v w ∧ T.degree w = 1)) ∧
        (∀ v, T.degree v = 2 → (∀ u, T.Adj v u → T.degree u = 4) ∨
          ((∃ u, T.Adj v u ∧ T.degree u = 4) ∧ (∃ w, T.Adj v w ∧ T.degree w = 1))) ∧
        (∀ u v, T.Adj u v → ¬(T.degree u = 4 ∧ T.degree v = 4)) := by
  classical
  rw [← edgeDegreeCount_eq_zero_iff T 4 4]
  constructor
  · intro h
    have hn6 := h.six_le_card
    obtain ⟨hT, hmod, _, _, hm12, hm13, hm22, hm23, hm33, hm34, hm44⟩ := h
    have hno3 := (edgeDegreeCount_three_eq_zero_iff_no_deg_three hT).mpr ⟨hm13, hm23, hm33, hm34⟩
    have hm22' := (edgeDegreeCount_eq_zero_iff T 2 2).mp hm22
    have hnbr_1_or_4 : ∀ {v z : V}, T.degree v = 2 → T.Adj v z →
        T.degree z = 1 ∨ T.degree z = 4 := fun {v z} hv hvz ↦ by
      have := hT.one_le_degree (by omega) z; have := hT.degree_le_four z
      have : T.degree z ≠ 2 := fun hz ↦ hm22' v z hvz ⟨hv, hz⟩; have := hno3 z; omega
    obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp (edgeDegreeCount_def T 1 2 ▸ hm12)
    have hmem_12 : ∀ {w v : V}, T.Adj v w → T.degree w = 1 → T.degree v = 2 →
        s(w, v) = e₀ := fun {w v} hvw hw hv ↦ Finset.mem_singleton.mp
      (he₀_eq ▸ Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr hvw.symm, by rw [Sym2.map_mk, hw, hv]⟩)
    have hdisj : ∀ v, T.degree v = 2 → (∀ u, T.Adj v u → T.degree u = 4) ∨
        ((∃ u, T.Adj v u ∧ T.degree u = 4) ∧ (∃ w, T.Adj v w ∧ T.degree w = 1)) := by
      intro v hv
      obtain ⟨z₁, z₂, hz_ne, hzf⟩ :=
        Finset.card_eq_two.mp ((T.card_neighborFinset_eq_degree v).trans hv)
      have hm₂ : z₂ ∈ T.neighborFinset v :=
        hzf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
      have hadj₁ := (T.mem_neighborFinset v z₁).mp (hzf ▸ Finset.mem_insert_self z₁ {z₂})
      have hadj₂ := (T.mem_neighborFinset v z₂).mp hm₂
      rcases hnbr_1_or_4 hv hadj₁ with h1 | h1 <;> rcases hnbr_1_or_4 hv hadj₂ with h2 | h2
      · exfalso
        rcases Sym2.eq_iff.mp ((hmem_12 hadj₁ h1 hv).trans (hmem_12 hadj₂ h2 hv).symm) with
          ⟨hzz, _⟩ | ⟨hzv, _⟩
        · exact hz_ne hzz
        · rw [hzv] at h1; omega
      · exact Or.inr ⟨⟨z₂, hadj₂, h2⟩, ⟨z₁, hadj₁, h1⟩⟩
      · exact Or.inr ⟨⟨z₁, hadj₁, h1⟩, ⟨z₂, hadj₂, h2⟩⟩
      · refine Or.inl fun u hvu ↦ ?_
        rcases Finset.mem_insert.mp (hzf ▸ (T.mem_neighborFinset v u).mpr hvu) with hzu | hum
        · rw [hzu]; exact h1
        · rw [Finset.mem_singleton.mp hum]; exact h2
    obtain ⟨he₀E, he₀D⟩ := Finset.mem_filter.mp (he₀_eq ▸ Finset.mem_singleton_self e₀)
    have hex_of : ∀ {a b : V}, s(a, b) = e₀ → T.Adj a b → T.degree a = 1 → T.degree b = 2 →
        ∃! v, T.degree v = 2 ∧ (∃ u, T.Adj v u ∧ T.degree u = 4) ∧
          (∃ w, T.Adj v w ∧ T.degree w = 1) := fun {a b} heq hab ha hb ↦ by
      rcases hdisj b hb with hall4 | h14
      · exfalso; have := hall4 a hab.symm; omega
      · refine ⟨b, ⟨hb, h14⟩, fun v ⟨hv, _, ⟨w, hvw, hw⟩⟩ ↦ ?_⟩
        rcases Sym2.eq_iff.mp ((hmem_12 hvw hw hv).trans heq.symm) with ⟨_, hvb⟩ | ⟨_, hvb⟩
        · exact hvb
        · rw [← hvb] at ha; omega
    have hex_uniq : ∃! v, T.degree v = 2 ∧ (∃ u, T.Adj v u ∧ T.degree u = 4) ∧
        (∃ w, T.Adj v w ∧ T.degree w = 1) := by
      induction e₀ using Sym2.ind with | _ a b =>
      have hab : T.Adj a b := T.mem_edgeFinset.mp he₀E
      rcases Sym2.eq_iff.mp (Sym2.map_mk (fun w ↦ T.degree w) a b ▸ he₀D) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hex_of rfl hab ha hb
      · exact hex_of Sym2.eq_swap hab.symm hb ha
    exact ⟨hT, hmod, hno3, hex_uniq, hdisj, hm44⟩
  · rintro ⟨hT, hmod, hno3, ⟨v₀, ⟨hv₀2, ⟨u₀, hvu₀, hu₀4⟩, ⟨w₀, hvw₀, hw₀1⟩⟩, hv₀_uniq⟩,
      hdisj, hm44⟩
    have hn5 := five_le_card_of_degree_eq_four hu₀4
    obtain ⟨hm13, hm23, hm33, hm34⟩ := (edgeDegreeCount_three_eq_zero_iff_no_deg_three hT).mp hno3
    have huw_ne : u₀ ≠ w₀ := fun h ↦ by rw [h] at hu₀4; omega
    have hnbr_v₀ : T.neighborFinset v₀ = {u₀, w₀} := by
      symm; refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · rcases Finset.mem_insert.mp hz with hzu | hz
        · rw [hzu]; exact (T.mem_neighborFinset v₀ u₀).mpr hvu₀
        · rw [Finset.mem_singleton.mp hz]; exact (T.mem_neighborFinset v₀ w₀).mpr hvw₀
      · rw [T.card_neighborFinset_eq_degree, hv₀2, Finset.card_pair huw_ne]
    have h12_eq : ∀ {a b : V}, T.Adj a b → T.degree a = 1 → T.degree b = 2 →
        a = w₀ ∧ b = v₀ := fun {a b} hab ha hb ↦ by
      rcases hdisj b hb with hall4 | h14
      · exfalso; have := hall4 a hab.symm; omega
      · obtain rfl := hv₀_uniq b ⟨hb, h14⟩
        rcases Finset.mem_insert.mp (hnbr_v₀ ▸ (T.mem_neighborFinset b a).mpr hab.symm) with
          hau | ham
        · rw [hau] at ha; omega
        · exact ⟨Finset.mem_singleton.mp ham, rfl⟩
    have hm22 : edgeDegreeCount T 2 2 = 0 :=
      (edgeDegreeCount_eq_zero_iff T 2 2).mpr fun a b hab ⟨ha, hb⟩ ↦ by
        rcases hdisj a ha with hall4 | h14
        · have := hall4 b hab; omega
        · obtain rfl := hv₀_uniq a ⟨ha, h14⟩
          rcases Finset.mem_insert.mp (hnbr_v₀ ▸ (T.mem_neighborFinset a b).mpr hab) with hbu | hbm
          · rw [hbu] at hb; omega
          · rw [Finset.mem_singleton.mp hbm] at hb; omega
    have hm12 : edgeDegreeCount T 1 2 = 1 := by
      rw [edgeDegreeCount_def T]
      have hset : T.edgeFinset.filter (fun e ↦ Sym2.map (fun v ↦ T.degree v) e = s(1, 2)) =
          {s(w₀, v₀)} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨heE, hed⟩ ↦ ?_, fun h ↦ h ▸ ⟨T.mem_edgeFinset.mpr hvw₀.symm,
          by rw [Sym2.map_mk, hw₀1, hv₀2]⟩⟩
        induction e using Sym2.ind with | _ a b =>
        have hab : T.Adj a b := T.mem_edgeFinset.mp heE
        rcases Sym2.eq_iff.mp (Sym2.map_mk (fun w ↦ T.degree w) a b ▸ hed) with
          ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨rfl, rfl⟩ := h12_eq hab ha hb; rfl
        · obtain ⟨rfl, rfl⟩ := h12_eq hab.symm hb ha; exact Sym2.eq_swap
      rw [hset, Finset.card_singleton]
    have := hT.six_mul_edgeDegreeCount_one_four_eq (by omega)
    have := hT.six_mul_edgeDegreeCount_two_four_eq (by omega)
    exact ⟨hT, hmod, by omega, by omega, hm12, hm13, hm22, hm23, hm33, hm34, hm44⟩

/-- Equivalence between `IsExtremalMolecularTree3` and the structural vertex-adjacency
characterization of $\mathcal{T}_3$: there is a unique vertex of degree `3`, it has two neighbors
of degree `1` and one neighbor of degree `4`, every vertex of degree `2` is adjacent only to
vertices of degree `4`, and no two vertices of degree `4` are adjacent. -/
theorem isExtremalMolecularTree3_iff_structural :
    IsExtremalMolecularTree3 T ↔
      IsMolecularTree T ∧ Fintype.card V % 4 = 3 ∧ (∃! v, T.degree v = 3) ∧
        (∀ v, T.degree v = 3 → #{u ∈ T.neighborFinset v | T.degree u = 1} = 2 ∧
          #{u ∈ T.neighborFinset v | T.degree u = 4} = 1) ∧
        (∀ v, T.degree v = 2 → ∀ u, T.Adj v u → T.degree u = 4) ∧
        (∀ u v, T.Adj u v → ¬(T.degree u = 4 ∧ T.degree v = 4)) := by
  rw [← edgeDegreeCount_eq_zero_iff T 4 4]
  constructor
  · intro h
    have hn7 := h.seven_le_card
    obtain ⟨hT, hmod, _, _, hm13, hm34, hm12, hm22, hm23, hm33, hm44⟩ := h
    have hn3 : degreeCount T 3 = 1 := by have := hT.edgeDegreeCount_sum_three; omega
    obtain ⟨v₀, hv₀_deg, hv₀_uniq⟩ := (degreeCount_eq_one_iff T 3).mp hn3
    have hv₀_iff : ∀ w, T.degree w = 3 ↔ w = v₀ :=
      fun w ↦ ⟨fun hw ↦ hv₀_uniq w hw, fun hw ↦ hw ▸ hv₀_deg⟩
    refine ⟨hT, hmod, ⟨v₀, hv₀_deg, hv₀_uniq⟩, fun v hv ↦ ?_,
      (deg_two_neighbors_four_iff hT (by omega) hm23).mpr ⟨hm12, hm22⟩, hm44⟩
    obtain rfl := hv₀_uniq v hv
    rw [← edgeDegreeCount_three_eq_card_neighbor_filter hv₀_iff (by omega : 1 ≠ 3),
      ← edgeDegreeCount_three_eq_card_neighbor_filter hv₀_iff (by omega : 4 ≠ 3),
      edgeDegreeCount_comm T 3 1]
    exact ⟨hm13, hm34⟩
  · rintro ⟨hT, hmod, hex3, hnbr3, hdeg2, hm44⟩
    have hn3 : degreeCount T 3 = 1 := (degreeCount_eq_one_iff T 3).mpr hex3
    obtain ⟨v₀, hv₀_deg, hv₀_uniq⟩ := hex3
    have hv₀_iff : ∀ w, T.degree w = 3 ↔ w = v₀ :=
      fun w ↦ ⟨fun hw ↦ hv₀_uniq w hw, fun hw ↦ hw ▸ hv₀_deg⟩
    obtain ⟨hc1, hc4⟩ := hnbr3 v₀ hv₀_deg
    have hm13 : edgeDegreeCount T 1 3 = 2 := by
      rwa [edgeDegreeCount_comm T 1 3,
        edgeDegreeCount_three_eq_card_neighbor_filter hv₀_iff (by omega : 1 ≠ 3)]
    have hm34 : edgeDegreeCount T 3 4 = 1 := by
      rwa [edgeDegreeCount_three_eq_card_neighbor_filter hv₀_iff (by omega : 4 ≠ 3)]
    have hm33 : edgeDegreeCount T 3 3 = 0 :=
      (edgeDegreeCount_eq_zero_iff T 3 3).mpr fun a b hab ⟨ha, hb⟩ ↦
        hab.ne ((hv₀_uniq a ha).trans (hv₀_uniq b hb).symm)
    have hm23 : edgeDegreeCount T 2 3 = 0 := by have := hT.edgeDegreeCount_sum_three; omega
    have hn5 := five_le_card_of_edgeDegreeCount_four_pos T (i := 3) (by omega)
    obtain ⟨hm12, hm22⟩ := (deg_two_neighbors_four_iff hT (by omega) hm23).mp hdeg2
    have := hT.six_mul_edgeDegreeCount_one_four_eq (by omega)
    have := hT.six_mul_edgeDegreeCount_two_four_eq (by omega)
    exact ⟨hT, hmod, by omega, by omega, hm13, hm34, hm12, hm22, hm23, hm33, hm44⟩

end StructuralCharacterizations
end ExtremalMolecularTreeClasses

/-! ### 4. Constructive Realizations of $\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2,
\mathcal{T}_3$ for All $n \ge 5$ -/

section ConstructiveRealizations

private def attachLeaves {V : Type*} (G : SimpleGraph V) (u : V) (m : ℕ) :
    SimpleGraph (V ⊕ Fin m) where
  Adj | .inl x, .inl y => G.Adj x y | .inl x, .inr _ => x = u
      | .inr _, .inl y => y = u | .inr _, .inr _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> first | exact G.symm.symm _ _ h | exact h⟩
  loopless := ⟨fun | .inl x => G.loopless.irrefl x | .inr _ => id⟩

private instance {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u : V) (m : ℕ) : DecidableRel (attachLeaves G u m).Adj :=
  fun a b ↦ by cases a <;> cases b <;> dsimp [attachLeaves] <;> infer_instance

@[simp] private lemma attachLeaves_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u : V) (m : ℕ)
    (x y : V) : (attachLeaves G u m).Adj (.inl x) (.inl y) ↔ G.Adj x y := Iff.rfl
@[simp] private lemma attachLeaves_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u : V) (m : ℕ)
    (x : V) (i : Fin m) : (attachLeaves G u m).Adj (.inl x) (.inr i) ↔ x = u := Iff.rfl
@[simp] private lemma attachLeaves_adj_inr_inl {V : Type*} (G : SimpleGraph V) (u : V) (m : ℕ)
    (i : Fin m) (y : V) : (attachLeaves G u m).Adj (.inr i) (.inl y) ↔ y = u := Iff.rfl
@[simp] private lemma attachLeaves_adj_inr_inr {V : Type*} (G : SimpleGraph V) (u : V) (m : ℕ)
    (i j : Fin m) : ¬(attachLeaves G u m).Adj (.inr i) (.inr j) := id

private def attachLeavesZeroIso {V : Type*} (G : SimpleGraph V) (u : V) :
    attachLeaves G u 0 ≃g G where
  toFun | .inl x => x | .inr i => i.elim0
  invFun x := .inl x
  left_inv | .inl _ => rfl | .inr i => i.elim0
  right_inv _ := rfl
  map_rel_iff' := fun {a b} ↦ by
    rcases a with x | i; swap; · exact i.elim0
    rcases b with y | j; swap; · exact j.elim0
    exact Iff.rfl

private def attachLeavesSuccIso {V : Type*} (G : SimpleGraph V) (u : V) (m : ℕ) :
    attachLeaves G u (m + 1) ≃g (attachLeaves G u m).adjoinLeaf (.inl u) where
  toFun | .inl x => some (.inl x) | .inr i => Fin.cases none (fun j ↦ some (.inr j)) i
  invFun | none => .inr 0 | some (.inl x) => .inl x | some (.inr j) => .inr j.succ
  left_inv | .inl _ => rfl | .inr i => Fin.cases rfl (fun _ ↦ rfl) i
  right_inv | none => rfl | some (.inl _) => rfl | some (.inr _) => by simp
  map_rel_iff' := fun {a b} ↦ by
    rcases a with x | i <;> rcases b with y | k
    · simp
    · refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp
    · refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
    · refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp

private lemma isTree_attachLeaves {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    ∀ m : ℕ, (attachLeaves T u m).IsTree
  | 0 => (attachLeavesZeroIso T u).isTree_iff.mpr hT
  | m + 1 => (attachLeavesSuccIso T u m).isTree_iff.mpr
      (isTree_attachLeaf (isTree_attachLeaves hT u m) (.inl u))

private lemma degree_attachLeaves_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (m : ℕ) (i : Fin m) :
    (attachLeaves G u m).degree (.inr i) = 1 := by
  have hnbr : (attachLeaves G u m).neighborFinset (.inr i) = {.inl u} := by
    ext z; rcases z with y | j <;> simp
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]

private lemma neighborFinset_attachLeaves_inl_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (m : ℕ) :
    (attachLeaves G u m).neighborFinset (.inl u) =
      (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext z; rcases z with y | j <;> simp [eq_comm]

private lemma degree_attachLeaves_inl_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (m : ℕ) :
    (attachLeaves G u m).degree (.inl u) = G.degree u + m := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_attachLeaves_inl_self,
    Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]),
    Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    card_neighborFinset_eq_degree]

private lemma degree_attachLeaves_inl_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u x : V} (hx : x ≠ u) (m : ℕ) :
    (attachLeaves G u m).degree (.inl x) = G.degree x := by
  have hnbr : (attachLeaves G u m).neighborFinset (.inl x) =
      (G.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext z; rcases z with y | j <;> simp [hx]
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_map, card_neighborFinset_eq_degree]

private lemma isMolecularTree_attachLeaves {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : IsMolecularTree T) {u : V} {m : ℕ}
    (hm : T.degree u + m ≤ 4) : IsMolecularTree (attachLeaves T u m) := by
  refine ⟨isTree_attachLeaves hT.isTree u m, fun | .inl x => ?_ | .inr i => ?_⟩
  · by_cases hxu : x = u
    · subst hxu; rw [degree_attachLeaves_inl_self]; exact hm
    · rw [degree_attachLeaves_inl_ne hxu]; exact hT.degree_le_four x
  · rw [degree_attachLeaves_inr]; omega

private structure LeafFourWitness (k : ℕ) where
  V : Type
  instFintype : Fintype V
  instDecidableEq : DecidableEq V
  T : SimpleGraph V
  instDecidableRel : DecidableRel T.Adj
  card_eq : Fintype.card V = 4 * k + 5
  extremal : IsExtremalMolecularTree1 T
  leaf : V
  parent : V
  adj_leaf_parent : T.Adj leaf parent
  degree_leaf : T.degree leaf = 1
  degree_parent : T.degree parent = 4

attribute [instance] LeafFourWitness.instFintype LeafFourWitness.instDecidableEq
  LeafFourWitness.instDecidableRel

private lemma LeafFourWitness.parent_ne_leaf {k : ℕ} (w : LeafFourWitness k) :
    w.parent ≠ w.leaf := w.adj_leaf_parent.ne'
private lemma LeafFourWitness.eq_parent_of_adj {k : ℕ} (w : LeafFourWitness k) {y : w.V}
    (hly : w.T.Adj w.leaf y) : y = w.parent := by
  obtain ⟨_, -, hq⟩ := degree_eq_one_iff_existsUnique_adj.mp w.degree_leaf
  exact (hq y hly).trans (hq w.parent w.adj_leaf_parent).symm
private lemma LeafFourWitness.attach_deg_inl {k : ℕ} (w : LeafFourWitness k) (m : ℕ) (x : w.V) :
    (attachLeaves w.T w.leaf m).degree (.inl x) = if x = w.leaf then 1 + m else w.T.degree x := by
  by_cases hxl : x = w.leaf
  · subst hxl; rw [ite_eq_left rfl, degree_attachLeaves_inl_self, w.degree_leaf]
  · rw [ite_eq_right hxl, degree_attachLeaves_inl_ne hxl]

private lemma LeafFourWitness.attach_not_adj_four_four {k : ℕ} (w : LeafFourWitness k) {m : ℕ}
    (hm : m ≤ 2) {a b : w.V ⊕ Fin m} (hab : (attachLeaves w.T w.leaf m).Adj a b) :
    ¬((attachLeaves w.T w.leaf m).degree a = 4 ∧ (attachLeaves w.T w.leaf m).degree b = 4) := by
  have h5 : 5 ≤ Fintype.card w.V := by rw [w.card_eq]; omega
  obtain ⟨_, _, _, _, hno44⟩ := (isExtremalMolecularTree1_iff_structural h5).mp w.extremal
  rintro ⟨ha, hb⟩; rcases a with x | i <;> rcases b with y | j
  · rw [w.attach_deg_inl] at ha hb
    split_ifs at ha hb with hxl hyl hyl <;> [omega; omega; omega; exact hno44 x y hab ⟨ha, hb⟩]
  · rw [degree_attachLeaves_inr] at hb; omega
  · rw [degree_attachLeaves_inr] at ha; omega
  · exact hab

private lemma LeafFourWitness.attach_deg_two_adj {k : ℕ} (w : LeafFourWitness k) {m : ℕ}
    {x : w.V} (hxl : x ≠ w.leaf) (hx2 : w.T.degree x = 2) {q : w.V ⊕ Fin m}
    (hxq : (attachLeaves w.T w.leaf m).Adj (.inl x) q) :
    (attachLeaves w.T w.leaf m).degree q = 4 := by
  have h5 : 5 ≤ Fintype.card w.V := by rw [w.card_eq]; omega
  obtain ⟨_, _, _, hdeg2, _⟩ := (isExtremalMolecularTree1_iff_structural h5).mp w.extremal
  rcases q with y | j
  · have hy4 : w.T.degree y = 4 := hdeg2 x hx2 y hxq
    have hyl : y ≠ w.leaf := fun h ↦ by rw [h, w.degree_leaf] at hy4; omega
    rwa [degree_attachLeaves_inl_ne hyl]
  · exact (hxl hxq).elim

private def leafFourWitnessZero : LeafFourWitness 0 :=
  { V := Fin 5, instFintype := inferInstance, instDecidableEq := inferInstance
    T := starGraph 0, instDecidableRel := inferInstance, card_eq := Fintype.card_fin 5
    leaf := 1, parent := 0
    adj_leaf_parent := starGraph_adj.mpr ⟨by decide, Or.inr rfl⟩
    degree_leaf := degree_starGraph_of_ne_center (by decide)
    degree_parent := by rw [degree_starGraph_center, Fintype.card_fin]
    extremal := by
      rw [isExtremalMolecularTree1_iff_structural (by simp)]
      refine ⟨isMolecularTree_starGraph_of_card_le_five 0 (by simp), by decide,
        fun v ↦ ?_, fun v hv ↦ ?_, fun u v huv ⟨hu, hv⟩ ↦ ?_⟩
      · by_cases hv : v = 0 <;> [subst hv; skip]
        · rw [degree_starGraph_center, Fintype.card_fin]; omega
        · rw [degree_starGraph_of_ne_center hv]; omega
      · exfalso; by_cases h0 : v = 0 <;> [subst h0; skip]
        · rw [degree_starGraph_center, Fintype.card_fin] at hv; omega
        · rw [degree_starGraph_of_ne_center h0] at hv; omega
      · rcases (starGraph_adj.mp huv).2 with rfl | rfl
        · rw [degree_starGraph_of_ne_center (starGraph_adj.mp huv).1.symm] at hv; omega
        · rw [degree_starGraph_of_ne_center (starGraph_adj.mp huv).1] at hu; omega }

private lemma leafFourWitness_attach_one {k : ℕ} (w : LeafFourWitness k) :
    IsExtremalMolecularTree2 (attachLeaves w.T w.leaf 1) := by
  have h5 : 5 ≤ Fintype.card w.V := by rw [w.card_eq]; omega
  obtain ⟨hT, _, hno3, _, _⟩ := (isExtremalMolecularTree1_iff_structural h5).mp w.extremal
  have hd_l : (attachLeaves w.T w.leaf 1).degree (.inl w.leaf) = 2 := by
    rw [w.attach_deg_inl, ite_eq_left rfl]
  have hd_p : (attachLeaves w.T w.leaf 1).degree (.inl w.parent) = 4 := by
    rw [degree_attachLeaves_inl_ne w.parent_ne_leaf, w.degree_parent]
  have hl_14 : (∃ u, (attachLeaves w.T w.leaf 1).Adj (.inl w.leaf) u ∧
        (attachLeaves w.T w.leaf 1).degree u = 4) ∧
      (∃ q, (attachLeaves w.T w.leaf 1).Adj (.inl w.leaf) q ∧
        (attachLeaves w.T w.leaf 1).degree q = 1) :=
    ⟨⟨.inl w.parent, w.adj_leaf_parent, hd_p⟩,
     ⟨.inr 0, rfl, degree_attachLeaves_inr w.T w.leaf 1 0⟩⟩
  rw [isExtremalMolecularTree2_iff_structural]
  refine ⟨isMolecularTree_attachLeaves hT (by rw [w.degree_leaf]; omega),
    by rw [Fintype.card_sum, w.card_eq, Fintype.card_fin]; omega, fun z ↦ ?_,
    ⟨.inl w.leaf, ⟨hd_l, hl_14⟩, fun z ⟨hz2, _, q, hzq, hq1⟩ ↦ ?_⟩,
    fun z hz2 ↦ ?_, fun a b hab ↦ w.attach_not_adj_four_four (by omega) hab⟩
  · rcases z with x | i
    · rw [w.attach_deg_inl]; split_ifs with hxl <;> [omega; exact hno3 x]
    · rw [degree_attachLeaves_inr]; omega
  · rcases z with x | i
    · by_cases hxl : x = w.leaf
      · exact congrArg Sum.inl hxl
      · rw [degree_attachLeaves_inl_ne hxl] at hz2
        have := w.attach_deg_two_adj hxl hz2 hzq; omega
    · rw [degree_attachLeaves_inr] at hz2; omega
  · rcases z with x | i
    · by_cases hxl : x = w.leaf
      · subst hxl; exact Or.inr hl_14
      · rw [degree_attachLeaves_inl_ne hxl] at hz2
        exact Or.inl fun q hxq ↦ w.attach_deg_two_adj hxl hz2 hxq
    · rw [degree_attachLeaves_inr] at hz2; omega

private lemma leafFourWitness_attach_two {k : ℕ} (w : LeafFourWitness k) :
    IsExtremalMolecularTree3 (attachLeaves w.T w.leaf 2) := by
  have h5 : 5 ≤ Fintype.card w.V := by rw [w.card_eq]; omega
  obtain ⟨hT, _, hno3, _, _⟩ := (isExtremalMolecularTree1_iff_structural h5).mp w.extremal
  have hd_l : (attachLeaves w.T w.leaf 2).degree (.inl w.leaf) = 3 := by
    rw [w.attach_deg_inl, ite_eq_left rfl]
  have hd_p : (attachLeaves w.T w.leaf 2).degree (.inl w.parent) = 4 := by
    rw [degree_attachLeaves_inl_ne w.parent_ne_leaf, w.degree_parent]
  have hdeg3_iff : ∀ z, (attachLeaves w.T w.leaf 2).degree z = 3 ↔ z = .inl w.leaf := fun
    | .inl x => by
      by_cases hxl : x = w.leaf
      · subst hxl; simp [hd_l]
      · rw [degree_attachLeaves_inl_ne hxl]
        exact ⟨fun hx3 ↦ (hno3 x hx3).elim, fun h ↦ (hxl (Sum.inl.inj h)).elim⟩
    | .inr i => by rw [degree_attachLeaves_inr]; simp
  have hnbr_l : (attachLeaves w.T w.leaf 2).neighborFinset (.inl w.leaf) =
      {.inl w.parent, .inr 0, .inr 1} := by
    have hwl : w.T.neighborFinset w.leaf = {w.parent} := by
      ext y; simp only [mem_neighborFinset, Finset.mem_singleton]
      exact ⟨w.eq_parent_of_adj, fun h ↦ h ▸ w.adj_leaf_parent⟩
    rw [neighborFinset_attachLeaves_inl_self, hwl]
    ext z; rcases z with y | i <;> [simp; (fin_cases i <;> simp)]
  rw [isExtremalMolecularTree3_iff_structural]
  refine ⟨isMolecularTree_attachLeaves hT (by rw [w.degree_leaf]; omega),
    by rw [Fintype.card_sum, w.card_eq, Fintype.card_fin]; omega,
    ⟨.inl w.leaf, hd_l, fun z hz ↦ (hdeg3_iff z).mp hz⟩, fun z hz ↦ ?_,
    fun z hz2 q hzq ↦ ?_, fun a b hab ↦ w.attach_not_adj_four_four le_rfl hab⟩
  · obtain rfl := (hdeg3_iff z).mp hz; rw [hnbr_l]
    refine ⟨?_, ?_⟩ <;>
    · rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
        hd_p, degree_attachLeaves_inr, degree_attachLeaves_inr]; simp
  · rcases z with x | i
    · rw [w.attach_deg_inl] at hz2
      have hxl : x ≠ w.leaf := fun h ↦ by simp [h] at hz2
      rw [ite_eq_right hxl] at hz2; exact w.attach_deg_two_adj hxl hz2 hzq
    · rw [degree_attachLeaves_inr] at hz2; omega

private lemma leafFourWitness_attach_three {k : ℕ} (w : LeafFourWitness k) :
    IsExtremalMolecularTree0 (attachLeaves w.T w.leaf 3) := by
  have h5 : 5 ≤ Fintype.card w.V := by rw [w.card_eq]; omega
  obtain ⟨hT, _, hno3, _, hno44⟩ := (isExtremalMolecularTree1_iff_structural h5).mp w.extremal
  have hd_l : (attachLeaves w.T w.leaf 3).degree (.inl w.leaf) = 4 := by
    rw [w.attach_deg_inl, ite_eq_left rfl]
  have hd_p : (attachLeaves w.T w.leaf 3).degree (.inl w.parent) = 4 := by
    rw [degree_attachLeaves_inl_ne w.parent_ne_leaf, w.degree_parent]
  rw [isExtremalMolecularTree0_iff_structural]
  refine ⟨isMolecularTree_attachLeaves hT (by rw [w.degree_leaf]),
    by rw [Fintype.card_sum, w.card_eq, Fintype.card_fin]; omega,
    fun z ↦ ?_, fun z hz2 q hzq ↦ ?_, ?_⟩
  · rcases z with x | i
    · rw [w.attach_deg_inl]; split_ifs with hxl <;> [omega; exact hno3 x]
    · rw [degree_attachLeaves_inr]; omega
  · rcases z with x | i
    · rw [w.attach_deg_inl] at hz2
      have hxl : x ≠ w.leaf := fun h ↦ by simp [h] at hz2
      rw [ite_eq_right hxl] at hz2; exact w.attach_deg_two_adj hxl hz2 hzq
    · rw [degree_attachLeaves_inr] at hz2; omega
  · refine ⟨s(.inl w.leaf, .inl w.parent),
      ⟨(attachLeaves w.T w.leaf 3).mem_edgeFinset.mpr w.adj_leaf_parent, fun z hz ↦ ?_⟩,
      fun e ⟨heE, hed⟩ ↦ ?_⟩
    · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    · induction e using Sym2.ind with | _ a b =>
      have hab := (attachLeaves w.T w.leaf 3).mem_edgeFinset.mp heE
      have ha4 := hed a (Sym2.mem_mk_left a b); have hb4 := hed b (Sym2.mem_mk_right a b)
      rcases a with x | i <;> rcases b with y | j
      · by_cases hxl : x = w.leaf
        · subst hxl; rw [w.eq_parent_of_adj hab]
        · by_cases hyl : y = w.leaf
          · subst hyl; rw [w.eq_parent_of_adj hab.symm]; exact Sym2.eq_swap
          · rw [degree_attachLeaves_inl_ne hxl] at ha4; rw [degree_attachLeaves_inl_ne hyl] at hb4
            exact (hno44 x y hab ⟨ha4, hb4⟩).elim
      · rw [degree_attachLeaves_inr] at hb4; omega
      · rw [degree_attachLeaves_inr] at ha4; omega
      · exact hab.elim

private def leafFourWitnessSucc {k : ℕ} (w : LeafFourWitness k) : LeafFourWitness (k + 1) := by
  have h5 : 5 ≤ Fintype.card w.V := by rw [w.card_eq]; omega
  obtain ⟨hT, _, hno3, hdeg2, hno44⟩ := (isExtremalMolecularTree1_iff_structural h5).mp w.extremal
  have hmol₁ :=
    isMolecularTree_attachLeaves hT (u := w.leaf) (m := 1) (by rw [w.degree_leaf]; omega)
  have hd1_r0 : (attachLeaves w.T w.leaf 1).degree (.inr 0) = 1 :=
    degree_attachLeaves_inr w.T w.leaf 1 0
  have hmol₂ := isMolecularTree_attachLeaves hmol₁ (u := .inr 0) (m := 3) (by rw [hd1_r0])
  have hcard : Fintype.card ((w.V ⊕ Fin 1) ⊕ Fin 3) = 4 * (k + 1) + 5 := by
    simp only [Fintype.card_sum, w.card_eq, Fintype.card_fin]; omega
  have hd_a : (attachLeaves (attachLeaves w.T w.leaf 1) (.inr 0) 3).degree (.inl (.inr 0)) = 4 := by
    rw [degree_attachLeaves_inl_self, hd1_r0]
  have hd_v : ∀ x : w.V,
      (attachLeaves (attachLeaves w.T w.leaf 1) (.inr 0) 3).degree (.inl (.inl x)) =
        if x = w.leaf then 2 else w.T.degree x := fun x ↦ by
    rw [degree_attachLeaves_inl_ne (by simp), w.attach_deg_inl]
  have hextr : IsExtremalMolecularTree1 (attachLeaves (attachLeaves w.T w.leaf 1) (.inr 0) 3) := by
    rw [isExtremalMolecularTree1_iff_structural (by rw [hcard]; omega)]
    refine ⟨hmol₂, by rw [hcard]; omega, fun z ↦ ?_, fun z hz2 q hzq ↦ ?_,
      fun a b hab ⟨ha, hb⟩ ↦ ?_⟩
    · rcases z with (x | i) | j
      · rw [hd_v x]; split_ifs with hxl <;> [omega; exact hno3 x]
      · rw [Fin.eq_zero i, hd_a]; omega
      · rw [degree_attachLeaves_inr]; omega
    · rcases z with (x | i) | j
      · rw [hd_v x] at hz2; rcases q with (y | i') | j'
        · by_cases hxl : x = w.leaf
          · subst hxl
            rw [w.eq_parent_of_adj hzq, hd_v, ite_eq_right w.parent_ne_leaf, w.degree_parent]
          · rw [ite_eq_right hxl] at hz2
            have hy4 : w.T.degree y = 4 := hdeg2 x hz2 y hzq
            have hyl : y ≠ w.leaf := fun h ↦ by rw [h, w.degree_leaf] at hy4; omega
            rwa [hd_v, ite_eq_right hyl]
        · rw [Fin.eq_zero i']; exact hd_a
        · simp at hzq
      · rw [Fin.eq_zero i, hd_a] at hz2; omega
      · rw [degree_attachLeaves_inr] at hz2; omega
    · rcases a with (x | i) | j <;> rcases b with (y | i') | j'
      · rw [hd_v x] at ha; rw [hd_v y] at hb
        split_ifs at ha hb with hxl hyl hyl <;> [omega; omega; omega; exact hno44 x y hab ⟨ha, hb⟩]
      · have hxl : x = w.leaf := hab; rw [hxl, hd_v, ite_eq_left rfl] at ha; omega
      · simp at hab
      · have hyl : y = w.leaf := hab; rw [hyl, hd_v, ite_eq_left rfl] at hb; omega
      · exact hab
      · rw [degree_attachLeaves_inr] at hb; omega
      · simp at hab
      · rw [degree_attachLeaves_inr] at ha; omega
      · exact hab
  exact ⟨(w.V ⊕ Fin 1) ⊕ Fin 3, inferInstance, inferInstance,
    attachLeaves (attachLeaves w.T w.leaf 1) (.inr 0) 3, inferInstance, hcard, hextr,
    .inr 0, .inl (.inr 0), rfl, degree_attachLeaves_inr _ _ 3 0, hd_a⟩

private def leafFourWitness (k : ℕ) : LeafFourWitness k :=
  Nat.rec leafFourWitnessZero (fun _ ih ↦ leafFourWitnessSucc ih) k

private def comapEquiv {V W : Type*} (G : SimpleGraph W) (e : V ≃ W) : SimpleGraph V where
  Adj x y := G.Adj (e x) (e y)
  symm := ⟨fun _ _ h ↦ G.symm.symm _ _ h⟩
  loopless := ⟨fun x ↦ G.loopless.irrefl (e x)⟩

private instance {V W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] (e : V ≃ W) :
    DecidableRel (comapEquiv G e).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj (e x) (e y)))

private def comapEquivIso {V W : Type*} (G : SimpleGraph W) (e : V ≃ W) :
    comapEquiv G e ≃g G := ⟨e, Iff.rfl⟩

/-- Constructive realization of $\mathcal{T}_0$: for every $n \ge 5$ with $n \equiv 0 \pmod 4$,
there exists a molecular tree on `Fin n` belonging to `IsExtremalMolecularTree0`. -/
theorem exists_isExtremalMolecularTree0 {n : ℕ} (hn : 5 ≤ n) (hmod : n % 4 = 0) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsExtremalMolecularTree0 T := by
  let w := leafFourWitness ((n - 8) / 4)
  have hcard : Fintype.card (w.V ⊕ Fin 3) = n := by
    rw [Fintype.card_sum, w.card_eq, Fintype.card_fin]; omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨comapEquiv (attachLeaves w.T w.leaf 3) e, inferInstance,
    (isExtremalMolecularTree0_iff_of_iso (comapEquivIso (attachLeaves w.T w.leaf 3) e)).mpr
      (leafFourWitness_attach_three w)⟩

/-- Constructive realization of $\mathcal{T}_1$: for every $n \ge 5$ with $n \equiv 1 \pmod 4$,
there exists a molecular tree on `Fin n` belonging to `IsExtremalMolecularTree1`. -/
theorem exists_isExtremalMolecularTree1 {n : ℕ} (hn : 5 ≤ n) (hmod : n % 4 = 1) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsExtremalMolecularTree1 T := by
  let w := leafFourWitness ((n - 5) / 4)
  have hcard : Fintype.card w.V = n := by rw [w.card_eq]; omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨comapEquiv w.T e, inferInstance,
    (isExtremalMolecularTree1_iff_of_iso (comapEquivIso w.T e)).mpr w.extremal⟩

/-- Constructive realization of $\mathcal{T}_2$: for every $n \ge 5$ with $n \equiv 2 \pmod 4$,
there exists a molecular tree on `Fin n` belonging to `IsExtremalMolecularTree2`. -/
theorem exists_isExtremalMolecularTree2 {n : ℕ} (hn : 5 ≤ n) (hmod : n % 4 = 2) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsExtremalMolecularTree2 T := by
  let w := leafFourWitness ((n - 6) / 4)
  have hcard : Fintype.card (w.V ⊕ Fin 1) = n := by
    rw [Fintype.card_sum, w.card_eq, Fintype.card_fin]; omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨comapEquiv (attachLeaves w.T w.leaf 1) e, inferInstance,
    (isExtremalMolecularTree2_iff_of_iso (comapEquivIso (attachLeaves w.T w.leaf 1) e)).mpr
      (leafFourWitness_attach_one w)⟩

/-- Constructive realization of $\mathcal{T}_3$: for every $n \ge 5$ with $n \equiv 3 \pmod 4$,
there exists a molecular tree on `Fin n` belonging to `IsExtremalMolecularTree3`. -/
theorem exists_isExtremalMolecularTree3 {n : ℕ} (hn : 5 ≤ n) (hmod : n % 4 = 3) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsExtremalMolecularTree3 T := by
  let w := leafFourWitness ((n - 7) / 4)
  have hcard : Fintype.card (w.V ⊕ Fin 2) = n := by
    rw [Fintype.card_sum, w.card_eq, Fintype.card_fin]; omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨comapEquiv (attachLeaves w.T w.leaf 2) e, inferInstance,
    (isExtremalMolecularTree3_iff_of_iso (comapEquivIso (attachLeaves w.T w.leaf 2) e)).mpr
      (leafFourWitness_attach_two w)⟩

/-- For every $n \ge 5$, there exists an extremal molecular tree on `Fin n`. -/
theorem exists_isExtremalMolecularTree {n : ℕ} (hn : 5 ≤ n) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsExtremalMolecularTree T := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨T, inst, h⟩ := exists_isExtremalMolecularTree0 hn h0; exact ⟨T, inst, Or.inl h⟩
  · obtain ⟨T, inst, h⟩ := exists_isExtremalMolecularTree1 hn h1; exact ⟨T, inst, Or.inr (Or.inl h)⟩
  · obtain ⟨T, inst, h⟩ := exists_isExtremalMolecularTree2 hn h2
    exact ⟨T, inst, Or.inr (Or.inr (Or.inl h))⟩
  · obtain ⟨T, inst, h⟩ := exists_isExtremalMolecularTree3 hn h3
    exact ⟨T, inst, Or.inr (Or.inr (Or.inr h))⟩

end ConstructiveRealizations

end Papers.arxiv_2208_09154
