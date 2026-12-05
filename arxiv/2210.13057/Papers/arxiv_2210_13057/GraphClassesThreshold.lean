module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import Papers.arxiv_2210_13057.GraphClassesSplit

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combinatorial Foundations: Threshold and Trivially Perfect Graphs

This module establishes the Section 3.2 threshold-graph characterizations on `PaperLib`'s
`SimpleGraph.IsThresholdGraph` (Chvátal–Hammer forbidden `{P_4, C_4, 2K_2}` and
isolated/universal elimination equivalence, split + NNO equivalence, repaired Algorithm 4
`thresholdPeelCheck`, compiling counterexample `algo_p4threshold_literal_counterexample` on
`K_2 ⊕g K_1`, and peeled-core `P_4` extraction) and Section 3.3 trivially perfect graph
characterizations (`IsTriviallyPerfect`, `ucoCheck_iff_isUCO`, `nonUCO_pathFour_or_cycleFour`,
and `isTriviallyPerfect_iff_isUCO_of_nonIncreasingDeg`).
-/

public section

open SimpleGraph Finset

namespace Papers.arxiv_2210_13057

/-! ### Section 3.2: Threshold graphs, universal/isolated peeling, and `P_4` extraction -/

section ThresholdTheory

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- `twoK2Graph` is not a threshold graph. -/
theorem not_isThresholdGraph_twoK2Graph : ¬ twoK2Graph.IsThresholdGraph := by
  intro hT
  rw [SimpleGraph.isThresholdGraph_iff] at hT
  obtain ⟨w, t, heq⟩ := hT
  have h01 : t < w (.inl 0) + w (.inl 1) := by
    have : (weightedThresholdGraph w t).Adj (.inl 0) (.inl 1) :=
      heq ▸ (by decide : twoK2Graph.Adj (.inl 0) (.inl 1))
    exact (SimpleGraph.weightedThresholdGraph_adj.mp this).2
  have h23 : t < w (.inr 0) + w (.inr 1) := by
    have : (weightedThresholdGraph w t).Adj (.inr 0) (.inr 1) :=
      heq ▸ (by decide : twoK2Graph.Adj (.inr 0) (.inr 1))
    exact (SimpleGraph.weightedThresholdGraph_adj.mp this).2
  have hn02 : w (.inl 0) + w (.inr 0) ≤ t := by
    have : ¬ (weightedThresholdGraph w t).Adj (.inl 0) (.inr 0) :=
      heq ▸ (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 0))
    rw [SimpleGraph.weightedThresholdGraph_adj] at this
    push Not at this
    exact this (by decide)
  have hn13 : w (.inl 1) + w (.inr 1) ≤ t := by
    have : ¬ (weightedThresholdGraph w t).Adj (.inl 1) (.inr 1) :=
      heq ▸ (by decide : ¬ twoK2Graph.Adj (.inl 1) (.inr 1))
    rw [SimpleGraph.weightedThresholdGraph_adj] at this
    push Not at this
    exact this (by decide)
  linarith

/-- Helper: adding an isolated or universal vertex to a finite threshold graph yields a threshold
graph (constructing explicit real weights with threshold `0`). -/
private theorem isThresholdGraph_of_induce_erase [Finite V] {v₀ : V}
    (hsub : (G.induce ({v₀}ᶜ : Set V)).IsThresholdGraph)
    (hiso_or_univ : IsIsolated G v₀ ∨ IsUniversal G v₀) : G.IsThresholdGraph := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.isThresholdGraph_iff] at hsub ⊢
  obtain ⟨w', t', heq'⟩ := hsub
  -- Shift weights so threshold is `0`: `u x = w' x - t' / 2`, then `u x + u y > 0 ↔ w' x + w' y >
  -- t'`.
  let u : ({v₀}ᶜ : Set V) → ℝ := fun x => w' x - t' / 2
  let M : ℝ := 1 + Finset.univ.sum fun x : ({v₀}ᶜ : Set V) => |u x|
  have hM_gt : ∀ x : ({v₀}ᶜ : Set V), |u x| < M := fun x => by
    have hle : |u x| ≤ Finset.univ.sum fun y : ({v₀}ᶜ : Set V) => |u y| :=
      Finset.single_le_sum (f := fun y : ({v₀}ᶜ : Set V) => |u y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    linarith
  let w : V → ℝ := fun x =>
    if hx : x = v₀ then (if IsIsolated G v₀ then -2 * M else 2 * M)
    else u ⟨x, hx⟩
  refine ⟨w, 0, ?_⟩
  ext a b
  rw [SimpleGraph.weightedThresholdGraph_adj]
  by_cases ha : a = v₀
  · subst ha
    by_cases hb : b = a
    · subst hb; simp
    · simp only [w, ↓reduceDIte, hb]
      have hub := hM_gt ⟨b, hb⟩
      have hub1 : -M < u ⟨b, hb⟩ ∧ u ⟨b, hb⟩ < M := abs_lt.mp hub
      rcases hiso_or_univ with hiso | huniv
      · simp only [hiso, ↓reduceIte]
        have hna : ¬ G.Adj a b := hiso b
        constructor
        · intro h; exact absurd h hna
        · rintro ⟨_, hlt⟩; linarith
      · by_cases hiso : IsIsolated G a
        · exfalso; exact hiso b (huniv b hb)
        · simp only [hiso, ↓reduceIte]
          exact ⟨fun _ => ⟨Ne.symm hb, by linarith⟩, fun _ => huniv b hb⟩
  · by_cases hb : b = v₀
    · subst hb
      simp only [w, ha, ↓reduceDIte]
      have hua := hM_gt ⟨a, ha⟩
      have hua1 : -M < u ⟨a, ha⟩ ∧ u ⟨a, ha⟩ < M := abs_lt.mp hua
      rcases hiso_or_univ with hiso | huniv
      · simp only [hiso, ↓reduceIte]
        have hna : ¬ G.Adj a b := fun h => hiso a h.symm
        constructor
        · intro h; exact absurd h hna
        · rintro ⟨_, hlt⟩; linarith
      · by_cases hiso : IsIsolated G b
        · exfalso; exact hiso a (huniv a ha)
        · simp only [hiso, ↓reduceIte]
          exact ⟨fun _ => ⟨ha, by linarith⟩, fun _ => (huniv a ha).symm⟩
    · simp only [w, ha, hb, ↓reduceDIte]
      have hadj_iff : G.Adj a b ↔
          (weightedThresholdGraph w' t').Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
        have h1 : (G.induce ({v₀}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔ G.Adj a b := Iff.rfl
        rw [← h1, heq']
      rw [hadj_iff, SimpleGraph.weightedThresholdGraph_adj]
      refine ⟨fun ⟨hne, hlt⟩ => ⟨fun h => hne (Subtype.ext h), by dsimp only [u]; linarith⟩,
        fun ⟨hne, hlt⟩ =>
          ⟨fun h => hne (congrArg Subtype.val h), by dsimp only [u] at hlt; linarith⟩⟩

/-- **Chvátal–Hammer characterization on `SimpleGraph.IsThresholdGraph`**:
a finite graph `G` is a threshold graph iff it excludes `{P_4, C_4, 2K_2}`, iff every nonempty
induced subgraph has an isolated or universal vertex. -/
theorem isThresholdGraph_iff_forbidden_and_elim [Finite V] :
    (G.IsThresholdGraph ↔
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G)) ∧
    (G.IsThresholdGraph ↔
      ∀ S : Set V, S.Nonempty →
        (∃ v : S, IsIsolated (G.induce S) v) ∨ (∃ v : S, IsUniversal (G.induce S) v)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h12 : G.IsThresholdGraph →
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G) := by
    intro hT
    refine ⟨⟨fun f => SimpleGraph.not_isThresholdGraph_pathGraph_four (f.isThresholdGraph hT)⟩,
      ⟨fun f => SimpleGraph.not_isThresholdGraph_cycleGraph_four (f.isThresholdGraph hT)⟩,
      ⟨fun f => not_isThresholdGraph_twoK2Graph (f.isThresholdGraph hT)⟩⟩
  have h23 : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsEmpty (pathGraph 4 ↪g H) → IsEmpty (cycleGraph 4 ↪g H) → IsEmpty (twoK2Graph ↪g H) →
      Nonempty W → (∃ v : W, IsIsolated H v) ∨ (∃ v : W, IsUniversal H v) := by
    intro W _ H _ hP4 hC4 h2K2 hne
    have hC5 : IsEmpty (cycleGraph 5 ↪g H) := ⟨fun f => hP4.false (pathFourOfCycleFive f)⟩
    have hsplit : H.IsSplit := SimpleGraph.isSplit_of_isEmpty_twoK2_c4_c5 h2K2 hC4 hC5
    obtain ⟨K, I, hKI⟩ := hsplit
    let Ifin : Finset W := Finset.univ.filter (· ∈ I)
    by_cases hIemp : Ifin = ∅
    · right
      obtain ⟨v⟩ := hne
      have hvK : v ∈ K := (hKI.mem_or_mem v).resolve_right fun h =>
        Finset.notMem_empty v (hIemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      refine ⟨v, fun u huv => hKI.isClique hvK
        ((hKI.mem_or_mem u).resolve_right fun h =>
          Finset.notMem_empty u (hIemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)) huv.symm⟩
    · have hIne : Ifin.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIemp
      obtain ⟨v, hvIfin, hvmin⟩ := Finset.exists_min_image Ifin (fun x => H.degree x) hIne
      have hvI : v ∈ I := (Finset.mem_filter.mp hvIfin).2
      by_cases hNv : (H.neighborFinset v).Nonempty
      · obtain ⟨u, hu⟩ := hNv
        rw [SimpleGraph.mem_neighborFinset] at hu
        have huK : u ∈ K := (hKI.mem_or_mem u).resolve_right fun huI =>
          hKI.isIndepSet hvI huI hu.ne hu
        right
        refine ⟨u, fun w hwu => ?_⟩
        rcases hKI.mem_or_mem w with hwK | hwI
        · exact hKI.isClique huK hwK hwu.symm
        · -- Since `deg(v) ≤ deg(w)`, if `¬ H.Adj u w`, there exists `x ∈ N(w) \ N(v)` in `K`,
          -- giving `v - u - x - w = P_4`!
          by_contra hnuw
          have hnot_sub : ¬ (H.neighborFinset w ⊆ H.neighborFinset v) := by
            intro hsub
            have hssub : H.neighborFinset w ⊂ H.neighborFinset v :=
              (Finset.ssubset_iff_of_subset hsub).mpr
                ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr hu,
                  by simpa [SimpleGraph.mem_neighborFinset] using fun h => hnuw h.symm⟩
            have hlt := Finset.card_lt_card hssub
            rw [SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree] at hlt
            have := hvmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwI⟩)
            omega
          obtain ⟨x, hxw, hnxv⟩ := Finset.not_subset.mp hnot_sub
          rw [SimpleGraph.mem_neighborFinset] at hxw hnxv
          have hxK : x ∈ K := (hKI.mem_or_mem x).resolve_right fun hxI =>
            hKI.isIndepSet hwI hxI hxw.ne hxw
          have hux_ne : u ≠ x := fun h => hnxv (h ▸ hu)
          have hux : H.Adj u x := hKI.isClique huK hxK hux_ne
          have hnvw : ¬ H.Adj v w := fun h => hKI.isIndepSet hvI hwI h.ne h
          exact hP4.false (pathFourEmbedding hu hux hxw.symm hnxv hnvw hnuw)
      · left
        refine ⟨v, fun w hvw => hNv ⟨w, (SimpleGraph.mem_neighborFinset H v w).mpr hvw⟩⟩
  have h31 : ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n →
      (∀ S : Set W, S.Nonempty →
        (∃ v : S, IsIsolated (H.induce S) v) ∨ (∃ v : S, IsUniversal (H.induce S) v)) →
      H.IsThresholdGraph := by
    intro n
    induction n with
    | zero =>
        intro W _ H hcard _
        have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
        refine SimpleGraph.isThresholdGraph_iff.mpr ⟨fun v => (IsEmpty.false v).elim, 0, ?_⟩
        ext a; exact (IsEmpty.false a).elim
    | succ k ih =>
        intro W _ H hcard helim
        have hne : (Set.univ : Set W).Nonempty := by
          have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
          exact Set.univ_nonempty
        obtain ⟨⟨v₀, _⟩, hv₀⟩ | ⟨⟨v₀, _⟩, hv₀⟩ := helim Set.univ hne
        · have hiso : IsIsolated H v₀ := fun u => hv₀ ⟨u, Set.mem_univ u⟩
          have hcard' : Fintype.card ({v₀}ᶜ : Set W) = k := by
            have h1 := Fintype.card_subtype_compl (fun v : W => v = v₀)
            have h2 : Fintype.card {v : W // v = v₀} = 1 := Fintype.card_unique
            have h3 : Fintype.card ({v₀}ᶜ : Set W) = Fintype.card {v : W // ¬ v = v₀} := rfl
            omega
          have hsub : (H.induce ({v₀}ᶜ : Set W)).IsThresholdGraph :=
            ih (H.induce ({v₀}ᶜ : Set W)) hcard' fun S hSne => by
              let S' : Set W := Subtype.val '' S
              have hS'ne : S'.Nonempty := hSne.image _
              rcases helim S' hS'ne with ⟨⟨w, hw⟩, hi⟩ | ⟨⟨w, hw⟩, hu⟩
              · obtain ⟨x, hxS, rfl⟩ := hw
                exact Or.inl ⟨⟨x, hxS⟩, fun y hy => hi ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ hy⟩
              · obtain ⟨x, hxS, rfl⟩ := hw
                exact Or.inr ⟨⟨x, hxS⟩, fun y hy => hu ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
                  (fun heq => hy
                    (Subtype.ext (Subtype.ext (congrArg (Subtype.val : S' → W) heq))))⟩
          exact isThresholdGraph_of_induce_erase hsub (Or.inl hiso)
        · have huniv : IsUniversal H v₀ := fun u hu =>
            hv₀ ⟨u, Set.mem_univ u⟩ (fun heq => hu (congrArg Subtype.val heq))
          have hcard' : Fintype.card ({v₀}ᶜ : Set W) = k := by
            have h1 := Fintype.card_subtype_compl (fun v : W => v = v₀)
            have h2 : Fintype.card {v : W // v = v₀} = 1 := Fintype.card_unique
            have h3 : Fintype.card ({v₀}ᶜ : Set W) = Fintype.card {v : W // ¬ v = v₀} := rfl
            omega
          have hsub : (H.induce ({v₀}ᶜ : Set W)).IsThresholdGraph :=
            ih (H.induce ({v₀}ᶜ : Set W)) hcard' fun S hSne => by
              let S' : Set W := Subtype.val '' S
              have hS'ne : S'.Nonempty := hSne.image _
              rcases helim S' hS'ne with ⟨⟨w, hw⟩, hi⟩ | ⟨⟨w, hw⟩, hu⟩
              · obtain ⟨x, hxS, rfl⟩ := hw
                exact Or.inl ⟨⟨x, hxS⟩, fun y hy => hi ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ hy⟩
              · obtain ⟨x, hxS, rfl⟩ := hw
                exact Or.inr ⟨⟨x, hxS⟩, fun y hy => hu ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
                  (fun heq => hy
                    (Subtype.ext (Subtype.ext (congrArg (Subtype.val : S' → W) heq))))⟩
          exact isThresholdGraph_of_induce_erase hsub (Or.inr huniv)
  have h2_to_elim :
      (IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G)) →
      ∀ S : Set V, S.Nonempty →
        (∃ v : S, IsIsolated (G.induce S) v) ∨ (∃ v : S, IsUniversal (G.induce S) v) := by
    rintro ⟨hP4, hC4, h2K2⟩ S hSne
    have : Nonempty S := hSne.to_subtype
    exact h23 (G.induce S)
      ⟨fun f => hP4.false ((SimpleGraph.Embedding.induce S).comp f)⟩
      ⟨fun f => hC4.false ((SimpleGraph.Embedding.induce S).comp f)⟩
      ⟨fun f => h2K2.false ((SimpleGraph.Embedding.induce S).comp f)⟩
      inferInstance
  exact ⟨⟨h12, fun h => h31 (Fintype.card V) G rfl (h2_to_elim h)⟩,
    ⟨fun h => h2_to_elim (h12 h), fun h => h31 (Fintype.card V) G rfl h⟩⟩

/-- Every threshold graph is a split graph. -/
theorem isThresholdGraph_isSplit [Finite V] (hT : G.IsThresholdGraph) : G.IsSplit := by
  obtain ⟨hP4, hC4, h2K2⟩ := isThresholdGraph_iff_forbidden_and_elim.1.mp hT
  exact SimpleGraph.isSplit_of_isEmpty_twoK2_c4_c5 h2K2 hC4
    ⟨fun f => hP4.false (pathFourOfCycleFive f)⟩

/-- A finite simple graph is a threshold graph iff it has a split partition `(K, I)` whose
independent set `I` admits a nested neighborhood ordering. -/
theorem isThresholdGraph_iff_split_and_nno [Finite V] :
    G.IsThresholdGraph ↔
      ∃ (K I : Set V), G.IsSplitPartition K I ∧
        ∃ (k : ℕ) (β : Fin k ≃ I), IsNNO G I β := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hT
    obtain ⟨hP4, _, _⟩ := isThresholdGraph_iff_forbidden_and_elim.1.mp hT
    obtain ⟨K, I, hKI⟩ := isThresholdGraph_isSplit hT
    refine ⟨K, I, hKI, Fintype.card I, ?_⟩
    let e0 : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let s : Equiv.Perm (Fin (Fintype.card I)) := Tuple.sort (fun i => G.degree (e0.symm i).1)
    let β : Fin (Fintype.card I) ≃ I := s.trans e0.symm
    refine ⟨β, fun i j hij x hx => ?_⟩
    have hdeg_le : G.degree (β i).1 ≤ G.degree (β j).1 :=
      Tuple.monotone_sort (fun r => G.degree (e0.symm r).1) hij
    have hx_adj_i : G.Adj (β i).1 x := hx.1
    have hx_notI : x ∉ I := hx.2
    have hxK : x ∈ K := (hKI.mem_or_mem x).resolve_right hx_notI
    refine ⟨?_, hx_notI⟩
    by_contra hnxj
    have hnot_sub : ¬ (G.neighborFinset (β j).1 ⊆ G.neighborFinset (β i).1) := by
      intro hsub
      have hssub : G.neighborFinset (β j).1 ⊂ G.neighborFinset (β i).1 :=
        (Finset.ssubset_iff_of_subset hsub).mpr
          ⟨x, (SimpleGraph.mem_neighborFinset G (β i).1 x).mpr hx_adj_i,
            by simpa [SimpleGraph.mem_neighborFinset] using hnxj⟩
      have hlt := Finset.card_lt_card hssub
      rw [SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hlt
      omega
    obtain ⟨y, hyj, hnyi⟩ := Finset.not_subset.mp hnot_sub
    rw [SimpleGraph.mem_neighborFinset] at hyj hnyi
    have hyK : y ∈ K := (hKI.mem_or_mem y).resolve_right fun hyI =>
      hKI.isIndepSet (β j).2 hyI hyj.ne hyj
    have hxy : x ≠ y := fun h => hnyi (h ▸ hx_adj_i)
    have hadj_xy : G.Adj x y := hKI.isClique hxK hyK hxy
    have hn_ij : ¬ G.Adj (β i).1 (β j).1 := fun hij_adj =>
      hKI.isIndepSet (β i).2 (β j).2 hij_adj.ne hij_adj
    have hnxj' : ¬ G.Adj x (β j).1 := fun h => hnxj h.symm
    exact hP4.false (pathFourEmbedding hx_adj_i hadj_xy hyj.symm hnyi hn_ij hnxj')
  · rintro ⟨K, I, hKI, k, β, hβ⟩
    rw [isThresholdGraph_iff_forbidden_and_elim.1]
    have hsplit : G.IsSplit := ⟨K, I, hKI⟩
    refine ⟨⟨fun f => ?_⟩, hsplit.isEmpty_cycleGraph_four_embedding,
      hsplit.isEmpty_twoK2Graph_embedding⟩
    set v₀ := f 0; set v₁ := f 1; set v₂ := f 2; set v₃ := f 3
    have h01 : G.Adj v₀ v₁ := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 0 1)
    have h12 : G.Adj v₁ v₂ := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 2)
    have h23 : G.Adj v₂ v₃ := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 2 3)
    have hn02 : ¬ G.Adj v₀ v₂ := mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 0 2)
    have hn03 : ¬ G.Adj v₀ v₃ := mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 0 3)
    have hn13 : ¬ G.Adj v₁ v₃ := mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 1 3)
    have hne02 : v₀ ≠ v₂ := fun h => absurd (f.injective h) (by decide)
    have hne03 : v₀ ≠ v₃ := fun h => absurd (f.injective h) (by decide)
    have hne13 : v₁ ≠ v₃ := fun h => absurd (f.injective h) (by decide)
    have hv₀I : v₀ ∈ I := by
      rcases hKI.mem_or_mem v₀ with hv₀K | hv₀I
      · exfalso
        have hv₂I : v₂ ∈ I := (hKI.mem_or_mem v₂).resolve_left fun hv₂K =>
          hn02 (hKI.isClique hv₀K hv₂K hne02)
        have hv₃I : v₃ ∈ I := (hKI.mem_or_mem v₃).resolve_left fun hv₃K =>
          hn03 (hKI.isClique hv₀K hv₃K hne03)
        exact hKI.isIndepSet hv₂I hv₃I h23.ne h23
      · exact hv₀I
    have hv₃I : v₃ ∈ I := by
      rcases hKI.mem_or_mem v₃ with hv₃K | hv₃I
      · exfalso
        have hv₁I : v₁ ∈ I := (hKI.mem_or_mem v₁).resolve_left fun hv₁K =>
          hn13 (hKI.isClique hv₁K hv₃K hne13)
        exact hKI.isIndepSet hv₀I hv₁I h01.ne h01
      · exact hv₃I
    have hv₁K : v₁ ∈ K := (hKI.mem_or_mem v₁).resolve_right fun hv₁I =>
      hKI.isIndepSet hv₀I hv₁I h01.ne h01
    have hv₂K : v₂ ∈ K := (hKI.mem_or_mem v₂).resolve_right fun hv₂I =>
      hKI.isIndepSet hv₂I hv₃I h23.ne h23
    have hv₁_notI : v₁ ∉ I := Set.disjoint_left.mp hKI.disjoint hv₁K
    have hv₂_notI : v₂ ∉ I := Set.disjoint_left.mp hKI.disjoint hv₂K
    let i₀ := β.symm ⟨v₀, hv₀I⟩
    let i₃ := β.symm ⟨v₃, hv₃I⟩
    rcases le_total i₀ i₃ with hle | hle
    · have hsub := hβ hle
      have hmem : v₁ ∈ G.neighborSet (β i₀).1 \ I := by
        simpa [i₀] using ⟨h01, hv₁_notI⟩
      have := hsub hmem
      simp only [i₃, Equiv.apply_symm_apply, Set.mem_sdiff, SimpleGraph.mem_neighborSet] at this
      exact hn13 this.1.symm
    · have hsub := hβ hle
      have hmem : v₂ ∈ G.neighborSet (β i₃).1 \ I := by
        simpa [i₃] using ⟨h23.symm, hv₂_notI⟩
      have := hsub hmem
      simp only [i₀, Equiv.apply_symm_apply, Set.mem_sdiff, SimpleGraph.mem_neighborSet] at this
      exact hn02 this.1

/-- Count of vertices `v_r` (`r < i`) with `L(v_r) = ∅` and `min H(v_r) = i`. -/
@[expose]
def newlyIsolatedCount (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V)
    (i : Fin n) : ℕ :=
  (Finset.univ.filter fun r : Fin n =>
    lowerNeighbors G σ r = ∅ ∧
      ∃ hne : (higherNeighbors G σ r).Nonempty, (higherNeighbors G σ r).min' hne = i).card

theorem newlyIsolatedCount_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : Fin n ≃ V) (i : Fin n) :
    newlyIsolatedCount G σ i =
      (Finset.univ.filter fun r : Fin n =>
        lowerNeighbors G σ r = ∅ ∧
          ∃ hne : (higherNeighbors G σ r).Nonempty, (higherNeighbors G σ r).min' hne = i).card :=
  rfl

/-- Number of initially isolated vertices (`L(v_r) = ∅` and `H(v_r) = ∅`). -/
@[expose]
def initialIsolatedCount (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) : ℕ :=
  (Finset.univ.filter fun r : Fin n =>
    lowerNeighbors G σ r = ∅ ∧ higherNeighbors G σ r = ∅).card

theorem initialIsolatedCount_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : Fin n ≃ V) :
    initialIsolatedCount G σ =
      (Finset.univ.filter fun r : Fin n =>
        lowerNeighbors G σ r = ∅ ∧ higherNeighbors G σ r = ∅).card := rfl

/-- Repaired Algorithm 4 (`algo:p4threshold`) condition. -/
@[expose]
def thresholdPeelCheck (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, (lowerNeighbors G σ i).Nonempty →
    let nDel := initialIsolatedCount G σ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (if (lowerNeighbors G σ j).Nonempty then 1 else 0) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), newlyIsolatedCount G σ j
    (lowerNeighbors G σ i).card = (n - 1) - nDel

private def peelDeletedSet (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V)
    (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n =>
    i < r ∨ (r ≤ i ∧ lowerNeighbors G σ r = ∅ ∧ ∀ w ∈ higherNeighbors G σ r, i < w)

private theorem card_peelDeletedSet_eq [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) :
    (peelDeletedSet G σ i).card =
      initialIsolatedCount G σ +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        if (lowerNeighbors G σ j).Nonempty then 1 else 0) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), newlyIsolatedCount G σ j) := by
  classical
  let A := Finset.univ.filter fun r : Fin n =>
    lowerNeighbors G σ r = ∅ ∧ higherNeighbors G σ r = ∅
  let B := Finset.univ.filter fun r : Fin n =>
    i < r ∧ (lowerNeighbors G σ r).Nonempty
  let C := Finset.univ.filter fun r : Fin n =>
    lowerNeighbors G σ r = ∅ ∧
      ∃ hne : (higherNeighbors G σ r).Nonempty, i < (higherNeighbors G σ r).min' hne
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro r hrA hrB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hrA hrB
    rw [hrA.1] at hrB; exact Finset.not_nonempty_empty hrB.2
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro r hrA hrC
    simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at hrA hrC
    obtain ⟨hne, _⟩ := hrC.2
    rw [hrA.2] at hne; exact Finset.not_nonempty_empty hne
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro r hrB hrC
    simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hrB hrC
    rw [hrC.1] at hrB; exact Finset.not_nonempty_empty hrB.2
  have hunion : peelDeletedSet G σ i = A ∪ B ∪ C := by
    ext r
    simp only [peelDeletedSet, A, B, C, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hgt | ⟨hle, hL0, hHgt⟩)
      · by_cases hL : (lowerNeighbors G σ r).Nonempty
        · exact Or.inl (Or.inr ⟨hgt, hL⟩)
        · rw [Finset.not_nonempty_iff_eq_empty] at hL
          by_cases hH : (higherNeighbors G σ r).Nonempty
          · right
            refine ⟨hL, hH, lt_trans hgt (mem_higherNeighbors.mp (Finset.min'_mem _ hH)).1⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hH
            exact Or.inl (Or.inl ⟨hL, hH⟩)
      · by_cases hH : (higherNeighbors G σ r).Nonempty
        · exact Or.inr ⟨hL0, hH, hHgt _ (Finset.min'_mem _ hH)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hH
          exact Or.inl (Or.inl ⟨hL0, hH⟩)
    · rintro ((⟨hL0, hH0⟩ | ⟨hgt, _⟩) | ⟨hL0, hne, hmin⟩)
      · rcases le_or_gt r i with hle | hgt
        · exact Or.inr ⟨hle, hL0, fun w hw => by rw [hH0] at hw; simp at hw⟩
        · exact Or.inl hgt
      · exact Or.inl hgt
      · rcases le_or_gt r i with hle | hgt
        · exact Or.inr ⟨hle, hL0, fun w hw => lt_of_lt_of_le hmin (Finset.min'_le _ w hw)⟩
        · exact Or.inl hgt
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB]
  have hBcard : B.card = ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      if (lowerNeighbors G σ j).Nonempty then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext j; simp [B]
  have hCcard : C.card = ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      newlyIsolatedCount G σ j := by
    have hbi : C = (Finset.univ.filter (fun j : Fin n => i < j)).biUnion fun j =>
        Finset.univ.filter fun r : Fin n =>
          lowerNeighbors G σ r = ∅ ∧
            ∃ hne : (higherNeighbors G σ r).Nonempty, (higherNeighbors G σ r).min' hne = j := by
      ext r
      simp only [C, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hL0, hne, hmin⟩
        exact ⟨(higherNeighbors G σ r).min' hne, hmin, hL0, hne, rfl⟩
      · rintro ⟨j, hj, hL0, hne, rfl⟩
        exact ⟨hL0, hne, hj⟩
    rw [hbi, Finset.card_biUnion]
    · rfl
    · intro j₁ _ j₂ _ hne_j
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      obtain ⟨_, rfl⟩ := hr₁.2
      obtain ⟨_, rfl⟩ := hr₂.2
      exact hne_j rfl
  rw [hBcard, hCcard]; rfl

/-- **Exact soundness and completeness of repaired Algorithm 4 (`algo:p4threshold`)**:
for any non-decreasing degree ordering `σ` of `G`, `thresholdPeelCheck G σ` holds iff `G` is a
threshold graph! -/
theorem thresholdPeelCheck_iff_isThresholdGraph [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} {σ : Fin n ≃ V} (hdeg : IsNonDecreasingDeg G σ) :
    thresholdPeelCheck G σ ↔ G.IsThresholdGraph := by
  classical
  have hL_sub : ∀ i : Fin n,
      lowerNeighbors G σ i ⊆ (Finset.univ \ peelDeletedSet G σ i).erase i := by
    intro i r hr
    rw [mem_lowerNeighbors] at hr
    refine Finset.mem_erase.mpr ⟨hr.1.ne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, ?_⟩⟩
    simp only [peelDeletedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
    refine ⟨not_lt.mpr hr.1.le, fun _ _ hall => ?_⟩
    exact lt_irrefl i (hall i (mem_higherNeighbors.mpr ⟨hr.1, hr.2.symm⟩))
  have hi_not_del : ∀ i : Fin n, (lowerNeighbors G σ i).Nonempty →
      i ∉ peelDeletedSet G σ i := by
    intro i hne hmem
    simp only [peelDeletedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with hlt | ⟨_, hL0, _⟩
    · exact lt_irrefl i hlt
    · rw [hL0] at hne; exact Finset.not_nonempty_empty hne
  have hrem_card : ∀ i : Fin n, (lowerNeighbors G σ i).Nonempty →
      ((Finset.univ \ peelDeletedSet G σ i).erase i).card =
        (n - 1) - (peelDeletedSet G σ i).card := by
    intro i hne
    have hmem : i ∈ Finset.univ \ peelDeletedSet G σ i :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not_del i hne⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  constructor
  · intro hcheck
    rw [isThresholdGraph_iff_forbidden_and_elim.2]
    intro S hSne
    have hSfin : (Finset.univ.filter fun i : Fin n => σ i ∈ S).Nonempty := by
      obtain ⟨v, hv⟩ := hSne
      exact ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩⟩
    set i := (Finset.univ.filter fun r : Fin n => σ r ∈ S).max' hSfin
    have hiS : σ i ∈ S := (Finset.mem_filter.mp (Finset.max'_mem _ hSfin)).2
    have hmax : ∀ r : Fin n, σ r ∈ S → r ≤ i := fun r hr =>
      Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    by_cases hL : (lowerNeighbors G σ i).Nonempty
    · have hEq : lowerNeighbors G σ i = (Finset.univ \ peelDeletedSet G σ i).erase i := by
        apply Finset.eq_of_subset_of_card_le (hL_sub i)
        rw [hrem_card i hL, card_peelDeletedSet_eq]
        exact (hcheck i hL).ge
      by_cases hexD : ∃ r : Fin n, σ r ∈ S ∧ r ∈ peelDeletedSet G σ i
      · obtain ⟨r, hrS, hrD⟩ := hexD
        left
        refine ⟨⟨σ r, hrS⟩, fun ⟨u, huS⟩ hadj => ?_⟩
        change G.Adj (σ r) u at hadj
        have hle_r : r ≤ i := hmax r hrS
        have hle_u : σ.symm u ≤ i := hmax (σ.symm u) (by simpa using huS)
        simp only [peelDeletedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hrD
        rcases hrD with hgt | ⟨_, hL0, hHgt⟩
        · exact not_lt.mpr hle_r hgt
        · rcases lt_trichotomy (σ.symm u) r with hlt | heq | hgt
          · have : σ.symm u ∈ lowerNeighbors G σ r :=
              mem_lowerNeighbors.mpr ⟨hlt, by simpa using hadj⟩
            rw [hL0] at this; simp at this
          · exact hadj.ne (by rw [← heq, σ.apply_symm_apply])
          · have : i < σ.symm u := hHgt (σ.symm u)
              (mem_higherNeighbors.mpr ⟨hgt, by simpa using hadj⟩)
            exact not_lt.mpr hle_u this
      · push Not at hexD
        right
        refine ⟨⟨σ i, hiS⟩, fun ⟨u, huS⟩ hne => ?_⟩
        change G.Adj (σ i) u
        have hr_ne : σ.symm u ≠ i := fun h => by
          have hσ : u = σ i := by rw [← σ.apply_symm_apply u, h]
          exact hne (Subtype.ext hσ)
        have hr_notD : σ.symm u ∉ peelDeletedSet G σ i := hexD (σ.symm u) (by simpa using huS)
        have hr_mem : σ.symm u ∈ lowerNeighbors G σ i := by
          rw [hEq]
          exact Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr_notD⟩⟩
        simpa using (mem_lowerNeighbors.mp hr_mem).2
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      left
      refine ⟨⟨σ i, hiS⟩, fun ⟨u, huS⟩ hadj => ?_⟩
      change G.Adj (σ i) u at hadj
      have hle : σ.symm u ≤ i := hmax (σ.symm u) (by simpa using huS)
      have hne : σ.symm u ≠ i := fun h => by
        have hσ : u = σ i := by rw [← σ.apply_symm_apply u, h]
        exact hadj.ne hσ.symm
      have : σ.symm u ∈ lowerNeighbors G σ i :=
        mem_lowerNeighbors.mpr ⟨lt_of_le_of_ne hle hne, by simpa using hadj⟩
      rw [hL] at this; simp at this
  · intro hT i hL
    obtain ⟨hP4, hC4, _⟩ := isThresholdGraph_iff_forbidden_and_elim.1.mp hT
    dsimp only
    rw [← card_peelDeletedSet_eq, ← hrem_card i hL]
    apply congrArg Finset.card
    apply Finset.Subset.antisymm (hL_sub i)
    intro r hr
    obtain ⟨hri, hr_sdiff⟩ := Finset.mem_erase.mp hr
    have hr_notD := (Finset.mem_sdiff.mp hr_sdiff).2
    have hri_lt : r < i := by
      by_contra hge
      have hgt : i < r := lt_of_le_of_ne (not_lt.mp hge) hri.symm
      exact hr_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inl hgt⟩)
    rw [mem_lowerNeighbors]
    refine ⟨hri_lt, ?_⟩
    let Rfin : Finset (Fin n) := Finset.univ \ peelDeletedSet G σ i
    let S : Set V := {v : V | σ.symm v ∈ Rfin}
    have hiR : i ∈ Rfin := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not_del i hL⟩
    have hrR : r ∈ Rfin := hr_sdiff
    have hno_iso : ∀ x ∈ Rfin, ∃ y ∈ Rfin, G.Adj (σ x) (σ y) := by
      intro x hxR
      have hx_notD := (Finset.mem_sdiff.mp hxR).2
      simp only [peelDeletedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_and] at hx_notD
      have hxi : x ≤ i := not_lt.mp hx_notD.1
      by_cases hxL : (lowerNeighbors G σ x).Nonempty
      · obtain ⟨y, hy⟩ := hxL
        have hy_lt : y < x := (mem_lowerNeighbors.mp hy).1
        have hy_notD : y ∉ peelDeletedSet G σ i := by
          intro hyD
          simp only [peelDeletedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyD
          rcases hyD with hgt | ⟨_, _, hall⟩
          · exact not_lt.mpr (hy_lt.le.trans hxi) hgt
          · have : i < x :=
            hall x (mem_higherNeighbors.mpr ⟨hy_lt, (mem_lowerNeighbors.mp hy).2.symm⟩)
            exact not_lt.mpr hxi this
        exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_notD⟩, (mem_lowerNeighbors.mp hy).2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hxL
        have hxH := hx_notD.2 hxi hxL
        push Not at hxH
        obtain ⟨y, hyH, hyi⟩ := hxH
        have hy_notD : y ∉ peelDeletedSet G σ i := by
          intro hyD
          simp only [peelDeletedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyD
          rcases hyD with hgt | ⟨_, hyL0, _⟩
          · exact not_lt.mpr hyi hgt
          · have : x ∈ lowerNeighbors G σ y :=
              mem_lowerNeighbors.mpr ⟨(mem_higherNeighbors.mp hyH).1,
                (mem_higherNeighbors.mp hyH).2.symm⟩
            rw [hyL0] at this; simp at this
        exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_notD⟩, (mem_higherNeighbors.mp hyH).2⟩
    have hT_S := isThresholdGraph_iff_forbidden_and_elim.2.mp hT S ⟨σ i, by simpa [S] using hiR⟩
    have huniv_S : ∃ u ∈ Rfin, ∀ w ∈ Rfin, w ≠ u → G.Adj (σ u) (σ w) := by
      rcases hT_S with ⟨⟨v, hvS⟩, hiso⟩ | ⟨⟨v, hvS⟩, huniv⟩
      · exfalso
        obtain ⟨y, hyR, hadj⟩ := hno_iso (σ.symm v) hvS
        exact hiso ⟨σ y, by simpa [S] using hyR⟩ (by simpa using hadj)
      · refine ⟨σ.symm v, hvS, fun w hwR hwu => ?_⟩
        have h := huniv ⟨σ w, by simpa [S] using hwR⟩ (fun heq => hwu (by
          have hvw : σ w = v := congrArg Subtype.val heq
          rw [← hvw, σ.symm_apply_apply]))
        change G.Adj v (σ w) at h
        rwa [σ.apply_symm_apply]
    obtain ⟨u, huR, hu_univ⟩ := huniv_S
    by_cases hui : u = i
    · subst hui; exact hu_univ r hrR hri
    · have hu_lt : u < i := by
        have hu_notD := (Finset.mem_sdiff.mp huR).2
        simp only [peelDeletedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu_notD
        exact lt_of_le_of_ne (not_lt.mp hu_notD.1) hui
      have hdeg_ui : G.degree (σ u) ≤ G.degree (σ i) := hdeg hu_lt.le
      by_contra hnir
      by_cases hru : r = u
      · subst hru; exact hnir (hu_univ i hiR (Ne.symm hui)).symm
      · have hur : G.Adj (σ u) (σ r) := hu_univ r hrR hru
        have hui_adj : G.Adj (σ u) (σ i) := hu_univ i hiR (Ne.symm hui)
        have hne_ir : σ i ≠ σ r := fun h => hri (σ.injective h).symm
        obtain ⟨x, hix, hnux, hxne_u, _, _⟩ :=
          exists_private_neighbor_of_degree_le hdeg_ui hui_adj.symm hur hnir hne_ir
        by_cases hxr : G.Adj x (σ r)
        · exact hC4.false
            (cycleFourEmbedding hui_adj hix hxr hur.symm hnux hnir hxne_u.symm hne_ir)
        · exact hP4.false
            (pathFourEmbedding hix.symm hui_adj.symm hur (fun h => hnux h.symm) hxr hnir)

/-- Literal Algorithm 4 (`algo:p4threshold`, `main.tex` L402–427) starts with `n_del = 0`. -/
def literalAlgo4Check (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, (lowerNeighbors G σ i).Nonempty →
    let nDel :=
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (if (lowerNeighbors G σ j).Nonempty then 1 else 0) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), newlyIsolatedCount G σ j
    (lowerNeighbors G σ i).card = (n - 1) - nDel

private abbrev counterexAlgo4Graph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun a b : Fin 3 => (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))

private instance : DecidableRel counterexAlgo4Graph.Adj := fun a b => by
  change Decidable (a ≠ b ∧ (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∨
    ((b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 1))))
  infer_instance

/-- **Compiling counterexample to literal Algorithm 4 (`main.tex` L402–427)**: on `K_2 ⊕g K_1`,
which IS a threshold graph with non-decreasing degree ordering `Equiv.refl (Fin 3)`, literal
Algorithm 4 fails because `n_del` is initialized to `0` rather than `1`. -/
theorem algo_p4threshold_literal_counterexample :
    ∃ G : SimpleGraph (Fin 3), ∃ _ : DecidableRel G.Adj,
      G.IsThresholdGraph ∧
        IsNonDecreasingDeg G (Equiv.refl (Fin 3)) ∧
        ¬ literalAlgo4Check G (Equiv.refl (Fin 3)) := by
  refine ⟨counterexAlgo4Graph, inferInstance, ?_, ?_, ?_⟩
  · refine SimpleGraph.isThresholdGraph_iff.mpr ⟨![(0 : ℝ), 1, 1], 1, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [counterexAlgo4Graph, SimpleGraph.fromRel_adj,
        SimpleGraph.weightedThresholdGraph_adj]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  · intro h
    have h2 := h 2 (⟨1, by decide⟩)
    revert h2; decide

/-- **Peeled-core `P_4` construction (Section 3.2, lines 308–313)**: if `(K', I')` is any nonempty
split-partition restriction with no `u ∈ K'` having `N(u) ∩ I' = ∅` and no `v ∈ I'` having
`N(v) ∩ K' = K'`, choosing max-degree `v ∈ I'`, `y ∈ K' \ N(v)`, `z ∈ N(y) ∩ I'`, and
`w ∈ (N(v) ∩ K') \ N(z)` yields an induced `P_4`. -/
theorem peeled_split_core_pathFour {K' I' : Finset V}
    (hKclq : G.IsClique (K' : Set V)) (hIind : G.IsIndepSet (I' : Set V))
    (hIne : I'.Nonempty)
    (hK_peeled : ∀ u ∈ K', ∃ z ∈ I', G.Adj u z)
    (hI_peeled : ∀ v ∈ I', ∃ y ∈ K', ¬ G.Adj v y) :
    ∃ v w y z : V, v ∈ I' ∧ z ∈ I' ∧ w ∈ K' ∧ y ∈ K' ∧
      Nonempty (pathGraph 4 ↪g G) := by
  classical
  let degInK (v : V) : ℕ := (K'.filter (G.Adj v)).card
  obtain ⟨v, hvI, hvmax⟩ := Finset.exists_max_image I' degInK hIne
  obtain ⟨y, hyK, hnvy⟩ := hI_peeled v hvI
  obtain ⟨z, hzI, hyz⟩ := hK_peeled y hyK
  have hex_w : ∃ w ∈ K', G.Adj v w ∧ ¬ G.Adj z w := by
    by_contra! hall
    have hsub : K'.filter (G.Adj v) ⊆ (K'.filter (G.Adj z)).erase y := by
      intro w hw
      obtain ⟨hwK, hvw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨fun h => hnvy (h ▸ hvw),
        Finset.mem_filter.mpr ⟨hwK, hall w hwK hvw⟩⟩
    have hy_in : y ∈ K'.filter (G.Adj z) := Finset.mem_filter.mpr ⟨hyK, hyz.symm⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hy_in
    have h3 : degInK z ≤ degInK v := hvmax z hzI
    dsimp only [degInK] at h3
    omega
  obtain ⟨w, hwK, hvw, hnzw⟩ := hex_w
  have hwy_ne : w ≠ y := fun h => hnvy (h ▸ hvw)
  have hwy : G.Adj w y := hKclq hwK hyK hwy_ne
  have hnvz : ¬ G.Adj v z := fun hvz => hIind hvI hzI hvz.ne hvz
  exact ⟨v, w, y, z, hvI, hzI, hwK, hyK,
    ⟨pathFourEmbedding hvw hwy hyz hnvy hnvz (fun h => hnzw h.symm)⟩⟩

/-- **NO-certificate extraction (`P_4`) from a non-threshold split graph (Section 3.2,
lines 306–313)**. -/
theorem nonThreshold_split_pathFour [Finite V] {K I : Finset V}
    (hKI : G.IsSplitPartition (K : Set V) (I : Set V))
    (hnotT : ¬ G.IsThresholdGraph) :
    ∃ v w y z : V, v ∈ I ∧ z ∈ I ∧ w ∈ K ∧ y ∈ K ∧
      Nonempty (pathGraph 4 ↪g G) := by
  classical
  have hP4 : Nonempty (pathGraph 4 ↪g G) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hsplit : G.IsSplit := ⟨K, I, hKI⟩
    exact hnotT (isThresholdGraph_iff_forbidden_and_elim.1.mpr
      ⟨hemp, hsplit.isEmpty_cycleGraph_four_embedding, hsplit.isEmpty_twoK2Graph_embedding⟩)
  obtain ⟨f⟩ := hP4
  set v₀ := f 0; set v₁ := f 1; set v₂ := f 2; set v₃ := f 3
  have h01 : G.Adj v₀ v₁ := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 0 1)
  have h12 : G.Adj v₁ v₂ := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 2)
  have h23 : G.Adj v₂ v₃ := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 2 3)
  have hn02 : ¬ G.Adj v₀ v₂ := mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 0 2)
  have hn03 : ¬ G.Adj v₀ v₃ := mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 0 3)
  have hn13 : ¬ G.Adj v₁ v₃ := mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 1 3)
  have hne02 : v₀ ≠ v₂ := fun h => absurd (f.injective h) (by decide)
  have hne03 : v₀ ≠ v₃ := fun h => absurd (f.injective h) (by decide)
  have hne13 : v₁ ≠ v₃ := fun h => absurd (f.injective h) (by decide)
  have hv₀I : v₀ ∈ I := by
    rcases hKI.mem_or_mem v₀ with hK | hI
    · exfalso
      have h2I : v₂ ∈ I := (hKI.mem_or_mem v₂).resolve_left fun h =>
        hn02 (hKI.isClique hK h hne02)
      have h3I : v₃ ∈ I := (hKI.mem_or_mem v₃).resolve_left fun h =>
        hn03 (hKI.isClique hK h hne03)
      exact hKI.isIndepSet h2I h3I h23.ne h23
    · exact hI
  have hv₃I : v₃ ∈ I := by
    rcases hKI.mem_or_mem v₃ with hK | hI
    · exfalso
      have h1I : v₁ ∈ I := (hKI.mem_or_mem v₁).resolve_left fun h =>
        hn13 (hKI.isClique h hK hne13)
      exact hKI.isIndepSet hv₀I h1I h01.ne h01
    · exact hI
  have hv₁K : v₁ ∈ K := (hKI.mem_or_mem v₁).resolve_right fun h =>
    hKI.isIndepSet hv₀I h h01.ne h01
  have hv₂K : v₂ ∈ K := (hKI.mem_or_mem v₂).resolve_right fun h =>
    hKI.isIndepSet h hv₃I h23.ne h23
  exact ⟨v₀, v₁, v₂, v₃, hv₀I, hv₃I, hv₁K, hv₂K, ⟨f⟩⟩

end ThresholdTheory

/-! ### Section 3.3: Trivially perfect graphs and UCO verification -/

section TriviallyPerfectTheory

variable {V : Type*} {G : SimpleGraph V}

/-- A graph is **trivially perfect** (`main.tex` L347) if it has no induced `P_4` (`IsCograph`)
and no induced `C_4`. -/
@[expose]
def IsTriviallyPerfect (G : SimpleGraph V) : Prop :=
  G.IsCograph ∧ IsEmpty (cycleGraph 4 ↪g G)

/-- The 1-indexed label `ℓ(v_i)` assigned to `v_i` by Algorithm 3 (`algo:uco`). -/
@[expose]
def ucoLabel (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) : ℕ :=
  if hne : (lowerNeighbors G σ i).Nonempty then
    ((lowerNeighbors G σ i).max' hne).val + 1
  else 0

/-- The label of `v_j` immediately before processing neighbor `v_i` (`i < j`). -/
@[expose]
def ucoPrevLabel (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V)
    (i j : Fin n) : ℕ :=
  let prev := (lowerNeighbors G σ j).filter (· < i)
  if hne : prev.Nonempty then (prev.max' hne).val + 1 else 0

/-- Repaired Algorithm 3 (`algo:uco`) acceptance condition. -/
@[expose]
def ucoCheck (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, i < j → G.Adj (σ i) (σ j) → ucoPrevLabel G σ i j = ucoLabel G σ i

theorem ucoLabel_eq_dite [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) :
    ucoLabel G σ i =
      if hne : (lowerNeighbors G σ i).Nonempty then
        ((lowerNeighbors G σ i).max' hne).val + 1
      else 0 := rfl

theorem ucoPrevLabel_eq_dite [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (i j : Fin n) :
    ucoPrevLabel G σ i j =
      let prev := (lowerNeighbors G σ j).filter (· < i)
      if hne : prev.Nonempty then (prev.max' hne).val + 1 else 0 := rfl

theorem ucoLabel_of_nonempty [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} {i : Fin n}
    (hne : (lowerNeighbors G σ i).Nonempty) :
    ucoLabel G σ i = ((lowerNeighbors G σ i).max' hne).val + 1 := by
  unfold ucoLabel; simp [hne]

theorem ucoLabel_le [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) :
    ucoLabel G σ i ≤ n := by
  unfold ucoLabel; split_ifs with hne
  · exact ((lowerNeighbors G σ i).max' hne).isLt
  · exact Nat.zero_le n

theorem ucoPrevLabel_of_nonempty [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} {i j : Fin n}
    (hne : ((lowerNeighbors G σ j).filter (· < i)).Nonempty) :
    ucoPrevLabel G σ i j = (((lowerNeighbors G σ j).filter (· < i)).max' hne).val + 1 := by
  unfold ucoPrevLabel; simp [hne]

theorem ucoPrevLabel_of_empty [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} {i j : Fin n}
    (he : (lowerNeighbors G σ j).filter (· < i) = ∅) :
    ucoPrevLabel G σ i j = 0 := by
  unfold ucoPrevLabel; simp [he]

theorem ucoPrevLabel_le [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (i j : Fin n) :
    ucoPrevLabel G σ i j ≤ n := by
  unfold ucoPrevLabel; dsimp only; split_ifs with hne
  · exact (((lowerNeighbors G σ j).filter (· < i)).max' hne).isLt
  · exact Nat.zero_le n

theorem ucoCheck_iff [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} :
    ucoCheck G σ ↔
      ∀ i j : Fin n, i < j → G.Adj (σ i) (σ j) → ucoPrevLabel G σ i j = ucoLabel G σ i :=
  Iff.rfl

theorem ucoLabel_eq_zero_iff [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} {i : Fin n} :
    ucoLabel G σ i = 0 ↔ lowerNeighbors G σ i = ∅ := by
  unfold ucoLabel
  split_ifs with hne
  · simp [Finset.nonempty_iff_ne_empty.mp hne]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

theorem ucoLabel_eq_succ_iff [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} {i : Fin n} {k : ℕ} :
    ucoLabel G σ i = k + 1 ↔
      ∃ hk : k < n, ⟨k, hk⟩ < i ∧ G.Adj (σ ⟨k, hk⟩) (σ i) ∧
        ∀ s : Fin n, ⟨k, hk⟩ < s → s < i → ¬ G.Adj (σ s) (σ i) := by
  unfold ucoLabel
  split_ifs with hne
  · set m := (lowerNeighbors G σ i).max' hne
    have hm_mem := Finset.max'_mem _ hne
    rw [mem_lowerNeighbors] at hm_mem
    constructor
    · intro h
      have hmk : m.val = k := by omega
      refine ⟨hmk ▸ m.isLt, ?_, ?_, ?_⟩
      · exact Fin.lt_def.mpr (by dsimp only; rw [← hmk]; exact hm_mem.1)
      · convert hm_mem.2.symm using 2; exact Fin.ext hmk.symm
      · intro s hs1 hs2 hadj
        have hs_mem : s ∈ lowerNeighbors G σ i := mem_lowerNeighbors.mpr ⟨hs2, hadj.symm⟩
        have hle := Finset.le_max' _ s hs_mem
        change s.val ≤ m.val at hle
        change k < s.val at hs1
        omega
    · rintro ⟨hk, hki, hadj, hmax⟩
      have hmem : (⟨k, hk⟩ : Fin n) ∈ lowerNeighbors G σ i :=
        mem_lowerNeighbors.mpr ⟨hki, hadj.symm⟩
      have hle : (⟨k, hk⟩ : Fin n) ≤ m := Finset.le_max' _ _ hmem
      have hge : m ≤ ⟨k, hk⟩ := by
        by_contra hgt
        exact hmax m (lt_of_not_ge hgt) hm_mem.1 hm_mem.2.symm
      have heq : m = ⟨k, hk⟩ := le_antisymm hge hle
      simp [heq]
  · simp only [false_iff]
    rintro ⟨hk, hki, hadj, _⟩
    exact hne ⟨⟨k, hk⟩, mem_lowerNeighbors.mpr ⟨hki, hadj.symm⟩⟩

theorem ucoPrevLabel_eq_succ_iff [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V}
    {i j : Fin n} (hij : i < j) {k : ℕ} :
    ucoPrevLabel G σ i j = k + 1 ↔
      ∃ hk : k < n, ⟨k, hk⟩ < i ∧ G.Adj (σ ⟨k, hk⟩) (σ j) ∧
        ∀ s : Fin n, ⟨k, hk⟩ < s → s < i → ¬ G.Adj (σ s) (σ j) := by
  unfold ucoPrevLabel
  dsimp only
  split_ifs with hne
  · set prev := (lowerNeighbors G σ j).filter (· < i)
    set m := prev.max' hne
    have hm_mem := Finset.max'_mem _ hne
    simp only [prev, Finset.mem_filter, mem_lowerNeighbors] at hm_mem
    constructor
    · intro h
      have hmk : m.val = k := by omega
      refine ⟨hmk ▸ m.isLt, ?_, ?_, ?_⟩
      · exact Fin.lt_def.mpr (by dsimp only; rw [← hmk]; exact hm_mem.2)
      · convert hm_mem.1.2.symm using 2; exact Fin.ext hmk.symm
      · intro s hs1 hs2 hadj
        have hs_mem : s ∈ prev := Finset.mem_filter.mpr
          ⟨mem_lowerNeighbors.mpr ⟨hs2.trans hij, hadj.symm⟩, hs2⟩
        have hle := Finset.le_max' _ s hs_mem
        change s.val ≤ m.val at hle
        change k < s.val at hs1
        omega
    · rintro ⟨hk, hki, hadj, hmax⟩
      have hmem : (⟨k, hk⟩ : Fin n) ∈ prev := Finset.mem_filter.mpr
        ⟨mem_lowerNeighbors.mpr ⟨hki.trans hij, hadj.symm⟩, hki⟩
      have hle : (⟨k, hk⟩ : Fin n) ≤ m := Finset.le_max' _ _ hmem
      have hge : m ≤ ⟨k, hk⟩ := by
        by_contra hgt
        exact hmax m (lt_of_not_ge hgt) hm_mem.2 hm_mem.1.2.symm
      have heq : m = ⟨k, hk⟩ := le_antisymm hge hle
      simp [heq]
  · simp only [false_iff]
    rintro ⟨hk, hki, hadj, _⟩
    exact hne ⟨⟨k, hk⟩, Finset.mem_filter.mpr
      ⟨mem_lowerNeighbors.mpr ⟨hki.trans hij, hadj.symm⟩, hki⟩⟩

/-- **Exact soundness and completeness of repaired Algorithm 3 (`algo:uco`) for any ordering `σ`**:
`ucoCheck G σ ↔ IsUCO G σ`. -/
theorem ucoCheck_iff_isUCO [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) :
    ucoCheck G σ ↔ IsUCO G σ := by
  constructor
  · intro hcheck
    have hagree : ∀ (t : ℕ) (i j : Fin n), i.val = t → i < j → G.Adj (σ i) (σ j) →
        ∀ s : Fin n, s < i → (G.Adj (σ s) (σ i) ↔ G.Adj (σ s) (σ j)) := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
          intro i j hit hij hadj_ij s hsi
          have heq := hcheck i j hij hadj_ij
          cases hlab : ucoLabel G σ i with
          | zero =>
              have hL0 := ucoLabel_eq_zero_iff.mp hlab
              have hP0 : ucoPrevLabel G σ i j = 0 := heq.trans hlab
              have hni : ¬ G.Adj (σ s) (σ i) := fun h => by
                have : s ∈ lowerNeighbors G σ i := mem_lowerNeighbors.mpr ⟨hsi, h.symm⟩
                rw [hL0] at this; simp at this
              have hnj : ¬ G.Adj (σ s) (σ j) := fun h => by
                have hne : ((lowerNeighbors G σ j).filter (· < i)).Nonempty :=
                  ⟨s, Finset.mem_filter.mpr ⟨mem_lowerNeighbors.mpr ⟨hsi.trans hij, h.symm⟩, hsi⟩⟩
                unfold ucoPrevLabel at hP0
                simp [hne] at hP0
              simp [hni, hnj]
          | succ k =>
              obtain ⟨hk, hki, hki_adj, hmax_i⟩ := ucoLabel_eq_succ_iff.mp hlab
              obtain ⟨_, _, hkj_adj, hmax_j⟩ :=
                (ucoPrevLabel_eq_succ_iff hij).mp (heq.trans hlab)
              set m : Fin n := ⟨k, hk⟩
              rcases lt_trichotomy s m with hlt | rfl | hgt
              · have hlt_t : m.val < t := by rw [← hit]; exact hki
                have h1 := ih m.val hlt_t m i rfl hki hki_adj s hlt
                have h2 := ih m.val hlt_t m j rfl (hki.trans hij) hkj_adj s hlt
                exact h1.symm.trans h2
              · simp [hki_adj, hkj_adj]
              · simp [hmax_i s hgt hsi, hmax_j s hgt hsi]
    intro i j hij hreach
    obtain ⟨w⟩ := hreach
    suffices hwalk : ∀ {a b : {v : V | i ≤ σ.symm v}}
        (p : (G.induce {v : V | i ≤ σ.symm v}).Walk a b),
        (a.1 = σ i ∨ G.Adj (σ i) a.1) → (b.1 = σ i ∨ G.Adj (σ i) b.1) by
      rcases hwalk w (Or.inl rfl) with heq | hadj
      · exact absurd (σ.injective heq).symm hij.ne
      · exact hadj
    intro a b p
    induction p with
    | nil => exact id
    | @cons u v w hadj _ ih =>
        intro hu
        apply ih
        change G.Adj u.1 v.1 at hadj
        rcases hu with hu_eq | hu_adj
        · exact Or.inr (hu_eq ▸ hadj)
        · by_cases hv_eq : v.1 = σ i
          · exact Or.inl hv_eq
          · right
            have hui : i < σ.symm u.1 :=
              lt_of_le_of_ne u.2 (fun h => hu_adj.ne (by rw [← σ.apply_symm_apply u.1, ← h]))
            have hvi : i < σ.symm v.1 :=
              lt_of_le_of_ne v.2 (fun h => hv_eq (by rw [← σ.apply_symm_apply v.1, ← h]))
            rcases lt_or_gt_of_ne (fun h => hadj.ne (σ.symm.injective h)) with huv | hvu
            · have h := hagree (σ.symm u.1).val (σ.symm u.1) (σ.symm v.1) rfl huv
                (by simpa using hadj) i hui
              simpa using h.mp (by simpa using hu_adj)
            · have h := hagree (σ.symm v.1).val (σ.symm v.1) (σ.symm u.1) rfl hvu
                (by simpa using hadj.symm) i hvi
              simpa using h.mpr (by simpa using hu_adj)
  · intro huco i j hij hadj_ij
    have hsame : ∀ s : Fin n, s < i → (G.Adj (σ s) (σ i) ↔ G.Adj (σ s) (σ j)) := by
      intro s hsi
      constructor
      · intro hsi_adj
        have hstep1 : (G.induce {v : V | s ≤ σ.symm v}).Adj ⟨σ s, by simp⟩
            ⟨σ i, by simp [hsi.le]⟩ := hsi_adj
        have hstep2 : (G.induce {v : V | s ≤ σ.symm v}).Adj ⟨σ i, by simp [hsi.le]⟩
            ⟨σ j, by simp [(hsi.trans hij).le]⟩ := hadj_ij
        exact huco s j (hsi.trans hij)
          ⟨SimpleGraph.Walk.cons hstep1 (SimpleGraph.Walk.cons hstep2 .nil)⟩
      · intro hsj_adj
        have hstep1 : (G.induce {v : V | s ≤ σ.symm v}).Adj ⟨σ s, by simp⟩
            ⟨σ j, by simp [(hsi.trans hij).le]⟩ := hsj_adj
        have hstep2 : (G.induce {v : V | s ≤ σ.symm v}).Adj ⟨σ j, by simp [(hsi.trans hij).le]⟩
            ⟨σ i, by simp [hsi.le]⟩ := hadj_ij.symm
        exact huco s i hsi
          ⟨SimpleGraph.Walk.cons hstep1 (SimpleGraph.Walk.cons hstep2 .nil)⟩
    have hset : (lowerNeighbors G σ j).filter (· < i) = lowerNeighbors G σ i := by
      ext s
      simp only [Finset.mem_filter, mem_lowerNeighbors]
      constructor
      · rintro ⟨⟨_, hsj⟩, hsi⟩
        exact ⟨hsi, ((hsame s hsi).mpr hsj.symm).symm⟩
      · rintro ⟨hsi, hsi_adj⟩
        exact ⟨⟨hsi.trans hij, ((hsame s hsi).mp hsi_adj.symm).symm⟩, hsi⟩
    unfold ucoPrevLabel ucoLabel
    simp [hset]

/-- **NO-certificate extraction from any UCO mismatch (Section 3.3, lines 393–400)**. -/
theorem nonUCO_pathFour_or_cycleFour [Fintype V] [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V}
    (hdeg : IsNonIncreasingDeg G σ) {i j : Fin n} (hij : i < j)
    (hadj_ij : G.Adj (σ i) (σ j))
    (hmis : ucoPrevLabel G σ i j ≠ ucoLabel G σ i) :
    Nonempty (pathGraph 4 ↪g G) ∨ Nonempty (cycleGraph 4 ↪g G) := by
  have extract : ∀ {k b c : Fin n}, k ≠ c → G.degree (σ b) ≤ G.degree (σ k) →
      G.Adj (σ k) (σ b) → G.Adj (σ b) (σ c) → ¬ G.Adj (σ k) (σ c) →
      Nonempty (pathGraph 4 ↪g G) ∨ Nonempty (cycleGraph 4 ↪g G) := by
    intro k b c hkc hdbk hkb hbc hnkc
    obtain ⟨x, hkx, hnbx, hxne_b, _, _⟩ :=
      exists_private_neighbor_of_degree_le hdbk hkb hbc hnkc (fun h => hkc (σ.injective h))
    by_cases hxc : G.Adj x (σ c)
    · exact Or.inr ⟨cycleFourEmbedding hkb hbc hxc.symm hkx.symm hnkc hnbx
        (fun h => hkc (σ.injective h)) hxne_b.symm⟩
    · exact Or.inl ⟨pathFourEmbedding hkx.symm hkb hbc (fun h => hnbx h.symm) hxc hnkc⟩
  set a := ucoLabel G σ i
  set b := ucoPrevLabel G σ i j
  rcases lt_or_gt_of_ne hmis with hlt | hgt
  · cases ha : a with
    | zero => omega
    | succ k =>
        obtain ⟨hk, hki, hki_adj, _⟩ := ucoLabel_eq_succ_iff.mp ha
        have hnkj : ¬ G.Adj (σ ⟨k, hk⟩) (σ j) := by
          intro hkj
          have hmem : (⟨k, hk⟩ : Fin n) ∈ (lowerNeighbors G σ j).filter (· < i) :=
            Finset.mem_filter.mpr ⟨mem_lowerNeighbors.mpr ⟨hki.trans hij, hkj.symm⟩, hki⟩
          have hne : ((lowerNeighbors G σ j).filter (· < i)).Nonempty := ⟨_, hmem⟩
          have hle := Finset.le_max' _ _ hmem
          have hb_ge : k + 1 ≤ b := by
            simp only [b, ucoPrevLabel, hne, ↓reduceDIte]
            have : k ≤ (((lowerNeighbors G σ j).filter (· < i)).max' hne).val := hle
            omega
          omega
        exact extract (hki.trans hij).ne (hdeg hki.le) hki_adj hadj_ij hnkj
  · cases hb : b with
    | zero => omega
    | succ k =>
        obtain ⟨hk, hki, hkj_adj, _⟩ := (ucoPrevLabel_eq_succ_iff hij).mp hb
        have hnki : ¬ G.Adj (σ ⟨k, hk⟩) (σ i) := by
          intro hki_adj
          have hmem : (⟨k, hk⟩ : Fin n) ∈ lowerNeighbors G σ i :=
            mem_lowerNeighbors.mpr ⟨hki, hki_adj.symm⟩
          have hne : (lowerNeighbors G σ i).Nonempty := ⟨_, hmem⟩
          have hle := Finset.le_max' _ _ hmem
          have ha_ge : k + 1 ≤ a := by
            simp only [a, ucoLabel, hne, ↓reduceDIte]
            have : k ≤ ((lowerNeighbors G σ i).max' hne).val := hle
            omega
          omega
        exact extract hki.ne (hdeg (hki.trans hij).le) hkj_adj hadj_ij.symm hnki

/-- Every graph admitting a UCO is trivially perfect (`{P_4, C_4}`-free). -/
theorem isTriviallyPerfect_of_isUCO {n : ℕ} {σ : Fin n ≃ V} (huco : IsUCO G σ) :
    IsTriviallyPerfect G := by
  classical
  constructor
  · rw [SimpleGraph.isCograph_iff]
    refine ⟨fun f => ?_⟩
    set S : Finset (Fin n) := (Finset.univ : Finset (Fin 4)).image (fun t => σ.symm (f t))
    have hSne : S.Nonempty := ⟨σ.symm (f 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    set i₀ := S.min' hSne
    obtain ⟨t₀, _, ht₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hSne)
    have hi₀_eq : i₀ = σ.symm (f t₀) := ht₀.symm
    have hall_ge : ∀ t : Fin 4, i₀ ≤ σ.symm (f t) := fun t =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    have hreach : ∀ t : Fin 4, (G.induce {v : V | i₀ ≤ σ.symm v}).Reachable
        ⟨σ i₀, by simp⟩ ⟨f t, hall_ge t⟩ := by
      have hconn_p4 : (pathGraph 4).Connected := SimpleGraph.connected_pathGraph.mpr (by decide)
      intro t
      obtain ⟨w⟩ := hconn_p4 t₀ t
      have hmap : ∀ {a b : Fin 4} (p : (pathGraph 4).Walk a b),
          (G.induce {v : V | i₀ ≤ σ.symm v}).Reachable
            ⟨f a, hall_ge a⟩ ⟨f b, hall_ge b⟩ := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
            have hadj_ind : (G.induce {v : V | i₀ ≤ σ.symm v}).Adj
                ⟨f x, hall_ge x⟩ ⟨f y, hall_ge y⟩ := f.map_adj_iff.mpr hxy
            exact hadj_ind.reachable.trans ih
      have h0 := hmap w
      have hft₀ : (⟨f t₀, hall_ge t₀⟩ : {v : V | i₀ ≤ σ.symm v}) = ⟨σ i₀, by simp⟩ :=
        Subtype.ext (by dsimp only; rw [hi₀_eq, σ.apply_symm_apply])
      exact hft₀ ▸ h0
    have hall_adj : ∀ t : Fin 4, t ≠ t₀ → (pathGraph 4).Adj t₀ t := by
      intro t hne
      have hlt : i₀ < σ.symm (f t) :=
        lt_of_le_of_ne (hall_ge t)
          (fun h => hne (f.injective (σ.symm.injective (h.symm.trans hi₀_eq))))
      have hadj := huco i₀ (σ.symm (f t)) hlt (by simpa [σ.apply_symm_apply] using hreach t)
      rw [σ.apply_symm_apply] at hadj
      have hft₀ : σ i₀ = f t₀ := by rw [hi₀_eq, σ.apply_symm_apply]
      rw [hft₀] at hadj
      exact f.map_adj_iff.mp hadj
    fin_cases t₀
    · exact absurd (hall_adj 2 (by decide)) (by decide)
    · exact absurd (hall_adj 3 (by decide)) (by decide)
    · exact absurd (hall_adj 0 (by decide)) (by decide)
    · exact absurd (hall_adj 1 (by decide)) (by decide)
  · refine ⟨fun f => ?_⟩
    set S : Finset (Fin n) := (Finset.univ : Finset (Fin 4)).image (fun t => σ.symm (f t))
    have hSne : S.Nonempty := ⟨σ.symm (f 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    set i₀ := S.min' hSne
    obtain ⟨t₀, _, ht₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hSne)
    have hi₀_eq : i₀ = σ.symm (f t₀) := ht₀.symm
    have hall_ge : ∀ t : Fin 4, i₀ ≤ σ.symm (f t) := fun t =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    have hreach : ∀ t : Fin 4, (G.induce {v : V | i₀ ≤ σ.symm v}).Reachable
        ⟨σ i₀, by simp⟩ ⟨f t, hall_ge t⟩ := by
      have hconn_c4 : (cycleGraph 4).Connected := by
        refine SimpleGraph.Connected.mk fun a b => ?_
        have h01 : (cycleGraph 4).Reachable 0 1 :=
          SimpleGraph.Adj.reachable (by decide : (cycleGraph 4).Adj 0 1)
        have h12 : (cycleGraph 4).Reachable 1 2 :=
          SimpleGraph.Adj.reachable (by decide : (cycleGraph 4).Adj 1 2)
        have h23 : (cycleGraph 4).Reachable 2 3 :=
          SimpleGraph.Adj.reachable (by decide : (cycleGraph 4).Adj 2 3)
        have h0 : ∀ x : Fin 4, (cycleGraph 4).Reachable 0 x := by
          intro x; fin_cases x
          · exact .refl 0
          · exact h01
          · exact h01.trans h12
          · exact (h01.trans h12).trans h23
        exact (h0 a).symm.trans (h0 b)
      intro t
      obtain ⟨w⟩ := hconn_c4 t₀ t
      have hmap : ∀ {a b : Fin 4} (p : (cycleGraph 4).Walk a b),
          (G.induce {v : V | i₀ ≤ σ.symm v}).Reachable
            ⟨f a, hall_ge a⟩ ⟨f b, hall_ge b⟩ := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
            have hadj_ind : (G.induce {v : V | i₀ ≤ σ.symm v}).Adj
                ⟨f x, hall_ge x⟩ ⟨f y, hall_ge y⟩ := f.map_adj_iff.mpr hxy
            exact hadj_ind.reachable.trans ih
      have h0 := hmap w
      have hft₀ : (⟨f t₀, hall_ge t₀⟩ : {v : V | i₀ ≤ σ.symm v}) = ⟨σ i₀, by simp⟩ :=
        Subtype.ext (by dsimp only; rw [hi₀_eq, σ.apply_symm_apply])
      exact hft₀ ▸ h0
    have hall_adj : ∀ t : Fin 4, t ≠ t₀ → (cycleGraph 4).Adj t₀ t := by
      intro t hne
      have hlt : i₀ < σ.symm (f t) :=
        lt_of_le_of_ne (hall_ge t)
          (fun h => hne (f.injective (σ.symm.injective (h.symm.trans hi₀_eq))))
      have hadj := huco i₀ (σ.symm (f t)) hlt (by simpa [σ.apply_symm_apply] using hreach t)
      rw [σ.apply_symm_apply] at hadj
      have hft₀ : σ i₀ = f t₀ := by rw [hi₀_eq, σ.apply_symm_apply]
      rw [hft₀] at hadj
      exact f.map_adj_iff.mp hadj
    fin_cases t₀
    · exact absurd (hall_adj 2 (by decide)) (by decide)
    · exact absurd (hall_adj 3 (by decide)) (by decide)
    · exact absurd (hall_adj 0 (by decide)) (by decide)
    · exact absurd (hall_adj 1 (by decide)) (by decide)

/-- **One-to-one characterization (Section 3.3, line 349 / Heggernes–Kratsch 2007)**:
a finite graph `G` is trivially perfect iff any non-increasing degree ordering `γ` is a uco! -/
theorem isTriviallyPerfect_iff_isUCO_of_nonIncreasingDeg [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} {γ : Fin n ≃ V} (hdeg : IsNonIncreasingDeg G γ) :
    IsTriviallyPerfect G ↔ IsUCO G γ := by
  constructor
  · intro hTP
    rw [← ucoCheck_iff_isUCO]
    intro i j hij hadj
    by_contra hmis
    rcases nonUCO_pathFour_or_cycleFour hdeg hij hadj hmis with hP4 | hC4
    · obtain ⟨f⟩ := hP4
      exact (SimpleGraph.isCograph_iff.mp hTP.1).false f
    · obtain ⟨f⟩ := hC4
      exact hTP.2.false f
  · exact isTriviallyPerfect_of_isUCO

end TriviallyPerfectTheory

end Papers.arxiv_2210_13057
