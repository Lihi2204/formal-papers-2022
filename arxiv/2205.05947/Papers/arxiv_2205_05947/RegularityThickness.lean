module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Michael Zheng, "Interval
   colorings of graphs—Coordinated and unstable no‐wait schedules", arXiv:2205.05947,
   https://arxiv.org/abs/2205.05947v1, DOI: https://doi.org/10.1002/jgt.23003. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntervalEdgeColoring.Thickness.Basic
public import PaperLib.Combinatorics.Regularity.SuperRegular
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2205_05947.Defs

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.EdgeCountBound
import PaperLib.Combinatorics.IntervalEdgeColoring.Thickness.ExtremalBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Regularity Decomposition and Sublinear Interval Thickness (`θ(n) = o(n)`)

Formalizes Section 1 observations and the Asratian–Casselgren–Petrosyan bound, Section 2
regularity preliminaries and bounded-thickness subgraph approximation, and the Section 4 proof that
`maxIntervalThickness n = o(n)` (`θ(n) = o(n)`).

## Main declarations

- **Section 1**: `isIntervalColorable_of_isAcyclic`, `exists_intIntervalEdgeColoring_of_isAcyclic`,
  `isIntervalColorable_of_regular_bipartite`, `exists_intIntervalEdgeColoring_of_regular_bipartite`,
  `not_isIntervalColorable_of_class_two`, `not_isIntervalColorable_top_fin_three`,
  `intervalThickness_le_arboricity_bound`, `maxIntervalThickness_acp_bounds`.
- **Section 2**: `szemeredi_regularity_partition`, `alon_rodl_rucinski_regular_subgraph`,
  `exists_superRegular_subpair`, `exists_subgraph_intervalThickness_le_and_edge_diff_le`.
- **Section 4**: `forall_large_card_intervalThickness_le_mul`,
  `eventually_maxIntervalThickness_le_mul`, `maxIntervalThickness_isLittleO`.

## Source correspondence

Formalizes Section 1, Section 2, and Section 4 (thickness proof) of `arXiv:2205.05947`
(`Interval-thickness-2022-5-12.tex`, lines 94–113, 154–245, 410–416;
labels `\label{basic}`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05947

open Finset SimpleGraph

universe u

/-- Every nonempty finite forest is interval edge colorable. -/
theorem isIntervalColorable_of_isAcyclic {V : Type u} [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (hne : F ≠ ⊥) : F.IsIntervalColorable := hF.isIntervalColorable hne

private lemma exists_intIntervalEdgeColoring_bot {V : Type u} :
    ∃ C : (⊥ : SimpleGraph V).EdgeLabeling ℤ, IsIntIntervalEdgeColoring ⊥ C := by
  let C : (⊥ : SimpleGraph V).EdgeLabeling ℤ := fun e ↦ False.elim (by simpa using e.2)
  refine ⟨C, isProperEdgeColoring_bot C, fun v ↦ ?_⟩
  rw [(C.incidentColorSet_eq_empty_iff v).mpr fun _ h ↦ h]; exact Set.ordConnected_empty

/-- Every finite forest `F` admits a `ℤ`-valued interval edge coloring. -/
theorem exists_intIntervalEdgeColoring_of_isAcyclic {V : Type u} [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) : ∃ C : F.EdgeLabeling ℤ, IsIntIntervalEdgeColoring F C := by
  by_cases hbot : F = ⊥
  · subst hbot; exact exists_intIntervalEdgeColoring_bot
  · obtain ⟨_, _, C, hC⟩ := isIntervalColorable_of_isAcyclic hF hbot
    exact ⟨C.compRight Int.ofNat, isIntIntervalEdgeColoring_of_isIntervalEdgeColoring hC⟩

/-- Every finite nonempty `r`-regular bipartite simple graph with `0 < r` is interval colorable. -/
theorem isIntervalColorable_of_regular_bipartite {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hbip : G.IsBipartite)
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r) : G.IsIntervalColorable := by
  let _ : Fintype V := Fintype.ofFinite V; classical
  have hreg' : @IsRegularOfDegree V G (fun _ ↦ Subtype.fintype _) r := fun v ↦
    (@ncard_neighborSet V G v (Subtype.fintype _)).symm.trans
      ((G.ncard_neighborSet v).trans (hreg v))
  exact (hreg'.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree hr).mpr
    (IsBipartite.chromaticNumber_lineGraph_eq_maxDegree hbip)

/-- Every finite `r`-regular bipartite simple graph admits a `ℤ`-valued interval edge coloring. -/
theorem exists_intIntervalEdgeColoring_of_regular_bipartite {V : Type u} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hbip : G.IsBipartite)
    (hreg : G.IsRegularOfDegree r) : ∃ C : G.EdgeLabeling ℤ, IsIntIntervalEdgeColoring G C := by
  rcases isEmpty_or_nonempty V with _ | _
  · obtain rfl : G = ⊥ := Subsingleton.elim _ _; exact exists_intIntervalEdgeColoring_bot
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · obtain rfl : G = ⊥ := by
        ext u v; simp only [bot_adj, iff_false]; intro huv
        exact Nat.lt_irrefl 0 (hreg u ▸ huv.degree_pos_left)
      exact exists_intIntervalEdgeColoring_bot
    · obtain ⟨_, _, C, hC⟩ := isIntervalColorable_of_regular_bipartite hbip hreg hr
      exact ⟨C.compRight Int.ofNat, isIntIntervalEdgeColoring_of_isIntervalEdgeColoring hC⟩

/-- Any finite simple graph of Class 2 is not interval edge colorable. -/
theorem not_isIntervalColorable_of_class_two {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hclass2 : (G.maxDegree : ℕ∞) < G.lineGraph.chromaticNumber) :
    ¬ G.IsIntervalColorable := fun hG ↦ hclass2.ne hG.chromaticNumber_lineGraph_eq_maxDegree.symm

/-- The triangle `K₃` (`⊤ : SimpleGraph (Fin 3)`) is not interval edge colorable. -/
theorem not_isIntervalColorable_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsIntervalColorable :=
  SimpleGraph.not_isIntervalColorable_top_fin_three

/-- For every finite simple graph `G`, `G.intervalThickness ≤ G.arboricity`. -/
theorem intervalThickness_le_arboricity_bound {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.intervalThickness ≤ PaperLib.SimpleGraph.arboricity G := G.intervalThickness_le_arboricity

private lemma ceil_div_five_eq (n : ℕ) : Nat.ceil ((n : ℝ) / 5) = (n + 4) / 5 := by
  let q := (n + 4) / 5; rcases Nat.eq_zero_or_pos n with rfl | _
  · norm_num [q]
  · refine (Nat.ceil_eq_iff (show q ≠ 0 by dsimp [q]; omega)).mpr ⟨?_, ?_⟩
    · have h1 : ((5 * (q - 1) : ℕ) : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 5 * (q - 1) < n by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h1; linarith
    · have h2 : (n : ℝ) ≤ ((5 * q : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 5 * q by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h2; linarith

/-- **Asratian–Casselgren–Petrosyan bounds**: for `n ≥ 3`, `2 ≤ maxIntervalThickness n` and
`maxIntervalThickness n ≤ 2 * ⌈(n : ℝ) / 5⌉₊`. -/
theorem maxIntervalThickness_acp_bounds {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ maxIntervalThickness n ∧ maxIntervalThickness n ≤ 2 * Nat.ceil ((n : ℝ) / 5) := by
  rw [ceil_div_five_eq n]; exact two_le_maxIntervalThickness_and_le_two_mul hn

private lemma card_interedges_eq_sum_deg {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (A B : Finset V) :
    #(G.interedges A B) = ∑ a ∈ A, #(G.neighborFinset a ∩ B) := by
  have hbi : G.interedges A B = A.biUnion fun a ↦
      (G.neighborFinset a ∩ B).map ⟨(a, ·), Prod.mk_right_injective a⟩ := by
    ext ⟨a, b⟩
    simp only [G.mem_interedges_iff, mem_biUnion, mem_map, mem_inter, mem_neighborFinset,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    exact ⟨fun ⟨ha, hb, hadj⟩ ↦ ⟨a, ha, b, ⟨hadj, hb⟩, rfl, rfl⟩,
      fun ⟨_, ha', _, ⟨hadj, hb'⟩, h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨ha', hb', hadj⟩⟩
  rw [hbi, card_biUnion]; · exact sum_congr rfl fun _ _ ↦ card_map _
  intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro _ hp₁ hp₂
  rcases mem_map.mp hp₁ with ⟨_, _, rfl⟩; rcases mem_map.mp hp₂ with ⟨_, _, heq⟩
  exact hne (congrArg Prod.fst heq).symm

/-- **Szemerédi's regularity lemma (Diestel formulation)**: for every `ε > 0` and `m : ℕ`, there
exists `M : ℕ` such that every finite simple graph `G` on at least `m` vertices admits a Diestel
`ε`-regular partition `V₀, parts : Fin k → Finset V` with `m ≤ k ≤ M`. -/
theorem szemeredi_regularity_partition {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ M : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], m ≤ Fintype.card V →
        ∃ (k : ℕ) (V₀ : Finset V) (parts : Fin k → Finset V),
          m ≤ k ∧ k ≤ M ∧ G.DiestelRegularPartition ε V₀ parts := by
  obtain ⟨M₀, hM₀⟩ := exists_diestelRegularPartition_partition.{0} hε m
  refine ⟨M₀, fun {V} _ _ G _ hmV ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm; classical
  obtain ⟨k, _, V₀₀, parts₀, hmk, hkM, _, hDP₀⟩ := hM₀ G₀ (by simpa using hmV)
  let V₀ : Finset V := V₀₀.map e.symm.toEmbedding
  let parts : Fin k → Finset V := fun i ↦ (parts₀ i).map e.symm.toEmbedding
  rcases hDP₀ with ⟨hdisj0, hdisjp, hcov, ⟨ℓ, hlen⟩, hne, hV₀, hirr⟩
  have hbi : univ.biUnion parts = (univ.biUnion parts₀).map e.symm.toEmbedding := by
    ext v; simp [parts]
  have hinter_eq : ∀ A B : Finset (Fin (Fintype.card V)),
      #(G.interedges (A.map e.symm.toEmbedding) (B.map e.symm.toEmbedding)) =
        #(G₀.interedges A B) := fun A B ↦
    Finset.card_bij (fun p _ ↦ (e p.1, e p.2))
      (fun ⟨u, v⟩ hp ↦ by
        rcases G.mem_interedges_iff.mp hp with ⟨hu, hv, hadj⟩
        rcases mem_map.mp hu with ⟨a, ha, rfl⟩; rcases mem_map.mp hv with ⟨b, hb, rfl⟩
        simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at hadj ⊢
        exact G₀.mem_interedges_iff.mpr ⟨ha, hb, hadj⟩)
      (fun _ _ _ _ hEq ↦ Prod.ext (e.injective (congrArg Prod.fst hEq))
        (e.injective (congrArg Prod.snd hEq)))
      (fun ⟨a, b⟩ hab ↦ by
        rcases G₀.mem_interedges_iff.mp hab with ⟨ha, hb, hadj⟩
        exact ⟨(e.symm a, e.symm b), G.mem_interedges_iff.mpr
          ⟨mem_map_of_mem _ ha, mem_map_of_mem _ hb, hadj⟩, by simp⟩)
  have hdens_eq : ∀ A B : Finset (Fin (Fintype.card V)),
      G.edgeDensity (A.map e.symm.toEmbedding) (B.map e.symm.toEmbedding) =
        G₀.edgeDensity A B := fun A B ↦ by simp only [edgeDensity_def, hinter_eq, card_map]
  have hreg_iff : ∀ i j : Fin k, G.IsSparseRegular ε 1 (parts i) (parts j) ↔
      G₀.IsSparseRegular ε 1 (parts₀ i) (parts₀ j) := fun i j ↦ by
    simp only [isSparseRegular_iff, sparseDensity_one]
    refine ⟨fun h A hA B hB hAc hBc ↦ ?_, fun h A' hA' B' hB' hA'c hB'c ↦ ?_⟩
    · simpa only [parts, hdens_eq] using h (A.map e.symm.toEmbedding) (map_subset_map.mpr hA)
        (B.map e.symm.toEmbedding) (map_subset_map.mpr hB)
        (by simpa [parts] using hAc) (by simpa [parts] using hBc)
    · have hsub : ∀ {S : Finset V} {T : Finset (Fin (Fintype.card V))},
          S ⊆ T.map e.symm.toEmbedding → S.map e.toEmbedding ⊆ T := fun hS x hx ↦ by
        rcases mem_map.mp hx with ⟨v, hv, rfl⟩; rcases mem_map.mp (hS hv) with ⟨y, hy, hyv⟩
        have hyv' : e.symm y = v := hyv
        exact (e.symm.injective (hyv'.trans (e.symm_apply_apply v).symm)) ▸ hy
      have hmap : ∀ S : Finset V, (S.map e.toEmbedding).map e.symm.toEmbedding = S :=
        fun S ↦ by ext v; simp
      rw [← hmap A', ← hmap B']
      simpa only [parts, hdens_eq] using h (A'.map e.toEmbedding) (hsub hA')
        (B'.map e.toEmbedding) (hsub hB') (by simpa [parts] using hA'c)
        (by simpa [parts] using hB'c)
  have hirr_eq : (G.diestelIrregularPairs ε parts).card =
      (G₀.diestelIrregularPairs ε parts₀).card := by
    congr 1; ext ⟨i, j⟩
    rw [mem_diestelIrregularPairs_iff, mem_diestelIrregularPairs_iff, hreg_iff]
  refine ⟨k, V₀, parts, hmk, hkM, hbi ▸ (disjoint_map e.symm.toEmbedding).mpr hdisj0,
    fun i j hij ↦ (disjoint_map e.symm.toEmbedding).mpr (hdisjp i j hij), ?_,
    ⟨ℓ, fun i ↦ by simp [parts, hlen i]⟩, fun i ↦ (hne i).map, by simpa [V₀] using hV₀,
    hirr_eq ▸ hirr⟩
  ext v; simp only [mem_union, mem_univ, iff_true, hbi]
  exact (mem_union.mp (hcov ▸ mem_univ (e v))).imp
    (fun h ↦ mem_map.mpr ⟨e v, h, e.symm_apply_apply v⟩)
    (fun h ↦ mem_map.mpr ⟨e v, h, e.symm_apply_apply v⟩)

/-- **Alon–Rödl–Ruciński regular subgraph lemma**: if `(X, Y)` is a balanced `ε`-super-regular
pair in `G` with `|X| = |Y| = n` and `d_G(X, Y) > 2 * ε`, then `G` contains a bipartite subgraph
`H ≤ G` between `X` and `Y` that is `⌈(d_G(X, Y) - 2 * ε) * n⌉₊`-regular on `X ∪ Y` and isolated
outside `X ∪ Y`. -/
theorem alon_rodl_rucinski_regular_subgraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} {X Y : Finset V} {n : ℕ}
    (hSR : G.IsSuperRegularPair ε X Y) (hn : X.card = n)
    (hd : 2 * ε < (G.edgeDensity X Y : ℝ)) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ (∀ u v, H.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧
      (∀ v ∈ X ∪ Y, H.degree v = Nat.ceil (((G.edgeDensity X Y : ℝ) - 2 * ε) * (n : ℝ))) ∧
      (∀ v ∉ X ∪ Y, H.IsIsolated v) := by
  subst hn; rcases lt_or_eq_of_le hSR.nonneg with hε_pos | rfl
  · exact exists_kRegular_spanning_subgraph_of_isSuperRegularPair G hSR hε_pos hd
  · let H : SimpleGraph V := G.between (X : Set V) (Y : Set V)
    have hd_pos : 0 < (G.edgeDensity X Y : ℝ) := by simpa using hd
    have hXne : X.Nonempty := by
      by_contra hXe; rw [not_nonempty_iff_eq_empty] at hXe; subst hXe; simp at hd_pos
    have hYne : Y.Nonempty := card_pos.mp (hSR.card_eq ▸ hXne.card_pos)
    have hdeg_side : ∀ {U W : Finset V}, G.IsSuperRegularPair 0 U W → U.Nonempty →
        ∀ u ∈ U, (#(G.neighborFinset u ∩ W) : ℝ) = (G.edgeDensity U W : ℝ) * (U.card : ℝ) :=
      fun {U W} hUW hUne u hu ↦ by
        have hsum : ∑ a ∈ U, (#(G.neighborFinset a ∩ W) : ℝ) = (#(G.interedges U W) : ℝ) := by
          exact_mod_cast (card_interedges_eq_sum_deg G U W).symm
        have hinter_d : (#(G.interedges U W) : ℝ) =
            ∑ _a ∈ U, (G.edgeDensity U W : ℝ) * (U.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, edgeDensity_def, ← hUW.card_eq]; push_cast
          have hpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
          field_simp [hpos.ne']
        have hge : ∀ a ∈ U, (G.edgeDensity U W : ℝ) * (U.card : ℝ) ≤
            (#(G.neighborFinset a ∩ W) : ℝ) := fun a ha ↦ by simpa using hUW.deg_left ha
        exact ((sum_eq_sum_iff_of_le hge).mp (hinter_d.symm.trans hsum.symm) u hu).symm
    refine ⟨H, inferInstance, between_le, fun _ _ huv ↦ huv.2, fun v hv ↦ ?_, fun v hv _ hw ↦
      hw.2.elim (fun h ↦ hv (mem_union_left _ h.1)) (fun h ↦ hv (mem_union_right _ h.1))⟩
    simp only [mul_zero, sub_zero]
    rcases mem_union.mp hv with hvX | hvY
    · have hnb : H.neighborFinset v = G.neighborFinset v ∩ Y := by
        ext w; simp only [H, mem_neighborFinset, between_adj, Finset.mem_coe, mem_inter]
        have hvY' : v ∉ Y := Finset.disjoint_left.mp hSR.disjoint hvX
        exact ⟨fun ⟨h1, h⟩ ↦ ⟨h1, h.elim (·.2) fun h2 ↦ (hvY' h2.1).elim⟩,
          fun ⟨h1, hwY⟩ ↦ ⟨h1, Or.inl ⟨hvX, hwY⟩⟩⟩
      rw [← H.card_neighborFinset_eq_degree v, hnb, ← hdeg_side hSR hXne v hvX, Nat.ceil_natCast]
    · have hnb : H.neighborFinset v = G.neighborFinset v ∩ X := by
        ext w; simp only [H, mem_neighborFinset, between_adj, Finset.mem_coe, mem_inter]
        have hvX' : v ∉ X := Finset.disjoint_right.mp hSR.disjoint hvY
        exact ⟨fun ⟨h1, h⟩ ↦ ⟨h1, h.elim (fun h2 ↦ (hvX' h2.1).elim) (·.2)⟩,
          fun ⟨h1, hwX⟩ ↦ ⟨h1, Or.inr ⟨hvY, hwX⟩⟩⟩
      rw [← H.card_neighborFinset_eq_degree v, hnb, G.edgeDensity_comm X Y, hSR.card_eq,
        ← hdeg_side hSR.symm hYne v hvY, Nat.ceil_natCast]

/-- **Super-regular subpair extraction lemma**: every disjoint equal-sized `(ε, 1)`-regular pair
`(X, Y)` of size `|X| = |Y| = n` in a locally finite graph `G` with `0 < ε` and
`4 * ε < d_G(X, Y)` contains subsets `X' ⊆ X` and `Y' ⊆ Y` with `|X'| = |Y'| > (1 - ε) * n`,
`(3 * ε)`-super-regularity in `G`, and `d_G(X, Y) - ε ≤ d_G(X', Y')`. -/
theorem exists_superRegular_subpair {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.LocallyFinite] {ε : ℝ} {X Y : Finset V} {n : ℕ}
    (hdisj : Disjoint X Y) (hX : X.card = n) (hY : Y.card = n)
    (hreg : G.IsSparseRegular ε 1 X Y) (hε : 0 < ε) (hd : 4 * ε < (G.edgeDensity X Y : ℝ)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, X'.card = Y'.card ∧ (1 - ε) * (n : ℝ) < (X'.card : ℝ) ∧
      G.IsSuperRegularPair (3 * ε) X' Y' ∧
      (G.edgeDensity X Y : ℝ) - ε ≤ (G.edgeDensity X' Y' : ℝ) := by
  subst hX; exact exists_isSuperRegularPair_of_isSparseRegular G hdisj hY.symm hreg hε hd

private lemma intervalThickness_le_card_of_finite {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.intervalThickness ≤ Nat.card V := by
  let n := Nat.card V; rcases le_or_gt n 1 with _ | _
  · let _ : Fintype V := Fintype.ofFinite V
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp
      (by rwa [Fintype.card_eq_nat_card])
    obtain rfl : G = ⊥ := Subsingleton.elim _ _; simp
  · have hbd := G.intervalThickness_le_two_mul_ceil_div_five
    change G.intervalThickness ≤ 2 * ((n + 4) / 5) at hbd; omega

private lemma card_lt_pairs_le_half_sq {α : Type*} {k : ℕ} [LinearOrder α]
    (S : Finset α) (hS : S.card = k) :
    (#((S ×ˢ S).filter fun p ↦ p.1 < p.2) : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
  let P_lt := (S ×ˢ S).filter fun p ↦ p.1 < p.2; let P_gt := (S ×ˢ S).filter fun p ↦ p.2 < p.1
  have hbij : #P_lt = #P_gt := Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ mem_filter.mpr ⟨mem_product.mpr (mem_product.mp (mem_filter.mp hp).1).symm,
      (mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp ↦ ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr
      (mem_product.mp (mem_filter.mp hp).1).symm, (mem_filter.mp hp).2⟩, rfl⟩)
  have hdisj : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hle := (card_union_of_disjoint hdisj).symm.trans_le
    ((card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
      (by rw [card_product, hS]))
  have hr : 2 * (#P_lt : ℝ) ≤ (k : ℝ) * (k : ℝ) := by
    exact_mod_cast (show 2 * #P_lt ≤ k * k by omega)
  nlinarith

private lemma card_edges_between_eq_card_interedges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {X Y : Finset (Fin n)} (hdisj : Disjoint X Y) :
    #(G.edgeFinset.filter fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) = #(G.interedges X Y) :=
  Eq.symm <| Finset.card_bij (fun p _ ↦ s(p.1, p.2))
    (fun ⟨u, v⟩ hp ↦ mem_filter.mpr ⟨mem_edgeFinset.mpr (G.mem_interedges_iff.mp hp).2.2,
      u, (G.mem_interedges_iff.mp hp).1, v, (G.mem_interedges_iff.mp hp).2.1, rfl⟩)
    (fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · rfl
      exact (Finset.disjoint_left.mp hdisj
        (G.mem_interedges_iff.mp hp₁).1 (G.mem_interedges_iff.mp hp₂).2.1).elim)
    (fun e he ↦ by
      rcases mem_filter.mp he with ⟨heG, u, hu, v, hv, rfl⟩
      exact ⟨(u, v), G.mem_interedges_iff.mpr ⟨hu, hv, G.mem_edgeSet.mp (mem_edgeFinset.mp heG)⟩,
        rfl⟩)

private lemma card_edges_within_le_half_sq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    (#(G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∈ S, e = s(u, v)) : ℝ) ≤ (S.card : ℝ) ^ 2 / 2 := by
  let E_S := G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∈ S, e = s(u, v)
  let P_S := (S ×ˢ S).filter fun p ↦ p.1 < p.2
  have hinj : ∀ e ∈ E_S, ∃ p ∈ P_S, s(p.1, p.2) = e := fun e he ↦ by
    rcases mem_filter.mp he with ⟨heG, u, hu, v, hv, rfl⟩
    rcases lt_or_gt_of_ne (G.mem_edgeSet.mp (mem_edgeFinset.mp heG)).ne with hlt | hgt
    · exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hlt⟩, rfl⟩
    · exact ⟨(v, u), mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, hgt⟩, Sym2.eq_swap⟩
  let f : E_S → P_S := fun e ↦ ⟨(hinj e.1 e.2).choose, (hinj e.1 e.2).choose_spec.1⟩
  have hfinj : Function.Injective f := fun e₁ e₂ hEq ↦ Subtype.ext
    ((hinj e₁.1 e₁.2).choose_spec.2.symm.trans ((congrArg (fun p ↦ s(p.1, p.2))
      (congrArg Subtype.val hEq)).trans (hinj e₂.1 e₂.2).choose_spec.2))
  have hle : (#E_S : ℝ) ≤ (#P_S : ℝ) := by
    exact_mod_cast (by simpa using Fintype.card_le_of_injective f hfinj : #E_S ≤ #P_S)
  exact hle.trans (card_lt_pairs_le_half_sq S rfl)

private lemma card_biUnion_le_mul {ι β : Type*} [DecidableEq β] (S : Finset ι) (F : ι → Finset β)
    {B : ℝ} (hF : ∀ i ∈ S, (#(F i) : ℝ) ≤ B) : (#(S.biUnion F) : ℝ) ≤ (#S : ℝ) * B := by
  have h1 : (#(S.biUnion F) : ℝ) ≤ ∑ i ∈ S, (#(F i) : ℝ) := by exact_mod_cast card_biUnion_le
  exact h1.trans ((sum_le_sum hF).trans_eq (by rw [sum_const, nsmul_eq_mul]))

private lemma dense_pair_deficit_le {d ε : ℝ} {ℓ ℓ' q : ℕ}
    (hε : 0 < ε) (hε1 : ε < 1) (hd1 : d ≤ 1) (hd7 : 7 * ε < d)
    (hℓ'gt : (1 - ε) * (ℓ : ℝ) < (ℓ' : ℝ)) (hq : (d - 7 * ε) * (ℓ' : ℝ) ≤ (q : ℝ)) :
    d * (ℓ : ℝ) ^ 2 - (q : ℝ) * (ℓ' : ℝ) ≤ 10 * ε * (ℓ : ℝ) ^ 2 := by
  have hsq : ((1 - ε) * (ℓ : ℝ)) ^ 2 ≤ (ℓ' : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hℓ'gt.le 2
  have h1 : (d - 7 * ε) * ((1 - ε) * (ℓ : ℝ)) ^ 2 ≤ (q : ℝ) * (ℓ' : ℝ) := by
    calc (d - 7 * ε) * ((1 - ε) * (ℓ : ℝ)) ^ 2 ≤ ((d - 7 * ε) * (ℓ' : ℝ)) * (ℓ' : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ d - 7 * ε by linarith)]
      _ ≤ (q : ℝ) * (ℓ' : ℝ) := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)
  have hexp : d * (ℓ : ℝ) ^ 2 - (d - 7 * ε) * ((1 - ε) * (ℓ : ℝ)) ^ 2 =
      (7 + 2 * d - d * ε - 14 * ε + 7 * ε ^ 2) * ε * (ℓ : ℝ) ^ 2 := by ring
  have hcoef : 7 + 2 * d - d * ε - 14 * ε + 7 * ε ^ 2 ≤ 10 := by
    nlinarith [mul_nonneg (show 0 ≤ d by linarith) hε.le,
      mul_nonneg (show 0 ≤ 2 - ε by linarith) hε.le]
  linarith [hexp ▸ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef hε.le) (sq_nonneg (ℓ : ℝ))]

private structure DensePairSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ε : ℝ) (ℓ : ℕ) (X Y : Finset (Fin n)) where
  (subgraph : SimpleGraph (Fin n)) (leftSub rightSub : Finset (Fin n)) (deg : ℕ)
  (le_graph : subgraph ≤ G) (left_subset : leftSub ⊆ X) (right_subset : rightSub ⊆ Y)
  (card_gt : (1 - ε) * (ℓ : ℝ) < (leftSub.card : ℝ))
  (card_edges_eq : subgraph.edgeSet.ncard = deg * leftSub.card)
  bip : ∀ u v, subgraph.Adj u v → (u ∈ leftSub ∧ v ∈ rightSub) ∨ (u ∈ rightSub ∧ v ∈ leftSub)
  deg_ge : ((G.edgeDensity X Y : ℝ) - 7 * ε) * (leftSub.card : ℝ) ≤ (deg : ℝ)
  intervalColorable : subgraph.IsIntervalColorable

private noncomputable def chooseDensePairSubgraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {ε : ℝ} {ℓ : ℕ} {X Y : Finset (Fin n)}
    (hε : 0 < ε) (hdisj : Disjoint X Y) (hX : X.card = ℓ) (hY : Y.card = ℓ)
    (hreg : G.IsSparseRegular ε 1 X Y) (hd7 : 7 * ε < (G.edgeDensity X Y : ℝ)) :
    DensePairSubgraph G ε ℓ X Y :=
  Classical.choice <| by
    obtain ⟨X', hX'sub, Y', hY'sub, _, hX'gt, hSR3, hd'lo⟩ :=
      exists_isSuperRegularPair_of_isSparseRegular G hdisj (hX.trans hY.symm) hreg hε (by linarith)
    rw [hX] at hX'gt
    obtain ⟨H, instH, hHG, hbip, hdeg, _, hic⟩ :=
      exists_intervalColorable_kRegular_spanning_subgraph_of_isSuperRegularPair G
        hSR3 (by positivity) (by linarith)
    let q := Nat.ceil (((G.edgeDensity X' Y' : ℝ) - 2 * (3 * ε)) * (X'.card : ℝ))
    have hbw : H.IsBipartiteWith (X' : Set (Fin n)) (Y' : Set (Fin n)) :=
      ⟨Finset.disjoint_coe.mpr (Disjoint.mono hX'sub hY'sub hdisj), fun u v h ↦ hbip u v h⟩
    have hcard_H : H.edgeSet.ncard = q * X'.card := by
      let _ : DecidableRel H.Adj := instH
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset,
        ← isBipartiteWith_sum_degrees_eq_card_edges hbw]
      exact (sum_congr rfl fun v hv ↦ hdeg v (mem_union_left _ hv)).trans
        (by rw [sum_const, smul_eq_mul, mul_comm])
    exact ⟨⟨H, X', Y', q, hHG, hX'sub, hY'sub, hX'gt, hcard_H, hbip,
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans (Nat.le_ceil _), hic⟩⟩

private lemma exists_subgraph_fin_of_diestel {ε γ : ℝ} {m M₀ n : ℕ}
    (hε : 0 < ε) (hε14 : ε < 1 / 14) (hm1 : 1 ≤ m)
    (hγ_budget : 1 / (2 * (m : ℝ)) + (11 + ε / 2) * ε ≤ γ)
    {k ℓ : ℕ} {V₀ : Finset (Fin n)} {parts : Fin k → Finset (Fin n)}
    (hmk : m ≤ k) (hkM₀ : k ≤ M₀) (hcard : ∀ i, (parts i).card = ℓ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hDP : G.DiestelRegularPartition ε V₀ parts) :
    ∃ G' : SimpleGraph (Fin n), G' ≤ G ∧ G'.intervalThickness ≤ max M₀ m ∧
      (G.edgeSet.ncard : ℝ) - (G'.edgeSet.ncard : ℝ) ≤ γ * (n : ℝ) ^ 2 := by
  classical
  rcases hDP with ⟨hdisj0, hdisjp, hcov, _, hne_parts, hV₀, hirr⟩
  have hk_pos : 1 ≤ k := hm1.trans hmk
  have hpart_eq : ∀ {w : Fin n} {a b : Fin k}, w ∈ parts a → w ∈ parts b → a = b :=
    fun ha hb ↦ by by_contra hab; exact Finset.disjoint_left.mp (hdisjp _ _ hab) ha hb
  let pairs : Finset (Fin k × Fin k) := univ.filter fun p ↦ p.1 < p.2
  let denseReg (p : Fin k × Fin k) : Prop := p.1 < p.2 ∧ G.IsSparseRegular ε 1 (parts p.1)
    (parts p.2) ∧ 7 * ε < (G.edgeDensity (parts p.1) (parts p.2) : ℝ)
  let W (p : Fin k × Fin k) (hp : denseReg p) :=
    chooseDensePairSubgraph G hε (hdisjp p.1 p.2 hp.1.ne) (hcard p.1) (hcard p.2) hp.2.1 hp.2.2
  let Gij (p : Fin k × Fin k) : SimpleGraph (Fin n) :=
    if hp : denseReg p then (W p hp).subgraph else ⊥
  have hGij_le : ∀ p, Gij p ≤ G := fun p ↦ by
    dsimp [Gij]; split_ifs with hp
    · exact (W p hp).le_graph
    · exact bot_le
  have hGij_edge : ∀ p u v, (Gij p).Adj u v → ∃ a b, u ∈ parts a ∧ v ∈ parts b ∧
      s(p.1, p.2) = s(a, b) := fun p u v huv ↦ by
    dsimp [Gij] at huv; split_ifs at huv with hp
    · rcases (W p hp).bip u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨p.1, p.2, (W p hp).left_subset hu, (W p hp).right_subset hv, rfl⟩
      · exact ⟨p.2, p.1, (W p hp).right_subset hu, (W p hp).left_subset hv, Sym2.eq_swap⟩
    · exact False.elim huv
  have hGij_col : ∀ p, Gij p = ⊥ ∨ (Gij p).IsIntervalColorable := fun p ↦ by
    dsimp [Gij]; split_ifs with hp
    · exact Or.inr (W p hp).intervalColorable
    · exact Or.inl rfl
  let G' : SimpleGraph (Fin n) := ⨆ p : Fin k × Fin k, Gij p
  have hG'_le : G' ≤ G := iSup_le hGij_le
  obtain ⟨cK, hcK⟩ := exists_isProperEdgeColoring_top_fin hk_pos
  let Gs (s : Fin k) : SimpleGraph (Fin n) :=
    ⨆ p : {p : Fin k × Fin k // ∃ hlt : p.1 < p.2, cK ⟨s(p.1, p.2), hlt.ne⟩ = s}, Gij p.1
  have hGs_col : ∀ s : Fin k, Gs s = ⊥ ∨ (Gs s).IsIntervalColorable := fun s ↦ by
    by_cases hbot : Gs s = ⊥; · exact Or.inl hbot
    refine Or.inr (isIntervalColorable_iSup_of_pairwise_disjoint_support
      (fun p₁ p₂ v hne hv w hw ↦ ?_) (fun p ↦ hGij_col p.1) ?_)
    · rcases p₁ with ⟨⟨i₁, j₁⟩, hlt₁, hc₁⟩; rcases p₂ with ⟨⟨i₂, j₂⟩, hlt₂, hc₂⟩
      obtain ⟨u, hu⟩ := exists_adj_iff_not_isIsolated.mpr hv
      obtain ⟨a₁, _, hva₁, _, hs₁⟩ := hGij_edge (i₁, j₁) v u hu
      obtain ⟨a₂, _, hva₂, _, hs₂⟩ := hGij_edge (i₂, j₂) v w hw
      obtain rfl : a₁ = a₂ := hpart_eq hva₁ hva₂
      let e₁ : (⊤ : SimpleGraph (Fin k)).edgeSet := ⟨s(i₁, j₁), hlt₁.ne⟩
      let e₂ : (⊤ : SimpleGraph (Fin k)).edgeSet := ⟨s(i₂, j₂), hlt₂.ne⟩
      have he_eq : e₁ = e₂ := by
        by_contra he_ne
        have hm1 : a₁ ∈ (e₁ : Sym2 (Fin k)) := by change a₁ ∈ s(i₁, j₁); rw [hs₁]; simp
        have hm2 : a₁ ∈ (e₂ : Sym2 (Fin k)) := by change a₁ ∈ s(i₂, j₂); rw [hs₂]; simp
        exact hcK ⟨he_ne, a₁, hm1, hm2⟩ (hc₁.trans hc₂.symm)
      rcases Sym2.eq_iff.mp (congrArg Subtype.val he_eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact lt_asymm hlt₁ hlt₂
    · by_contra hnone; push Not at hnone; apply hbot
      ext u v; simp only [Gs, iSup_adj, bot_adj, iff_false]
      rintro ⟨p, hp⟩; rw [hnone p] at hp; exact hp
  have hGs_sup : ⨆ s : Fin k, Gs s = G' := by
    ext u v; simp only [Gs, G', iSup_adj]; constructor
    · rintro ⟨_, ⟨p, hp⟩⟩; exact ⟨p.1, hp⟩
    · rintro ⟨p, hp⟩
      have hdense : denseReg p := by
        by_contra hnot; rw [show Gij p = ⊥ from dite_eq_right hnot] at hp; exact hp
      exact ⟨cK ⟨s(p.1, p.2), hdense.1.ne⟩, ⟨⟨p, hdense.1, rfl⟩, hp⟩⟩
  have hGs_disj : Pairwise (fun s₁ s₂ ↦ Disjoint (Gs s₁).edgeSet (Gs s₂).edgeSet) := by
    intro s₁ s₂ hs; rw [Set.disjoint_left]; intro e he₁ he₂
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, iSup_adj] at he₁ he₂
    rcases he₁ with ⟨⟨p₁, hlt₁, hc₁⟩, hp₁⟩; rcases he₂ with ⟨⟨p₂, hlt₂, hc₂⟩, hp₂⟩
    obtain ⟨a₁, b₁, hua₁, hvb₁, hs₁⟩ := hGij_edge p₁ u v hp₁
    obtain ⟨a₂, b₂, hua₂, hvb₂, hs₂⟩ := hGij_edge p₂ u v hp₂
    obtain rfl : a₁ = a₂ := hpart_eq hua₁ hua₂; obtain rfl : b₁ = b₂ := hpart_eq hvb₁ hvb₂
    have he_eq : (⟨s(p₁.1, p₁.2), hlt₁.ne⟩ : (⊤ : SimpleGraph (Fin k)).edgeSet) =
        ⟨s(p₂.1, p₂.2), hlt₂.ne⟩ := Subtype.ext (hs₁.trans hs₂.symm)
    exact hs (hc₁.symm.trans (congrArg cK he_eq |>.trans hc₂))
  have hG'_thick : G'.intervalThickness ≤ max M₀ m :=
    (intervalThickness_le_of_cover_or_bot Gs hGs_col
      (fun _ ↦ iSup_le fun p ↦ le_iSup Gij p.1) hGs_sup hGs_disj).trans
      (hkM₀.trans (le_max_left M₀ m))
  let D := G.edgeFinset \ G'.edgeFinset
  have hcard_diff : (G.edgeSet.ncard : ℝ) - (G'.edgeSet.ncard : ℝ) = (#D : ℝ) := by
    have hsub : G'.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hG'_le
    rw [← G.coe_edgeFinset, ← G'.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset,
      ← Nat.cast_sub (card_le_card hsub), ← card_sdiff_of_subset hsub]
  let E_V0_cross := G.edgeFinset.filter fun e ↦ ∃ u ∈ V₀, ∃ v ∈ univ \ V₀, e = s(u, v)
  let E_in (S : Finset (Fin n)) := G.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∈ S, e = s(u, v)
  let E_pair (p : Fin k × Fin k) :=
    G.edgeFinset.filter fun e ↦ ∃ u ∈ parts p.1, ∃ v ∈ parts p.2, e = s(u, v)
  let E₁ := E_V0_cross ∪ (G.diestelIrregularPairs ε parts).biUnion E_pair
  let E₂ := E_in V₀ ∪ univ.biUnion fun i : Fin k ↦ E_in (parts i)
  let sparseRegPairs := pairs.filter fun p ↦ G.IsSparseRegular ε 1 (parts p.1) (parts p.2) ∧
    (G.edgeDensity (parts p.1) (parts p.2) : ℝ) ≤ 7 * ε
  let denseRegPairs := pairs.filter fun p ↦ G.IsSparseRegular ε 1 (parts p.1) (parts p.2) ∧
    7 * ε < (G.edgeDensity (parts p.1) (parts p.2) : ℝ)
  let E₃ := sparseRegPairs.biUnion E_pair
  let E₄ := denseRegPairs.biUnion fun p ↦ E_pair p \ (Gij p).edgeFinset
  have hclassify_lt : ∀ {i j : Fin k} {e : Sym2 (Fin n)}, i < j → e ∈ E_pair (i, j) →
      e ∉ G'.edgeFinset → e ∈ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := fun {i j e} hij he_ij heNotG' ↦ by
    by_cases hreg : G.IsSparseRegular ε 1 (parts i) (parts j)
    · by_cases hd7 : 7 * ε < (G.edgeDensity (parts i) (parts j) : ℝ)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨(i, j), mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hij⟩, hreg, hd7⟩,
          mem_sdiff.mpr ⟨he_ij, fun h ↦ heNotG' (edgeFinset_mono (le_iSup Gij (i, j)) h)⟩⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨(i, j), mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hij⟩, hreg, le_of_not_gt hd7⟩, he_ij⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨(i, j), mem_diestelIrregularPairs_iff.mpr ⟨hij, hreg⟩, he_ij⟩))))
  have hD_sub : D ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := fun e he ↦ by
    rcases mem_sdiff.mp he with ⟨heG, heNotG'⟩; induction e using Sym2.ind with | _ u v =>
    rcases mem_union.mp (hcov ▸ mem_univ u) with hu0 | hup <;>
      rcases mem_union.mp (hcov ▸ mem_univ v) with hv0 | hvp
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_union_left _ (mem_filter.mpr ⟨heG, u, hu0, v, hv0, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨heG, u, hu0, v, mem_sdiff.mpr ⟨mem_univ v, Finset.disjoint_right.mp hdisj0 hvp⟩, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨heG, v, hv0, u, mem_sdiff.mpr ⟨mem_univ u, Finset.disjoint_right.mp hdisj0 hup⟩,
          Sym2.eq_swap⟩))))
    · rcases mem_biUnion.mp hup with ⟨i, _, hui⟩; rcases mem_biUnion.mp hvp with ⟨j, _, hvj⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hclassify_lt hij (mem_filter.mpr ⟨heG, u, hui, v, hvj, rfl⟩) heNotG'
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_union_right _
          (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨heG, u, hui, v, hvj, rfl⟩⟩))))
      · exact hclassify_lt hji (mem_filter.mpr ⟨heG, v, hvj, u, hui, Sym2.eq_swap⟩) heNotG'
  have hℓ_sq_le : (k : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hkℓ : k * ℓ ≤ n := by
      have hle := card_le_univ (univ.biUnion parts)
      have hsum : ∑ i : Fin k, (parts i).card = k * ℓ := by simp [hcard, sum_const]
      rwa [card_biUnion (fun i _ j _ hij ↦ hdisjp i j hij), hsum, Fintype.card_fin] at hle
    have hkℓ_r : (k : ℝ) * (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkℓ
    calc (k : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 = ((k : ℝ) * (ℓ : ℝ)) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hkℓ_r 2
  have hpairs_r : (#pairs : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
    have heq : pairs = ((univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k))).filter
        fun p ↦ p.1 < p.2 := by ext p; simp [pairs]
    rw [heq]; exact card_lt_pairs_le_half_sq univ (Fintype.card_fin k)
  have hV₀_r : (V₀.card : ℝ) ≤ ε * (n : ℝ) := by simpa using hV₀
  have hinter_sub : ∀ A B : Finset (Fin n), G.interedges A B ⊆ A ×ˢ B := fun _ _ _ hp ↦
    mem_product.mpr ⟨(G.mem_interedges_iff.mp hp).1, (G.mem_interedges_iff.mp hp).2.1⟩
  have hE_pair_le : ∀ p : Fin k × Fin k, p.1 < p.2 → (#(E_pair p) : ℝ) ≤ (ℓ : ℝ) ^ 2 :=
    fun p hp ↦ by
      rw [card_edges_between_eq_card_interedges G (hdisjp p.1 p.2 hp.ne)]
      have hle : #(G.interedges (parts p.1) (parts p.2)) ≤ ℓ * ℓ :=
        (card_le_card (hinter_sub _ _)).trans_eq (by rw [card_product, hcard p.1, hcard p.2])
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr hle)
  have hE_pair_dens : ∀ p : Fin k × Fin k, p.1 < p.2 →
      (#(E_pair p) : ℝ) = (G.edgeDensity (parts p.1) (parts p.2) : ℝ) * (ℓ : ℝ) ^ 2 :=
    fun p hp ↦ by
      rw [card_edges_between_eq_card_interedges G (hdisjp p.1 p.2 hp.ne)]
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr ((hcard p.1) ▸ (hne_parts p.1).card_pos)
      rw [edgeDensity_def, hcard p.1, hcard p.2]; push_cast
      rw [sq, div_mul_cancel₀ _ (mul_ne_zero hℓ_pos.ne' hℓ_pos.ne')]
  have hx₁ : (#E₁ : ℝ) ≤ 2 * ε * (n : ℝ) ^ 2 := by
    have hV0_cross : (#E_V0_cross : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
      rw [card_edges_between_eq_card_interedges G disjoint_sdiff_self_right]
      have h1 : #(G.interedges V₀ (univ \ V₀)) ≤ V₀.card * n :=
        ((card_le_card (hinter_sub V₀ (univ \ V₀))).trans_eq (card_product _ _)).trans
          (Nat.mul_le_mul_left V₀.card ((card_le_univ _).trans_eq (Fintype.card_fin n)))
      have hle : (#(G.interedges V₀ (univ \ V₀)) : ℝ) ≤ (V₀.card : ℝ) * (n : ℝ) := by
        exact_mod_cast h1
      calc (#(G.interedges V₀ (univ \ V₀)) : ℝ) ≤ (ε * (n : ℝ)) * (n : ℝ) :=
            hle.trans (mul_le_mul_of_nonneg_right hV₀_r (Nat.cast_nonneg _))
        _ = ε * (n : ℝ) ^ 2 := by ring
    have hirr_sum : (#((G.diestelIrregularPairs ε parts).biUnion E_pair) : ℝ) ≤
        ε * (n : ℝ) ^ 2 :=
      (card_biUnion_le_mul _ E_pair fun p hp ↦
          hE_pair_le p (mem_diestelIrregularPairs_iff.mp hp).1).trans
        (calc ((G.diestelIrregularPairs ε parts).card : ℝ) * (ℓ : ℝ) ^ 2
            ≤ (ε * (k : ℝ) ^ 2) * (ℓ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hirr (sq_nonneg _)
          _ = ε * ((k : ℝ) ^ 2 * (ℓ : ℝ) ^ 2) := by ring
          _ ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hℓ_sq_le hε.le)
    have hu : (#E₁ : ℝ) ≤ (#E_V0_cross : ℝ) +
        (#((G.diestelIrregularPairs ε parts).biUnion E_pair) : ℝ) := by
      exact_mod_cast card_union_le _ _
    linarith
  have hx₂ : (#E₂ : ℝ) ≤ (ε ^ 2 / 2 + 1 / (2 * (k : ℝ))) * (n : ℝ) ^ 2 := by
    have hV0_in : (#(E_in V₀) : ℝ) ≤ ε ^ 2 / 2 * (n : ℝ) ^ 2 := by
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hV₀_r 2, card_edges_within_le_half_sq G V₀]
    have hparts_in : (#(univ.biUnion fun i : Fin k ↦ E_in (parts i)) : ℝ) ≤
        1 / (2 * (k : ℝ)) * (n : ℝ) ^ 2 := by
      have h1 := card_biUnion_le_mul (univ : Finset (Fin k)) (fun i ↦ E_in (parts i))
        fun i _ ↦ (hcard i) ▸ card_edges_within_le_half_sq G (parts i)
      rw [card_univ, Fintype.card_fin] at h1
      have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      refine h1.trans ?_; rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith [hℓ_sq_le]
    have hu : (#E₂ : ℝ) ≤ (#(E_in V₀) : ℝ) +
        (#(univ.biUnion fun i : Fin k ↦ E_in (parts i)) : ℝ) := by exact_mod_cast card_union_le _ _
    linarith
  have hx₃ : (#E₃ : ℝ) ≤ 7 / 2 * ε * (n : ℝ) ^ 2 := by
    have h1 := card_biUnion_le_mul sparseRegPairs E_pair fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hp_lt, _, hd7⟩
      rw [hE_pair_dens p (mem_filter.mp hp_lt).2]
      exact mul_le_mul_of_nonneg_right hd7 (sq_nonneg _)
    calc (#E₃ : ℝ) ≤ ((k : ℝ) ^ 2 / 2) * (7 * ε * (ℓ : ℝ) ^ 2) := h1.trans
          (mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hpairs_r) (by positivity))
      _ = 7 / 2 * ε * ((k : ℝ) ^ 2 * (ℓ : ℝ) ^ 2) := by ring
      _ ≤ 7 / 2 * ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hℓ_sq_le (by positivity)
  have hx₄ : (#E₄ : ℝ) ≤ 5 * ε * (n : ℝ) ^ 2 := by
    have h1 := card_biUnion_le_mul denseRegPairs (fun p ↦ E_pair p \ (Gij p).edgeFinset)
      fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hp_lt, hreg, hd7⟩
        have hlt : p.1 < p.2 := (mem_filter.mp hp_lt).2
        let wp := W p ⟨hlt, hreg, hd7⟩
        have hH_sub : wp.subgraph.edgeFinset ⊆ E_pair p := fun e he ↦ by
          induction e using Sym2.ind with | _ u v =>
          have hadj : wp.subgraph.Adj u v := wp.subgraph.mem_edgeSet.mp (mem_edgeFinset.mp he)
          rcases wp.bip u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact mem_filter.mpr ⟨mem_edgeFinset.mpr (wp.le_graph hadj),
              u, wp.left_subset hu, v, wp.right_subset hv, rfl⟩
          · exact mem_filter.mpr ⟨mem_edgeFinset.mpr (wp.le_graph hadj),
              v, wp.left_subset hv, u, wp.right_subset hu, Sym2.eq_swap⟩
        have hwp_card : #wp.subgraph.edgeFinset = wp.deg * wp.leftSub.card := by
          rw [← Set.ncard_coe_finset, wp.subgraph.coe_edgeFinset, wp.card_edges_eq]
        rw [show Gij p = wp.subgraph from dite_eq_left ⟨hlt, hreg, hd7⟩,
          card_sdiff_of_subset hH_sub, Nat.cast_sub (card_le_card hH_sub),
          hE_pair_dens p hlt, hwp_card, Nat.cast_mul]
        exact dense_pair_deficit_le hε (by linarith)
          (by exact_mod_cast G.edgeDensity_le_one (parts p.1) (parts p.2)) hd7 wp.card_gt wp.deg_ge
    calc (#E₄ : ℝ) ≤ ((k : ℝ) ^ 2 / 2) * (10 * ε * (ℓ : ℝ) ^ 2) := h1.trans
          (mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hpairs_r) (by positivity))
      _ = 5 * ε * ((k : ℝ) ^ 2 * (ℓ : ℝ) ^ 2) := by ring
      _ ≤ 5 * ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hℓ_sq_le (by positivity)
  have hD_le : (#D : ℝ) ≤ (#E₁ : ℝ) + (#E₂ : ℝ) + (#E₃ : ℝ) + (#E₄ : ℝ) := by
    have h1 := (card_le_card hD_sub).trans (card_union_le _ _)
    exact_mod_cast h1.trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le E₁ E₂) _)) _)
  have hk_inv : 1 / (2 * (k : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hmk_r : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨G', hG'_le, hG'_thick, ?_⟩; rw [hcard_diff]
  calc (#D : ℝ) ≤ (2 * ε + ε ^ 2 / 2 + 1 / (2 * (k : ℝ)) + 7 / 2 * ε + 5 * ε) * (n : ℝ) ^ 2 := by
        nlinarith [hD_le, hx₁, hx₂, hx₃, hx₄]
    _ ≤ (1 / (2 * (m : ℝ)) + (11 + ε / 2) * ε) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ γ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hγ_budget (sq_nonneg _)

/-- **Bounded-thickness dense subgraph approximation**: for every `γ` with `0 < γ < 1 / 2`, there
exists `M : ℕ` such that every finite simple graph `G` contains a subgraph `G' ≤ G` with
`G'.intervalThickness ≤ M` and `(G.edgeSet.ncard : ℝ) - (G'.edgeSet.ncard : ℝ) ≤ γ * |V|^2`. -/
theorem exists_subgraph_intervalThickness_le_and_edge_diff_le {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    ∃ M : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.intervalThickness ≤ M ∧
        (G.edgeSet.ncard : ℝ) - (G'.edgeSet.ncard : ℝ) ≤ γ * (Nat.card V : ℝ) ^ 2 := by
  let ε : ℝ := min (γ / 24) (1 / 16); let m : ℕ := Nat.ceil (1 / γ) + 1
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_γ : ε ≤ γ / 24 := min_le_left _ _; have hε_16 : ε ≤ 1 / 16 := min_le_right _ _
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hγ_budget : 1 / (2 * (m : ℝ)) + (11 + ε / 2) * ε ≤ γ := by
    have hm_ge : 1 / γ ≤ (m : ℝ) := by
      have hm_cast : (m : ℝ) = (Nat.ceil (1 / γ) : ℝ) + 1 := by simp [m]
      linarith [Nat.le_ceil (1 / γ)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h1m : 1 / (2 * (m : ℝ)) ≤ γ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [(div_le_iff₀' hγ₀).mp hm_ge]
    nlinarith
  obtain ⟨M₀, hM₀⟩ := exists_diestelRegularPartition_partition.{0} hε m
  refine ⟨max M₀ m, fun {V} _ G ↦ ?_⟩
  let n : ℕ := Nat.card V; rcases lt_or_ge n m with hsmall | hlarge
  · exact ⟨G, le_rfl, (intervalThickness_le_card_of_finite G).trans
      (hsmall.le.trans (le_max_right M₀ m)), by rw [sub_self]; positivity⟩
  · let _ : Fintype V := Fintype.ofFinite V; classical
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_eq_nat_card])
    let G₀ : SimpleGraph (Fin n) := G.comap e.symm
    obtain ⟨k, ℓ, V₀, parts, hmk, hkM₀, hcard, hDP⟩ := hM₀ G₀ (by simpa using hlarge)
    obtain ⟨G₀', hG₀'_le, hG₀'_thick, hG₀'_diff⟩ :=
      exists_subgraph_fin_of_diestel hε (by linarith) hm1 hγ_budget hmk hkM₀ hcard G₀ hDP
    let G' : SimpleGraph V := G₀'.comap e
    let hiso : G ≃g G₀ := ⟨e, fun {u v} ↦ by simp [G₀]⟩
    let hiso' : G' ≃g G₀' := ⟨e, fun {u v} ↦ Iff.rfl⟩
    have hncard : ∀ {H : SimpleGraph V} {H₀ : SimpleGraph (Fin n)} [DecidableRel H.Adj]
        [DecidableRel H₀.Adj], (H ≃g H₀) → H.edgeSet.ncard = H₀.edgeSet.ncard :=
      fun {H H₀} _ _ h ↦ by
        rw [← H.coe_edgeFinset, ← H₀.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        exact h.card_edgeFinset_eq
    exact ⟨G', fun u v huv ↦ by simpa [G₀] using hG₀'_le huv,
      hiso'.intervalThickness_eq.trans_le hG₀'_thick, by rwa [hncard hiso, hncard hiso']⟩

/-- For every `ε > 0`, there exists `N : ℕ` such that every finite simple graph `G` on `n ≥ N`
vertices satisfies `(G.intervalThickness : ℝ) ≤ ε * n`. -/
theorem forall_large_card_intervalThickness_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V), N ≤ Nat.card V →
      (G.intervalThickness : ℝ) ≤ ε * (Nat.card V : ℝ) := by
  let γ : ℝ := min (1 / 4) ((ε / 2) ^ 2)
  have hγ₀ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ₁ : γ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hsqrt_γ : 2 * Real.sqrt γ ≤ ε := by
    have hle := Real.sqrt_le_sqrt (min_le_right (1 / 4) ((ε / 2) ^ 2))
    rw [Real.sqrt_sq (by positivity)] at hle; linarith
  obtain ⟨M, hM⟩ := exists_subgraph_intervalThickness_le_and_edge_diff_le.{u} hγ₀ hγ₁
  refine ⟨Nat.ceil (((M : ℝ) + 1) / Real.sqrt γ), fun {V} _ G hN ↦ ?_⟩
  let _ : Fintype V := Fintype.ofFinite V; classical
  let n : ℕ := Nat.card V; obtain ⟨G', hG'_le, hG'_thick, hdiff⟩ := hM G; let G'' := G \ G'
  have hdisj : Disjoint G'.edgeSet G''.edgeSet := Set.disjoint_left.mpr fun e he' he'' ↦ by
    induction e using Sym2.ind with | _ u v => rw [mem_edgeSet] at he' he''; exact he''.2 he'
  have hG''_edges : (G''.edgeSet.ncard : ℝ) ≤ γ * (n : ℝ) ^ 2 := by
    have hsub : G'.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hG'_le
    rw [← G''.coe_edgeFinset, Set.ncard_coe_finset, edgeFinset_sdiff, card_sdiff_of_subset hsub,
      Nat.cast_sub (card_le_card hsub), ← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
      G.coe_edgeFinset, G'.coe_edgeFinset]; exact hdiff
  have hG''_thick : (G''.intervalThickness : ℝ) ≤ Real.sqrt γ * (n : ℝ) + 1 := by
    have h1 := Nat.cast_le (α := ℝ).mpr (G''.intervalThickness_le_arboricity.trans
      (PaperLib.SimpleGraph.arboricity_le_ceil_sqrt_half_ncard_edgeSet G''))
    have hsqrt_le : Real.sqrt ((G''.edgeSet.ncard : ℝ) / 2) ≤ Real.sqrt γ * (n : ℝ) := by
      have hdiv : (G''.edgeSet.ncard : ℝ) / 2 ≤ γ * (n : ℝ) ^ 2 := by
        linarith [show (0 : ℝ) ≤ (G''.edgeSet.ncard : ℝ) by positivity]
      exact (Real.sqrt_le_sqrt hdiv).trans_eq
        (by rw [Real.sqrt_mul hγ₀.le, Real.sqrt_sq (Nat.cast_nonneg n)])
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg ((G''.edgeSet.ncard : ℝ) / 2))]
  have hG_add : (G.intervalThickness : ℝ) ≤
      (G'.intervalThickness : ℝ) + (G''.intervalThickness : ℝ) := by
    exact_mod_cast (sup_sdiff_cancel_right hG'_le ▸ intervalThickness_le_add_of_disjoint hdisj)
  have hM1_le : (M : ℝ) + 1 ≤ Real.sqrt γ * (n : ℝ) := by
    linarith [(div_le_iff₀ (Real.sqrt_pos.mpr hγ₀)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN))]
  have hG'_r : (G'.intervalThickness : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hG'_thick
  exact (by linarith : (G.intervalThickness : ℝ) ≤ 2 * Real.sqrt γ * (n : ℝ)).trans
    (mul_le_mul_of_nonneg_right hsqrt_γ (Nat.cast_nonneg n))

/-- For every `ε > 0`, eventually for large `n`, `(maxIntervalThickness n : ℝ) ≤ ε * n`. -/
theorem eventually_maxIntervalThickness_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (maxIntervalThickness n : ℝ) ≤ ε * (n : ℝ) := by
  obtain ⟨N, hN⟩ := forall_large_card_intervalThickness_le_mul.{0} hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨G, hG⟩ := le_maxIntervalThickness_iff.mp (le_refl (maxIntervalThickness n))
  exact (Nat.cast_le.mpr hG).trans (by simpa using hN G (by simpa using hn))

/-- **Main asymptotic bound (`θ(n) = o(n)`)**: the extremal interval thickness over `n`-vertex
simple graphs is sublinear in `n`, i.e.,
`(fun n : ℕ ↦ (maxIntervalThickness n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))`. -/
theorem maxIntervalThickness_isLittleO :
    (fun n : ℕ ↦ (maxIntervalThickness n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [eventually_maxIntervalThickness_le_mul hε] with n hn
  rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]

end Papers.arxiv_2205_05947
