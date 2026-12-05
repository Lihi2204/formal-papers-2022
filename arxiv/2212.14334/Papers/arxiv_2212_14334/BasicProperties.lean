module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Łącki, Vahab Mirrokni, Christian
   Sohler, "Constant Approximation for Normalized Modularity and Associations Clustering",
   arXiv:2212.14334, https://arxiv.org/abs/2212.14334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14334.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Properties of the Clustering Objective

This module formalizes Section 2 (`lem:interpol`, `lem:interpolate`, and Theorem `thm:ub`) of
Jakub Łącki, Vahab Mirrokni, and Christian Sohler, *Constant Approximation for Normalized
Modularity and Associations Clustering* (`arXiv:2212.14334`).

## Main definitions

- `edgeCard`: classical number of edges `|E(G)|`.
- `minVertexWeight`: minimum vertex weight `min_{v ∈ V} w(v)`.
- `invMaxDegWeight`: edge weight `W(u, v) = 1 / max(deg(u), deg(v))` from Theorem `thm:ub`.
- `forestWeight`, `IsSpanningForest`, `maxSpanningForestWeight`: spanning forest weight `M`.

## Main results

- `unique_max_clusteringQuality_of_lt_neg_bound` and `unique_max_clusteringQuality_of_gt_bound`:
  Lemma 1 (`lem:interpol`, `main.tex:240-254`).
- `unique_max_clusteringQualityDeg_of_le_neg_one` and
  `unique_max_clusteringQualityDeg_of_ge_one`: Lemma 2 (`lem:interpolate`, `main.tex:258-291`).
- `maxSpanningForest_bounds_optQualityDeg`: Theorem `thm:ub` (`main.tex:295-302`, proof
  `main.tex:660-699`), `M / (3 √n) - 1/3 ≤ Q^0(Opt_G) ≤ 2 M`.
-/

public section

namespace Papers.arxiv_2212_14334

open Finset SimpleGraph

section GeneralInterpolation

variable {V : Type*} [Fintype V]

/-- Classical edge count `|E(G)|` of a finite simple graph. -/
noncomputable def edgeCard (G : SimpleGraph V) : ℕ := by
  classical
  exact G.edgeFinset.card

/-- `edgeCard G` equals `G.edgeFinset.card` for any decidable adjacency instance. -/
lemma edgeCard_eq_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCard G = G.edgeFinset.card := by
  classical
  unfold edgeCard
  congr 1
  ext e
  simp

/-- Minimum vertex weight `min_{v ∈ V} w(v)` on a nonempty finite vertex set. -/
def minVertexWeight [Nonempty V] (w : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty w

/-- Every vertex weight is at least `minVertexWeight w`. -/
lemma minVertexWeight_le [Nonempty V] (w : V → ℝ) (v : V) :
    minVertexWeight w ≤ w v :=
  Finset.inf'_le w (Finset.mem_univ v)

/-- Under positive vertex weights, `minVertexWeight w > 0`. -/
lemma minVertexWeight_pos [Nonempty V] {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    0 < minVertexWeight w :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ ↦ hw v

/-- If `𝒞 ≠ indiscreteClustering V` on a nonempty vertex set, then `2 ≤ |𝒞|`. -/
lemma two_le_card_parts_of_ne_indiscrete [DecidableEq V] [Nonempty V]
    {𝒞 : Clustering V} (hne : 𝒞 ≠ indiscreteClustering V) :
    2 ≤ 𝒞.parts.card := by
  by_contra hlt
  have hle : 𝒞.parts.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hemp : 𝒞.parts = ∅ := Finset.card_eq_zero.mp h0
    have hu := 𝒞.biUnion_parts
    rw [hemp, Finset.biUnion_empty] at hu
    exact Finset.univ_nonempty.ne_empty hu.symm
  · obtain ⟨C, hC⟩ := Finset.card_eq_one.mp h1
    have hu := 𝒞.biUnion_parts
    rw [hC, Finset.singleton_biUnion, id_eq] at hu
    apply hne
    ext D
    rw [hC, indiscreteClustering_parts, hu]

/-- If `𝒞 ≠ singletonClustering V`, then `|𝒞| < |V|`. -/
lemma card_parts_lt_card_of_ne_singleton [DecidableEq V]
    {𝒞 : Clustering V} (hne : 𝒞 ≠ singletonClustering V) :
    𝒞.parts.card < Fintype.card V := by
  have hle : 𝒞.parts.card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using 𝒞.card_parts_le_card
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hsum : ∑ C ∈ 𝒞.parts, C.card = ∑ _C ∈ 𝒞.parts, (1 : ℕ) := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, heq]
    simpa [Finset.card_univ] using 𝒞.sum_card_parts
  have hcard1 : ∀ C ∈ 𝒞.parts, C.card = 1 := by
    intro C hC
    by_contra hne1
    have hge1 : ∀ D ∈ 𝒞.parts, 1 ≤ D.card := fun D hD ↦
      Finset.card_pos.mpr (𝒞.nonempty_of_mem_parts hD)
    have hgt1 : 1 < C.card := lt_of_le_of_ne (hge1 C hC) (Ne.symm hne1)
    have hlt := Finset.sum_lt_sum hge1 ⟨C, hC, hgt1⟩
    omega
  ext C
  rw [singletonClustering_parts, Finset.mem_map]
  constructor
  · intro hC
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hcard1 C hC)
    exact ⟨v, Finset.mem_univ v, rfl⟩
  · rintro ⟨v, _, rfl⟩
    obtain ⟨D, hD, hvD⟩ := 𝒞.exists_mem (Finset.mem_univ v)
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (hcard1 D hD)
    rw [Finset.mem_singleton] at hvD
    subst hvD
    exact hD

/-- Upper bound `Q_w^0(𝒞) ≤ 2 |E| / min_{v ∈ V} w(v)` from the proof of Lemma 1 (`lem:interpol`). -/
theorem clusteringQuality_zero_le_two_mul_edgeCard_div_minWeight [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v) (𝒞 : Clustering V) :
    clusteringQuality G w 0 𝒞 ≤ 2 * (edgeCard G : ℝ) / minVertexWeight w := by
  classical
  have hm_pos : 0 < minVertexWeight w := minVertexWeight_pos hw
  have hterm : ∀ C ∈ 𝒞.parts,
      clusterQuality G w C ≤ 2 * ((innerEdges G C).card : ℝ) / minVertexWeight w := by
    intro C hC
    rw [clusterQuality_eq]
    obtain ⟨v, hv⟩ := 𝒞.nonempty_of_mem_parts hC
    have hwC : minVertexWeight w ≤ weightSum w C :=
      (minVertexWeight_le w v).trans (by
        rw [← weightSum_singleton w v]
        exact weightSum_mono hw (Finset.singleton_subset_iff.mpr hv))
    exact div_le_div_of_nonneg_left (by positivity) hm_pos hwC
  calc
    clusteringQuality G w 0 𝒞
        = ∑ C ∈ 𝒞.parts, clusterQuality G w C := clusteringQuality_zero_eq G w 𝒞
    _ ≤ ∑ C ∈ 𝒞.parts, 2 * ((innerEdges G C).card : ℝ) / minVertexWeight w :=
          Finset.sum_le_sum hterm
    _ = 2 * (∑ C ∈ 𝒞.parts, ((innerEdges G C).card : ℝ)) / minVertexWeight w := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ 2 * (edgeCard G : ℝ) / minVertexWeight w := by
          apply div_le_div_of_nonneg_right _ hm_pos.le
          have hsum_nat : ∑ C ∈ 𝒞.parts, (innerEdges G C).card ≤ edgeCard G := by
            rw [edgeCard_eq_card_edgeFinset]
            exact sum_card_innerEdges_clustering_le G 𝒞
          have hsum_real :
              (∑ C ∈ 𝒞.parts, ((innerEdges G C).card : ℝ)) ≤ (edgeCard G : ℝ) := by
            exact_mod_cast hsum_nat
          linarith

/-- Lemma 1(a) (`lem:interpol`, `main.tex:240-254`): for `λ < -2|E| / min_v w(v)`, the
single-cluster clustering `{V}` strictly maximizes `Q_w^λ`. -/
theorem unique_max_clusteringQuality_of_lt_neg_bound [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v) {lam : ℝ}
    (hlam : lam < -(2 * (edgeCard G : ℝ) / minVertexWeight w))
    {𝒞 : Clustering V} (hne : 𝒞 ≠ indiscreteClustering V) :
    clusteringQuality G w lam 𝒞 < clusteringQuality G w lam (indiscreteClustering V) := by
  have hM_nonneg : 0 ≤ 2 * (edgeCard G : ℝ) / minVertexWeight w :=
    div_nonneg (by positivity) (minVertexWeight_pos hw).le
  have hk2 : 2 ≤ 𝒞.parts.card := two_le_card_parts_of_ne_indiscrete hne
  have hk_real : (2 : ℝ) ≤ (𝒞.parts.card : ℝ) := by exact_mod_cast hk2
  have hQ0 := clusteringQuality_zero_le_two_mul_edgeCard_div_minWeight G hw 𝒞
  have hQ0_ind : 0 ≤ clusteringQuality G w 0 (indiscreteClustering V) :=
    clusteringQuality_zero_nonneg G hw (indiscreteClustering V)
  rw [clusteringQuality_eq_mul_card_add_zero G w lam 𝒞,
    clusteringQuality_eq_mul_card_add_zero G w lam (indiscreteClustering V),
    indiscreteClustering_card_parts]
  have hlam_neg : lam < 0 := by linarith
  have hmul : lam * (𝒞.parts.card : ℝ) ≤ lam * 2 := by nlinarith
  norm_num
  linarith

/-- Lemma 1(a) uniqueness corollary: `𝒞` attains `optQuality G w lam` iff
`𝒞 = indiscreteClustering V`. -/
theorem clusteringQuality_eq_opt_iff_of_lt_neg_bound [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v) {lam : ℝ}
    (hlam : lam < -(2 * (edgeCard G : ℝ) / minVertexWeight w)) (𝒞 : Clustering V) :
    clusteringQuality G w lam 𝒞 = optQuality G w lam ↔ 𝒞 = indiscreteClustering V := by
  constructor
  · intro heq
    by_contra hne
    have hlt := unique_max_clusteringQuality_of_lt_neg_bound G hw hlam hne
    have hle := clusteringQuality_le_optQuality G w lam (indiscreteClustering V)
    linarith
  · rintro rfl
    obtain ⟨𝒞opt, hopt⟩ := exists_optClustering G w lam
    by_cases h : 𝒞opt = indiscreteClustering V
    · rw [← h, hopt]
    · exfalso
      have hlt := unique_max_clusteringQuality_of_lt_neg_bound G hw hlam h
      have hle := clusteringQuality_le_optQuality G w lam (indiscreteClustering V)
      linarith

/-- Lemma 1(b) (`lem:interpol`, `main.tex:240-254`): for `λ > 2|E| / min_v w(v)`, the
all-singletons clustering strictly maximizes `Q_w^λ`. -/
theorem unique_max_clusteringQuality_of_gt_bound [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v) {lam : ℝ}
    (hlam : 2 * (edgeCard G : ℝ) / minVertexWeight w < lam)
    {𝒞 : Clustering V} (hne : 𝒞 ≠ singletonClustering V) :
    clusteringQuality G w lam 𝒞 < clusteringQuality G w lam (singletonClustering V) := by
  have hM_nonneg : 0 ≤ 2 * (edgeCard G : ℝ) / minVertexWeight w :=
    div_nonneg (by positivity) (minVertexWeight_pos hw).le
  have hk_lt : 𝒞.parts.card < Fintype.card V := card_parts_lt_card_of_ne_singleton hne
  have hk_real : (𝒞.parts.card : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hk_lt
  have hQ0 := clusteringQuality_zero_le_two_mul_edgeCard_div_minWeight G hw 𝒞
  rw [clusteringQuality_eq_mul_card_add_zero G w lam 𝒞, clusteringQuality_singletonClustering]
  have hlam_pos : 0 < lam := by linarith
  have hmul : lam * ((𝒞.parts.card : ℝ) + 1) ≤ lam * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_left hk_real hlam_pos.le
  linarith

/-- Lemma 1(b) uniqueness corollary: `𝒞` attains `optQuality G w lam` iff
`𝒞 = singletonClustering V`. -/
theorem clusteringQuality_eq_opt_iff_of_gt_bound [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v) {lam : ℝ}
    (hlam : 2 * (edgeCard G : ℝ) / minVertexWeight w < lam) (𝒞 : Clustering V) :
    clusteringQuality G w lam 𝒞 = optQuality G w lam ↔ 𝒞 = singletonClustering V := by
  constructor
  · intro heq
    by_contra hne
    have hlt := unique_max_clusteringQuality_of_gt_bound G hw hlam hne
    have hle := clusteringQuality_le_optQuality G w lam (singletonClustering V)
    linarith
  · rintro rfl
    obtain ⟨𝒞opt, hopt⟩ := exists_optClustering G w lam
    by_cases h : 𝒞opt = singletonClustering V
    · rw [← h, hopt]
    · exfalso
      have hlt := unique_max_clusteringQuality_of_gt_bound G hw hlam h
      have hle := clusteringQuality_le_optQuality G w lam (singletonClustering V)
      linarith

end GeneralInterpolation

section DegreeInterpolation

variable {V : Type*} [Fintype V]

/-- A connected finite graph with at least 2 vertices has no isolated vertices. -/
lemma connected_noIsolatedVertices {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : NoIsolatedVertices G := by
  rw [noIsolatedVertices_iff]
  intro v
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ u _ hadj _ => exact ⟨u, hadj⟩

/-- In a connected graph, any proper nonempty vertex subset has at least one boundary edge. -/
lemma connected_outEdges_nonempty {G : SimpleGraph V} (hconn : G.Connected)
    {C : Finset V} (hne : C.Nonempty) (hproper : C ≠ Finset.univ) :
    (outEdges G C).Nonempty := by
  obtain ⟨u, hu⟩ := hne
  have hex : ∃ v : V, v ∉ C := by
    by_contra hall
    push Not at hall
    apply hproper
    ext x
    simp [hall x]
  obtain ⟨v, hv⟩ := hex
  obtain ⟨p⟩ := hconn u v
  obtain ⟨d, _, hfst, hsnd⟩ := p.exists_boundary_dart (C : Set V) hu hv
  refine ⟨s(d.fst, d.snd), (mem_outEdges_mk_iff G C d.fst d.snd).mpr ⟨d.adj, Or.inl ⟨hfst, hsnd⟩⟩⟩

/-- For a singleton cluster `{v}`, `|E_out({v})| = deg_G(v)`. -/
lemma outEdges_singleton_card (G : SimpleGraph V) (v : V) :
    (outEdges G {v}).card = vertexDeg G v := by
  have h := volume_eq_two_mul_innerEdges_add_outEdges G {v}
  rw [innerEdges_singleton, Finset.card_empty, mul_zero, zero_add, volume_singleton] at h
  exact h.symm

/-- `NCut` of the single-cluster clustering `{V}` is `0`. -/
lemma normCut_indiscrete [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    normCut G (indiscreteClustering V) = 0 := by
  rw [normCut_eq, indiscreteClustering_parts, Finset.sum_singleton, outEdges_univ]
  simp

/-- Lemma 2(a) (`lem:interpolate`, `main.tex:258-291`): on a connected graph with `|V| ≥ 3`
and `λ ≤ -1`, the single-cluster clustering `{V}` strictly maximizes `Q^λ`. -/
theorem unique_max_clusteringQualityDeg_of_le_neg_one [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {lam : ℝ} (hlam : lam ≤ -1) {𝒞 : Clustering V}
    (hne : 𝒞 ≠ @indiscreteClustering V _ _ hconn.nonempty) :
    clusteringQualityDeg G lam 𝒞 <
      clusteringQualityDeg G lam (@indiscreteClustering V _ _ hconn.nonempty) := by
  have : Nonempty V := hconn.nonempty
  have hiso : NoIsolatedVertices G := connected_noIsolatedVertices hconn (by omega)
  have hk2 : 2 ≤ 𝒞.parts.card := two_le_card_parts_of_ne_indiscrete hne
  have hk_real : (1 : ℝ) ≤ (𝒞.parts.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ 𝒞.parts.card)
  rw [clusteringQualityDeg_eq_sub_normCut G hiso lam 𝒞,
    clusteringQualityDeg_eq_sub_normCut G hiso lam (indiscreteClustering V),
    indiscreteClustering_card_parts, normCut_indiscrete]
  have hncut_pos : 0 < normCut G 𝒞 := by
    rw [normCut_eq]
    refine Finset.sum_pos (fun C hC ↦ ?_) (Finset.card_pos.mp (by omega))
    have hproper : C ≠ Finset.univ := by
      intro hCuniv
      have hcard_lt : 1 < 𝒞.parts.card := by omega
      obtain ⟨D, hD, hDC⟩ := Finset.exists_mem_ne hcard_lt C
      obtain ⟨v, hvD⟩ := 𝒞.nonempty_of_mem_parts hD
      have hdisj := 𝒞.supIndep.pairwiseDisjoint hD hC hDC
      exact Finset.disjoint_left.mp hdisj hvD (hCuniv ▸ Finset.mem_univ v)
    have hout_pos : 0 < (outEdges G C).card :=
      Finset.card_pos.mpr (connected_outEdges_nonempty hconn (𝒞.nonempty_of_mem_parts hC) hproper)
    have hvol_pos : 0 < volume G C := volume_pos hiso (𝒞.nonempty_of_mem_parts hC)
    positivity
  have hmul : (lam + 1) * (𝒞.parts.card : ℝ) ≤ (lam + 1) * 1 := by nlinarith
  norm_num
  linarith

/-- Strict upper bound `Q^1(𝒞) < |V|` for every non-singleton clustering on a connected graph
with `|V| ≥ 3`. -/
private lemma clusteringQualityDeg_one_lt_card [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {𝒞 : Clustering V} (hne : 𝒞 ≠ singletonClustering V) :
    clusteringQualityDeg G 1 𝒞 < (Fintype.card V : ℝ) := by
  have : Nonempty V := hconn.nonempty
  have hiso : NoIsolatedVertices G := connected_noIsolatedVertices hconn (by omega)
  have hk_lt : 𝒞.parts.card < Fintype.card V := card_parts_lt_card_of_ne_singleton hne
  rw [clusteringQualityDeg_eq_sub_normCut G hiso 1 𝒞]
  by_cases hk1 : 𝒞.parts.card = 1
  · have hind : 𝒞 = indiscreteClustering V := by
      by_contra hne_ind
      have := two_le_card_parts_of_ne_indiscrete hne_ind
      omega
    rw [hind, indiscreteClustering_card_parts, normCut_indiscrete]
    have hcardR : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    norm_num
    linarith
  · have hk_pos : 0 < 𝒞.parts.card := by
      by_contra h0
      have hemp : 𝒞.parts = ∅ := Finset.card_eq_zero.mp (by omega)
      have hu := 𝒞.biUnion_parts
      rw [hemp, Finset.biUnion_empty] at hu
      exact Finset.univ_nonempty.ne_empty hu.symm
    have hk_gt1 : 1 < 𝒞.parts.card := by omega
    let S₁ : Finset (Finset V) := 𝒞.parts.filter (fun C ↦ C.card = 1)
    let S₂ : Finset (Finset V) := 𝒞.parts.filter (fun C ↦ 1 < C.card)
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      simp only [S₁, S₂, Finset.mem_filter] at h1 h2
      omega
    have hunion12 : S₁ ∪ S₂ = 𝒞.parts := by
      ext C
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
      · intro hC
        have hpos : 0 < C.card := Finset.card_pos.mpr (𝒞.nonempty_of_mem_parts hC)
        by_cases h1 : C.card = 1
        · exact Or.inl ⟨hC, h1⟩
        · exact Or.inr ⟨hC, by omega⟩
    have hcard_parts : S₁.card + S₂.card = 𝒞.parts.card := by
      rw [← Finset.card_union_of_disjoint hdisj12, hunion12]
    have hsum_card : S₁.card + 2 * S₂.card ≤ Fintype.card V := by
      have htot : ∑ C ∈ 𝒞.parts, C.card = Fintype.card V := by
        simpa [Finset.card_univ] using 𝒞.sum_card_parts
      rw [← htot, ← hunion12, Finset.sum_union hdisj12]
      have h1 : S₁.card ≤ ∑ C ∈ S₁, C.card := by
        calc
          S₁.card = ∑ _C ∈ S₁, (1 : ℕ) := by simp
          _ ≤ ∑ C ∈ S₁, C.card := Finset.sum_le_sum fun C hC ↦ by
                simp only [S₁, Finset.mem_filter] at hC; omega
      have h2 : 2 * S₂.card ≤ ∑ C ∈ S₂, C.card := by
        calc
          2 * S₂.card = ∑ _C ∈ S₂, (2 : ℕ) := by simp [mul_comm]
          _ ≤ ∑ C ∈ S₂, C.card := Finset.sum_le_sum fun C hC ↦ by
                simp only [S₂, Finset.mem_filter] at hC; omega
      omega
    have hS₂_ne : S₂.Nonempty := by
      by_contra hS₂_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hS₂_emp
      have hS₁_eq : S₁ = 𝒞.parts := by rw [← hunion12, hS₂_emp, Finset.union_empty]
      have htot : ∑ C ∈ 𝒞.parts, C.card = Fintype.card V := by
        simpa [Finset.card_univ] using 𝒞.sum_card_parts
      have htot' : ∑ C ∈ 𝒞.parts, C.card = 𝒞.parts.card := by
        calc
          ∑ C ∈ 𝒞.parts, C.card = ∑ C ∈ 𝒞.parts, (1 : ℕ) :=
            Finset.sum_congr rfl fun C hC ↦ by
              have hC1 : C ∈ S₁ := hS₁_eq ▸ hC
              exact (Finset.mem_filter.mp hC1).2
          _ = 𝒞.parts.card := by simp
      omega
    have hncut_gt : (S₁.card : ℝ) < normCut G 𝒞 := by
      rw [normCut_eq, ← hunion12, Finset.sum_union hdisj12]
      have hS₁_sum : ∑ C ∈ S₁, ((outEdges G C).card : ℝ) / (volume G C : ℝ) = (S₁.card : ℝ) := by
        calc
          ∑ C ∈ S₁, ((outEdges G C).card : ℝ) / (volume G C : ℝ)
              = ∑ _C ∈ S₁, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun C hC ↦ ?_
                obtain ⟨_, hC1⟩ := Finset.mem_filter.mp hC
                obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hC1
                have hvol_pos : (0 : ℝ) < (volume G {v} : ℝ) := by
                  exact_mod_cast volume_pos hiso (Finset.singleton_nonempty v)
                have hout : (outEdges G {v}).card = volume G {v} := by
                  rw [outEdges_singleton_card, volume_singleton]
                rw [hout, div_self hvol_pos.ne']
          _ = (S₁.card : ℝ) := by simp
      have hS₂_pos : 0 < ∑ C ∈ S₂, ((outEdges G C).card : ℝ) / (volume G C : ℝ) := by
        refine Finset.sum_pos (fun C hC ↦ ?_) hS₂_ne
        have hCmem : C ∈ 𝒞.parts := (Finset.mem_filter.mp hC).1
        have hproper : C ≠ Finset.univ := by
          intro hCuniv
          obtain ⟨D, hD, hDC⟩ := Finset.exists_mem_ne hk_gt1 C
          obtain ⟨v, hvD⟩ := 𝒞.nonempty_of_mem_parts hD
          have hdisj := 𝒞.supIndep.pairwiseDisjoint hD hCmem hDC
          exact Finset.disjoint_left.mp hdisj hvD (hCuniv ▸ Finset.mem_univ v)
        have hout_pos : 0 < (outEdges G C).card :=
          Finset.card_pos.mpr
            (connected_outEdges_nonempty hconn (𝒞.nonempty_of_mem_parts hCmem) hproper)
        have hvol_pos : 0 < volume G C := volume_pos hiso (𝒞.nonempty_of_mem_parts hCmem)
        positivity
      linarith
    have hineq_real : 2 * (𝒞.parts.card : ℝ) - (Fintype.card V : ℝ) ≤ (S₁.card : ℝ) := by
      have hineq_nat : 2 * 𝒞.parts.card ≤ Fintype.card V + S₁.card := by omega
      have hR : 2 * (𝒞.parts.card : ℝ) ≤ (Fintype.card V : ℝ) + (S₁.card : ℝ) := by
        exact_mod_cast hineq_nat
      linarith
    linarith

/-- Lemma 2(b) (`lem:interpolate`, `main.tex:258-291`): on a connected graph with `|V| ≥ 3`
and `λ ≥ 1`, the all-singletons clustering strictly maximizes `Q^λ`. -/
theorem unique_max_clusteringQualityDeg_of_ge_one [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {lam : ℝ} (hlam : 1 ≤ lam) {𝒞 : Clustering V}
    (hne : 𝒞 ≠ singletonClustering V) :
    clusteringQualityDeg G lam 𝒞 < clusteringQualityDeg G lam (singletonClustering V) := by
  have hk_lt : 𝒞.parts.card < Fintype.card V := card_parts_lt_card_of_ne_singleton hne
  have hk_le : (𝒞.parts.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hk_lt.le
  have h1 := clusteringQualityDeg_one_lt_card hconn hcard hne
  have hdecomp : clusteringQualityDeg G lam 𝒞 =
      (lam - 1) * (𝒞.parts.card : ℝ) + clusteringQualityDeg G 1 𝒞 := by
    rw [clusteringQualityDeg_eq, clusteringQualityDeg_eq,
      clusteringQuality_eq_mul_card_add_zero, clusteringQuality_eq_mul_card_add_zero G _ 1]
    ring
  have hsing : clusteringQualityDeg G lam (singletonClustering V) = lam * (Fintype.card V : ℝ) := by
    rw [clusteringQualityDeg_eq]
    exact clusteringQuality_singletonClustering G (degWeight G) lam
  rw [hdecomp, hsing]
  nlinarith

/-- Lemma 2(a) uniqueness corollary: for `λ ≤ -1`, `𝒞` attains `optQualityDeg G lam` iff
`𝒞 = indiscreteClustering V`. -/
theorem clusteringQualityDeg_eq_opt_iff_of_le_neg_one [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {lam : ℝ} (hlam : lam ≤ -1) (𝒞 : Clustering V) :
    clusteringQualityDeg G lam 𝒞 = optQualityDeg G lam ↔
      𝒞 = @indiscreteClustering V _ _ hconn.nonempty := by
  have : Nonempty V := hconn.nonempty
  constructor
  · intro heq
    by_contra hne
    have hlt := unique_max_clusteringQualityDeg_of_le_neg_one hconn hcard hlam hne
    have hle : clusteringQualityDeg G lam (indiscreteClustering V) ≤ optQualityDeg G lam := by
      rw [clusteringQualityDeg_eq, optQualityDeg_eq]
      exact clusteringQuality_le_optQuality G (degWeight G) lam (indiscreteClustering V)
    linarith
  · rintro rfl
    obtain ⟨𝒞opt, hopt⟩ := exists_optClustering G (degWeight G) lam
    have hopt' : clusteringQualityDeg G lam 𝒞opt = optQualityDeg G lam := by
      rw [clusteringQualityDeg_eq, optQualityDeg_eq]
      exact hopt
    by_cases h : 𝒞opt = indiscreteClustering V
    · rw [← h]; exact hopt'
    · exfalso
      have hlt := unique_max_clusteringQualityDeg_of_le_neg_one hconn hcard hlam h
      have hle : clusteringQualityDeg G lam (indiscreteClustering V) ≤ optQualityDeg G lam := by
        rw [clusteringQualityDeg_eq, optQualityDeg_eq]
        exact clusteringQuality_le_optQuality G (degWeight G) lam (indiscreteClustering V)
      linarith

/-- Lemma 2(b) uniqueness corollary: for `λ ≥ 1`, `𝒞` attains `optQualityDeg G lam` iff
`𝒞 = singletonClustering V`. -/
theorem clusteringQualityDeg_eq_opt_iff_of_ge_one [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    {lam : ℝ} (hlam : 1 ≤ lam) (𝒞 : Clustering V) :
    clusteringQualityDeg G lam 𝒞 = optQualityDeg G lam ↔ 𝒞 = singletonClustering V := by
  constructor
  · intro heq
    by_contra hne
    have hlt := unique_max_clusteringQualityDeg_of_ge_one hconn hcard hlam hne
    have hle : clusteringQualityDeg G lam (singletonClustering V) ≤ optQualityDeg G lam := by
      rw [clusteringQualityDeg_eq, optQualityDeg_eq]
      exact clusteringQuality_le_optQuality G (degWeight G) lam (singletonClustering V)
    linarith
  · rintro rfl
    obtain ⟨𝒞opt, hopt⟩ := exists_optClustering G (degWeight G) lam
    have hopt' : clusteringQualityDeg G lam 𝒞opt = optQualityDeg G lam := by
      rw [clusteringQualityDeg_eq, optQualityDeg_eq]
      exact hopt
    by_cases h : 𝒞opt = singletonClustering V
    · rw [← h]; exact hopt'
    · exfalso
      have hlt := unique_max_clusteringQualityDeg_of_ge_one hconn hcard hlam h
      have hle : clusteringQualityDeg G lam (singletonClustering V) ≤ optQualityDeg G lam := by
        rw [clusteringQualityDeg_eq, optQualityDeg_eq]
        exact clusteringQuality_le_optQuality G (degWeight G) lam (singletonClustering V)
      linarith

end DegreeInterpolation

section SpanningForestBounds

variable {V : Type*} [Fintype V]

/-- Edge weight `W(u, v) = 1 / max(deg_G(u), deg_G(v))` from Theorem `thm:ub`. -/
noncomputable def invMaxDegWeight (G : SimpleGraph V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ (1 : ℝ) / ((max (vertexDeg G u) (vertexDeg G v) : ℕ) : ℝ),
    fun u v ↦ by dsimp only; rw [max_comm]⟩ e

/-- Evaluation of `invMaxDegWeight` on `s(u, v)`. -/
lemma invMaxDegWeight_mk (G : SimpleGraph V) (u v : V) :
    invMaxDegWeight G s(u, v) = (1 : ℝ) / ((max (vertexDeg G u) (vertexDeg G v) : ℕ) : ℝ) := by
  rfl

/-- `invMaxDegWeight` is always nonnegative. -/
lemma invMaxDegWeight_nonneg (G : SimpleGraph V) (e : Sym2 V) :
    0 ≤ invMaxDegWeight G e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [invMaxDegWeight_mk]
    positivity

/-- Total weight `W(F) = ∑ e ∈ E(F), W(e)` of a subgraph `F` under `invMaxDegWeight G`. -/
noncomputable def forestWeight (G F : SimpleGraph V) : ℝ := by
  classical
  exact ∑ e ∈ F.edgeFinset, invMaxDegWeight G e

/-- Evaluation of `forestWeight` with any decidable adjacency instance on `F`. -/
lemma forestWeight_eq (G F : SimpleGraph V) [DecidableRel F.Adj] :
    forestWeight G F = ∑ e ∈ F.edgeFinset, invMaxDegWeight G e := by
  classical
  unfold forestWeight
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp

/-- A subgraph `F` is a spanning forest of `G` iff `F ≤ G`, `F` is acyclic, and
`F.Reachable = G.Reachable`. -/
def IsSpanningForest (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ F.IsAcyclic ∧ F.Reachable = G.Reachable

/-- Maximum spanning forest weight `M` of `G` with edge weights `W(e) = 1 / max(deg u, deg v)`. -/
noncomputable def maxSpanningForestWeight (G : SimpleGraph V) : ℝ :=
  sSup {r : ℝ | ∃ F : SimpleGraph V, IsSpanningForest G F ∧ forestWeight G F = r}

/-- Every finite graph has a spanning forest attaining `maxSpanningForestWeight G`. -/
theorem exists_maxSpanningForest (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, IsSpanningForest G F ∧ forestWeight G F = maxSpanningForestWeight G := by
  have hfin :
      ({r : ℝ | ∃ F : SimpleGraph V, IsSpanningForest G F ∧ forestWeight G F = r}).Finite := by
    refine (Set.finite_range (forestWeight G)).subset ?_
    rintro r ⟨F, _, rfl⟩
    exact ⟨F, rfl⟩
  obtain ⟨F₀, _, hmax⟩ := G.exists_maximal_isAcyclic_of_le_isAcyclic bot_le isAcyclic_bot
  have hF₀ : IsSpanningForest G F₀ :=
    ⟨hmax.prop.1, hmax.prop.2,
      (SimpleGraph.maximal_isAcyclic_iff_reachable_eq hmax.prop.1 hmax.prop.2).mp hmax⟩
  have hne :
      ({r : ℝ | ∃ F : SimpleGraph V, IsSpanningForest G F ∧ forestWeight G F = r}).Nonempty :=
    ⟨forestWeight G F₀, F₀, hF₀, rfl⟩
  exact Set.Nonempty.csSup_mem hne hfin

/-- Every acyclic subgraph `F ≤ G` has weight at most `maxSpanningForestWeight G`. -/
lemma forestWeight_le_maxSpanningForestWeight {G F : SimpleGraph V}
    (hle : F ≤ G) (hacyc : F.IsAcyclic) :
    forestWeight G F ≤ maxSpanningForestWeight G := by
  classical
  obtain ⟨T, hFT, hmax⟩ := G.exists_maximal_isAcyclic_of_le_isAcyclic hle hacyc
  have hT : IsSpanningForest G T :=
    ⟨hmax.prop.1, hmax.prop.2,
      (SimpleGraph.maximal_isAcyclic_iff_reachable_eq hmax.prop.1 hmax.prop.2).mp hmax⟩
  have hsub : F.edgeFinset ⊆ T.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hFT he
  have hle_T : forestWeight G F ≤ forestWeight G T := by
    unfold forestWeight
    convert Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ invMaxDegWeight_nonneg G e)
  have hfin :
      ({r : ℝ | ∃ H : SimpleGraph V, IsSpanningForest G H ∧ forestWeight G H = r}).Finite := by
    refine (Set.finite_range (forestWeight G)).subset ?_
    rintro r ⟨H, _, rfl⟩
    exact ⟨H, rfl⟩
  exact hle_T.trans (le_csSup hfin.bddAbove ⟨T, hT, rfl⟩)

/-- A graph formed by a collection of edges, all incident to a single center inside each cluster
of a partition, is acyclic. -/
private lemma isAcyclic_of_cluster_stars [DecidableEq V] (𝒞 : Clustering V)
    (center : Finset V → V) {F : SimpleGraph V}
    (hF : ∀ u v : V, F.Adj u v →
      ∃ C ∈ 𝒞.parts, u ∈ C ∧ v ∈ C ∧ (u = center C ∨ v = center C)) :
    F.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  intro v c hcyc
  have hlen3 : 3 ≤ c.length := hcyc.three_le_length
  -- Extract the first three edges of the cycle: v - a - b - ...
  cases c with
  | nil => simp at hlen3
  | @cons _ a _ hva p1 =>
    cases p1 with
    | nil => simp at hlen3
    | @cons _ b _ hab p2 =>
      cases p2 with
      | nil => simp at hlen3
      | @cons _ w _ hbw p3 =>
        obtain ⟨C₁, hC₁, hvC₁, haC₁, hcent₁⟩ := hF v a hva
        obtain ⟨C₂, hC₂, haC₂, hbC₂, hcent₂⟩ := hF a b hab
        obtain ⟨C₃, hC₃, hbC₃, hwC₃, hcent₃⟩ := hF b w hbw
        have hC12 : C₁ = C₂ := 𝒞.eq_of_mem_parts hC₁ hC₂ haC₁ haC₂
        have hC23 : C₂ = C₃ := 𝒞.eq_of_mem_parts hC₂ hC₃ hbC₂ hbC₃
        subst hC12; subst hC23
        have hsupp_nodup : (Walk.cons hab (Walk.cons hbw p3)).support.Nodup := by
          have := hcyc.support_nodup
          simpa using this
        have hne_vb : v ≠ b := by
          intro hvb
          subst hvb
          have hmem : v ∈ (Walk.cons hbw p3).support := by simp
          have := hcyc.ne_nil
          -- In a cycle `v - a - v - ...`, `s(v, a)` appears twice contradicting `edges_nodup`
          have hedg := hcyc.edges_nodup
          simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hedg
          exact hedg.1 (Or.inl (Sym2.eq_swap))
        have hne_aw : a ≠ w := by
          intro haw
          subst haw
          have hedg := hcyc.edges_nodup
          simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hedg
          exact hedg.2.1 (Or.inl (Sym2.eq_swap))
        rcases hcent₁ with rfl | rfl
        · -- `v = center C₁`
          rcases hcent₂ with h1 | h2
          · exact F.ne_of_adj hva h1.symm
          · exact hne_vb h2.symm
        · -- `a = center C₁`
          rcases hcent₃ with h1 | h2
          · exact F.ne_of_adj hab h1.symm
          · exact hne_aw h2.symm

/-- Every cluster `C` contains a vertex `v ∈ C` whose incident star inside `C` has weight at least
`q_deg(C) / 2` under `invMaxDegWeight G`. -/
private lemma exists_heavy_star_in_cluster (G : SimpleGraph V) (C : Finset V) (hC : C.Nonempty) :
    ∃ v ∈ C, ∃ E_star ⊆ innerEdges G C,
      (∀ e ∈ E_star, v ∈ e) ∧
      clusterQuality G (degWeight G) C ≤ 2 * ∑ e ∈ E_star, invMaxDegWeight G e := by
  classical
  by_cases hE : (innerEdges G C).card = 0
  · obtain ⟨v, hv⟩ := hC
    refine ⟨v, hv, ∅, Finset.empty_subset _, by simp, ?_⟩
    rw [clusterQuality_eq, hE]
    simp
  · let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let higher (u v : V) : Prop :=
      vertexDeg G u < vertexDeg G v ∨ (vertexDeg G u = vertexDeg G v ∧ idx u < idx v)
    let inStar (v : V) : Finset (Sym2 V) :=
      (innerEdges G C).filter (fun e ↦ v ∈ e ∧ ∀ u ∈ e, u ≠ v → higher u v)
    have hpart_edge : ∀ e ∈ innerEdges G C, ∃! v ∈ C, e ∈ inStar v := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hxy, hxC, hyC⟩ := (mem_innerEdges_mk_iff G C x y).mp he
        have hne : x ≠ y := G.ne_of_adj hxy
        have hidx_ne : idx x ≠ idx y := fun h ↦ hne (idx.injective h)
        by_cases hxy_hi : higher x y
        · refine ⟨y, ⟨hyC, Finset.mem_filter.mpr
              ⟨he, Sym2.mem_mk_right x y, fun u hu huv ↦ ?_⟩⟩, ?_⟩
          · rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact hxy_hi
            · exact absurd rfl huv
          · rintro z ⟨_, hz⟩
            have hz_mem := (Finset.mem_filter.mp hz).2.1
            have hz_hi := (Finset.mem_filter.mp hz).2.2
            rcases Sym2.mem_iff.mp hz_mem with hzx | hzy
            · exfalso
              have hyx := hz_hi y (Sym2.mem_mk_right x y) (by rw [hzx]; exact hne.symm)
              rw [hzx] at hyx
              rcases hxy_hi with h1 | ⟨h1, h2⟩ <;> rcases hyx with h3 | ⟨h3, h4⟩ <;> omega
            · exact hzy
        · have hyx_hi : higher y x := by
            unfold higher at hxy_hi ⊢
            rcases lt_trichotomy (vertexDeg G x) (vertexDeg G y) with hlt | heq | hgt
            · exact absurd (Or.inl hlt) hxy_hi
            · right
              refine ⟨heq.symm, ?_⟩
              rcases lt_trichotomy (idx x) (idx y) with h1 | h2 | h3
              · exact absurd (Or.inr ⟨heq, h1⟩) hxy_hi
              · exact absurd h2 hidx_ne
              · exact h3
            · exact Or.inl hgt
          refine ⟨x, ⟨hxC, Finset.mem_filter.mpr
              ⟨he, Sym2.mem_mk_left x y, fun u hu huv ↦ ?_⟩⟩, ?_⟩
          · rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact absurd rfl huv
            · exact hyx_hi
          · rintro z ⟨_, hz⟩
            have hz_mem := (Finset.mem_filter.mp hz).2.1
            have hz_hi := (Finset.mem_filter.mp hz).2.2
            rcases Sym2.mem_iff.mp hz_mem with hzx | hzy
            · exact hzx
            · exfalso
              have hxy' := hz_hi x (Sym2.mem_mk_left x y) (by rw [hzy]; exact hne)
              rw [hzy] at hxy'
              exact hxy_hi hxy'
    have hweight_star : ∀ v ∈ C, ∀ e ∈ inStar v,
        invMaxDegWeight G e = 1 / (vertexDeg G v : ℝ) := by
      intro v _ e he
      obtain ⟨he_in, hv_e, hall⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := ((mem_innerEdges_mk_iff G C x y).mp he_in).1
        have hne : x ≠ y := G.ne_of_adj hxy
        rw [invMaxDegWeight_mk]
        rcases Sym2.mem_iff.mp hv_e with hvx | hvy
        · have hyx := hall y (Sym2.mem_mk_right x y) (by rw [hvx]; exact hne.symm)
          have hle : vertexDeg G y ≤ vertexDeg G v := by
            rcases hyx with h1 | ⟨h1, _⟩ <;> omega
          rw [← hvx, max_eq_left hle]
        · have hxy' := hall x (Sym2.mem_mk_left x y) (by rw [hvy]; exact hne)
          have hle : vertexDeg G x ≤ vertexDeg G v := by
            rcases hxy' with h1 | ⟨h1, _⟩ <;> omega
          rw [← hvy, max_eq_right hle]
    have hsum_star_card : ∑ v ∈ C, (inStar v).card = (innerEdges G C).card := by
      have hdisj : Set.PairwiseDisjoint (C : Set V) inStar := by
        intro u hu v hv huv
        change Disjoint (inStar u) (inStar v)
        rw [Finset.disjoint_left]
        intro e heu hev
        obtain ⟨_, _, huniq⟩ := hpart_edge e (Finset.mem_filter.mp heu).1
        exact huv ((huniq u ⟨hu, heu⟩).trans (huniq v ⟨hv, hev⟩).symm)
      rw [← Finset.card_biUnion hdisj]
      congr 1
      ext e
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨v, _, hv⟩; exact (Finset.mem_filter.mp hv).1
      · intro he
        obtain ⟨v, ⟨hvC, hve⟩, _⟩ := hpart_edge e he
        exact ⟨v, hvC, hve⟩
    suffices hex : ∃ v ∈ C,
        clusterQuality G (degWeight G) C ≤ 2 * ∑ e ∈ inStar v, invMaxDegWeight G e by
      obtain ⟨v, hv, hb⟩ := hex
      exact ⟨v, hv, inStar v, Finset.filter_subset _ _,
        fun e he ↦ (Finset.mem_filter.mp he).2.1, hb⟩
    by_contra hno
    push Not at hno
    have hvol_pos : 0 < volume G C := by
      have hhs := volume_eq_two_mul_innerEdges_add_outEdges G C
      omega
    have hstar_sum : ∀ v ∈ C,
        ∑ e ∈ inStar v, invMaxDegWeight G e = ((inStar v).card : ℝ) / (vertexDeg G v : ℝ) := by
      intro v hv
      rw [Finset.sum_congr rfl (hweight_star v hv), Finset.sum_const, nsmul_eq_mul]
      ring
    have hterm_le : ∀ v ∈ C,
        2 * ((inStar v).card : ℝ) ≤
          clusterQuality G (degWeight G) C * (vertexDeg G v : ℝ) := by
      intro v hv
      have hv_lt := hno v hv
      rw [hstar_sum v hv] at hv_lt
      by_cases hdv : vertexDeg G v = 0
      · have hstar0 : (inStar v).card = 0 := by
          by_contra hpos
          obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
          have he_in := (Finset.mem_filter.mp he).1
          have hv_e := (Finset.mem_filter.mp he).2.1
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : G.Adj x y := ((mem_innerEdges_mk_iff G C x y).mp he_in).1
            have hdeg_pos : 0 < vertexDeg G v := by
              rw [vertexDeg_pos_iff]
              rcases Sym2.mem_iff.mp hv_e with hvx | hvy
              · exact ⟨y, hvx ▸ hxy⟩
              · exact ⟨x, hvy ▸ hxy.symm⟩
            omega
        rw [hstar0, hdv]; simp
      · have hdv_pos : (0 : ℝ) < (vertexDeg G v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hdv
        have hmul := mul_lt_mul_of_pos_right hv_lt hdv_pos
        have hcancel : 2 * (((inStar v).card : ℝ) / (vertexDeg G v : ℝ)) * (vertexDeg G v : ℝ) =
            2 * ((inStar v).card : ℝ) := by
          rw [mul_assoc, div_mul_cancel₀ _ hdv_pos.ne']
        linarith
    have hex_strict : ∃ v ∈ C,
        2 * ((inStar v).card : ℝ) <
          clusterQuality G (degWeight G) C * (vertexDeg G v : ℝ) := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hE)
      obtain ⟨v, ⟨hvC, hve⟩, _⟩ := hpart_edge e he
      refine ⟨v, hvC, ?_⟩
      have hv_lt := hno v hvC
      rw [hstar_sum v hvC] at hv_lt
      have hdv_pos : (0 : ℝ) < (vertexDeg G v : ℝ) := by
        have he_in := (Finset.mem_filter.mp hve).1
        have hv_e := (Finset.mem_filter.mp hve).2.1
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : G.Adj x y := ((mem_innerEdges_mk_iff G C x y).mp he_in).1
          have hpos : 0 < vertexDeg G v := by
            rw [vertexDeg_pos_iff]
            rcases Sym2.mem_iff.mp hv_e with hvx | hvy
            · exact ⟨y, hvx ▸ hxy⟩
            · exact ⟨x, hvy ▸ hxy.symm⟩
          exact_mod_cast hpos
      have hmul := mul_lt_mul_of_pos_right hv_lt hdv_pos
      have hcancel : 2 * (((inStar v).card : ℝ) / (vertexDeg G v : ℝ)) * (vertexDeg G v : ℝ) =
          2 * ((inStar v).card : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ hdv_pos.ne']
      linarith
    have hsum_lt := Finset.sum_lt_sum hterm_le hex_strict
    have hlhs : ∑ v ∈ C, 2 * ((inStar v).card : ℝ) = 2 * ((innerEdges G C).card : ℝ) := by
      rw [← Finset.mul_sum]
      have : (∑ v ∈ C, ((inStar v).card : ℝ)) = ((innerEdges G C).card : ℝ) := by
        exact_mod_cast hsum_star_card
      rw [this]
    have hrhs : ∑ v ∈ C, clusterQuality G (degWeight G) C * (vertexDeg G v : ℝ) =
        2 * ((innerEdges G C).card : ℝ) := by
      rw [← Finset.mul_sum]
      have hvol_eq : ∑ v ∈ C, (vertexDeg G v : ℝ) = (volume G C : ℝ) := by
        rw [volume_eq_sum, Nat.cast_sum]
      rw [hvol_eq, clusterQuality_eq, weightSum_degWeight]
      have hvol_posR : (0 : ℝ) < (volume G C : ℝ) := by exact_mod_cast hvol_pos
      field_simp [hvol_posR.ne']
    linarith

/-- Upper bound of Theorem `thm:ub` (`main.tex:299`, `main.tex:663-685`):
`Q^0(Opt_G) ≤ 2 M` for every finite graph `G`. -/
theorem optQualityDeg_le_two_mul_maxSpanningForestWeight [DecidableEq V]
    (G : SimpleGraph V) :
    optQualityDeg G 0 ≤ 2 * maxSpanningForestWeight G := by
  classical
  by_cases hV : IsEmpty V
  · obtain ⟨𝒞, h𝒞⟩ := exists_optClustering G (degWeight G) 0
    rw [optQualityDeg_eq, ← h𝒞, clusteringQuality_zero_eq]
    have hemp : 𝒞.parts = ∅ := by
      ext C
      simp only [notMem_empty, iff_false]
      intro hC
      obtain ⟨v, _⟩ := 𝒞.nonempty_of_mem_parts hC
      exact hV.elim v
    rw [hemp, Finset.sum_empty]
    obtain ⟨T, _, hT⟩ := exists_maxSpanningForest G
    rw [← hT]
    have hM0 : 0 ≤ forestWeight G T := by
      unfold forestWeight
      exact Finset.sum_nonneg fun e _ ↦ invMaxDegWeight_nonneg G e
    linarith
  have : Nonempty V := not_isEmpty_iff.mp hV
  obtain ⟨𝒞, h𝒞⟩ := exists_optClustering G (degWeight G) 0
  rw [optQualityDeg_eq, ← h𝒞, ← clusteringQualityDeg_eq]
  have hchoice : ∀ C : Finset V, ∃ p : V × Finset (Sym2 V),
      C ∈ 𝒞.parts →
        p.1 ∈ C ∧ p.2 ⊆ innerEdges G C ∧ (∀ e ∈ p.2, p.1 ∈ e) ∧
          clusterQuality G (degWeight G) C ≤ 2 * ∑ e ∈ p.2, invMaxDegWeight G e := by
    intro C
    by_cases hC : C ∈ 𝒞.parts
    · obtain ⟨v, hv, E_s, hsub, hinc, hb⟩ :=
        exists_heavy_star_in_cluster G C (𝒞.nonempty_of_mem_parts hC)
      exact ⟨(v, E_s), fun _ ↦ ⟨hv, hsub, hinc, hb⟩⟩
    · exact ⟨(Classical.arbitrary V, ∅), fun h ↦ absurd h hC⟩
  choose starPair hstarPair using hchoice
  let center (C : Finset V) : V := (starPair C).1
  let starEdges (C : Finset V) : Finset (Sym2 V) := (starPair C).2
  let E_F : Finset (Sym2 V) := 𝒞.parts.biUnion starEdges
  let F : SimpleGraph V := SimpleGraph.fromEdgeSet (E_F : Set (Sym2 V))
  have hEF_sub_G : ∀ e ∈ E_F, e ∈ G.edgeSet := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨C, hC, hCe⟩ := he
    exact ((mem_innerEdges_iff G C e).mp ((hstarPair C hC).2.1 hCe)).1
  have hFG : F ≤ G := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    exact hEF_sub_G s(u, v) huv.1
  have hF_acyc : F.IsAcyclic := by
    apply isAcyclic_of_cluster_stars 𝒞 center
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    have heF : s(u, v) ∈ E_F := huv.1
    rw [Finset.mem_biUnion] at heF
    obtain ⟨C, hC, he⟩ := heF
    have he_in := (hstarPair C hC).2.1 he
    have hcent_in := (hstarPair C hC).2.2.1 s(u, v) he
    obtain ⟨_, huC, hvC⟩ := (mem_innerEdges_mk_iff G C u v).mp he_in
    rcases Sym2.mem_iff.mp hcent_in with h1 | h2
    · exact ⟨C, hC, huC, hvC, Or.inl h1.symm⟩
    · exact ⟨C, hC, huC, hvC, Or.inr h2.symm⟩
  have hdisj_stars : Set.PairwiseDisjoint (𝒞.parts : Set (Finset V)) starEdges := by
    intro C₁ h₁ C₂ h₂ hne
    exact (disjoint_innerEdges_of_disjoint G (𝒞.supIndep.pairwiseDisjoint h₁ h₂ hne)).mono
      (hstarPair C₁ h₁).2.1 (hstarPair C₂ h₂).2.1
  have hW_eq : forestWeight G F = ∑ C ∈ 𝒞.parts, ∑ e ∈ starEdges C, invMaxDegWeight G e := by
    rw [forestWeight_eq G F, ← Finset.sum_biUnion hdisj_stars]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp only [F, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.not_isDiag_of_mem_edgeSet (hEF_sub_G e h)⟩⟩
  have hQ_le : clusteringQualityDeg G 0 𝒞 ≤ 2 * forestWeight G F := by
    rw [hW_eq, Finset.mul_sum, clusteringQualityDeg_eq, clusteringQuality_zero_eq]
    exact Finset.sum_le_sum fun C hC ↦ (hstarPair C hC).2.2.2
  have hF_le_M : forestWeight G F ≤ maxSpanningForestWeight G :=
    forestWeight_le_maxSpanningForestWeight hFG hF_acyc
  linarith

/-- Greedy matching induction on heavy spanning-forest edges for the lower bound of Theorem
`thm:ub` (`main.tex:686-698`). -/
private lemma exists_partialClustering_of_heavy_edges (G : SimpleGraph V)
    (hiso : NoIsolatedVertices G) (E_sub : Finset (Sym2 V))
    (hsub : ∀ e ∈ E_sub, e ∈ G.edgeSet ∧
      1 / Real.sqrt (Fintype.card V : ℝ) < invMaxDegWeight G e) :
    ∃ P : PartialClustering V,
      (∀ v ∈ P.support, ∃ e ∈ E_sub, v ∈ e) ∧
      ∑ e ∈ E_sub, invMaxDegWeight G e ≤
        3 * Real.sqrt (Fintype.card V : ℝ) * partialClusteringQuality G (degWeight G) P := by
  classical
  -- Strong induction on `E_sub.card`.
  induction hn : E_sub.card using Nat.strong_induction_on generalizing E_sub with
  | ind k ih =>
    by_cases hemp : E_sub = ∅
    · refine ⟨PartialClustering.empty V, ?_, ?_⟩
      · intro v hv
        rw [PartialClustering.mem_support_iff] at hv
        rcases hv with ⟨C, hC, _⟩
        simp [PartialClustering.empty_parts] at hC
      · rw [hemp, Finset.sum_empty, partialClusteringQuality_eq]
        simp [PartialClustering.empty_parts]
    · have hne : E_sub.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨e_star, he_star, hmax⟩ := Finset.exists_max_image E_sub (invMaxDegWeight G) hne
      obtain ⟨he_G, he_heavy⟩ := hsub e_star he_star
      induction e_star using Sym2.ind with
      | _ u v =>
        have huv_adj : G.Adj u v := he_G
        have huv_ne : u ≠ v := G.ne_of_adj huv_adj
        let E_rem : Finset (Sym2 V) := E_sub.filter (fun e ↦ u ∉ e ∧ v ∉ e)
        have hE_rem_sub : E_rem ⊆ E_sub := Finset.filter_subset _ _
        have he_not_rem : s(u, v) ∉ E_rem := by
          simp [E_rem]
        have hE_rem_lt : E_rem.card < k := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hE_rem_sub, fun h ↦ he_not_rem (h ▸ he_star)⟩)
        obtain ⟨P', hP'_supp, hP'_bound⟩ :=
          ih E_rem.card hE_rem_lt E_rem (fun e he ↦ hsub e (hE_rem_sub he)) rfl
        have hu_not_supp : u ∉ P'.support := by
          intro hu
          obtain ⟨e, he, hue⟩ := hP'_supp u hu
          exact (Finset.mem_filter.mp he).2.1 hue
        have hv_not_supp : v ∉ P'.support := by
          intro hv
          obtain ⟨e, he, hve⟩ := hP'_supp v hv
          exact (Finset.mem_filter.mp he).2.2 hve
        let C₀ : Finset V := {u, v}
        have hC₀_disj : ∀ C ∈ P'.parts, Disjoint C₀ C := by
          intro C hC
          rw [Finset.disjoint_left]
          intro x hx₀ hxC
          simp only [C₀, Finset.mem_insert, Finset.mem_singleton] at hx₀
          rcases hx₀ with rfl | rfl
          · exact hu_not_supp (P'.mem_support_iff.mpr ⟨C, hC, hxC⟩)
          · exact hv_not_supp (P'.mem_support_iff.mpr ⟨C, hC, hxC⟩)
        have hC₀_not_mem : C₀ ∉ P'.parts := by
          intro hmem
          exact hu_not_supp (P'.mem_support_iff.mpr ⟨C₀, hmem, by simp [C₀]⟩)
        let P : PartialClustering V :=
          { parts := insert C₀ P'.parts
            pairwiseDisjoint := by
              intro A hA B hB hAB
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hA hB
              rcases hA with rfl | hA <;> rcases hB with rfl | hB
              · exact absurd rfl hAB
              · exact hC₀_disj B hB
              · exact (hC₀_disj A hA).symm
              · exact P'.disjoint_of_ne hA hB hAB
            nonempty_of_mem := by
              intro C hC
              rcases Finset.mem_insert.mp hC with rfl | hC
              · exact ⟨u, by simp [C₀]⟩
              · exact P'.nonempty_of_mem C hC }
        refine ⟨P, ?_, ?_⟩
        · intro x hx
          rw [P.mem_support_iff] at hx
          obtain ⟨C, hC, hxC⟩ := hx
          rcases Finset.mem_insert.mp hC with rfl | hC
          · refine ⟨s(u, v), he_star, ?_⟩
            simp only [C₀, Finset.mem_insert, Finset.mem_singleton] at hxC
            rcases hxC with hxu | hxv
            · rw [hxu]; exact Sym2.mem_mk_left u v
            · rw [hxv]; exact Sym2.mem_mk_right u v
          · obtain ⟨e, he, hxe⟩ := hP'_supp x (P'.mem_support_iff.mpr ⟨C, hC, hxC⟩)
            exact ⟨e, hE_rem_sub he, hxe⟩
        · -- Step 1: bound `q_deg({u, v}) ≥ invMaxDegWeight G s(u, v)`.
          have hdu_pos : 0 < vertexDeg G u :=
            (vertexDeg_pos_iff G u).mpr ((noIsolatedVertices_iff G).mp hiso u)
          have hdv_pos : 0 < vertexDeg G v :=
            (vertexDeg_pos_iff G v).mpr ((noIsolatedVertices_iff G).mp hiso v)
          have hmax_pos : (0 : ℝ) < ((max (vertexDeg G u) (vertexDeg G v) : ℕ) : ℝ) := by
            have : 0 < max (vertexDeg G u) (vertexDeg G v) :=
              lt_of_lt_of_le hdu_pos (le_max_left _ _)
            exact_mod_cast this
          have hq_ge : invMaxDegWeight G s(u, v) ≤ clusterQuality G (degWeight G) C₀ := by
            rw [clusterQuality_eq, invMaxDegWeight_mk, weightSum_degWeight]
            have hE_C₀ : 1 ≤ (innerEdges G C₀).card :=
              Finset.card_pos.mpr ⟨s(u, v), (mem_innerEdges_mk_iff G C₀ u v).mpr
                ⟨huv_adj, by simp [C₀], by simp [C₀]⟩⟩
            have hvol_C₀ : volume G C₀ = vertexDeg G u + vertexDeg G v := by
              rw [volume_eq_sum]
              simp [C₀, huv_ne]
            have hvol_le : (volume G C₀ : ℝ) ≤
                2 * ((max (vertexDeg G u) (vertexDeg G v) : ℕ) : ℝ) := by
              rw [hvol_C₀]
              have : vertexDeg G u + vertexDeg G v ≤
                  2 * max (vertexDeg G u) (vertexDeg G v) := by omega
              exact_mod_cast this
            have hvol_pos : (0 : ℝ) < (volume G C₀ : ℝ) := by
              rw [hvol_C₀]; exact_mod_cast (by omega : 0 < vertexDeg G u + vertexDeg G v)
            have hE_R : (1 : ℝ) ≤ ((innerEdges G C₀).card : ℝ) := by exact_mod_cast hE_C₀
            rw [div_le_div_iff₀ hmax_pos hvol_pos]
            nlinarith
          -- Step 2: bound `|(E_sub \ E_rem)| ≤ deg u + deg v ≤ 3 √n`.
          have hcard_removed : (E_sub \ E_rem).card ≤ vertexDeg G u + vertexDeg G v := by
            have hinc : E_sub \ E_rem ⊆ G.incidenceFinset u ∪ G.incidenceFinset v := by
              intro e he
              obtain ⟨he_sub, he_not⟩ := Finset.mem_sdiff.mp he
              have he_G' : e ∈ G.edgeSet := (hsub e he_sub).1
              have huv_in : u ∈ e ∨ v ∈ e := by
                by_contra hnone
                push Not at hnone
                exact he_not (Finset.mem_filter.mpr ⟨he_sub, hnone⟩)
              rw [Finset.mem_union]
              rcases huv_in with hu_e | hv_e
              · exact Or.inl (G.mem_incidenceFinset.mpr ⟨he_G', hu_e⟩)
              · exact Or.inr (G.mem_incidenceFinset.mpr ⟨he_G', hv_e⟩)
            calc
              (E_sub \ E_rem).card
                  ≤ (G.incidenceFinset u ∪ G.incidenceFinset v).card := Finset.card_le_card hinc
              _ ≤ (G.incidenceFinset u).card + (G.incidenceFinset v).card :=
                    Finset.card_union_le _ _
              _ = vertexDeg G u + vertexDeg G v := by
                    rw [G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree,
                      vertexDeg_eq_degree, vertexDeg_eq_degree]
          have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) := by
            have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
            exact Real.sqrt_pos.mpr (by exact_mod_cast hpos)
          have hmax_lt_sqrt :
              ((max (vertexDeg G u) (vertexDeg G v) : ℕ) : ℝ) < Real.sqrt (Fintype.card V : ℝ) := by
            rw [invMaxDegWeight_mk] at he_heavy
            rw [div_lt_div_iff₀ hsqrt_pos hmax_pos] at he_heavy
            linarith
          have hrem_le_3sqrt : ((E_sub \ E_rem).card : ℝ) ≤ 3 * Real.sqrt (Fintype.card V : ℝ) := by
            have h1 : ((E_sub \ E_rem).card : ℝ) ≤ (vertexDeg G u : ℝ) + (vertexDeg G v : ℝ) := by
              exact_mod_cast hcard_removed
            have h2 : (vertexDeg G u : ℝ) + (vertexDeg G v : ℝ) ≤
                2 * ((max (vertexDeg G u) (vertexDeg G v) : ℕ) : ℝ) := by
              have : vertexDeg G u + vertexDeg G v ≤
                  2 * max (vertexDeg G u) (vertexDeg G v) := by omega
              exact_mod_cast this
            linarith
          -- Step 3: combine removed edges with inductive hypothesis on `E_rem`.
          have hsum_split : ∑ e ∈ E_sub, invMaxDegWeight G e =
              ∑ e ∈ E_sub \ E_rem, invMaxDegWeight G e + ∑ e ∈ E_rem, invMaxDegWeight G e := by
            rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hE_rem_sub]
          have hsum_rem : ∑ e ∈ E_sub \ E_rem, invMaxDegWeight G e ≤
              3 * Real.sqrt (Fintype.card V : ℝ) * clusterQuality G (degWeight G) C₀ := by
            calc
              ∑ e ∈ E_sub \ E_rem, invMaxDegWeight G e
                  ≤ ∑ _e ∈ E_sub \ E_rem, invMaxDegWeight G s(u, v) :=
                    Finset.sum_le_sum fun e he ↦ hmax e (Finset.mem_sdiff.mp he).1
              _ = ((E_sub \ E_rem).card : ℝ) * invMaxDegWeight G s(u, v) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (3 * Real.sqrt (Fintype.card V : ℝ)) * invMaxDegWeight G s(u, v) :=
                    mul_le_mul_of_nonneg_right hrem_le_3sqrt (invMaxDegWeight_nonneg G s(u, v))
              _ ≤ (3 * Real.sqrt (Fintype.card V : ℝ)) * clusterQuality G (degWeight G) C₀ :=
                    mul_le_mul_of_nonneg_left hq_ge (by positivity)
          have hQ_P : partialClusteringQuality G (degWeight G) P =
              clusterQuality G (degWeight G) C₀ + partialClusteringQuality G (degWeight G) P' := by
            rw [partialClusteringQuality_eq, partialClusteringQuality_eq]
            simp [P, Finset.sum_insert hC₀_not_mem]
          rw [hsum_split, hQ_P]
          linarith

/-- Theorem `thm:ub` (`main.tex:295-302`, proof `main.tex:660-699`):
for a connected graph `G` with `n = |V|` vertices and maximum spanning forest weight `M` under
`W(u, v) = 1 / max(deg u, deg v)`,
`M / (3 √n) - 1/3 ≤ Q^0(Opt_G) ≤ 2 M`. -/
theorem maxSpanningForest_bounds_optQualityDeg [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    maxSpanningForestWeight G / (3 * Real.sqrt (Fintype.card V : ℝ)) - 1 / 3 ≤
        optQualityDeg G 0 ∧
      optQualityDeg G 0 ≤ 2 * maxSpanningForestWeight G := by
  classical
  refine ⟨?_, optQualityDeg_le_two_mul_maxSpanningForestWeight G⟩
  by_cases hcard1 : Fintype.card V ≤ 1
  · -- Degenerate 1-vertex connected graph: `E(G) = ∅`, `M = 0`, `Q^0 = 0`.
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1
    have hM0 : maxSpanningForestWeight G = 0 := by
      obtain ⟨T, ⟨_, _, _⟩, hT⟩ := exists_maxSpanningForest G
      rw [← hT]
      unfold forestWeight
      have hemp : T.edgeFinset = ∅ := by
        ext e
        simp only [mem_edgeFinset, notMem_empty, iff_false]
        induction e using Sym2.ind with
        | _ u v =>
          intro huv
          exact T.ne_of_adj huv (Subsingleton.elim u v)
      simp [hemp]
    have hQ0 : 0 ≤ optQualityDeg G 0 := by
      rw [optQualityDeg_eq]
      have h0 : 0 ≤ clusteringQuality G (degWeight G) 0 (singletonClustering V) := by
        rw [clusteringQuality_singletonClustering]
        simp
      exact h0.trans (clusteringQuality_le_optQuality G (degWeight G) 0 (singletonClustering V))
    rw [hM0]
    norm_num
    linarith
  · have hcard2 : 2 ≤ Fintype.card V := by omega
    have hiso : NoIsolatedVertices G := connected_noIsolatedVertices hconn hcard2
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V)
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_pos.mpr hn_pos
    obtain ⟨T, ⟨hTG, hT_acyc, hT_reach⟩, hT_weight⟩ := exists_maxSpanningForest G
    have : Nonempty V := hconn.nonempty
    have hT_conn : T.Connected := SimpleGraph.Connected.mk fun u v ↦
      (congrFun (congrFun hT_reach u) v).mpr (hconn u v)
    have hT_tree : T.IsTree := ⟨hT_conn, hT_acyc⟩
    have hT_card_le : T.edgeFinset.card ≤ Fintype.card V := by
      have := hT_tree.card_edgeFinset
      omega
    let E_hi : Finset (Sym2 V) :=
      T.edgeFinset.filter (fun e ↦ 1 / Real.sqrt (Fintype.card V : ℝ) < invMaxDegWeight G e)
    let E_lo : Finset (Sym2 V) := T.edgeFinset \ E_hi
    have hlo_bound : ∑ e ∈ E_lo, invMaxDegWeight G e ≤ Real.sqrt (Fintype.card V : ℝ) := by
      have hcard_lo : E_lo.card ≤ Fintype.card V :=
        (Finset.card_le_card Finset.sdiff_subset).trans hT_card_le
      have hcard_loR : (E_lo.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_lo
      calc
        ∑ e ∈ E_lo, invMaxDegWeight G e
            ≤ ∑ _e ∈ E_lo, (1 / Real.sqrt (Fintype.card V : ℝ)) := by
              refine Finset.sum_le_sum fun e he ↦ ?_
              have hnot : e ∉ E_hi := (Finset.mem_sdiff.mp he).2
              have hmemT : e ∈ T.edgeFinset := (Finset.mem_sdiff.mp he).1
              have hle : ¬ (1 / Real.sqrt (Fintype.card V : ℝ) < invMaxDegWeight G e) :=
                fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hmemT, hlt⟩)
              linarith
        _ = (E_lo.card : ℝ) * (1 / Real.sqrt (Fintype.card V : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card V : ℝ) * (1 / Real.sqrt (Fintype.card V : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_loR (by positivity)
        _ = Real.sqrt (Fintype.card V : ℝ) := by
              have hsq : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) =
                  (Fintype.card V : ℝ) := Real.mul_self_sqrt hn_pos.le
              field_simp [hsqrt_pos.ne']
              linarith
    have hT_split : maxSpanningForestWeight G =
        ∑ e ∈ E_lo, invMaxDegWeight G e + ∑ e ∈ E_hi, invMaxDegWeight G e := by
      rw [← hT_weight]
      unfold forestWeight
      have hsub : E_hi ⊆ T.edgeFinset := Finset.filter_subset _ _
      have hunion : E_lo ∪ E_hi = T.edgeFinset := Finset.sdiff_union_of_subset hsub
      rw [← Finset.sum_union Finset.sdiff_disjoint, hunion]
    obtain ⟨P, _, hP_bound⟩ := exists_partialClustering_of_heavy_edges G hiso E_hi (fun e he ↦ by
      obtain ⟨heT, hheavy⟩ := Finset.mem_filter.mp he
      exact ⟨SimpleGraph.edgeSet_mono hTG (mem_edgeFinset.mp heT), hheavy⟩)
    have hP_le_opt : partialClusteringQuality G (degWeight G) P ≤ optQualityDeg G 0 := by
      rw [optQualityDeg_eq]
      exact partialClusteringQuality_le_optQuality G (degWeight G) P
    have hM_sub : maxSpanningForestWeight G - Real.sqrt (Fintype.card V : ℝ) ≤
        3 * Real.sqrt (Fintype.card V : ℝ) * optQualityDeg G 0 := by
      have hmul : 3 * Real.sqrt (Fintype.card V : ℝ) * partialClusteringQuality G (degWeight G) P ≤
          3 * Real.sqrt (Fintype.card V : ℝ) * optQualityDeg G 0 :=
        mul_le_mul_of_nonneg_left hP_le_opt (by positivity)
      linarith
    have h3sqrt_pos : 0 < 3 * Real.sqrt (Fintype.card V : ℝ) := by positivity
    rw [sub_le_iff_le_add]
    have hdiv : (maxSpanningForestWeight G - Real.sqrt (Fintype.card V : ℝ)) /
        (3 * Real.sqrt (Fintype.card V : ℝ)) ≤ optQualityDeg G 0 :=
      (div_le_iff₀ h3sqrt_pos).mpr (by linarith)
    have hrew : (maxSpanningForestWeight G - Real.sqrt (Fintype.card V : ℝ)) /
        (3 * Real.sqrt (Fintype.card V : ℝ)) =
        maxSpanningForestWeight G / (3 * Real.sqrt (Fintype.card V : ℝ)) - 1 / 3 := by
      field_simp [hsqrt_pos.ne']
    linarith

end SpanningForestBounds

end Papers.arxiv_2212_14334
