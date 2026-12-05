module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Vandenbroucque, Ezequiel Ignacio
   Rodríguez Chiacchio, Ewan Munro, "The Houdayer Algorithm: Overview, Extensions, and
   Applications", arXiv:2211.11556 (v1), https://arxiv.org/abs/2211.11556. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11556.IsingAndHamming
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Houdayer Clusters, Energy Conservation, Percolation Bridge, and Potts Extension

Formalization of the original and generalized Houdayer cluster moves, cluster invariance, total
energy conservation, reachable-pair combinatorics, cluster selection probabilities, the $p = 1/2$
site-percolation bridge, and the Potts-model outlook from `arXiv:2211.11556v1`, proved in Lean
under standard Lean axioms.

## Main declarations
- **Overlap & clusters**: `localOverlap`, `localOverlap_eq_mul_of_isAlphabetConfig`,
  `localOverlap_spinReal_eq_mul`, `disagreeGraph`, `disagreeGraph_bool_eq_siteOpenGraph`,
  `houdayerClusters`, `mem_biUnion_houdayerClusters_iff`,
  `eq_of_adj_mem_biUnion_not_mem_biUnion`, `houdayerClusters_eq_empty_iff`,
  `card_houdayerClusters_le_card`, `agreeGraph`, `agreeClusters`,
  `ne_of_adj_mem_agreeClusters_boundary`.
- **Moves & energy**: `alphabetInvert`, `houdayerMove`,
  `houdayerMove_eq_invert_of_isAlphabetConfig`, `houdayerMove_eq_neg_of_isIsing`,
  `houdayerMove_eq_not_bool`, `houdayerClusters_houdayerMove`, `houdayerMove_involutive`,
  `graphHamiltonian_houdayerMove_add`, `graphHamiltonian_houdayerMove_singleton_add`,
  `graphHamiltonian_spinReal_houdayerMove_add`, `signFlipMove`,
  `graphHamiltonian_signFlipMove_add_zero_field`, `remark_3_2_nonzero_field_counterexample`,
  `remark_3_2_asymmetric_alphabet_counterexample`, `houdayerMove_injOn_powerset`,
  `card_image_powerset_houdayerMove`, `houdayerMove_sdiff_eq_swap`, `houdayerMove_all_eq_swap`,
  `origReachablePairs`, `card_origReachablePairs`, `origSingleCluster_eq_swap`,
  `card_houdayerClusters_top_le_one`, `card_houdayerClusters_top_eq_one`.
- **Selection, percolation & Potts**: `origClusterSelectProb`,
  `sum_card_houdayerClusters_eq_disagree_card`, `origClusterSelectProb_eq_site_count`,
  `sum_origClusterSelectProb_eq_one`, `pairOverlapBool`, `bernoulliHalf_prod_map_pairOverlapBool`,
  `prob_disagree_site_eq_half`, `siteCluster_pairOverlapBool_eq`, `pottsHamiltonian`,
  `pottsAllDisagreeCount_div`, `pottsAllDisagree_prob_eq_div`, `pottsAllDisagreeClusters`,
  `pottsNonAllEqualClusters`, `pottsClusterMove`, `erratum_potts_allDisagree_counterexample`,
  `pottsHamiltonian_nonAllEqualMove_add`, `witnessPath4`, `witnessPath4_properties`.

## Source correspondence
`arXiv:2211.11556v1`: `houdayer_moves/houdayer_move.tex` (Section 3,
Remark 3.1, `\label{remark:houdayer_quadratic_only}`, Corollary 3.1,
`\label{lemma:simple_houdayer_properties}`, `\label{section:houdayer_limitations}`,
`\label{equation:original_houdayer_cluster_probability}`); `generalized_houdayer_move.tex` (4.1) &
`tail/appendix.tex` (`\label{lemma:extended_houdayer_same_energy}`,
`\label{lemma:extended_houdayer_properties}`, `\label{appendix:percolation_theory}`); and
`conclusions/conclusions.tex` (Section VII). Note that for $q \ge 3$, boundary vertices outside
an all-disagree cluster can have some (not all) configurations equal, changing total energy
(`erratum_potts_allDisagree_counterexample` on $K_2$, $q = 3$, $J \equiv 1$, $h = 0$: $-1 \to -2$),
whereas non-all-equal clusters (`pottsNonAllEqualClusters`) preserve total Potts energy
(`pottsHamiltonian_nonAllEqualMove_add`); see `README.md ## Formalization Notes`.
-/

@[expose] public section

namespace Papers.arxiv_2211_11556

open Finset SimpleGraph MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Private shared infrastructure for predicate-induced cluster partitions -/

section PredClusters

private def predGraph {V : Type*} (G : SimpleGraph V) (P : V → Prop) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ P u ∧ P v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

private noncomputable def predClusters {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : V → Prop) : Finset (Finset V) :=
  (let _ : DecidableEq V := Classical.decEq V
   Set.toFinite { C : Finset V | ∃ c : (predGraph G P).ConnectedComponent,
     (∃ v ∈ c.supp, P v) ∧ (C : Set V) = c.supp }).toFinset

private lemma mem_predClusters_iff_component {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : V → Prop) (C : Finset V) :
    C ∈ predClusters G P ↔ ∃ c : (predGraph G P).ConnectedComponent,
      (∃ v ∈ c.supp, P v) ∧ (C : Set V) = c.supp := Set.Finite.mem_toFinset _

private lemma mem_predClusters_iff_exists_vertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : V → Prop) (C : Finset V) :
    C ∈ predClusters G P ↔
      ∃ v : V, P v ∧ (C : Set V) = ((predGraph G P).connectedComponentMk v).supp := by
  rw [mem_predClusters_iff_component]
  exact ⟨fun ⟨c, ⟨v, hv, hPv⟩, hC⟩ ↦
      ⟨v, hPv, by simpa [(ConnectedComponent.mem_supp_iff _ _).mp hv] using hC⟩,
    fun ⟨v, hPv, hC⟩ ↦ ⟨_, ⟨v, ConnectedComponent.connectedComponentMk_mem, hPv⟩, hC⟩⟩

private lemma predClusters_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    {P Q : V → Prop} (hPQ : ∀ i, P i ↔ Q i) : predClusters G P = predClusters G Q := by
  have hG : predGraph G P = predGraph G Q := by ext u v; simp only [predGraph, hPQ]
  ext C; simp only [mem_predClusters_iff_exists_vertex]; constructor <;>
    · rintro ⟨v, hv, hC⟩; exact ⟨v, by simp_all only, hC.trans (Set.ext fun u ↦ by
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hG])⟩

private lemma mem_predClusters_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : V → Prop} {C : Finset V} (hC : C ∈ predClusters G P) : C.Nonempty := by
  obtain ⟨c, ⟨v, hv, _⟩, hsupp⟩ := (mem_predClusters_iff_component G P C).mp hC
  exact ⟨v, Finset.mem_coe.mp (hsupp ▸ hv)⟩

private lemma pred_of_mem_predClusters {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : V → Prop} {C : Finset V} {i : V} (hC : C ∈ predClusters G P) (hi : i ∈ C) : P i := by
  obtain ⟨c, ⟨v, hv, hPv⟩, hsupp⟩ := (mem_predClusters_iff_component G P C).mp hC
  obtain ⟨w⟩ := c.reachable_of_mem_supp hv (hsupp ▸ Finset.mem_coe.mpr hi)
  exact (show ∀ {a b}, (predGraph G P).Walk a b → P a → P b from fun w' ↦ by
    induction w' with | nil => exact id | cons h _ ih => exact fun _ ↦ ih h.2.2) w hPv

private lemma connected_induce_of_mem_predClusters {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : V → Prop} {C : Finset V} (hC : C ∈ predClusters G P) :
    (G.induce (C : Set V)).Connected := by
  obtain ⟨c, _, hsupp⟩ := (mem_predClusters_iff_component G P C).mp hC
  rw [hsupp]; exact c.connected_toSimpleGraph.mono (fun _ _ (h : (predGraph G P).Adj _ _) ↦ h.1)

private lemma disjoint_of_mem_predClusters {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : V → Prop} {C₁ C₂ : Finset V} (h₁ : C₁ ∈ predClusters G P)
    (h₂ : C₂ ∈ predClusters G P) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  obtain ⟨c₁, _, hsupp₁⟩ := (mem_predClusters_iff_component G P C₁).mp h₁
  obtain ⟨c₂, _, hsupp₂⟩ := (mem_predClusters_iff_component G P C₂).mp h₂
  rw [← Finset.disjoint_coe, hsupp₁, hsupp₂]
  exact pairwise_disjoint_supp_connectedComponent (predGraph G P)
    (fun heq ↦ hne (Finset.coe_injective (by rw [hsupp₁, hsupp₂, heq])))

private lemma mem_biUnion_predClusters_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : V → Prop) (i : V) : i ∈ (predClusters G P).biUnion id ↔ P i := by
  rw [Finset.mem_biUnion]; constructor
  · rintro ⟨C, hC, hiC⟩; exact pred_of_mem_predClusters hC hiC
  · intro hi; refine ⟨(Set.toFinite ((predGraph G P).connectedComponentMk i).supp).toFinset,
      (mem_predClusters_iff_exists_vertex G P _).mpr ⟨i, hi, Set.Finite.coe_toFinset _⟩,
      by rw [id_eq, Set.Finite.mem_toFinset]; exact ConnectedComponent.connectedComponentMk_mem⟩

private lemma not_pred_of_adj_boundary {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : V → Prop} {T : Finset (Finset V)} (hT : T ⊆ predClusters G P)
    {i j : V} (hij : G.Adj i j) {C : Finset V} (hC : C ∈ T) (hi : i ∈ C)
    (hj : ∀ D ∈ T, j ∉ D) : ¬ P j := by
  intro hPj; obtain ⟨c, _, hsupp⟩ := (mem_predClusters_iff_component G P C).mp (hT hC)
  exact hj C hC (Finset.mem_coe.mp (hsupp ▸
    (c.mem_supp_congr_adj ⟨hij, pred_of_mem_predClusters (hT hC) hi, hPj⟩).mp
      (hsupp ▸ Finset.mem_coe.mpr hi)))

private lemma predClusters_eq_empty_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : V → Prop) : predClusters G P = ∅ ↔ ∀ i : V, ¬ P i := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h i hPi ↦ h _ ((mem_predClusters_iff_exists_vertex G P
      (Set.toFinite ((predGraph G P).connectedComponentMk i).supp).toFinset).mpr
      ⟨i, hPi, Set.Finite.coe_toFinset _⟩),
    fun h C hC ↦ let ⟨v, hv⟩ := mem_predClusters_nonempty hC; h v (pred_of_mem_predClusters hC hv)⟩

private lemma card_predClusters_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : V → Prop) : (predClusters G P).card ≤ Fintype.card V := by
  classical
  have hle : (predClusters G P).card ≤ ∑ C ∈ predClusters G P, (id C).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun C hC ↦ Finset.card_pos.mpr (mem_predClusters_nonempty hC)
  have hdisj : ((predClusters G P) : Set (Finset V)).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ hne ↦ disjoint_of_mem_predClusters h₁ h₂ hne
  rw [← Finset.card_biUnion hdisj] at hle; exact hle.trans (Finset.card_le_univ _)

private lemma singleton_mem_predClusters_of_isolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : V → Prop} {v : V} (hv : P v) (hiso : ∀ w, G.Adj v w → ¬ P w) :
    ({v} : Finset V) ∈ predClusters G P := by
  rw [mem_predClusters_iff_exists_vertex]; refine ⟨v, hv, ?_⟩
  ext x; simp only [Finset.mem_coe, Finset.mem_singleton, ConnectedComponent.mem_supp_iff,
    ConnectedComponent.eq]
  refine ⟨fun h ↦ h ▸ Reachable.rfl, fun hr ↦ ?_⟩
  obtain ⟨w⟩ := hr.symm
  cases w with | nil => rfl | cons hadj _ => exact absurd hadj.2.2 (hiso _ hadj.1)

end PredClusters

/-! ### Local overlap, disagree graph, Houdayer clusters, and agree clusters -/

section OverlapAndClusters

/-- Local overlap $q_i \in \{-1, +1\}$ equal to `+1` if `p.1 i = p.2 i` and `-1` otherwise. -/
def localOverlap {V α : Type*} [DecidableEq α] (p : (V → α) × (V → α)) (i : V) : ℝ :=
  if p.1 i = p.2 i then 1 else -1

/-- Definitional unfolding of `localOverlap`. -/
theorem localOverlap_def {V α : Type*} [DecidableEq α] (p : (V → α) × (V → α)) :
    localOverlap p = fun i ↦ if p.1 i = p.2 i then 1 else -1 := rfl

/-- Coordinatewise evaluation of `localOverlap`. -/
@[simp, grind =] theorem localOverlap_apply {V α : Type*} [DecidableEq α]
    (p : (V → α) × (V → α)) (i : V) :
    localOverlap p i = if p.1 i = p.2 i then 1 else -1 := rfl

/-- `localOverlap p i = 1 ↔ p.1 i = p.2 i`. -/
theorem localOverlap_eq_one_iff {V α : Type*} [DecidableEq α] (p : (V → α) × (V → α))
    (i : V) : localOverlap p i = 1 ↔ p.1 i = p.2 i := by
  rw [localOverlap_apply]; split_ifs with h <;> [simp [h]; norm_num [h]]

/-- `localOverlap p i = -1 ↔ p.1 i ≠ p.2 i`. -/
theorem localOverlap_eq_neg_one_iff {V α : Type*} [DecidableEq α] (p : (V → α) × (V → α))
    (i : V) : localOverlap p i = -1 ↔ p.1 i ≠ p.2 i := by
  rw [localOverlap_apply]; split_ifs with h <;> [norm_num [h]; simp [h]]

/-- Symmetry of `localOverlap` under swapping the pair of configurations. -/
theorem localOverlap_symm {V α : Type*} [DecidableEq α] (p : (V → α) × (V → α)) (i : V) :
    localOverlap (p.2, p.1) i = localOverlap p i := by simp only [localOverlap_apply, eq_comm]

/-- For Ising spin vectors in `{1, -1}`, `localOverlap p i = p.1 i * p.2 i`. -/
theorem localOverlap_eq_mul_of_isAlphabetConfig {V : Type*} {p : (V → ℝ) × (V → ℝ)}
    (hp1 : IsAlphabetConfig 1 (-1) p.1) (hp2 : IsAlphabetConfig 1 (-1) p.2) (i : V) :
    localOverlap p i = p.1 i * p.2 i := by
  rw [localOverlap_apply]; split_ifs with heq
  · rcases (isAlphabetConfig_iff 1 (-1) p.1).mp hp1 i with h1 | h1 <;> simp [← heq, h1]
  · rcases (isAlphabetConfig_iff 1 (-1) p.1).mp hp1 i with h1 | h1 <;>
      rcases (isAlphabetConfig_iff 1 (-1) p.2).mp hp2 i with h2 | h2 <;>
      first | exact absurd (h1.trans h2.symm) heq | norm_num [h1, h2]

/-- `localOverlap (spinReal p.1, spinReal p.2) i = spinReal p.1 i * spinReal p.2 i`. -/
theorem localOverlap_spinReal_eq_mul {V : Type*} (p : (V → Bool) × (V → Bool)) (i : V) :
    localOverlap (spinReal p.1, spinReal p.2) i = spinReal p.1 i * spinReal p.2 i :=
  localOverlap_eq_mul_of_isAlphabetConfig
    ((isAlphabetConfig_one_neg_one_iff _).mpr (isIsingSpinVec_spinReal p.1))
    ((isAlphabetConfig_one_neg_one_iff _).mpr (isIsingSpinVec_spinReal p.2)) i

/-- Subgraph of `G` induced on the disagreement set `{i | p.1 i ≠ p.2 i}`. -/
def disagreeGraph {V α : Type*} (G : SimpleGraph V) (p : (V → α) × (V → α)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ p.1 u ≠ p.2 u ∧ p.1 v ≠ p.2 v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional unfolding of `disagreeGraph`. -/
theorem disagreeGraph_def {V α : Type*} (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    disagreeGraph G p =
      { Adj := fun u v ↦ G.Adj u v ∧ p.1 u ≠ p.2 u ∧ p.1 v ≠ p.2 v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := rfl

/-- Adjacency characterization in `disagreeGraph G p`. -/
@[simp, grind =] theorem disagreeGraph_adj {V α : Type*} (G : SimpleGraph V)
    (p : (V → α) × (V → α)) (u v : V) :
    (disagreeGraph G p).Adj u v ↔ G.Adj u v ∧ p.1 u ≠ p.2 u ∧ p.1 v ≠ p.2 v := Iff.rfl

/-- `disagreeGraph G p` is a spanning subgraph of `G`. -/
theorem disagreeGraph_le {V α : Type*} (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    disagreeGraph G p ≤ G := fun _ _ h ↦ h.1

/-- `disagreeGraph G p` is invariant under swapping `p`. -/
theorem disagreeGraph_symm_pair {V α : Type*} (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    disagreeGraph G (p.2, p.1) = disagreeGraph G p := by
  ext u v; simp only [disagreeGraph_adj, ne_comm]

/-- For Boolean pairs, `disagreeGraph G p = G.siteOpenGraph (fun i ↦ decide (p.1 i ≠ p.2 i))`. -/
theorem disagreeGraph_bool_eq_siteOpenGraph {V : Type*} (G : SimpleGraph V)
    (p : (V → Bool) × (V → Bool)) :
    disagreeGraph G p = G.siteOpenGraph (fun i ↦ decide (p.1 i ≠ p.2 i)) := by
  ext u v; simp [siteOpenGraph_adj]

/-- Finite set of Houdayer clusters of `p` on `G`. -/
noncomputable def houdayerClusters {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) : Finset (Finset V) :=
  (let _ : DecidableEq V := Classical.decEq V
   Set.toFinite { C : Finset V | ∃ c : (disagreeGraph G p).ConnectedComponent,
     (∃ v ∈ c.supp, p.1 v ≠ p.2 v) ∧ (C : Set V) = c.supp }).toFinset

/-- Definitional unfolding of `houdayerClusters`. -/
theorem houdayerClusters_def {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    houdayerClusters G p = (let _ : DecidableEq V := Classical.decEq V
      Set.toFinite { C : Finset V | ∃ c : (disagreeGraph G p).ConnectedComponent,
        (∃ v ∈ c.supp, p.1 v ≠ p.2 v) ∧ (C : Set V) = c.supp }).toFinset := rfl

/-- Membership characterization in `houdayerClusters G p` via connected components. -/
theorem mem_houdayerClusters_iff_component {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (C : Finset V) :
    C ∈ houdayerClusters G p ↔
      ∃ c : (disagreeGraph G p).ConnectedComponent,
        (∃ v ∈ c.supp, p.1 v ≠ p.2 v) ∧ (C : Set V) = c.supp := Set.Finite.mem_toFinset _

/-- Every Houdayer cluster is nonempty. -/
theorem mem_houdayerClusters_nonempty {V α : Type*} [Fintype V] {G : SimpleGraph V}
    {p : (V → α) × (V → α)} {C : Finset V} (hC : C ∈ houdayerClusters G p) : C.Nonempty :=
  mem_predClusters_nonempty (P := fun i ↦ p.1 i ≠ p.2 i) hC

/-- Every vertex in a Houdayer cluster satisfies `p.1 i ≠ p.2 i`. -/
theorem ne_of_mem_houdayerClusters {V α : Type*} [Fintype V] {G : SimpleGraph V}
    {p : (V → α) × (V → α)} {C : Finset V} {i : V} (hC : C ∈ houdayerClusters G p)
    (hi : i ∈ C) : p.1 i ≠ p.2 i := pred_of_mem_predClusters (P := fun i ↦ p.1 i ≠ p.2 i) hC hi

/-- The induced subgraph of `G` on any Houdayer cluster is connected. -/
theorem connected_induce_of_mem_houdayerClusters {V α : Type*} [Fintype V] {G : SimpleGraph V}
    {p : (V → α) × (V → α)} {C : Finset V} (hC : C ∈ houdayerClusters G p) :
    (G.induce (C : Set V)).Connected :=
  connected_induce_of_mem_predClusters (P := fun i ↦ p.1 i ≠ p.2 i) hC

/-- Distinct Houdayer clusters are pairwise disjoint. -/
theorem disjoint_of_mem_houdayerClusters {V α : Type*} [Fintype V] {G : SimpleGraph V}
    {p : (V → α) × (V → α)} {C₁ C₂ : Finset V} (h₁ : C₁ ∈ houdayerClusters G p)
    (h₂ : C₂ ∈ houdayerClusters G p) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ :=
  disjoint_of_mem_predClusters (P := fun i ↦ p.1 i ≠ p.2 i) h₁ h₂ hne

/-- The union of all Houdayer clusters equals `{i | p.1 i ≠ p.2 i}`. -/
theorem mem_biUnion_houdayerClusters_iff {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (i : V) :
    i ∈ (houdayerClusters G p).biUnion id ↔ p.1 i ≠ p.2 i :=
  mem_biUnion_predClusters_iff G (fun i ↦ p.1 i ≠ p.2 i) i

/-- Boundary lemma: if `i ∈ T.biUnion id` for `T ⊆ houdayerClusters G p`, `G.Adj i j`, and
`j ∉ T.biUnion id`, then `p.1 j = p.2 j`. -/
theorem eq_of_adj_mem_biUnion_not_mem_biUnion {V α : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : (V → α) × (V → α)} {T : Finset (Finset V)}
    (hT : T ⊆ houdayerClusters G p) {i j : V} (hij : G.Adj i j)
    (hi : i ∈ T.biUnion id) (hj : j ∉ T.biUnion id) : p.1 j = p.2 j := by
  rw [Finset.mem_biUnion] at hi hj; rcases hi with ⟨C, hCT, hiC⟩
  exact not_not.mp (not_pred_of_adj_boundary (P := fun i ↦ p.1 i ≠ p.2 i)
    hT hij hCT hiC fun D hDT hjD ↦ hj ⟨D, hDT, hjD⟩)

/-- There are no Houdayer clusters iff `p.1 = p.2`. -/
@[simp, grind =] theorem houdayerClusters_eq_empty_iff {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) : houdayerClusters G p = ∅ ↔ p.1 = p.2 := by
  change predClusters G (fun i ↦ p.1 i ≠ p.2 i) = ∅ ↔ _
  rw [predClusters_eq_empty_iff, funext_iff]; simp only [not_not]

/-- The number of Houdayer clusters is at most `Fintype.card V`. -/
theorem card_houdayerClusters_le_card {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    (houdayerClusters G p).card ≤ Fintype.card V :=
  card_predClusters_le_card G (fun i ↦ p.1 i ≠ p.2 i)

/-- Swapping the two configurations preserves `houdayerClusters`. -/
theorem houdayerClusters_symm {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    houdayerClusters G (p.2, p.1) = houdayerClusters G p := predClusters_congr G fun _ ↦ ne_comm

/-- Subgraph of `G` induced on the agreement set `{i | p.1 i = p.2 i}`. -/
def agreeGraph {V α : Type*} (G : SimpleGraph V) (p : (V → α) × (V → α)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ p.1 u = p.2 u ∧ p.1 v = p.2 v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional unfolding of `agreeGraph`. -/
theorem agreeGraph_def {V α : Type*} (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    agreeGraph G p =
      { Adj := fun u v ↦ G.Adj u v ∧ p.1 u = p.2 u ∧ p.1 v = p.2 v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := rfl

/-- Adjacency characterization in `agreeGraph G p`. -/
@[simp, grind =] theorem agreeGraph_adj {V α : Type*} (G : SimpleGraph V)
    (p : (V → α) × (V → α)) (u v : V) :
    (agreeGraph G p).Adj u v ↔ G.Adj u v ∧ p.1 u = p.2 u ∧ p.1 v = p.2 v := Iff.rfl

/-- `agreeGraph G p` is a spanning subgraph of `G`. -/
theorem agreeGraph_le {V α : Type*} (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    agreeGraph G p ≤ G := fun _ _ h ↦ h.1

/-- `agreeGraph G p` is invariant under swapping `p`. -/
theorem agreeGraph_symm_pair {V α : Type*} (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    agreeGraph G (p.2, p.1) = agreeGraph G p := by ext u v; simp only [agreeGraph_adj, eq_comm]

/-- Finite set of agreement (`q_i = +1`) clusters of `p` on `G`. -/
noncomputable def agreeClusters {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) : Finset (Finset V) :=
  (let _ : DecidableEq V := Classical.decEq V
   Set.toFinite { C : Finset V | ∃ c : (agreeGraph G p).ConnectedComponent,
     (∃ v ∈ c.supp, p.1 v = p.2 v) ∧ (C : Set V) = c.supp }).toFinset

/-- Definitional unfolding of `agreeClusters`. -/
theorem agreeClusters_def {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    agreeClusters G p = (let _ : DecidableEq V := Classical.decEq V
      Set.toFinite { C : Finset V | ∃ c : (agreeGraph G p).ConnectedComponent,
        (∃ v ∈ c.supp, p.1 v = p.2 v) ∧ (C : Set V) = c.supp }).toFinset := rfl

/-- Membership characterization in `agreeClusters G p` via connected components. -/
theorem mem_agreeClusters_iff_component {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (C : Finset V) :
    C ∈ agreeClusters G p ↔
      ∃ c : (agreeGraph G p).ConnectedComponent,
        (∃ v ∈ c.supp, p.1 v = p.2 v) ∧ (C : Set V) = c.supp := Set.Finite.mem_toFinset _

/-- Every agreement cluster is nonempty. -/
theorem mem_agreeClusters_nonempty {V α : Type*} [Fintype V] {G : SimpleGraph V}
    {p : (V → α) × (V → α)} {C : Finset V} (hC : C ∈ agreeClusters G p) : C.Nonempty :=
  mem_predClusters_nonempty (P := fun i ↦ p.1 i = p.2 i) hC

/-- Every vertex in an agreement cluster satisfies `p.1 i = p.2 i`. -/
theorem eq_of_mem_agreeClusters {V α : Type*} [Fintype V] {G : SimpleGraph V}
    {p : (V → α) × (V → α)} {C : Finset V} {i : V} (hC : C ∈ agreeClusters G p)
    (hi : i ∈ C) : p.1 i = p.2 i := pred_of_mem_predClusters (P := fun i ↦ p.1 i = p.2 i) hC hi

/-- The induced subgraph of `G` on any agreement cluster is connected. -/
theorem connected_induce_of_mem_agreeClusters {V α : Type*} [Fintype V] {G : SimpleGraph V}
    {p : (V → α) × (V → α)} {C : Finset V} (hC : C ∈ agreeClusters G p) :
    (G.induce (C : Set V)).Connected :=
  connected_induce_of_mem_predClusters (P := fun i ↦ p.1 i = p.2 i) hC

/-- Distinct agreement clusters are pairwise disjoint. -/
theorem disjoint_of_mem_agreeClusters {V α : Type*} [Fintype V] {G : SimpleGraph V}
    {p : (V → α) × (V → α)} {C₁ C₂ : Finset V} (h₁ : C₁ ∈ agreeClusters G p)
    (h₂ : C₂ ∈ agreeClusters G p) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ :=
  disjoint_of_mem_predClusters (P := fun i ↦ p.1 i = p.2 i) h₁ h₂ hne

/-- The union of all agreement clusters equals `{i | p.1 i = p.2 i}`. -/
theorem mem_biUnion_agreeClusters_iff {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (i : V) :
    i ∈ (agreeClusters G p).biUnion id ↔ p.1 i = p.2 i :=
  mem_biUnion_predClusters_iff G (fun i ↦ p.1 i = p.2 i) i

/-- Boundary lemma for agreement clusters: if `i ∈ T.biUnion id` for `T ⊆ agreeClusters G p`,
`G.Adj i j`, and `j ∉ T.biUnion id`, then `p.1 j ≠ p.2 j`. -/
theorem ne_of_adj_mem_agreeClusters_boundary {V α : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : (V → α) × (V → α)} {T : Finset (Finset V)}
    (hT : T ⊆ agreeClusters G p) {i j : V} (hij : G.Adj i j)
    (hi : i ∈ T.biUnion id) (hj : j ∉ T.biUnion id) : p.1 j ≠ p.2 j := by
  rw [Finset.mem_biUnion] at hi hj; rcases hi with ⟨C, hCT, hiC⟩
  exact not_pred_of_adj_boundary (P := fun i ↦ p.1 i = p.2 i)
    hT hij hCT hiC fun D hDT hjD ↦ hj ⟨D, hDT, hjD⟩

/-- Swapping the two configurations preserves `agreeClusters`. -/
theorem agreeClusters_symm {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    agreeClusters G (p.2, p.1) = agreeClusters G p := predClusters_congr G fun _ ↦ eq_comm

end OverlapAndClusters

/-! ### Generalized and original Houdayer moves, invariance, and energy conservation -/

section HoudayerMoves

/-- Binary-alphabet inversion $\bar{x}$ on $\{a, b\}$ sending $a \mapsto b$ and $b \mapsto a$. -/
noncomputable def alphabetInvert (a b x : ℝ) : ℝ :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ; if x = a then b else a

/-- Definitional unfolding of `alphabetInvert`. -/
theorem alphabetInvert_def (a b x : ℝ) :
    alphabetInvert a b x = @ite ℝ (x = a) (Classical.decEq ℝ x a) b a := rfl

/-- Evaluating `alphabetInvert` with an explicit decidability instance. -/
@[simp, grind =] theorem alphabetInvert_apply (a b x : ℝ) [Decidable (x = a)] :
    alphabetInvert a b x = if x = a then b else a := by
  dsimp only [alphabetInvert]
  exact congrArg (fun inst ↦ @ite ℝ (x = a) inst b a) (Subsingleton.elim _ _)

/-- Inverting `a` in `{a, b}` yields `b`. -/
theorem alphabetInvert_left (a b : ℝ) : alphabetInvert a b a = b := by classical simp

/-- Inverting `b` in `{a, b}` yields `a` whenever `a ≠ b`. -/
theorem alphabetInvert_right {a b : ℝ} (hab : a ≠ b) : alphabetInvert a b b = a := by
  classical simp [alphabetInvert_apply, hab.symm]

/-- Generalized Houdayer move: exchanges coordinates of `p.1` and `p.2` on `T.biUnion id`. -/
noncomputable def houdayerMove {V α : Type*} (p : (V → α) × (V → α))
    (T : Finset (Finset V)) : (V → α) × (V → α) :=
  let _ : DecidableEq V := Classical.decEq V
  (fun i ↦ if i ∈ T.biUnion id then p.2 i else p.1 i,
   fun i ↦ if i ∈ T.biUnion id then p.1 i else p.2 i)

/-- Definitional unfolding of `houdayerMove` for an arbitrary `DecidableEq V` instance. -/
theorem houdayerMove_def {V α : Type*} [DecidableEq V] (p : (V → α) × (V → α))
    (T : Finset (Finset V)) :
    houdayerMove p T = (fun i ↦ if i ∈ T.biUnion id then p.2 i else p.1 i,
      fun i ↦ if i ∈ T.biUnion id then p.1 i else p.2 i) := by
  classical
  ext i <;> dsimp only [houdayerMove] <;> simp only [Finset.mem_biUnion, id_eq]

/-- First coordinate of `houdayerMove p T` at site `i`. -/
@[simp, grind =] theorem houdayerMove_fst_apply {V α : Type*} [DecidableEq V]
    (p : (V → α) × (V → α)) (T : Finset (Finset V)) (i : V) :
    (houdayerMove p T).1 i = if i ∈ T.biUnion id then p.2 i else p.1 i := by rw [houdayerMove_def]

/-- Second coordinate of `houdayerMove p T` at site `i`. -/
@[simp, grind =] theorem houdayerMove_snd_apply {V α : Type*} [DecidableEq V]
    (p : (V → α) × (V → α)) (T : Finset (Finset V)) (i : V) :
    (houdayerMove p T).2 i = if i ∈ T.biUnion id then p.1 i else p.2 i := by rw [houdayerMove_def]

private lemma houdayerMove_fst_of_mem {V α : Type*} (p : (V → α) × (V → α))
    {T : Finset (Finset V)} {C : Finset V} (hC : C ∈ T) {i : V} (hi : i ∈ C) :
    (houdayerMove p T).1 i = p.2 i := by
  classical
  rw [houdayerMove_fst_apply]; split_ifs with h <;>
    [rfl; exact absurd (Finset.mem_biUnion.mpr ⟨C, hC, hi⟩) h]

private lemma houdayerMove_fst_of_notMem {V α : Type*} (p : (V → α) × (V → α))
    {T : Finset (Finset V)} {i : V} (hi : ∀ C ∈ T, i ∉ C) : (houdayerMove p T).1 i = p.1 i := by
  classical
  rw [houdayerMove_fst_apply]; split_ifs with h <;>
    [exact absurd h (by simpa [Finset.mem_biUnion] using hi); rfl]

/-- Applying `houdayerMove` with `∅` leaves `p` unchanged. -/
@[simp, grind =] theorem houdayerMove_empty {V α : Type*} (p : (V → α) × (V → α)) :
    houdayerMove p ∅ = p := by classical ext i <;> simp

private lemma alphabetInvert_eq_other {a b x y : ℝ} (hab : a ≠ b)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hne : x ≠ y) : alphabetInvert a b x = y := by
  rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2 <;>
    first | exact absurd (hx1.trans hy1.symm) hne | exact absurd (hx2.trans hy2.symm) hne |
      (rw [hx1, hy2, alphabetInvert_left]) | (rw [hx2, hy1, alphabetInvert_right hab])

/-- For configurations over `{a, b}`, `houdayerMove` on `T ⊆ houdayerClusters G p` agrees with
`alphabetInvert a b` on covered sites. -/
theorem houdayerMove_eq_invert_of_isAlphabetConfig {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : ℝ} (hab : a ≠ b) {p : (V → ℝ) × (V → ℝ)}
    (hp1 : IsAlphabetConfig a b p.1) (hp2 : IsAlphabetConfig a b p.2)
    {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p) :
    houdayerMove p T =
      (fun i ↦ if i ∈ T.biUnion id then alphabetInvert a b (p.1 i) else p.1 i,
       fun i ↦ if i ∈ T.biUnion id then alphabetInvert a b (p.2 i) else p.2 i) := by
  ext i <;> by_cases hi : i ∈ T.biUnion id <;>
    simp only [houdayerMove_fst_apply, houdayerMove_snd_apply, hi, ↓reduceIte] <;>
    obtain ⟨C, hCT, hiC⟩ := Finset.mem_biUnion.mp hi
  · exact (alphabetInvert_eq_other hab ((isAlphabetConfig_iff a b p.1).mp hp1 i)
      ((isAlphabetConfig_iff a b p.2).mp hp2 i) (ne_of_mem_houdayerClusters (hT hCT) hiC)).symm
  · exact (alphabetInvert_eq_other hab ((isAlphabetConfig_iff a b p.2).mp hp2 i)
      ((isAlphabetConfig_iff a b p.1).mp hp1 i)
      (ne_of_mem_houdayerClusters (hT hCT) hiC).symm).symm

/-- For Ising spins in `{-1, +1}^V`, `houdayerMove` on `T ⊆ houdayerClusters G p` negates spins
on covered sites. -/
theorem houdayerMove_eq_neg_of_isIsing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : (V → ℝ) × (V → ℝ)}
    (hp1 : Optimization.Qubo.IsIsingSpinVec p.1) (hp2 : Optimization.Qubo.IsIsingSpinVec p.2)
    {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p) :
    houdayerMove p T = (fun i ↦ if i ∈ T.biUnion id then -p.1 i else p.1 i,
      fun i ↦ if i ∈ T.biUnion id then -p.2 i else p.2 i) := by
  rw [houdayerMove_eq_invert_of_isAlphabetConfig (by norm_num : (1 : ℝ) ≠ -1)
    ((isAlphabetConfig_one_neg_one_iff p.1).mpr hp1)
    ((isAlphabetConfig_one_neg_one_iff p.2).mpr hp2) hT]
  ext i <;> by_cases hi : i ∈ T.biUnion id <;> simp only [hi, ↓reduceIte] <;>
    [rcases (Optimization.Qubo.isIsingSpinVec_iff p.1).mp hp1 i with h1 | h1 <;> simp [h1];
     rcases (Optimization.Qubo.isIsingSpinVec_iff p.2).mp hp2 i with h2 | h2 <;> simp [h2]]

/-- For Boolean configurations, `houdayerMove` on `T ⊆ houdayerClusters G p` applies `!` on
covered sites. -/
theorem houdayerMove_eq_not_bool {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : (V → Bool) × (V → Bool)}
    {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p) :
    houdayerMove p T = (fun i ↦ if i ∈ T.biUnion id then !p.1 i else p.1 i,
      fun i ↦ if i ∈ T.biUnion id then !p.2 i else p.2 i) := by
  ext i <;> by_cases hi : i ∈ T.biUnion id <;>
    simp only [houdayerMove_fst_apply, houdayerMove_snd_apply, hi, ↓reduceIte] <;>
    obtain ⟨C, hCT, hiC⟩ := Finset.mem_biUnion.mp hi <;>
    have hne := ne_of_mem_houdayerClusters (hT hCT) hiC <;>
    cases h1 : p.1 i <;> cases h2 : p.2 i <;> simp_all

private lemma houdayerMove_ne_iff {V α : Type*} (p : (V → α) × (V → α))
    (T : Finset (Finset V)) (i : V) :
    (houdayerMove p T).1 i ≠ (houdayerMove p T).2 i ↔ p.1 i ≠ p.2 i := by
  classical
  simp only [houdayerMove_fst_apply, houdayerMove_snd_apply]; split_ifs <;> simp [ne_comm]

/-- Any `houdayerMove p T` preserves `disagreeGraph G p`. -/
theorem disagreeGraph_houdayerMove {V α : Type*} (G : SimpleGraph V)
    (p : (V → α) × (V → α)) (T : Finset (Finset V)) :
    disagreeGraph G (houdayerMove p T) = disagreeGraph G p := by
  ext u v; simp only [disagreeGraph_adj, houdayerMove_ne_iff]

/-- Any `houdayerMove p T` preserves `houdayerClusters G p`. -/
@[simp, grind =] theorem houdayerClusters_houdayerMove {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (T : Finset (Finset V)) :
    houdayerClusters G (houdayerMove p T) = houdayerClusters G p :=
  predClusters_congr G (houdayerMove_ne_iff p T)

/-- Applying `houdayerMove · T` twice restores `p`. -/
@[simp, grind =] theorem houdayerMove_involutive {V α : Type*} (p : (V → α) × (V → α))
    (T : Finset (Finset V)) : houdayerMove (houdayerMove p T) T = p := by
  classical ext i <;> by_cases hi : i ∈ T.biUnion id <;> simp [hi]

/-- **Total energy conservation for the generalized Houdayer move**: for $T \subseteq \mathcal{C}$,
$\mathcal{H}(\tau^{(1)}) + \mathcal{H}(\tau^{(2)}) =
\mathcal{H}(\sigma^{(1)}) + \mathcal{H}(\sigma^{(2)})$. -/
theorem graphHamiltonian_houdayerMove_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (p : (V → ℝ) × (V → ℝ))
    {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p) :
    graphHamiltonian G J h (houdayerMove p T).1 + graphHamiltonian G J h (houdayerMove p T).2 =
      graphHamiltonian G J h p.1 + graphHamiltonian G J h p.2 := by
  classical
  simp only [graphHamiltonian_def, graphHamiltonianLin_def, graphHamiltonianQuad_def]
  have hlin : ∑ i : V, (h i * (houdayerMove p T).1 i + h i * (houdayerMove p T).2 i) =
      ∑ i : V, (h i * p.1 i + h i * p.2 i) := Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : i ∈ T.biUnion id <;> simp [hi]; ring
  have hquad : ∑ e ∈ G.edgeFinset, (J e * edgeSpinProd (houdayerMove p T).1 e +
        J e * edgeSpinProd (houdayerMove p T).2 e) =
      ∑ e ∈ G.edgeFinset, (J e * edgeSpinProd p.1 e + J e * edgeSpinProd p.2 e) :=
    Finset.sum_congr rfl fun e he ↦ by
      induction e using Sym2.ind with
      | _ i j =>
        have hij := G.mem_edgeFinset.mp he
        simp only [edgeSpinProd_mk, houdayerMove_fst_apply, houdayerMove_snd_apply]
        by_cases hi : i ∈ T.biUnion id <;> by_cases hj : j ∈ T.biUnion id <;>
          simp only [hi, hj, ↓reduceIte]
        · ring
        · rw [eq_of_adj_mem_biUnion_not_mem_biUnion hT hij hi hj]; ring
        · rw [eq_of_adj_mem_biUnion_not_mem_biUnion hT hij.symm hj hi]; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hlin hquad; linarith

/-- Total energy conservation for the original single-cluster Houdayer move (`T = {C}`). -/
theorem graphHamiltonian_houdayerMove_singleton_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (p : (V → ℝ) × (V → ℝ))
    {C : Finset V} (hC : C ∈ houdayerClusters G p) :
    graphHamiltonian G J h (houdayerMove p {C}).1 +
        graphHamiltonian G J h (houdayerMove p {C}).2 =
      graphHamiltonian G J h p.1 + graphHamiltonian G J h p.2 :=
  graphHamiltonian_houdayerMove_add G J h p (Finset.singleton_subset_iff.mpr hC)

/-- Embedding Boolean configurations via `spinReal` preserves Houdayer clusters. -/
theorem houdayerClusters_spinReal {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → Bool) × (V → Bool)) :
    houdayerClusters G (spinReal p.1, spinReal p.2) = houdayerClusters G p :=
  predClusters_congr G fun i ↦ by
    simp only [spinReal_apply]; cases p.1 i <;> cases p.2 i <;> simp <;> norm_num

/-- `spinReal` intertwines coordinatewise with `houdayerMove`. -/
theorem spinReal_houdayerMove {V : Type*} (p : (V → Bool) × (V → Bool))
    (T : Finset (Finset V)) :
    (spinReal (houdayerMove p T).1, spinReal (houdayerMove p T).2) =
      houdayerMove (spinReal p.1, spinReal p.2) T := by
  classical
  ext i <;> simp only [spinReal_apply, houdayerMove_fst_apply, houdayerMove_snd_apply] <;>
    split_ifs <;> rfl

/-- Total energy conservation for generalized Houdayer moves on Boolean configurations. -/
theorem graphHamiltonian_spinReal_houdayerMove_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (p : (V → Bool) × (V → Bool))
    {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p) :
    graphHamiltonian G J h (spinReal (houdayerMove p T).1) +
        graphHamiltonian G J h (spinReal (houdayerMove p T).2) =
      graphHamiltonian G J h (spinReal p.1) + graphHamiltonian G J h (spinReal p.2) := by
  have heq := graphHamiltonian_houdayerMove_add G J h (spinReal p.1, spinReal p.2)
    ((houdayerClusters_spinReal G p).symm ▸ hT)
  simpa only [← congrArg Prod.fst (spinReal_houdayerMove p T),
    ← congrArg Prod.snd (spinReal_houdayerMove p T)] using heq

/-- Simultaneous sign-flip move negating both configurations on `S : Finset V`. -/
noncomputable def signFlipMove {V : Type*} (p : (V → ℝ) × (V → ℝ)) (S : Finset V) :
    (V → ℝ) × (V → ℝ) :=
  let _ : DecidableEq V := Classical.decEq V
  (fun i ↦ if i ∈ S then -p.1 i else p.1 i, fun i ↦ if i ∈ S then -p.2 i else p.2 i)

/-- Definitional unfolding of `signFlipMove` for an arbitrary `DecidableEq V` instance. -/
theorem signFlipMove_def {V : Type*} [DecidableEq V] (p : (V → ℝ) × (V → ℝ)) (S : Finset V) :
    signFlipMove p S = (fun i ↦ if i ∈ S then -p.1 i else p.1 i,
      fun i ↦ if i ∈ S then -p.2 i else p.2 i) := by
  ext i <;> dsimp only [signFlipMove] <;> split_ifs <;> rfl

/-- First coordinate of `signFlipMove p S` at site `i`. -/
@[simp, grind =] theorem signFlipMove_fst_apply {V : Type*} [DecidableEq V]
    (p : (V → ℝ) × (V → ℝ)) (S : Finset V) (i : V) :
    (signFlipMove p S).1 i = if i ∈ S then -p.1 i else p.1 i := by rw [signFlipMove_def]

/-- Second coordinate of `signFlipMove p S` at site `i`. -/
@[simp, grind =] theorem signFlipMove_snd_apply {V : Type*} [DecidableEq V]
    (p : (V → ℝ) × (V → ℝ)) (S : Finset V) (i : V) :
    (signFlipMove p S).2 i = if i ∈ S then -p.2 i else p.2 i := by rw [signFlipMove_def]

/-- Applying `signFlipMove` on `∅` leaves `p` unchanged. -/
@[simp, grind =] theorem signFlipMove_empty {V : Type*} (p : (V → ℝ) × (V → ℝ)) :
    signFlipMove p ∅ = p := by classical ext i <;> simp

/-- `signFlipMove · S` is an involution. -/
@[simp, grind =] theorem signFlipMove_involutive {V : Type*} (p : (V → ℝ) × (V → ℝ))
    (S : Finset V) : signFlipMove (signFlipMove p S) S = p := by
  classical ext i <;> by_cases hi : i ∈ S <;> simp [hi]

private lemma add_eq_zero_of_isAlphabetConfig_neg_self {V : Type*} {a : ℝ}
    {p : (V → ℝ) × (V → ℝ)} (hp1 : IsAlphabetConfig (-a) a p.1)
    (hp2 : IsAlphabetConfig (-a) a p.2) {i : V} (hne : p.1 i ≠ p.2 i) : p.1 i + p.2 i = 0 := by
  rcases (isAlphabetConfig_iff (-a) a p.1).mp hp1 i with h1 | h1 <;>
    rcases (isAlphabetConfig_iff (-a) a p.2).mp hp2 i with h2 | h2 <;>
    [exact absurd (h1.trans h2.symm) hne; linarith; linarith;
     exact absurd (h1.trans h2.symm) hne]

/-- At `h = 0` over `{-a, a}`, flipping `Tpos ⊆ agreeClusters G p` together with
`Tneg ⊆ houdayerClusters G p` preserves total energy. -/
theorem graphHamiltonian_signFlipMove_add_zero_field {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (a : ℝ) (p : (V → ℝ) × (V → ℝ))
    (hp1 : IsAlphabetConfig (-a) a p.1) (hp2 : IsAlphabetConfig (-a) a p.2)
    {Tpos Tneg : Finset (Finset V)} (hpos : Tpos ⊆ agreeClusters G p)
    (hneg : Tneg ⊆ houdayerClusters G p) :
    let S : Finset V := Tpos.biUnion id ∪ Tneg.biUnion id
    graphHamiltonian G J 0 (signFlipMove p S).1 +
        graphHamiltonian G J 0 (signFlipMove p S).2 =
      graphHamiltonian G J 0 p.1 + graphHamiltonian G J 0 p.2 := by
  classical
  intro S
  simp only [graphHamiltonian_def, graphHamiltonianLin_zero_field, add_zero,
    graphHamiltonianQuad_def]
  have hboundary : ∀ u v : V, G.Adj u v → u ∈ S → v ∉ S → p.1 u * p.1 v + p.2 u * p.2 v = 0 := by
    intro u v huv hu hv
    rcases Finset.mem_union.mp hu with hupos | huneg
    · obtain ⟨C, hCT, huC⟩ := Finset.mem_biUnion.mp hupos
      linear_combination p.2 u * add_eq_zero_of_isAlphabetConfig_neg_self hp1 hp2
        (ne_of_adj_mem_agreeClusters_boundary hpos huv hupos
          fun h ↦ hv (Finset.mem_union_left _ h)) +
        p.1 v * eq_of_mem_agreeClusters (hpos hCT) huC
    · obtain ⟨C, hCT, huC⟩ := Finset.mem_biUnion.mp huneg
      linear_combination p.2 v * add_eq_zero_of_isAlphabetConfig_neg_self hp1 hp2
        (ne_of_mem_houdayerClusters (hneg hCT) huC) +
        p.1 u * eq_of_adj_mem_biUnion_not_mem_biUnion hneg huv huneg
          fun h ↦ hv (Finset.mem_union_right _ h)
  have hsum : ∑ e ∈ G.edgeFinset, (J e * edgeSpinProd (signFlipMove p S).1 e +
        J e * edgeSpinProd (signFlipMove p S).2 e) =
      ∑ e ∈ G.edgeFinset, (J e * edgeSpinProd p.1 e + J e * edgeSpinProd p.2 e) :=
    Finset.sum_congr rfl fun e he ↦ by
      induction e using Sym2.ind with
      | _ i j =>
        have hij := G.mem_edgeFinset.mp he
        simp only [edgeSpinProd_mk, signFlipMove_fst_apply, signFlipMove_snd_apply]
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, ↓reduceIte]
        · ring
        · linear_combination -2 * J s(i, j) * hboundary i j hij hi hj
        · linear_combination -2 * J s(i, j) * hboundary j i hij.symm hj hi
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum; linarith

private lemma singleton_zero_mem_agreeClusters_top_fin2 {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (h0 : p.1 0 = p.2 0) (h1 : p.1 1 ≠ p.2 1) :
    ({0} : Finset (Fin 2)) ∈ agreeClusters (⊤ : SimpleGraph (Fin 2)) p :=
  singleton_mem_predClusters_of_isolated (P := fun i ↦ p.1 i = p.2 i) (v := 0) h0
    fun w hw ↦ by fin_cases w <;> simp_all

/-- Sharpness counterexample for nonzero external field (`h ≠ 0`) on $K_2$ with `J = 1, h = 1`.
-/
theorem remark_3_2_nonzero_field_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (J : Sym2 (Fin 2) → ℝ) (h : Fin 2 → ℝ)
      (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (Tpos : Finset (Finset (Fin 2))),
      (∀ e, J e ≠ 0) ∧ (∀ i, h i ≠ 0) ∧
      IsAlphabetConfig (-1) 1 p.1 ∧ IsAlphabetConfig (-1) 1 p.2 ∧ Tpos ⊆ agreeClusters G p ∧
      graphHamiltonian G J h (signFlipMove p (Tpos.biUnion id)).1 +
          graphHamiltonian G J h (signFlipMove p (Tpos.biUnion id)).2 ≠
        graphHamiltonian G J h p.1 + graphHamiltonian G J h p.2 := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤; let J : Sym2 (Fin 2) → ℝ := fun _ ↦ 1
  let h : Fin 2 → ℝ := fun _ ↦ 1; let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, -1], ![1, 1])
  let Tpos : Finset (Finset (Fin 2)) := {{0}}
  have hE : G.edgeFinset = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with | _ i j => fin_cases i <;> fin_cases j <;> simp [G]
  refine ⟨G, J, h, p, Tpos, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun i ↦ by fin_cases i <;> simp [p], fun i ↦ by fin_cases i <;> simp [p],
    Finset.singleton_subset_iff.mpr
      (singleton_zero_mem_agreeClusters_top_fin2 (by simp [p]) (by norm_num [p])), fun heq ↦ ?_⟩
  simp only [graphHamiltonian_def, graphHamiltonianQuad_def, graphHamiltonianLin_def, hE,
    Finset.sum_singleton, edgeSpinProd_mk, Fin.sum_univ_two, signFlipMove_fst_apply,
    signFlipMove_snd_apply, Tpos, Fin.isValue] at heq
  norm_num [p, J, h] at heq

/-- Sharpness counterexample for asymmetric binary alphabets (`a + b ≠ 0`) on `{0, 1}` on $K_2$
with `h = 0` and `J = 1`. -/
theorem remark_3_2_asymmetric_alphabet_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (J : Sym2 (Fin 2) → ℝ)
      (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (Tpos : Finset (Finset (Fin 2))),
      (∀ e, J e ≠ 0) ∧ IsAlphabetConfig 0 1 p.1 ∧ IsAlphabetConfig 0 1 p.2 ∧
      Tpos ⊆ agreeClusters G p ∧
      let τ : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
        (fun i ↦ if i ∈ Tpos.biUnion id then alphabetInvert 0 1 (p.1 i) else p.1 i,
         fun i ↦ if i ∈ Tpos.biUnion id then alphabetInvert 0 1 (p.2 i) else p.2 i)
      graphHamiltonian G J 0 τ.1 + graphHamiltonian G J 0 τ.2 ≠
        graphHamiltonian G J 0 p.1 + graphHamiltonian G J 0 p.2 := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤; let J : Sym2 (Fin 2) → ℝ := fun _ ↦ 1
  let p : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], ![1, 1])
  let Tpos : Finset (Finset (Fin 2)) := {{0}}
  have hE : G.edgeFinset = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with | _ i j => fin_cases i <;> fin_cases j <;> simp [G]
  refine ⟨G, J, p, Tpos, fun _ ↦ by norm_num, fun i ↦ by fin_cases i <;> simp [p],
    fun i ↦ by fin_cases i <;> simp [p],
    Finset.singleton_subset_iff.mpr
      (singleton_zero_mem_agreeClusters_top_fin2 (by simp [p]) (by norm_num [p])), ?_⟩
  dsimp only; intro heq
  simp only [graphHamiltonian_def, graphHamiltonianQuad_def, graphHamiltonianLin_zero_field,
    add_zero, hE, Finset.sum_singleton, edgeSpinProd_mk, Tpos, Fin.isValue] at heq
  norm_num [p, J, alphabetInvert_right (by norm_num : (0 : ℝ) ≠ 1)] at heq

/-- Distinct subsets of `houdayerClusters G p` produce distinct pairs under `houdayerMove p`. -/
theorem houdayerMove_injOn_powerset {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    Set.InjOn (houdayerMove p) ((houdayerClusters G p).powerset : Set (Finset (Finset V))) := by
  classical
  intro T₁ hT₁ T₂ hT₂ heq; rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
  have hsub : ∀ A B : Finset (Finset V), A ⊆ houdayerClusters G p →
      B ⊆ houdayerClusters G p → houdayerMove p A = houdayerMove p B → A ⊆ B := by
    intro A B hA hB hAB C hCA; have hC := hA hCA
    obtain ⟨v, hvC⟩ := mem_houdayerClusters_nonempty hC
    have hfst : (houdayerMove p A).1 v = p.2 v := houdayerMove_fst_of_mem p hCA hvC
    rw [hAB] at hfst; by_contra hCB
    rw [houdayerMove_fst_of_notMem p (fun D hDB hvD ↦ Finset.disjoint_left.mp
      (disjoint_of_mem_houdayerClusters hC (hB hDB) fun hCD ↦ hCB (hCD ▸ hDB)) hvC hvD)] at hfst
    exact ne_of_mem_houdayerClusters hC hvC hfst
  exact Finset.Subset.antisymm (hsub T₁ T₂ hT₁ hT₂ heq) (hsub T₂ T₁ hT₂ hT₁ heq.symm)

/-- A generalized Houdayer move reaches exactly $2^{|\mathcal{C}|}$ unique pairs. -/
theorem card_image_powerset_houdayerMove {V α : Type*} [Fintype V]
    [DecidableEq ((V → α) × (V → α))] (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    ((houdayerClusters G p).powerset.image (houdayerMove p)).card =
      2 ^ (houdayerClusters G p).card := by
  rw [Finset.card_image_of_injOn (houdayerMove_injOn_powerset G p), Finset.card_powerset]

private lemma mem_biUnion_sdiff_houdayerClusters_iff {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) {T : Finset (Finset V)}
    (hT : T ⊆ houdayerClusters G p) (i : V) :
    i ∈ (houdayerClusters G p \ T).biUnion id ↔ p.1 i ≠ p.2 i ∧ i ∉ T.biUnion id := by
  rw [Finset.mem_biUnion]; constructor
  · rintro ⟨C, hC, hiC⟩; have hCm := (Finset.mem_sdiff.mp hC).1
    refine ⟨ne_of_mem_houdayerClusters hCm hiC, fun hiT ↦ ?_⟩
    obtain ⟨D, hDT, hiD⟩ := Finset.mem_biUnion.mp hiT
    exact Finset.disjoint_left.mp (disjoint_of_mem_houdayerClusters hCm (hT hDT)
      fun heq ↦ (Finset.mem_sdiff.mp hC).2 (heq ▸ hDT)) hiC hiD
  · rintro ⟨hp, hiT⟩
    obtain ⟨C, hC, hiC⟩ := Finset.mem_biUnion.mp ((mem_biUnion_houdayerClusters_iff G p i).mpr hp)
    exact ⟨C, Finset.mem_sdiff.mpr ⟨hC, fun hCT ↦ hiT (Finset.mem_biUnion.mpr ⟨C, hCT, hiC⟩)⟩, hiC⟩

/-- Complementarity: `houdayerMove p (houdayerClusters G p \ T) = (houdayerMove p T).swap`. -/
theorem houdayerMove_sdiff_eq_swap {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : (V → α) × (V → α))
    {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p) :
    houdayerMove p (houdayerClusters G p \ T) = (houdayerMove p T).swap := by
  have hsite : ∀ i,
      (if i ∈ (houdayerClusters G p \ T).biUnion id then p.2 i else p.1 i) =
          (if i ∈ T.biUnion id then p.1 i else p.2 i) ∧
        (if i ∈ (houdayerClusters G p \ T).biUnion id then p.1 i else p.2 i) =
          (if i ∈ T.biUnion id then p.2 i else p.1 i) := fun i ↦ by
    by_cases h1 : i ∈ (houdayerClusters G p \ T).biUnion id <;>
      by_cases h2 : i ∈ T.biUnion id <;> simp only [h1, h2, ↓reduceIte]
    · rw [mem_biUnion_sdiff_houdayerClusters_iff G p hT] at h1; exact absurd h2 h1.2
    · trivial
    · trivial
    · have hp : p.1 i = p.2 i := by
        by_contra hne; exact h1 ((mem_biUnion_sdiff_houdayerClusters_iff G p hT i).mpr ⟨hne, h2⟩)
      exact ⟨hp, hp.symm⟩
  ext i
  · simp only [Prod.fst_swap, houdayerMove_fst_apply, houdayerMove_snd_apply]; exact (hsite i).1
  · simp only [Prod.snd_swap, houdayerMove_snd_apply, houdayerMove_fst_apply]; exact (hsite i).2

/-- Swapping all Houdayer clusters `houdayerClusters G p` yields `p.swap`. -/
theorem houdayerMove_all_eq_swap {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    houdayerMove p (houdayerClusters G p) = p.swap := by
  classical
  ext i <;> simp only [Prod.fst_swap, Prod.snd_swap, houdayerMove_fst_apply,
    houdayerMove_snd_apply, mem_biUnion_houdayerClusters_iff] <;>
    by_cases hp : p.1 i = p.2 i <;> simp [hp]

/-- Finite set of pairs reachable from `p` under the original single-cluster Houdayer move. -/
noncomputable def origReachablePairs {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) : Finset ((V → α) × (V → α)) :=
  let _ : DecidableEq ((V → α) × (V → α)) := Classical.decEq _
  insert p ((houdayerClusters G p).image (fun C ↦ houdayerMove p {C}))

/-- Definitional unfolding of `origReachablePairs`. -/
theorem origReachablePairs_def {V α : Type*} [Fintype V] [DecidableEq ((V → α) × (V → α))]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    origReachablePairs G p =
      insert p ((houdayerClusters G p).image (fun C ↦ houdayerMove p {C})) := by
  ext q; dsimp only [origReachablePairs]; simp only [Finset.mem_insert, Finset.mem_image]

/-- Membership characterization for `origReachablePairs G p`. -/
@[simp, grind =] theorem mem_origReachablePairs_iff {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p q : (V → α) × (V → α)) :
    q ∈ origReachablePairs G p ↔ q = p ∨ ∃ C ∈ houdayerClusters G p, houdayerMove p {C} = q := by
  classical rw [origReachablePairs_def, Finset.mem_insert, Finset.mem_image]

/-- The original single-cluster Houdayer move reaches exactly `|𝒞| + 1` unique pairs. -/
theorem card_origReachablePairs {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    (origReachablePairs G p).card = (houdayerClusters G p).card + 1 := by
  classical
  rw [origReachablePairs_def]
  have hp_notMem : p ∉ (houdayerClusters G p).image (fun C ↦ houdayerMove p {C}) := by
    rw [Finset.mem_image]; rintro ⟨C, hC, hpeq⟩
    obtain ⟨v, hvC⟩ := mem_houdayerClusters_nonempty hC
    have hfst := congrFun (congrArg Prod.fst hpeq) v
    rw [houdayerMove_fst_of_mem p (Finset.mem_singleton_self C) hvC] at hfst
    exact ne_of_mem_houdayerClusters hC hvC hfst.symm
  have hinj : Set.InjOn (fun C ↦ houdayerMove p {C}) (houdayerClusters G p) := fun _ h₁ _ h₂ heq ↦
    Finset.singleton_injective (houdayerMove_injOn_powerset G p
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr h₁))
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr h₂)) heq)
  rw [Finset.card_insert_of_notMem hp_notMem, Finset.card_image_of_injOn hinj]

/-- When there is a unique Houdayer cluster `C`, `houdayerMove p {C} = p.swap`. -/
theorem origSingleCluster_eq_swap {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α))
    (hcard : (houdayerClusters G p).card = 1) {C : Finset V} (hC : C ∈ houdayerClusters G p) :
    houdayerMove p {C} = p.swap := by
  obtain ⟨D, hD⟩ := Finset.card_eq_one.mp hcard
  have hCD : C = D := Finset.mem_singleton.mp (hD ▸ hC)
  rw [hCD, ← hD]; exact houdayerMove_all_eq_swap G p

/-- On the complete graph `⊤`, there is at most one Houdayer cluster. -/
theorem card_houdayerClusters_top_le_one {V α : Type*} [Fintype V]
    (p : (V → α) × (V → α)) : (houdayerClusters (⊤ : SimpleGraph V) p).card ≤ 1 := by
  rw [Finset.card_le_one]; intro C₁ hC₁ C₂ hC₂
  obtain ⟨v₁, hv₁⟩ := mem_houdayerClusters_nonempty hC₁
  obtain ⟨v₂, hv₂⟩ := mem_houdayerClusters_nonempty hC₂
  by_contra hne; have hdisj := disjoint_of_mem_houdayerClusters hC₁ hC₂ hne
  by_cases hv : v₁ = v₂
  · exact Finset.disjoint_left.mp hdisj hv₁ (hv ▸ hv₂)
  · obtain ⟨c₁, _, hsupp₁⟩ := (mem_houdayerClusters_iff_component (⊤ : SimpleGraph V) p C₁).mp hC₁
    exact Finset.disjoint_left.mp hdisj (Finset.mem_coe.mp (hsupp₁ ▸
      (c₁.mem_supp_congr_adj ⟨hv, ne_of_mem_houdayerClusters hC₁ hv₁,
        ne_of_mem_houdayerClusters hC₂ hv₂⟩).mp (hsupp₁ ▸ Finset.mem_coe.mpr hv₁))) hv₂

/-- On the complete graph `⊤`, there is a unique Houdayer cluster iff `p.1 ≠ p.2`. -/
theorem card_houdayerClusters_top_eq_one {V α : Type*} [Fintype V]
    (p : (V → α) × (V → α)) : (houdayerClusters (⊤ : SimpleGraph V) p).card = 1 ↔ p.1 ≠ p.2 :=
  ⟨fun hcard hp ↦ by
    rw [(houdayerClusters_eq_empty_iff (⊤ : SimpleGraph V) p).mpr hp, Finset.card_empty] at hcard
    norm_num at hcard,
   fun hp ↦ le_antisymm (card_houdayerClusters_top_le_one p) (Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr
      (mt (houdayerClusters_eq_empty_iff (⊤ : SimpleGraph V) p).mp hp)))⟩

end HoudayerMoves

/-! ### Original cluster selection probability and Appendix A percolation bridge -/

section PercolationAndSelection

/-- Selection probability $|C| / \sum_{D \in \mathcal{C}} |D|$ of Houdayer cluster `C`. -/
noncomputable def origClusterSelectProb {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (C : Finset V) : ℝ :=
  (C.card : ℝ) / ((∑ D ∈ houdayerClusters G p, D.card : ℕ) : ℝ)

/-- Definitional unfolding of `origClusterSelectProb`. -/
theorem origClusterSelectProb_def {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    origClusterSelectProb G p =
      fun C ↦ (C.card : ℝ) / ((∑ D ∈ houdayerClusters G p, D.card : ℕ) : ℝ) := rfl

/-- Evaluation of `origClusterSelectProb` on a cluster `C`. -/
@[simp, grind =] theorem origClusterSelectProb_apply {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (C : Finset V) :
    origClusterSelectProb G p C =
      (C.card : ℝ) / ((∑ D ∈ houdayerClusters G p, D.card : ℕ) : ℝ) := rfl

/-- Every cluster selection weight `origClusterSelectProb G p C` is nonnegative. -/
theorem origClusterSelectProb_nonneg {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) (C : Finset V) :
    0 ≤ origClusterSelectProb G p C := by rw [origClusterSelectProb_apply]; positivity

/-- The total cardinality of all Houdayer clusters equals the number of disagreement sites. -/
theorem sum_card_houdayerClusters_eq_disagree_card {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    ∑ D ∈ houdayerClusters G p, D.card =
      (Finset.univ.filter (fun i : V ↦ p.1 i ≠ p.2 i)).card := by
  classical
  have hdisj : ((houdayerClusters G p) : Set (Finset V)).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ hne ↦ disjoint_of_mem_houdayerClusters h₁ h₂ hne
  have hunion : (houdayerClusters G p).biUnion id =
      Finset.univ.filter (fun i : V ↦ p.1 i ≠ p.2 i) := by
    ext i
    simp only [mem_biUnion_houdayerClusters_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  change ∑ D ∈ houdayerClusters G p, (id D).card = _; rw [← Finset.card_biUnion hdisj, hunion]

/-- Uniformly picking a disagreement site chooses `C` with probability
`origClusterSelectProb G p C`. -/
theorem origClusterSelectProb_eq_site_count {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (G : SimpleGraph V) (p : (V → α) × (V → α))
    {C : Finset V} (hC : C ∈ houdayerClusters G p) :
    origClusterSelectProb G p C =
      ((Finset.univ.filter
          (fun i : V ↦ ∃ D ∈ houdayerClusters G p, i ∈ D ∧ D = C)).card : ℝ) /
        ((Finset.univ.filter (fun i : V ↦ p.1 i ≠ p.2 i)).card : ℝ) := by
  rw [origClusterSelectProb_apply, sum_card_houdayerClusters_eq_disagree_card]; congr 1
  have hfilt : Finset.univ.filter (fun i : V ↦ ∃ D ∈ houdayerClusters G p, i ∈ D ∧ D = C) = C := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, _, hiD, hDC⟩ ↦ hDC ▸ hiD, fun hiC ↦ ⟨C, hC, hiC, rfl⟩⟩
  rw [hfilt]

/-- Whenever `p.1 ≠ p.2`, the cluster selection probabilities sum to `1`. -/
theorem sum_origClusterSelectProb_eq_one {V α : Type*} [Fintype V]
    (G : SimpleGraph V) {p : (V → α) × (V → α)} (hp : p.1 ≠ p.2) :
    ∑ C ∈ houdayerClusters G p, origClusterSelectProb G p C = 1 := by
  obtain ⟨D₀, hD₀⟩ := Finset.nonempty_iff_ne_empty.mpr
    (mt (houdayerClusters_eq_empty_iff G p).mp hp)
  have hpos : (0 : ℝ) < ((∑ D ∈ houdayerClusters G p, D.card : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨D₀, hD₀, Finset.card_pos.mpr (mem_houdayerClusters_nonempty hD₀)⟩
  simp only [origClusterSelectProb_apply, ← Finset.sum_div]; norm_cast; exact div_self hpos.ne'

/-- Boolean disagreement indicator `i ↦ decide (p.1 i ≠ p.2 i)` of a Boolean pair. -/
def pairOverlapBool {V : Type*} (p : (V → Bool) × (V → Bool)) (i : V) : Bool :=
  decide (p.1 i ≠ p.2 i)

/-- Definitional unfolding of `pairOverlapBool`. -/
theorem pairOverlapBool_def {V : Type*} (p : (V → Bool) × (V → Bool)) :
    pairOverlapBool p = fun i ↦ decide (p.1 i ≠ p.2 i) := rfl

/-- Pointwise evaluation of `pairOverlapBool`. -/
@[simp, grind =] theorem pairOverlapBool_apply {V : Type*}
    (p : (V → Bool) × (V → Bool)) (i : V) :
    pairOverlapBool p i = decide (p.1 i ≠ p.2 i) := rfl

/-- `pairOverlapBool p i = true ↔ p.1 i ≠ p.2 i`. -/
theorem pairOverlapBool_eq_true_iff {V : Type*} (p : (V → Bool) × (V → Bool)) (i : V) :
    pairOverlapBool p i = true ↔ p.1 i ≠ p.2 i := by simp [pairOverlapBool_apply]

/-- `pairOverlapBool p i = false ↔ p.1 i = p.2 i`. -/
theorem pairOverlapBool_eq_false_iff {V : Type*} (p : (V → Bool) × (V → Bool)) (i : V) :
    pairOverlapBool p i = false ↔ p.1 i = p.2 i := by simp [pairOverlapBool_apply]

private lemma measurable_pairOverlapBool {V : Type*} :
    Measurable (pairOverlapBool (V := V)) := by
  refine Measurable.of_eval fun i ↦ measurable_to_bool ?_
  have m := fun (f : (V → Bool) × (V → Bool) → (V → Bool)) (hf : Measurable f) (b : Bool) ↦
    (measurableSet_singleton b).preimage ((measurable_pi_apply i).comp hf)
  have hpre : (fun p : (V → Bool) × (V → Bool) ↦ pairOverlapBool p i) ⁻¹' {true} =
      ({p | p.1 i = true} ∩ {p | p.2 i = false}) ∪
        ({p | p.1 i = false} ∩ {p | p.2 i = true}) := by
    ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, pairOverlapBool_apply,
      decide_eq_true_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    cases p.1 i <;> cases p.2 i <;> simp
  rw [hpre]
  exact ((m Prod.fst measurable_fst true).inter (m Prod.snd measurable_snd false)).union
    ((m Prod.fst measurable_fst false).inter (m Prod.snd measurable_snd true))

private lemma bernoulliHomMeasure_half_singleton {V : Type*} [Fintype V] (σ : V → Bool) :
    bernoulliHomMeasure V ⟨1 / 2, by norm_num, by norm_num⟩ {σ} =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ Fintype.card V) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  congr 1; rw [Finset.prod_congr rfl fun i _ ↦ (by cases σ i <;> norm_num :
    (if σ i then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) = 1 / 2)]; simp

/-- Pushing forward `(bernoulliHomMeasure V (1/2)).prod (bernoulliHomMeasure V (1/2))` along
`pairOverlapBool` yields `G.siteMeasure (1/2)`. -/
theorem bernoulliHalf_prod_map_pairOverlapBool {V : Type*} [Finite V] (G : SimpleGraph V) :
    ((bernoulliHomMeasure V ⟨1 / 2, by norm_num, by norm_num⟩).prod
        (bernoulliHomMeasure V ⟨1 / 2, by norm_num, by norm_num⟩)).map pairOverlapBool =
      G.siteMeasure ⟨1 / 2, by norm_num, by norm_num⟩ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let μ : Measure (V → Bool) := bernoulliHomMeasure V ⟨1 / 2, by norm_num, by norm_num⟩
  have hsingle : ∀ ω : V → Bool, (μ.prod μ).map pairOverlapBool {ω} =
      G.siteMeasure ⟨1 / 2, by norm_num, by norm_num⟩ {ω} := fun ω ↦ by
    have hpre : ∀ σ₁ : V → Bool,
        Prod.mk σ₁ ⁻¹' (pairOverlapBool ⁻¹' {ω}) = {fun i ↦ if ω i then !σ₁ i else σ₁ i} := by
      intro σ₁; ext σ₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, pairOverlapBool_apply]
      refine forall_congr' fun i ↦ ?_
      rcases Bool.dichotomy (σ₁ i) with h1 | h1 <;> rcases Bool.dichotomy (σ₂ i) with h2 | h2 <;>
        rcases Bool.dichotomy (ω i) with h3 | h3 <;> simp [h1, h2, h3]
    rw [Measure.map_apply measurable_pairOverlapBool (measurableSet_singleton ω),
      Measure.prod_apply (measurable_pairOverlapBool (measurableSet_singleton ω))]
    simp_rw [hpre]
    have hconst : ∀ σ₁ : V → Bool, μ {fun i ↦ if ω i then !σ₁ i else σ₁ i} =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ Fintype.card V) :=
      fun σ₁ ↦ bernoulliHomMeasure_half_singleton _
    simp_rw [hconst, lintegral_const, measure_univ, mul_one, siteMeasure_def]
    exact (bernoulliHomMeasure_half_singleton ω).symm
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  refine Measure.ext fun s _ ↦ ?_
  nth_rw 1 2 [show s = ⋃ ω ∈ s.toFinset, ({ω} : Set (V → Bool)) from by ext ω; simp]
  rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun ω _ ↦ measurableSet_singleton ω), measure_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun ω _ ↦ measurableSet_singleton ω)]
  exact Finset.sum_congr rfl fun ω _ ↦ hsingle ω

/-- At `p = 1/2`, each vertex is open with probability `1/2` under `G.siteMeasure`. -/
private lemma siteMeasure_half_eval_true {V : Type*} (G : SimpleGraph V) (i : V) :
    (G.siteMeasure ⟨1 / 2, by norm_num, by norm_num⟩).real {ω | ω i = true} = 1 / 2 := by
  rw [siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]

/-- Under a uniform pair of Boolean configurations, the disagreement probability at site `i` is
`1/2`. -/
theorem prob_disagree_site_eq_half {V : Type*} [Finite V] (G : SimpleGraph V) (i : V) :
    ((bernoulliHomMeasure V ⟨1 / 2, by norm_num, by norm_num⟩).prod
        (bernoulliHomMeasure V ⟨1 / 2, by norm_num, by norm_num⟩)).real {p | p.1 i ≠ p.2 i} =
      1 / 2 := by
  have hpre : {p : (V → Bool) × (V → Bool) | p.1 i ≠ p.2 i} =
      pairOverlapBool ⁻¹' {ω : V → Bool | ω i = true} := by ext p; simp [pairOverlapBool_apply]
  have hm : MeasurableSet ({ω : V → Bool | ω i = true}) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply i)
  rw [hpre, ← map_measureReal_apply measurable_pairOverlapBool hm,
    bernoulliHalf_prod_map_pairOverlapBool G, siteMeasure_half_eval_true]

/-- When `p.1 i ≠ p.2 i`, `G.siteCluster (pairOverlapBool p) i` equals a unique Houdayer
cluster containing `i`. -/
theorem siteCluster_pairOverlapBool_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → Bool) × (V → Bool)) {i : V} (hi : p.1 i ≠ p.2 i) :
    ∃ C ∈ houdayerClusters G p, i ∈ C ∧ G.siteCluster (pairOverlapBool p) i = (C : Set V) := by
  refine ⟨(Set.toFinite ((disagreeGraph G p).connectedComponentMk i).supp).toFinset,
    (mem_predClusters_iff_exists_vertex G (fun j ↦ p.1 j ≠ p.2 j) _).mpr
      ⟨i, hi, Set.Finite.coe_toFinset _⟩,
    by rw [Set.Finite.mem_toFinset]; exact ConnectedComponent.connectedComponentMk_mem, ?_⟩
  ext u; rw [mem_siteCluster, Set.Finite.coe_toFinset, ConnectedComponent.mem_supp_iff,
    ConnectedComponent.eq, disagreeGraph_bool_eq_siteOpenGraph, reachable_comm]
  simp [hi, pairOverlapBool_def]

/-- If `C ∈ houdayerClusters G p` and `i ∈ C`, then `G.siteCluster (pairOverlapBool p) i = C`. -/
theorem siteCluster_pairOverlapBool_eq_of_mem {V : Type*} [Fintype V] (G : SimpleGraph V)
    {p : (V → Bool) × (V → Bool)} {C : Finset V} {i : V}
    (hC : C ∈ houdayerClusters G p) (hi : i ∈ C) :
    G.siteCluster (pairOverlapBool p) i = (C : Set V) := by
  obtain ⟨D, hD, hiD, hsite⟩ :=
    siteCluster_pairOverlapBool_eq G p (ne_of_mem_houdayerClusters hC hi)
  have hCD : C = D := by
    by_contra hne; exact Finset.disjoint_left.mp (disjoint_of_mem_houdayerClusters hC hD hne) hi hiD
  rw [hsite, hCD]

end PercolationAndSelection

/-! ### Section 7 Potts outlook, all-disagree counterexample, and repaired move -/

section PottsModel

/-- $q$-state Potts Hamiltonian on configurations $\sigma : V \to \mathrm{Fin}\ q$. -/
noncomputable def pottsHamiltonian {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (q : ℕ) (σ : V → Fin q) : ℝ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  (-(∑ e ∈ G.edgeFinset, J e * Sym2.lift ⟨fun i j ↦ if σ i = σ j then (1 : ℝ) else 0,
    fun _ _ ↦ by simp [eq_comm]⟩ e)) - ∑ i : V, h i * ((σ i : ℕ) : ℝ)

/-- Definitional unfolding of `pottsHamiltonian`. -/
theorem pottsHamiltonian_def {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : Sym2 V → ℝ) (h : V → ℝ) (q : ℕ) (σ : V → Fin q) :
    pottsHamiltonian G J h q σ =
      (-(∑ e ∈ G.edgeFinset, J e * Sym2.lift ⟨fun i j ↦ if σ i = σ j then (1 : ℝ) else 0,
        fun _ _ ↦ by simp [eq_comm]⟩ e)) - ∑ i : V, h i * ((σ i : ℕ) : ℝ) := by
  classical dsimp only [pottsHamiltonian]
  congr 3; exact congrArg (@SimpleGraph.edgeFinset V G) (Subsingleton.elim _ _)

/-- On `⊥`, `pottsHamiltonian` reduces to the linear external-field term. -/
@[simp, grind =] theorem pottsHamiltonian_bot {V : Type*} [Fintype V] (J : Sym2 V → ℝ)
    (h : V → ℝ) (q : ℕ) (σ : V → Fin q) :
    pottsHamiltonian (⊥ : SimpleGraph V) J h q σ = -∑ i : V, h i * ((σ i : ℕ) : ℝ) := by
  rw [pottsHamiltonian_def]; simp

/-- When `J = 0`, `pottsHamiltonian` reduces to the linear external-field term. -/
@[simp, grind =] theorem pottsHamiltonian_zero_coupling {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : V → ℝ) (q : ℕ) (σ : V → Fin q) :
    pottsHamiltonian G 0 h q σ = -∑ i : V, h i * ((σ i : ℕ) : ℝ) := by
  classical rw [pottsHamiltonian_def]; simp

/-- Number of injective $q$-tuples `Fin q → Fin q` equals `q!`. -/
theorem pottsAllDisagreeCount (q : ℕ) :
    (Finset.univ.filter (fun f : Fin q → Fin q ↦ Function.Injective f)).card = Nat.factorial q := by
  classical
  have hcard := Fintype.card_congr
    ({ toFun := fun π : Equiv.Perm (Fin q) ↦ (⟨π, π.injective⟩ : {f // Function.Injective f})
       invFun := fun f ↦ Equiv.ofBijective f.1 (Finite.injective_iff_bijective.mp f.2)
       left_inv := fun _ ↦ by ext i; rfl, right_inv := fun _ ↦ by ext i; rfl })
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype] at hcard; exact hcard.symm

/-- Fraction of all-disagree $q$-tuples in $(\mathrm{Fin}\ q)^{\mathrm{Fin}\ q}$ is $q!/q^q$. -/
theorem pottsAllDisagreeCount_div (q : ℕ) :
    ((Finset.univ.filter (fun f : Fin q → Fin q ↦ Function.Injective f)).card : ℝ) /
        ((Finset.univ : Finset (Fin q → Fin q)).card : ℝ) =
      (Nat.factorial q : ℝ) / (q : ℝ) ^ q := by
  rw [pottsAllDisagreeCount q, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl

private noncomputable def splitConfigAt {V : Type*} [DecidableEq V] (q : ℕ) (i : V) :
    (Fin q → V → Fin q) ≃ (Fin q → Fin q) × (Fin q → {j : V // j ≠ i} → Fin q) where
  toFun σs := (fun a ↦ σs a i, fun a j ↦ σs a j.1)
  invFun p a j := if hji : j = i then p.1 a else p.2 a ⟨j, hji⟩
  left_inv σs := by ext a j; simp only; split_ifs with h <;> simp [h]
  right_inv p := Prod.ext (by funext a; simp) (by funext a j; dsimp only; simp [j.2])

/-- Under the uniform product measure on $q$ independent Potts configurations on $V$, the
probability that all $q$ configurations pairwise disagree at site $i$ equals $q! / q^q$. -/
theorem pottsAllDisagree_prob_eq_div {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (hq : 0 < q) (i : V) :
    (Measure.pi
        (fun _ : Fin q ↦ Measure.uniformOfFinset (Finset.univ : Finset (V → Fin q)))).real
        {σs | Function.Injective (fun a ↦ σs a i)} = (Nat.factorial q : ℝ) / (q : ℝ) ^ q := by
  classical
  let ν : Measure (V → Fin q) := Measure.uniformOfFinset (Finset.univ : Finset (V → Fin q))
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨fun _ ↦ ⟨0, hq⟩, Finset.mem_univ _⟩).ne') (ENNReal.natCast_ne_top _)⟩
  let P : Measure (Fin q → V → Fin q) := Measure.pi (fun _ : Fin q ↦ ν)
  let E : Finset (Fin q → V → Fin q) :=
    Finset.univ.filter (fun σs ↦ Function.Injective (fun a ↦ σs a i))
  have hmeas_E : P {σs | Function.Injective (fun a ↦ σs a i)} =
      (E.card : ℝ≥0∞) * ((Fintype.card (V → Fin q) : ℝ≥0∞) ^ q)⁻¹ := by
    have hsingle : ∀ σs : Fin q → V → Fin q,
        P {σs} = ((Fintype.card (V → Fin q) : ℝ≥0∞) ^ q)⁻¹ := fun σs ↦ by
      rw [Measure.pi_singleton, Finset.prod_congr rfl fun a _ ↦ by
          rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ],
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
    rw [show {σs : Fin q → V → Fin q | Function.Injective (fun a ↦ σs a i)} =
        ⋃ σs ∈ E, ({σs} : Set (Fin q → V → Fin q)) from by ext σs; simp [E],
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun σs _ ↦ measurableSet_singleton σs)]
    simp_rw [hsingle, Finset.sum_const, nsmul_eq_mul]
  let V' := {j : V // j ≠ i}
  have hE_card : E.card = Nat.factorial q * (q ^ Fintype.card V') ^ q := by
    have hsub : Fintype.card {σs : Fin q → V → Fin q // Function.Injective (fun a ↦ σs a i)} =
        Fintype.card ({f : Fin q → Fin q // Function.Injective f} × (Fin q → V' → Fin q)) :=
      Fintype.card_congr
        { toFun := fun ⟨σs, hσs⟩ ↦ (⟨(splitConfigAt q i σs).1, hσs⟩, (splitConfigAt q i σs).2)
          invFun := fun ⟨⟨f, hf⟩, g⟩ ↦ ⟨(splitConfigAt q i).symm (f, g), by
            dsimp only [splitConfigAt]; simpa using hf⟩
          left_inv := fun ⟨σs, _⟩ ↦ Subtype.ext ((splitConfigAt q i).left_inv σs)
          right_inv := fun ⟨⟨f, hf⟩, g⟩ ↦ Prod.ext (Subtype.ext (by funext a; simp [splitConfigAt]))
            (by funext a j; dsimp only [splitConfigAt]; simp [j.2]) }
    rw [Fintype.card_subtype] at hsub; change E.card = _ at hsub
    rw [hsub, Fintype.card_prod, Fintype.card_subtype, pottsAllDisagreeCount q,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  have hV_card : Fintype.card (V → Fin q) = q * q ^ Fintype.card V' := by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩),
      ← show Fintype.card V' = Fintype.card V - 1 from by simp [V'], pow_succ']
  rw [measureReal_def, hmeas_E, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, hE_card, hV_card]
  push_cast; rw [mul_pow, ← div_eq_mul_inv]
  exact mul_div_mul_right _ _ (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')))

/-- Subgraph of `G` restricted to sites where all `q` Potts configurations pairwise disagree. -/
def pottsAllDisagreeGraph {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (σs : Fin q → V → Fin q) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ Function.Injective (fun a ↦ σs a u) ∧ Function.Injective (fun a ↦ σs a v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency characterization in `pottsAllDisagreeGraph G σs`. -/
@[simp, grind =] theorem pottsAllDisagreeGraph_adj {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (σs : Fin q → V → Fin q) (u v : V) :
    (pottsAllDisagreeGraph G σs).Adj u v ↔
      G.Adj u v ∧ Function.Injective (fun a ↦ σs a u) ∧ Function.Injective (fun a ↦ σs a v) :=
  Iff.rfl

/-- Finite set of all-disagree Potts clusters. -/
noncomputable def pottsAllDisagreeClusters {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (σs : Fin q → V → Fin q) : Finset (Finset V) :=
  (let _ : DecidableEq V := Classical.decEq V
   Set.toFinite { C : Finset V | ∃ c : (pottsAllDisagreeGraph G σs).ConnectedComponent,
     (∃ v ∈ c.supp, Function.Injective (fun a ↦ σs a v)) ∧ (C : Set V) = c.supp }).toFinset

/-- Definitional unfolding of `pottsAllDisagreeClusters`. -/
theorem pottsAllDisagreeClusters_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (σs : Fin q → V → Fin q) :
    pottsAllDisagreeClusters G σs = (let _ : DecidableEq V := Classical.decEq V
      Set.toFinite { C : Finset V | ∃ c : (pottsAllDisagreeGraph G σs).ConnectedComponent,
        (∃ v ∈ c.supp, Function.Injective (fun a ↦ σs a v)) ∧
          (C : Set V) = c.supp }).toFinset := rfl

/-- Membership characterization for `pottsAllDisagreeClusters G σs`. -/
theorem mem_pottsAllDisagreeClusters_iff_component {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (σs : Fin q → V → Fin q) (C : Finset V) :
    C ∈ pottsAllDisagreeClusters G σs ↔
      ∃ c : (pottsAllDisagreeGraph G σs).ConnectedComponent,
        (∃ v ∈ c.supp, Function.Injective (fun a ↦ σs a v)) ∧ (C : Set V) = c.supp :=
  Set.Finite.mem_toFinset _

/-- Subgraph of `G` restricted to sites where not all `q` Potts configurations agree. -/
def pottsNonAllEqualGraph {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (σs : Fin q → V → Fin q) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (¬ ∀ a b : Fin q, σs a u = σs b u) ∧ (¬ ∀ a b : Fin q, σs a v = σs b v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency characterization in `pottsNonAllEqualGraph G σs`. -/
@[simp, grind =] theorem pottsNonAllEqualGraph_adj {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (σs : Fin q → V → Fin q) (u v : V) :
    (pottsNonAllEqualGraph G σs).Adj u v ↔
      G.Adj u v ∧ (¬ ∀ a b : Fin q, σs a u = σs b u) ∧ (¬ ∀ a b : Fin q, σs a v = σs b v) :=
  Iff.rfl

/-- Finite set of non-all-equal Potts clusters. -/
noncomputable def pottsNonAllEqualClusters {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (σs : Fin q → V → Fin q) : Finset (Finset V) :=
  (let _ : DecidableEq V := Classical.decEq V
   Set.toFinite { C : Finset V | ∃ c : (pottsNonAllEqualGraph G σs).ConnectedComponent,
     (∃ v ∈ c.supp, ¬ ∀ a b : Fin q, σs a v = σs b v) ∧ (C : Set V) = c.supp }).toFinset

/-- Definitional unfolding of `pottsNonAllEqualClusters`. -/
theorem pottsNonAllEqualClusters_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (σs : Fin q → V → Fin q) :
    pottsNonAllEqualClusters G σs = (let _ : DecidableEq V := Classical.decEq V
      Set.toFinite { C : Finset V | ∃ c : (pottsNonAllEqualGraph G σs).ConnectedComponent,
        (∃ v ∈ c.supp, ¬ ∀ a b : Fin q, σs a v = σs b v) ∧
          (C : Set V) = c.supp }).toFinset := rfl

/-- Membership characterization for `pottsNonAllEqualClusters G σs`. -/
theorem mem_pottsNonAllEqualClusters_iff_component {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (σs : Fin q → V → Fin q) (C : Finset V) :
    C ∈ pottsNonAllEqualClusters G σs ↔
      ∃ c : (pottsNonAllEqualGraph G σs).ConnectedComponent,
        (∃ v ∈ c.supp, ¬ ∀ a b : Fin q, σs a v = σs b v) ∧ (C : Set V) = c.supp :=
  Set.Finite.mem_toFinset _

/-- Boundary lemma for non-all-equal Potts clusters. -/
theorem allEqual_of_adj_mem_biUnion_not_mem_biUnion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {q : ℕ} {σs : Fin q → V → Fin q} {T : Finset (Finset V)}
    (hT : T ⊆ pottsNonAllEqualClusters G σs) {i j : V} (hij : G.Adj i j)
    (hi : i ∈ T.biUnion id) (hj : j ∉ T.biUnion id) : ∀ a b : Fin q, σs a j = σs b j := by
  rw [Finset.mem_biUnion] at hi hj; rcases hi with ⟨C, hCT, hiC⟩
  exact not_not.mp (not_pred_of_adj_boundary (P := fun k ↦ ¬ ∀ a b : Fin q, σs a k = σs b k)
    hT hij hCT hiC fun D hDT hjD ↦ hj ⟨D, hDT, hjD⟩)

/-- Potts cluster move: permutes the $q$ configurations by `π` on `T.biUnion id`. -/
noncomputable def pottsClusterMove {V : Type*} {q : ℕ} (σs : Fin q → V → Fin q)
    (T : Finset (Finset V)) (π : Equiv.Perm (Fin q)) : Fin q → V → Fin q :=
  let _ : DecidableEq V := Classical.decEq V
  fun a i ↦ if i ∈ T.biUnion id then σs (π a) i else σs a i

/-- Definitional unfolding of `pottsClusterMove` for an arbitrary `DecidableEq V` instance. -/
theorem pottsClusterMove_def {V : Type*} [DecidableEq V] {q : ℕ} (σs : Fin q → V → Fin q)
    (T : Finset (Finset V)) (π : Equiv.Perm (Fin q)) :
    pottsClusterMove σs T π = fun a i ↦ if i ∈ T.biUnion id then σs (π a) i else σs a i := by
  classical ext a i; dsimp only [pottsClusterMove]; simp only [Finset.mem_biUnion, id_eq]

/-- Evaluation of `pottsClusterMove σs T π` at configuration index `a` and site `i`. -/
@[simp, grind =] theorem pottsClusterMove_apply {V : Type*} [DecidableEq V] {q : ℕ}
    (σs : Fin q → V → Fin q) (T : Finset (Finset V)) (π : Equiv.Perm (Fin q))
    (a : Fin q) (i : V) :
    pottsClusterMove σs T π a i = if i ∈ T.biUnion id then σs (π a) i else σs a i := by
  rw [pottsClusterMove_def]

/-- Applying `pottsClusterMove` on `∅` leaves `σs` unchanged. -/
@[simp, grind =] theorem pottsClusterMove_empty {V : Type*} {q : ℕ} (σs : Fin q → V → Fin q)
    (π : Equiv.Perm (Fin q)) : pottsClusterMove σs ∅ π = σs := by classical ext a i; simp

/-- Counterexample to the $q$-Potts all-disagree cluster claim on `completeGraph (Fin 2)` with
$q = 3$, $J \equiv 1$, and $h = 0$. -/
theorem erratum_potts_allDisagree_counterexample :
    let G : SimpleGraph (Fin 2) := completeGraph (Fin 2)
    let J : Sym2 (Fin 2) → ℝ := fun _ ↦ 1; let h : Fin 2 → ℝ := 0
    let σs : Fin 3 → Fin 2 → Fin 3 := ![![0, 0], ![1, 0], ![2, 1]]
    let T : Finset (Finset (Fin 2)) := {{0}}; let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    T ⊆ pottsAllDisagreeClusters G σs ∧
      ∑ a : Fin 3, pottsHamiltonian G J h 3 (σs a) = -1 ∧
      ∑ a : Fin 3, pottsHamiltonian G J h 3 (pottsClusterMove σs T π a) = -2 ∧
      ∑ a : Fin 3, pottsHamiltonian G J h 3 (pottsClusterMove σs T π a) ≠
        ∑ a : Fin 3, pottsHamiltonian G J h 3 (σs a) := by
  classical
  intro G J h σs T π
  have hinj0 : Function.Injective (fun a : Fin 3 ↦ σs a 0) :=
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [σs]
  have hnot1 : ¬ Function.Injective (fun a : Fin 3 ↦ σs a 1) :=
    fun hinj ↦ absurd (hinj (by simp [σs] : σs 0 1 = σs 1 1)) (by decide)
  have hT : T ⊆ pottsAllDisagreeClusters G σs := Finset.singleton_subset_iff.mpr
    (singleton_mem_predClusters_of_isolated (P := fun i ↦ Function.Injective (fun a ↦ σs a i))
      (v := 0) hinj0 fun w hw ↦ by fin_cases w <;> simp_all [G])
  have hE : G.edgeFinset = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with | _ i j => fin_cases i <;> fin_cases j <;> simp [G]
  have hsum1 : ∑ a : Fin 3, pottsHamiltonian G J h 3 (σs a) = -1 := by
    simp only [pottsHamiltonian_def, hE, Finset.sum_singleton, Sym2.lift_mk, Fin.sum_univ_three,
      σs, J, h, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]; norm_num
  have hsum2 : ∑ a : Fin 3, pottsHamiltonian G J h 3 (pottsClusterMove σs T π a) = -2 := by
    simp only [pottsHamiltonian_def, hE, Finset.sum_singleton, Sym2.lift_mk, Fin.sum_univ_three,
      pottsClusterMove_apply, T, π, σs, J, h, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      sub_zero]
    norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
  exact ⟨hT, hsum1, hsum2, by rw [hsum1, hsum2]; norm_num⟩

private lemma potts_boundary_sum_eq {q : ℕ} (f : Fin q → Fin q) {g : Fin q → Fin q}
    (hall : ∀ a b : Fin q, g a = g b) (π : Equiv.Perm (Fin q)) :
    ∑ a : Fin q, (if f (π a) = g a then (1 : ℝ) else 0) =
      ∑ a : Fin q, (if f a = g a then (1 : ℝ) else 0) := by
  rw [Finset.sum_congr rfl fun a _ ↦ by rw [hall a (π a)]]
  exact Equiv.sum_comp π (fun a ↦ if f a = g a then (1 : ℝ) else 0)

/-- **Repaired Potts energy conservation**: permuting the $q$ configurations via `π` on any
combination `T ⊆ pottsNonAllEqualClusters G σs` preserves total Potts Hamiltonian energy. -/
theorem pottsHamiltonian_nonAllEqualMove_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (q : ℕ) (σs : Fin q → V → Fin q)
    {T : Finset (Finset V)} (hT : T ⊆ pottsNonAllEqualClusters G σs) (π : Equiv.Perm (Fin q)) :
    ∑ a : Fin q, pottsHamiltonian G J h q (pottsClusterMove σs T π a) =
      ∑ a : Fin q, pottsHamiltonian G J h q (σs a) := by
  classical
  simp_rw [pottsHamiltonian_def, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hlin : (∑ a : Fin q, ∑ i : V, h i * ((pottsClusterMove σs T π a i : ℕ) : ℝ)) =
      ∑ a : Fin q, ∑ i : V, h i * ((σs a i : ℕ) : ℝ) := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ T.biUnion id <;> simp only [pottsClusterMove_apply, hi, ↓reduceIte]
    exact Equiv.sum_comp π (fun a ↦ h i * ((σs a i : ℕ) : ℝ))
  have hquad : (∑ a : Fin q, ∑ e ∈ G.edgeFinset, J e * Sym2.lift
      ⟨fun i j ↦ if pottsClusterMove σs T π a i = pottsClusterMove σs T π a j
        then (1 : ℝ) else 0, fun _ _ ↦ by simp [eq_comm]⟩ e) =
      ∑ a : Fin q, ∑ e ∈ G.edgeFinset, J e * Sym2.lift ⟨fun i j ↦ if σs a i = σs a j
        then (1 : ℝ) else 0, fun _ _ ↦ by simp [eq_comm]⟩ e := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      have hij := G.mem_edgeFinset.mp he; simp only [Sym2.lift_mk, ← Finset.mul_sum]; congr 1
      by_cases hi : i ∈ T.biUnion id <;> by_cases hj : j ∈ T.biUnion id <;>
        simp only [pottsClusterMove_apply, hi, hj, ↓reduceIte]
      · exact Equiv.sum_comp π (fun a ↦ if σs a i = σs a j then (1 : ℝ) else 0)
      · exact potts_boundary_sum_eq (fun a ↦ σs a i)
          (allEqual_of_adj_mem_biUnion_not_mem_biUnion hT hij hi hj) π
      · simpa only [eq_comm] using potts_boundary_sum_eq (fun a ↦ σs a j)
          (allEqual_of_adj_mem_biUnion_not_mem_biUnion hT hij.symm hj hi) π
  rw [hquad, hlin]

end PottsModel

/-! ### Non-vacuity witness on a 4-vertex path graph -/

section Witness

/-- 4-vertex path graph $0 - 1 - 2 - 3$ on `Fin 4`. -/
def witnessPath4 : SimpleGraph (Fin 4) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private lemma witnessPath4_reach_two_subset :
    let p : (Fin 4 → Bool) × (Fin 4 → Bool) :=
      (![true, true, false, true], ![false, true, true, false])
    ∀ {a b : Fin 4}, (disagreeGraph witnessPath4 p).Walk a b →
      (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) := by
  intro p a b w
  have hs : ∀ u v : Fin 4, (disagreeGraph witnessPath4 p).Adj u v →
      (u = 2 ∨ u = 3) → (v = 2 ∨ v = 3) := fun u v ⟨hG, _, _⟩ hu ↦ by
    rcases hu with rfl | rfl <;> fin_cases v <;> simp_all [witnessPath4, p]
  induction w with | nil => exact id | cons hadj _ ih => intro ha; exact ih (hs _ _ hadj ha)

/-- Non-vacuity witness on `witnessPath4` establishing two Houdayer clusters (`{0}` and `{2, 3}`),
four reachable pairs, three original reachable pairs, selection probabilities `1/3` and `2/3`,
agreement cluster `{1}`, and energy conservation. -/
theorem witnessPath4_properties :
    let J : Sym2 (Fin 4) → ℝ := fun _ ↦ 1; let h : Fin 4 → ℝ := fun _ ↦ 2
    let pBool : (Fin 4 → Bool) × (Fin 4 → Bool) :=
      (![true, true, false, true], ![false, true, true, false])
    let pReal : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (spinReal pBool.1, spinReal pBool.2)
    let C₁ : Finset (Fin 4) := {0}; let C₂ : Finset (Fin 4) := {2, 3}
    (houdayerClusters witnessPath4 pBool).card = 2 ∧
      C₁ ∈ houdayerClusters witnessPath4 pBool ∧ C₂ ∈ houdayerClusters witnessPath4 pBool ∧
      ((houdayerClusters witnessPath4 pBool).powerset.image (houdayerMove pBool)).card = 4 ∧
      (origReachablePairs witnessPath4 pBool).card = 3 ∧
      origClusterSelectProb witnessPath4 pBool C₁ = 1 / 3 ∧
      origClusterSelectProb witnessPath4 pBool C₂ = 2 / 3 ∧
      ∑ C ∈ houdayerClusters witnessPath4 pBool, origClusterSelectProb witnessPath4 pBool C = 1 ∧
      ({1} : Finset (Fin 4)) ∈ agreeClusters witnessPath4 pBool ∧
      graphHamiltonian witnessPath4 J h (spinReal (houdayerMove pBool {C₁}).1) +
          graphHamiltonian witnessPath4 J h (spinReal (houdayerMove pBool {C₁}).2) =
        graphHamiltonian witnessPath4 J h pReal.1 + graphHamiltonian witnessPath4 J h pReal.2 := by
  classical
  intro J h pBool pReal C₁ C₂
  have hC₁ : C₁ ∈ houdayerClusters witnessPath4 pBool :=
    singleton_mem_predClusters_of_isolated (P := fun i ↦ pBool.1 i ≠ pBool.2 i) (v := 0)
      (by decide) fun w hw ↦ by fin_cases w <;> simp_all [witnessPath4, pBool]
  have hC₂ : C₂ ∈ houdayerClusters witnessPath4 pBool :=
    (mem_houdayerClusters_iff_component _ _ _).mpr
      ⟨(disagreeGraph witnessPath4 pBool).connectedComponentMk 2, ⟨2, rfl, by decide⟩, by
        ext x; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, C₂]
        exact ⟨fun hx ↦ by rcases hx with rfl | rfl; exacts [Reachable.rfl,
          (by rw [disagreeGraph_adj]; exact ⟨Or.inl rfl, by decide, by decide⟩ :
            (disagreeGraph witnessPath4 pBool).Adj 2 3).symm.reachable],
          fun ⟨w⟩ ↦ witnessPath4_reach_two_subset w.reverse (Or.inl rfl)⟩⟩
  have hclusters : houdayerClusters witnessPath4 pBool = {C₁, C₂} := by
    ext C; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hC ↦ ?_, fun hC ↦ by rcases hC with rfl | rfl <;> assumption⟩
    obtain ⟨v, hv⟩ := mem_houdayerClusters_nonempty hC
    have hdj := fun {D} (hD : D ∈ houdayerClusters witnessPath4 pBool) (hvD : v ∈ D) ↦
      not_not.mp fun hne ↦ Finset.disjoint_left.mp
        (disjoint_of_mem_houdayerClusters hC hD hne) hv hvD
    fin_cases v
    · exact Or.inl (hdj hC₁ (by simp [C₁]))
    · exact absurd (ne_of_mem_houdayerClusters hC hv) (by decide)
    · exact Or.inr (hdj hC₂ (by simp [C₂]))
    · exact Or.inr (hdj hC₂ (by simp [C₂]))
  have hcard : (houdayerClusters witnessPath4 pBool).card = 2 := by
    rw [hclusters, Finset.card_pair (by decide : C₁ ≠ C₂)]
  have hsum_card : ∑ D ∈ houdayerClusters witnessPath4 pBool, D.card = 3 := by
    rw [hclusters, Finset.sum_pair (by decide : C₁ ≠ C₂)]; decide
  have hagree : ({1} : Finset (Fin 4)) ∈ agreeClusters witnessPath4 pBool :=
    singleton_mem_predClusters_of_isolated (P := fun i ↦ pBool.1 i = pBool.2 i) (v := 1)
      (by decide) fun w hw ↦ by fin_cases w <;> simp_all [witnessPath4, pBool]
  exact ⟨hcard, hC₁, hC₂, by rw [card_image_powerset_houdayerMove, hcard]; norm_num,
    by rw [card_origReachablePairs, hcard],
    by rw [origClusterSelectProb_apply, hsum_card]; norm_num [C₁],
    by rw [origClusterSelectProb_apply, hsum_card]; norm_num [C₂],
    sum_origClusterSelectProb_eq_one witnessPath4 (by decide : pBool.1 ≠ pBool.2), hagree,
    graphHamiltonian_spinReal_houdayerMove_add witnessPath4 J h pBool
      (Finset.singleton_subset_iff.mpr hC₁)⟩

end Witness

end Papers.arxiv_2211_11556
