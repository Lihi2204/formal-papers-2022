module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Bold, Marc Goerigk, "A faster exact
   method for solving the robust multi-mode resource-constrained project scheduling problem",
   arXiv:2203.06983, https://arxiv.org/abs/2203.06983. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Optimization.IntegerProgramming.Farkas

import Mathlib.Tactic.FinCases

/-!
# Resource-Flow Feasibility and Forbidden Antichains

This module formalizes the single-resource flow conservation, cut capacity, soundness, and
completeness theory for transitive project precedence networks underlying the compact MILP
formulation in Section 3 of Matthew Bold and Marc Goerigk,
*A faster exact method for solving the robust multi-mode resource-constrained project scheduling
problem* (`arXiv:2203.06983`).

Specifically, for a finite vertex set `V` with distinct dummy `source` and `sink`, a precedence
matrix `y : V → V → ℝ`, renewable resource demands `r : V → ℝ`, and availability `R : ℝ`:

1. **Transitive closure digraph (`transClosureDigraph`)**: the digraph whose arcs are
   positive-length directed walks `Relation.TransGen G.Adj`, together with transitivity,
   idempotence, and the acyclicity equivalence `(transClosureDigraph G).IsAcyclic ↔ G.IsAcyclic`.
2. **Single-resource flows (`IsSingleResourceFlow`) and cut conservation
   (`sum_cut_of_isSingleResourceFlow`)**: nonnegativity, support on `y i j = 1` with `i ≠ sink` and
   `j ≠ source`, and inflow/outflow conservation imply that the total flow crossing any
   downward-closed cut separating `source` from `sink` equals `r source` (proven first in a general
   inflow-zero form not requiring binary `y`).
3. **Soundness (`no_forbidden_antichain_of_isSingleResourceFlow`)**: every feasible resource flow
   on an acyclic precedence network forbids any antichain `F ⊆ V \ {source, sink}` with
   `∑ a ∈ F, r a > r source`.
4. **Completeness (`exists_isSingleResourceFlow_of_no_forbidden_antichain`)**: conversely, if `G`
   is acyclic with `source` reaching all other vertices, all other vertices reaching `sink`,
   nonnegative demands `r` with `r source = r sink = R`, and no forbidden antichain exceeds `R`,
   then Farkas' lemma (`Matrix.exists_nonneg_mulVec_eq_iff`) and a threshold layer-cake reduction
   yield a feasible resource flow `f` on `transClosureDigraph G` satisfying
   `f i j ≤ min (r i) (r j) * y i j`.
5. **Equivalence (`exists_isSingleResourceFlow_iff_no_forbidden_antichain`)** and concrete
   four-activity positive, separation, and transitive-arc benchmark witnesses on `Fin 4`.

## Main declarations

- `Papers.arxiv_2203_06983.transClosureDigraph`,
  `Papers.arxiv_2203_06983.isAcyclic_transClosureDigraph_iff`
- `Papers.arxiv_2203_06983.transClosureIndicator`
- `Papers.arxiv_2203_06983.IsSingleResourceFlow`,
  `Papers.arxiv_2203_06983.IsSingleResourceFlow.le_min_mul`
- `Papers.arxiv_2203_06983.sum_cut_of_isSingleResourceFlow_of_inflow_zero`,
  `Papers.arxiv_2203_06983.sum_cut_of_isSingleResourceFlow`
- `Papers.arxiv_2203_06983.no_forbidden_antichain_of_isSingleResourceFlow_of_pos`,
  `Papers.arxiv_2203_06983.no_forbidden_antichain_of_isSingleResourceFlow`
- `Papers.arxiv_2203_06983.exists_isSingleResourceFlow_of_no_forbidden_antichain_of_imp`,
  `Papers.arxiv_2203_06983.exists_isSingleResourceFlow_of_no_forbidden_antichain`,
  `Papers.arxiv_2203_06983.exists_isSingleResourceFlow_iff_no_forbidden_antichain`

## Source correspondence

- `paper.tex`, Section 2:
  dummy source/sink project network `G(V, E)` and forbidden sets `F_m`.
- `paper.tex`, Section 3:
  transitive closure `T(E ∪ X_m)` (`transClosureDigraph`), resource-flow capacity and
  conservation constraints (Eqs. (12)–(14), `paper.tex:143-145`; `IsSingleResourceFlow`),
  and equivalence between resource-flow feasibility and absence of forbidden antichains.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_06983

open Finset Function Relation

section TransitiveClosure

variable {V : Type*}

/-- The transitive closure digraph `transClosureDigraph G` on `V`, whose arcs `(u, v)` are pairs
connected by a positive-length directed walk `Relation.TransGen G.Adj u v`. -/
@[expose] def transClosureDigraph (G : Digraph V) : Digraph V where
  Adj u v := Relation.TransGen G.Adj u v

/-- Definitional unfolding of `transClosureDigraph`. -/
lemma transClosureDigraph_def (G : Digraph V) :
    transClosureDigraph G = ⟨Relation.TransGen G.Adj⟩ := by rfl

/-- Adjacency in `transClosureDigraph G` is positive-length reachability in `G`. -/
@[simp, grind =] theorem transClosureDigraph_adj (G : Digraph V) (u v : V) :
    (transClosureDigraph G).Adj u v ↔ Relation.TransGen G.Adj u v := .rfl

/-- Every digraph is a spanning subdigraph of its transitive closure. -/
theorem le_transClosureDigraph (G : Digraph V) : G ≤ transClosureDigraph G :=
  fun _ _ hadj ↦ Relation.TransGen.single hadj

/-- Adjacency in `transClosureDigraph G` is transitive. -/
theorem transClosureDigraph_trans (G : Digraph V) {u v w : V}
    (huv : (transClosureDigraph G).Adj u v) (hvw : (transClosureDigraph G).Adj v w) :
    (transClosureDigraph G).Adj u w :=
  huv.trans hvw

/-- Positive-length reachability in `transClosureDigraph G` coincides with that in `G`. -/
@[simp] theorem transGen_transClosureDigraph_iff (G : Digraph V) (u v : V) :
    Relation.TransGen (transClosureDigraph G).Adj u v ↔ Relation.TransGen G.Adj u v := by
  constructor
  · intro h
    induction h with
    | single hadj => exact hadj
    | tail _ hadj ih => exact ih.trans hadj
  · exact Relation.TransGen.single

/-- Taking the transitive closure twice leaves `transClosureDigraph G` unchanged. -/
@[simp, grind =] theorem transClosureDigraph_transClosureDigraph (G : Digraph V) :
    transClosureDigraph (transClosureDigraph G) = transClosureDigraph G := by
  ext u v
  exact transGen_transClosureDigraph_iff G u v

/-- Taking the transitive closure of a digraph preserves and reflects directed acyclicity. -/
@[simp] theorem isAcyclic_transClosureDigraph_iff (G : Digraph V) :
    (transClosureDigraph G).IsAcyclic ↔ G.IsAcyclic := by
  simp [Digraph.isAcyclic_iff]

/-- Transitive closure is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr, mono] theorem transClosureDigraph_mono :
    Monotone (transClosureDigraph (V := V)) :=
  fun _ _ hle u v huv ↦ Relation.TransGen.mono hle u v huv

/-- Taking the transitive closure commutes with arc reversal. -/
@[simp] theorem transClosureDigraph_reverse (G : Digraph V) :
    (transClosureDigraph G).reverse = transClosureDigraph G.reverse := by
  ext u v
  simp [Digraph.transGen_reverse_iff]

/-- The transitive closure of the empty digraph `⊥` is `⊥`. -/
@[simp] theorem transClosureDigraph_bot :
    transClosureDigraph (⊥ : Digraph V) = ⊥ := by
  ext u v
  constructor
  · intro h
    obtain ⟨_, hadj, -⟩ := Relation.TransGen.head'_iff.mp h
    exact hadj
  · exact Relation.TransGen.single

/-- In an acyclic digraph where every vertex other than `sink` reaches `sink`, no arc of
`Relation.TransGen G.Adj` can leave `sink`. -/
theorem ne_sink_of_transGen {G : Digraph V} (hacyc : G.IsAcyclic) {sink u v : V}
    (hsink : ∀ i, i ≠ sink → Relation.TransGen G.Adj i sink)
    (huv : Relation.TransGen G.Adj u v) : u ≠ sink := by
  intro hu
  rw [hu] at huv
  by_cases hv : v = sink
  · rw [hv] at huv
    exact hacyc sink huv
  · exact hacyc sink (huv.trans (hsink v hv))

/-- In an acyclic digraph where `source` reaches every other vertex, no arc of
`Relation.TransGen G.Adj` can enter `source`. -/
theorem ne_source_of_transGen {G : Digraph V} (hacyc : G.IsAcyclic) {source u v : V}
    (hsource : ∀ i, i ≠ source → Relation.TransGen G.Adj source i)
    (huv : Relation.TransGen G.Adj u v) : v ≠ source := by
  intro hv
  rw [hv] at huv
  by_cases hu : u = source
  · rw [hu] at huv
    exact hacyc source huv
  · exact hacyc source ((hsource u hu).trans huv)

/-- Real-valued `{0, 1}` indicator of positive-length directed reachability `TransGen G.Adj`. -/
noncomputable def transClosureIndicator (G : Digraph V) (i j : V) : ℝ :=
  @ite ℝ (Relation.TransGen G.Adj i j) (Classical.dec _) 1 0

/-- Definitional unfolding of `transClosureIndicator`. -/
lemma transClosureIndicator_def (G : Digraph V) (i j : V) :
    transClosureIndicator G i j =
      @ite ℝ (Relation.TransGen G.Adj i j) (Classical.dec _) 1 0 := by rfl

/-- On a reachable pair `(i, j)`, `transClosureIndicator G i j` equals `1`. -/
@[simp] theorem transClosureIndicator_of_transGen {G : Digraph V} {i j : V}
    (h : Relation.TransGen G.Adj i j) : transClosureIndicator G i j = 1 := by
  rw [transClosureIndicator_def]
  split_ifs
  rfl

/-- On an unreachable pair `(i, j)`, `transClosureIndicator G i j` equals `0`. -/
@[simp] theorem transClosureIndicator_of_not_transGen {G : Digraph V} {i j : V}
    (h : ¬ Relation.TransGen G.Adj i j) : transClosureIndicator G i j = 0 := by
  rw [transClosureIndicator_def]
  split_ifs
  rfl

/-- Characterization of when `transClosureIndicator G i j` equals `1`. -/
theorem transClosureIndicator_eq_one_iff {G : Digraph V} {i j : V} :
    transClosureIndicator G i j = 1 ↔ Relation.TransGen G.Adj i j := by
  by_cases h : Relation.TransGen G.Adj i j
  · simp [h]
  · simp [h]

/-- Characterization of when `transClosureIndicator G i j` equals `0`. -/
theorem transClosureIndicator_eq_zero_iff {G : Digraph V} {i j : V} :
    transClosureIndicator G i j = 0 ↔ ¬ Relation.TransGen G.Adj i j := by
  by_cases h : Relation.TransGen G.Adj i j
  · simp [h]
  · simp [h]

/-- `transClosureIndicator G` is always nonnegative. -/
@[simp] theorem transClosureIndicator_nonneg (G : Digraph V) (i j : V) :
    0 ≤ transClosureIndicator G i j := by
  by_cases h : Relation.TransGen G.Adj i j <;> simp [h]

/-- `transClosureIndicator G` is always at most `1`. -/
@[simp] theorem transClosureIndicator_le_one (G : Digraph V) (i j : V) :
    transClosureIndicator G i j ≤ 1 := by
  by_cases h : Relation.TransGen G.Adj i j <;> simp [h]

/-- On an acyclic digraph `G`, `transClosureIndicator G` vanishes on the diagonal. -/
theorem transClosureIndicator_self_eq_zero {G : Digraph V} (hacyc : G.IsAcyclic) (i : V) :
    transClosureIndicator G i i = 0 :=
  transClosureIndicator_of_not_transGen (hacyc i)

end TransitiveClosure

section SingleResourceFlow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for a single-resource flow `f : V → V → ℝ` relative to a precedence
indicator matrix `y : V → V → ℝ`, dummy `source` and `sink` vertices, and resource demands
`r : V → ℝ`: flows are nonnegative, supported on active precedence arcs `(i, j)` with `i ≠ sink`,
`j ≠ source`, and `y i j = 1`, and conserve the demand `r` at every inflow into `j ≠ source` and
every outflow from `i ≠ sink`. -/
structure IsSingleResourceFlow (y : V → V → ℝ) (source sink : V)
    (r : V → ℝ) (f : V → V → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ f i j
  support : ∀ i j, i = sink ∨ j = source ∨ y i j ≠ 1 → f i j = 0
  inflow_eq : ∀ j, j ≠ source → ∑ i ∈ Finset.univ.erase sink, f i j = r j
  outflow_eq : ∀ i, i ≠ sink → ∑ j ∈ Finset.univ.erase source, f i j = r i

/-- Definitional characterization of `IsSingleResourceFlow`. -/
lemma isSingleResourceFlow_def (y : V → V → ℝ) (source sink : V) (r : V → ℝ) (f : V → V → ℝ) :
    IsSingleResourceFlow y source sink r f ↔
      (∀ i j, 0 ≤ f i j) ∧
      (∀ i j, (i = sink ∨ j = source ∨ y i j ≠ 1) → f i j = 0) ∧
      (∀ j, j ≠ source → ∑ i ∈ Finset.univ.erase sink, f i j = r j) ∧
      (∀ i, i ≠ sink → ∑ j ∈ Finset.univ.erase source, f i j = r i) :=
  ⟨fun h ↦ ⟨h.nonneg, h.support, h.inflow_eq, h.outflow_eq⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- No flow leaves `sink` in a single-resource flow. -/
theorem IsSingleResourceFlow.sink_left {y : V → V → ℝ} {source sink : V} {r : V → ℝ}
    {f : V → V → ℝ} (hf : IsSingleResourceFlow y source sink r f) (j : V) : f sink j = 0 :=
  hf.support sink j (Or.inl rfl)

/-- No flow enters `source` in a single-resource flow. -/
theorem IsSingleResourceFlow.source_right {y : V → V → ℝ} {source sink : V} {r : V → ℝ}
    {f : V → V → ℝ} (hf : IsSingleResourceFlow y source sink r f) (i : V) : f i source = 0 :=
  hf.support i source (Or.inr (Or.inl rfl))

/-- Flow vanishes whenever `y i j ≠ 1`. -/
theorem IsSingleResourceFlow.eq_zero_of_ne_one {y : V → V → ℝ} {source sink : V} {r : V → ℝ}
    {f : V → V → ℝ} (hf : IsSingleResourceFlow y source sink r f) {i j : V} (hy : y i j ≠ 1) :
    f i j = 0 :=
  hf.support i j (Or.inr (Or.inr hy))

/-- Any strictly positive flow arc satisfies `i ≠ sink`, `j ≠ source`, and `y i j = 1`. -/
theorem IsSingleResourceFlow.pos_implies {y : V → V → ℝ} {source sink : V} {r : V → ℝ}
    {f : V → V → ℝ} (hf : IsSingleResourceFlow y source sink r f) {i j : V} (hpos : 0 < f i j) :
    i ≠ sink ∧ j ≠ source ∧ y i j = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    simp [hf.sink_left] at hpos
  · rintro rfl
    simp [hf.source_right] at hpos
  · by_contra hy
    simp [hf.eq_zero_of_ne_one hy] at hpos

/-- Total inflow over all of `V` into `j ≠ source` equals `r j`. -/
theorem IsSingleResourceFlow.sum_in_univ_eq {y : V → V → ℝ} {source sink : V} {r : V → ℝ}
    {f : V → V → ℝ} (hf : IsSingleResourceFlow y source sink r f) {j : V} (hj : j ≠ source) :
    ∑ i : V, f i j = r j := by
  rw [← hf.inflow_eq j hj, ← Finset.add_sum_erase Finset.univ (fun i ↦ f i j) (mem_univ sink)]
  simp [hf.sink_left j]

/-- Total outflow over all of `V` from `i ≠ sink` equals `r i`. -/
theorem IsSingleResourceFlow.sum_out_univ_eq {y : V → V → ℝ} {source sink : V} {r : V → ℝ}
    {f : V → V → ℝ} (hf : IsSingleResourceFlow y source sink r f) {i : V} (hi : i ≠ sink) :
    ∑ j : V, f i j = r i := by
  rw [← hf.outflow_eq i hi, ← Finset.add_sum_erase Finset.univ (fun j ↦ f i j) (mem_univ source)]
  simp [hf.source_right i]

/-- When `source ≠ sink`, any vertex demand `r v` supporting a single-resource flow is
nonnegative. -/
theorem IsSingleResourceFlow.r_nonneg {y : V → V → ℝ} {source sink : V} (hne : source ≠ sink)
    {r : V → ℝ} {f : V → V → ℝ} (hf : IsSingleResourceFlow y source sink r f) (v : V) :
    0 ≤ r v := by
  by_cases hv : v = sink
  · rw [hv, ← hf.inflow_eq sink hne.symm]
    exact Finset.sum_nonneg fun i _ ↦ hf.nonneg i sink
  · rw [← hf.outflow_eq v hv]
    exact Finset.sum_nonneg fun j _ ↦ hf.nonneg v j

/-- Every single-resource flow satisfies the big-M upper bound `f i j ≤ min (r i) (r j) * y i j`
whenever `source ≠ sink` and `y` is nonnegative. -/
theorem IsSingleResourceFlow.le_min_mul {y : V → V → ℝ} {source sink : V} (hne : source ≠ sink)
    (hy : ∀ i j, 0 ≤ y i j) {r : V → ℝ} {f : V → V → ℝ}
    (hf : IsSingleResourceFlow y source sink r f) (i j : V) :
    f i j ≤ min (r i) (r j) * y i j := by
  have hr_nonneg : ∀ v, 0 ≤ r v := hf.r_nonneg hne
  by_cases hsupp : i = sink ∨ j = source ∨ y i j ≠ 1
  · rw [hf.support i j hsupp]
    exact mul_nonneg (le_min (hr_nonneg i) (hr_nonneg j)) (hy i j)
  · push Not at hsupp
    rcases hsupp with ⟨hi, hj, hy1⟩
    have hri : f i j ≤ r i := by
      rw [← hf.outflow_eq i hi]
      exact Finset.single_le_sum (fun j' _ ↦ hf.nonneg i j') (mem_erase.mpr ⟨hj, mem_univ j⟩)
    have hrj : f i j ≤ r j := by
      rw [← hf.inflow_eq j hj]
      exact Finset.single_le_sum (fun i' _ ↦ hf.nonneg i' j) (mem_erase.mpr ⟨hi, mem_univ i⟩)
    simpa [hy1] using le_min hri hrj

end SingleResourceFlow

section CutAndSoundness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General cut conservation for single-resource flows**: if `S : Finset V` contains `source`,
avoids `sink`, and receives zero flow from `Finset.univ \ S`, then the total flow crossing from
`S` into `Finset.univ \ S` equals `r source`. -/
theorem sum_cut_of_isSingleResourceFlow_of_inflow_zero {y : V → V → ℝ} {source sink : V}
    {r : V → ℝ} {f : V → V → ℝ} (hf : IsSingleResourceFlow y source sink r f)
    {S : Finset V} (hs : source ∈ S) (ht : sink ∉ S)
    (hzero : ∀ u v, u ∉ S → v ∈ S → f u v = 0) :
    ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v = r source := by
  have hout : ∑ u ∈ S, r u =
      (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v) + ∑ u ∈ S, ∑ v ∈ S, f u v := by
    calc
      ∑ u ∈ S, r u = ∑ u ∈ S, ∑ v : V, f u v := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        exact (hf.sum_out_univ_eq (ne_of_mem_of_not_mem hu ht)).symm
      _ = ∑ u ∈ S, ((∑ v ∈ Finset.univ \ S, f u v) + ∑ v ∈ S, f u v) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact (Finset.sum_sdiff (Finset.subset_univ S)).symm
      _ = (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v) + ∑ u ∈ S, ∑ v ∈ S, f u v :=
        Finset.sum_add_distrib
  have hin_erase : ∑ v ∈ S.erase source, r v = ∑ v ∈ S, ∑ u ∈ S, f u v := by
    have hin_eq : ∑ v ∈ S.erase source, r v = ∑ v ∈ S.erase source, ∑ u ∈ S, f u v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_ne : v ≠ source := (mem_erase.mp hv).1
      have hv_mem : v ∈ S := (mem_erase.mp hv).2
      rw [← hf.sum_in_univ_eq hv_ne, ← Finset.sum_sdiff (Finset.subset_univ S)]
      have hzero_sum : ∑ u ∈ Finset.univ \ S, f u v = 0 :=
        Finset.sum_eq_zero fun u hu ↦ hzero u v (mem_sdiff.mp hu).2 hv_mem
      rw [hzero_sum, zero_add]
    rw [hin_eq, ← Finset.add_sum_erase S (fun v ↦ ∑ u ∈ S, f u v) hs]
    have hsrc_zero : ∑ u ∈ S, f u source = 0 :=
      Finset.sum_eq_zero fun u _ ↦ hf.source_right u
    rw [hsrc_zero, zero_add]
  have hin : ∑ v ∈ S, r v = r source + ∑ u ∈ S, ∑ v ∈ S, f u v := by
    rw [← Finset.add_sum_erase S r hs, hin_erase, Finset.sum_comm]
  linarith

/-- **Cut conservation for single-resource flows**: if `S : Finset V` contains `source`, avoids
`sink`, and is downward closed under `y u v = 1`, then the total flow crossing from `S` to
`Finset.univ \ S` equals `r source`. -/
theorem sum_cut_of_isSingleResourceFlow {y : V → V → ℝ} {source sink : V} {r : V → ℝ}
    {f : V → V → ℝ} (hf : IsSingleResourceFlow y source sink r f)
    {S : Finset V} (hs : source ∈ S) (ht : sink ∉ S)
    (hclosed : ∀ u v, v ∈ S → y u v = 1 → u ∈ S) :
    ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v = r source := by
  refine sum_cut_of_isSingleResourceFlow_of_inflow_zero hf hs ht fun u v hu hv ↦ ?_
  exact hf.eq_zero_of_ne_one fun hy ↦ hu (hclosed u v hv hy)

/-- When `source ≠ sink`, any single-resource flow satisfies `r source = r sink`. -/
theorem IsSingleResourceFlow.r_source_eq_r_sink {y : V → V → ℝ} {source sink : V}
    (hne : source ≠ sink) {r : V → ℝ} {f : V → V → ℝ}
    (hf : IsSingleResourceFlow y source sink r f) : r source = r sink := by
  let S : Finset V := Finset.univ.erase sink
  have hs : source ∈ S := mem_erase.mpr ⟨hne, mem_univ source⟩
  have ht : sink ∉ S := notMem_erase sink Finset.univ
  have hzero : ∀ u v, u ∉ S → v ∈ S → f u v = 0 := by
    intro u v hu _
    have hus : u = sink := by
      by_contra hne_u
      exact hu (mem_erase.mpr ⟨hne_u, mem_univ u⟩)
    subst hus
    exact hf.sink_left v
  have hcut := sum_cut_of_isSingleResourceFlow_of_inflow_zero hf hs ht hzero
  have hsdiff : Finset.univ \ S = {sink} := by
    ext v
    simp [S]
  rw [hsdiff] at hcut
  simp only [Finset.sum_singleton, S] at hcut
  rw [hf.inflow_eq sink hne.symm] at hcut
  exact hcut.symm

/-- **Soundness of single-resource flows (positive-flow arc form)**: if `G` is acyclic with
`source` reaching every other vertex and every other vertex reaching `sink`, and every strictly
positive flow arc of `f` lies in `transClosureDigraph G`, then every antichain `F` avoiding
`source` and `sink` satisfies `∑ a ∈ F, r a ≤ r source`. -/
theorem no_forbidden_antichain_of_isSingleResourceFlow_of_pos
    {G : Digraph V} (hacyc : G.IsAcyclic) {source sink : V} (hne : source ≠ sink)
    (hsource : ∀ i, i ≠ source → Relation.TransGen G.Adj source i)
    (hsink : ∀ i, i ≠ sink → Relation.TransGen G.Adj i sink)
    {y : V → V → ℝ} {r : V → ℝ} {f : V → V → ℝ}
    (hf : IsSingleResourceFlow y source sink r f)
    (hpos : ∀ i j, 0 < f i j → Relation.TransGen G.Adj i j)
    {F : Finset V} (hF_src : source ∉ F) (hF_snk : sink ∉ F)
    (hanti : ∀ a ∈ F, ∀ b ∈ F, ¬ Relation.TransGen G.Adj a b) :
    ∑ a ∈ F, r a ≤ r source := by
  classical
  let S : Finset V := insert source
    (Finset.univ.filter fun u ↦ u ∉ F ∧ ∃ a ∈ F, Relation.TransGen G.Adj u a)
  have hs : source ∈ S := mem_insert_self _ _
  have ht : sink ∉ S := by
    intro hmem
    rcases mem_insert.mp hmem with hss | hflt
    · exact hne hss.symm
    · rcases (mem_filter.mp hflt).2 with ⟨_, a, haF, hsink_a⟩
      have ha_ne : a ≠ sink := fun h ↦ hF_snk (h ▸ haF)
      exact hacyc sink (hsink_a.trans (hsink a ha_ne))
  have hdown : ∀ u v, u ∉ S → v ∈ S → ¬ Relation.TransGen G.Adj u v := by
    intro u v hu hv huv
    rcases mem_insert.mp hv with hv_eq | hflt
    · rw [hv_eq] at huv
      exact hacyc source ((hsource u fun h ↦ hu (h ▸ hs)).trans huv)
    · rcases (mem_filter.mp hflt).2 with ⟨_, a, haF, hva⟩
      have hua : Relation.TransGen G.Adj u a := huv.trans hva
      by_cases huF : u ∈ F
      · exact hanti u huF a haF hua
      · exact hu (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ u, huF, a, haF, hua⟩))
  have hzero : ∀ u v, u ∉ S → v ∈ S → f u v = 0 := by
    intro u v hu hv
    by_contra hnz
    have hgt : 0 < f u v := lt_of_le_of_ne (hf.nonneg u v) (Ne.symm hnz)
    exact hdown u v hu hv (hpos u v hgt)
  have hcut : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v = r source :=
    sum_cut_of_isSingleResourceFlow_of_inflow_zero hf hs ht hzero
  have hF_sub : F ⊆ Finset.univ \ S := by
    intro a haF
    refine mem_sdiff.mpr ⟨mem_univ a, fun haS ↦ ?_⟩
    rcases mem_insert.mp haS with rfl | hflt
    · exact hF_src haF
    · exact (mem_filter.mp hflt).2.1 haF
  have hr_eq : ∀ a ∈ F, r a = ∑ u ∈ S, f u a := by
    intro a haF
    have ha_ne : a ≠ source := fun h ↦ hF_src (h ▸ haF)
    rw [← hf.sum_in_univ_eq ha_ne, ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hzero_a : ∑ u ∈ Finset.univ \ S, f u a = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu_not_S : u ∉ S := (mem_sdiff.mp hu).2
      by_contra hnz
      have hgt : 0 < f u a := lt_of_le_of_ne (hf.nonneg u a) (Ne.symm hnz)
      have hua : Relation.TransGen G.Adj u a := hpos u a hgt
      by_cases huF : u ∈ F
      · exact hanti u huF a haF hua
      · exact hu_not_S (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ u, huF, a, haF, hua⟩))
    rw [hzero_a, zero_add]
  calc
    ∑ a ∈ F, r a = ∑ a ∈ F, ∑ u ∈ S, f u a := Finset.sum_congr rfl hr_eq
    _ = ∑ u ∈ S, ∑ a ∈ F, f u a := Finset.sum_comm
    _ ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun v _ _ ↦ hf.nonneg u v
    _ = r source := hcut

/-- **Soundness of single-resource flows**: if `G` is acyclic with `source` reaching every other
vertex and every other vertex reaching `sink`, `f` is a single-resource flow for `y`, every active
distinct-vertex precedence arc `y i j = 1` (`i ≠ sink`, `j ≠ source`, `i ≠ j`) lies in
`transClosureDigraph G`, and `y i i = 0` for `i ∉ {source, sink}`, then every antichain
`F ⊆ V \ {source, sink}` satisfies `∑ a ∈ F, r a ≤ r source`. -/
theorem no_forbidden_antichain_of_isSingleResourceFlow
    {G : Digraph V} (hacyc : G.IsAcyclic) {source sink : V} (hne : source ≠ sink)
    (hsource : ∀ i, i ≠ source → Relation.TransGen G.Adj source i)
    (hsink : ∀ i, i ≠ sink → Relation.TransGen G.Adj i sink)
    {y : V → V → ℝ} {r : V → ℝ} {f : V → V → ℝ}
    (hf : IsSingleResourceFlow y source sink r f)
    (hy_trans : ∀ i j, y i j = 1 → i ≠ sink → j ≠ source → i ≠ j →
      Relation.TransGen G.Adj i j)
    (hy_diag : ∀ i, i ≠ source → i ≠ sink → y i i = 0)
    {F : Finset V} (hF_src : source ∉ F) (hF_snk : sink ∉ F)
    (hanti : ∀ a ∈ F, ∀ b ∈ F, ¬ Relation.TransGen G.Adj a b) :
    ∑ a ∈ F, r a ≤ r source := by
  refine no_forbidden_antichain_of_isSingleResourceFlow_of_pos
    hacyc hne hsource hsink hf (fun i j hij ↦ ?_) hF_src hF_snk hanti
  rcases hf.pos_implies hij with ⟨hi, hj, hy1⟩
  by_cases heq : i = j
  · subst heq
    have h0 : y i i = 0 := hy_diag i hj hi
    linarith
  · exact hy_trans i j hy1 hi hj heq

end CutAndSoundness

section Completeness

open scoped Matrix

/-- **Layer-cake truncation reduction**: for nonnegative weights `r` and nonnegative vertex
functions `p, q : V → ℝ` over finite sets `A, B : Finset V`, if every nonnegative threshold `t`
satisfies `∑ j ∈ A.filter (t < p ·), r j ≤ ∑ i ∈ B.filter (t < q ·), r i`, then
`∑ j ∈ A, r j * p j ≤ ∑ i ∈ B, r i * q i`. -/
private theorem sum_weighted_le_of_forall_threshold_le {V : Type*}
    (A B : Finset V) (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) :
    ∀ (p q : V → ℝ), (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) →
      (∀ t : ℝ, 0 ≤ t →
        ∑ j ∈ A.filter (fun j ↦ t < p j), r j ≤
          ∑ i ∈ B.filter (fun i ↦ t < q i), r i) →
      ∑ j ∈ A, r j * p j ≤ ∑ i ∈ B, r i * q i := by
  classical
  let posSet : (V → ℝ) → (V → ℝ) → Finset ℝ :=
    fun p q ↦ (A.image p ∪ B.image q).filter (fun v ↦ 0 < v)
  have main : ∀ n : ℕ, ∀ (p q : V → ℝ), (posSet p q).card ≤ n →
      (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) →
      (∀ t : ℝ, 0 ≤ t →
        ∑ j ∈ A.filter (fun j ↦ t < p j), r j ≤
          ∑ i ∈ B.filter (fun i ↦ t < q i), r i) →
      ∑ j ∈ A, r j * p j ≤ ∑ i ∈ B, r i * q i := by
    intro n
    induction n with
    | zero =>
      intro p q hcard hp hq _
      have hempty : posSet p q = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hp0 : ∀ j ∈ A, p j = 0 := by
        intro j hj
        by_contra hnz
        have hpos : 0 < p j := lt_of_le_of_ne (hp j) (Ne.symm hnz)
        have hmem : p j ∈ posSet p q :=
          mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem p hj), hpos⟩
        rw [hempty] at hmem
        exact notMem_empty _ hmem
      have hq0 : ∀ i ∈ B, q i = 0 := by
        intro i hi
        by_contra hnz
        have hpos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hnz)
        have hmem : q i ∈ posSet p q :=
          mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem q hi), hpos⟩
        rw [hempty] at hmem
        exact notMem_empty _ hmem
      have hL : ∑ j ∈ A, r j * p j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hp0 j hj]
      have hR : ∑ i ∈ B, r i * q i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hq0 i hi]
      linarith
    | succ n ih =>
      intro p q hcard hp hq ht
      by_cases hcard_le : (posSet p q).card ≤ n
      · exact ih p q hcard_le hp hq ht
      · have hne : (posSet p q).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he
          apply hcard_le
          simp [he]
        let m₂ : ℝ := (posSet p q).max' hne
        have hm₂_mem : m₂ ∈ posSet p q := Finset.max'_mem _ hne
        have hm₂_pos : 0 < m₂ := (mem_filter.mp hm₂_mem).2
        let pos' : Finset ℝ := (posSet p q).erase m₂
        let m₁ : ℝ := if h : pos'.Nonempty then pos'.max' h else 0
        have hm₁_nonneg : 0 ≤ m₁ := by
          dsimp [m₁]
          split_ifs with h
          · exact le_of_lt (mem_filter.mp (mem_of_mem_erase (Finset.max'_mem _ h))).2
          · exact le_rfl
        have hm₁_lt_m₂ : m₁ < m₂ := by
          dsimp [m₁]
          split_ifs with h
          · have hmem : pos'.max' h ∈ pos' := Finset.max'_mem _ h
            exact lt_of_le_of_ne (Finset.le_max' _ _ (mem_of_mem_erase hmem))
              (mem_erase.mp hmem).1
          · exact hm₂_pos
        have hp_gap : ∀ j ∈ A, m₁ < p j → p j = m₂ := by
          intro j hj hgt
          have hpos : 0 < p j := lt_of_le_of_lt hm₁_nonneg hgt
          have hmem : p j ∈ posSet p q :=
            mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem p hj), hpos⟩
          have hle : p j ≤ m₂ := Finset.le_max' _ _ hmem
          by_contra hne_m₂
          have hmem' : p j ∈ pos' := mem_erase.mpr ⟨hne_m₂, hmem⟩
          have hle_m₁ : p j ≤ m₁ := by
            dsimp [m₁]
            split_ifs with h
            · exact Finset.le_max' _ _ hmem'
            · exact (h ⟨p j, hmem'⟩).elim
          linarith
        have hq_gap : ∀ i ∈ B, m₁ < q i → q i = m₂ := by
          intro i hi hgt
          have hpos : 0 < q i := lt_of_le_of_lt hm₁_nonneg hgt
          have hmem : q i ∈ posSet p q :=
            mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem q hi), hpos⟩
          have hle : q i ≤ m₂ := Finset.le_max' _ _ hmem
          by_contra hne_m₂
          have hmem' : q i ∈ pos' := mem_erase.mpr ⟨hne_m₂, hmem⟩
          have hle_m₁ : q i ≤ m₁ := by
            dsimp [m₁]
            split_ifs with h
            · exact Finset.le_max' _ _ hmem'
            · exact (h ⟨q i, hmem'⟩).elim
          linarith
        let p' : V → ℝ := fun x ↦ min (p x) m₁
        let q' : V → ℝ := fun x ↦ min (q x) m₁
        have hp' : ∀ x, 0 ≤ p' x := fun x ↦ le_min (hp x) hm₁_nonneg
        have hq' : ∀ x, 0 ≤ q' x := fun x ↦ le_min (hq x) hm₁_nonneg
        have hsub' : posSet p' q' ⊆ pos' := by
          intro y hy
          rcases mem_filter.mp hy with ⟨hy_img, hy_pos⟩
          rcases mem_union.mp hy_img with hyA | hyB
          · obtain ⟨j, hjA, rfl⟩ := mem_image.mp hyA
            by_cases hgt : m₁ < p j
            · have hp'_eq : p' j = m₁ := min_eq_right (le_of_lt hgt)
              rw [hp'_eq] at hy_pos ⊢
              by_cases h : pos'.Nonempty
              · have hm₁ : m₁ = pos'.max' h := by simp [m₁, h]
                rw [hm₁]
                exact Finset.max'_mem _ h
              · have hm₁ : m₁ = 0 := by simp [m₁, h]
                rw [hm₁] at hy_pos
                exact absurd hy_pos (lt_irrefl (0 : ℝ))
            · have hle : p j ≤ m₁ := not_lt.mp hgt
              have hp'_eq : p' j = p j := min_eq_left hle
              rw [hp'_eq] at hy_pos ⊢
              exact mem_erase.mpr ⟨(lt_of_le_of_lt hle hm₁_lt_m₂).ne,
                mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem p hjA), hy_pos⟩⟩
          · obtain ⟨i, hiB, rfl⟩ := mem_image.mp hyB
            by_cases hgt : m₁ < q i
            · have hq'_eq : q' i = m₁ := min_eq_right (le_of_lt hgt)
              rw [hq'_eq] at hy_pos ⊢
              by_cases h : pos'.Nonempty
              · have hm₁ : m₁ = pos'.max' h := by simp [m₁, h]
                rw [hm₁]
                exact Finset.max'_mem _ h
              · have hm₁ : m₁ = 0 := by simp [m₁, h]
                rw [hm₁] at hy_pos
                exact absurd hy_pos (lt_irrefl (0 : ℝ))
            · have hle : q i ≤ m₁ := not_lt.mp hgt
              have hq'_eq : q' i = q i := min_eq_left hle
              rw [hq'_eq] at hy_pos ⊢
              exact mem_erase.mpr ⟨(lt_of_le_of_lt hle hm₁_lt_m₂).ne,
                mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem q hiB), hy_pos⟩⟩
        have hcard' : (posSet p' q').card ≤ n := by
          have hlt_card : pos'.card < (posSet p q).card := Finset.card_erase_lt_of_mem hm₂_mem
          have h1 : (posSet p' q').card ≤ pos'.card := Finset.card_le_card hsub'
          omega
        have ht' : ∀ t : ℝ, 0 ≤ t →
            ∑ j ∈ A.filter (fun j ↦ t < p' j), r j ≤
              ∑ i ∈ B.filter (fun i ↦ t < q' i), r i := by
          intro t ht0
          by_cases htm : m₁ ≤ t
          · have hA_empty : A.filter (fun j ↦ t < p' j) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro j _
              exact not_lt.mpr ((min_le_right _ _).trans htm)
            rw [hA_empty, Finset.sum_empty]
            exact Finset.sum_nonneg fun i _ ↦ hr i
          · have htm' : t < m₁ := not_le.mp htm
            have hA_eq : A.filter (fun j ↦ t < p' j) = A.filter (fun j ↦ t < p j) := by
              ext j
              simp [p', lt_min_iff, htm']
            have hB_eq : B.filter (fun i ↦ t < q' i) = B.filter (fun i ↦ t < q i) := by
              ext i
              simp [q', lt_min_iff, htm']
            rw [hA_eq, hB_eq]
            exact ht t ht0
        have hIH := ih p' q' hcard' hp' hq' ht'
        have hstep := ht m₁ hm₁_nonneg
        have hδ : 0 ≤ m₂ - m₁ := sub_nonneg.mpr hm₁_lt_m₂.le
        have hmul_step :
            (m₂ - m₁) * ∑ j ∈ A.filter (fun j ↦ m₁ < p j), r j ≤
              (m₂ - m₁) * ∑ i ∈ B.filter (fun i ↦ m₁ < q i), r i :=
          mul_le_mul_of_nonneg_left hstep hδ
        have hsplitA : ∑ j ∈ A, r j * p j =
            (∑ j ∈ A, r j * p' j) + (m₂ - m₁) * ∑ j ∈ A.filter (fun j ↦ m₁ < p j), r j := by
          rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          by_cases hgt : m₁ < p j
          · have hpj : p j = m₂ := hp_gap j hj hgt
            have hp'j : p' j = m₁ := min_eq_right hgt.le
            split_ifs
            rw [hpj, hp'j]
            ring
          · have hle : p j ≤ m₁ := not_lt.mp hgt
            have hp'j : p' j = p j := min_eq_left hle
            split_ifs
            rw [hp'j]
            ring
        have hsplitB : ∑ i ∈ B, r i * q i =
            (∑ i ∈ B, r i * q' i) + (m₂ - m₁) * ∑ i ∈ B.filter (fun i ↦ m₁ < q i), r i := by
          rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          by_cases hgt : m₁ < q i
          · have hqi : q i = m₂ := hq_gap i hi hgt
            have hq'i : q' i = m₁ := min_eq_right hgt.le
            split_ifs
            rw [hqi, hq'i]
            ring
          · have hle : q i ≤ m₁ := not_lt.mp hgt
            have hq'i : q' i = q i := min_eq_left hle
            split_ifs
            rw [hq'i]
            ring
        linarith
  exact fun p q hp hq ht ↦ main (posSet p q).card p q le_rfl hp hq ht

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Balancing identity when `r source = R = r sink` and `source ≠ sink`. -/
private theorem sum_erase_source_eq_sum_erase_sink {source sink : V} (hne : source ≠ sink)
    {r : V → ℝ} {R : ℝ} (hs : r source = R) (ht : r sink = R) :
    ∑ j ∈ Finset.univ.erase source, r j = ∑ i ∈ Finset.univ.erase sink, r i := by
  have h1 : r sink + ∑ j ∈ (Finset.univ.erase source).erase sink, r j =
      ∑ j ∈ Finset.univ.erase source, r j :=
    Finset.add_sum_erase (Finset.univ.erase source) r (mem_erase.mpr ⟨hne.symm, mem_univ sink⟩)
  have h2 : r source + ∑ i ∈ (Finset.univ.erase sink).erase source, r i =
      ∑ i ∈ Finset.univ.erase sink, r i :=
    Finset.add_sum_erase (Finset.univ.erase sink) r (mem_erase.mpr ⟨hne, mem_univ source⟩)
  have hcomm : (Finset.univ.erase sink).erase source = (Finset.univ.erase source).erase sink := by
    ext x
    simp [and_comm]
  rw [hcomm, hs] at h2
  rw [ht] at h1
  linarith

/-- **Completeness of single-resource flows (general precedence-indicator form)**: suppose `G` is
acyclic with `source ≠ sink`, `source` reaching all other vertices, all other vertices reaching
`sink`, nonnegative demands `r` with `r source = R` and `r sink = R`, and every antichain
`F ⊆ V \ {source, sink}` satisfying `∑ a ∈ F, r a ≤ R`. Then for any nonnegative `y : V → V → ℝ`
that equals `1` on `TransGen G.Adj`, there exists a single-resource flow `f` for `y` satisfying
`f i j ≤ min (r i) (r j) * y i j`. -/
theorem exists_isSingleResourceFlow_of_no_forbidden_antichain_of_imp
    {G : Digraph V} (hacyc : G.IsAcyclic) {source sink : V} (hne : source ≠ sink)
    (hsource : ∀ i, i ≠ source → Relation.TransGen G.Adj source i)
    (hsink : ∀ i, i ≠ sink → Relation.TransGen G.Adj i sink)
    {r : V → ℝ} (hr_nonneg : ∀ i, 0 ≤ r i) {R : ℝ}
    (hr_source : r source = R) (hr_sink : r sink = R)
    (hanti_bound : ∀ F : Finset V, source ∉ F → sink ∉ F →
      (∀ a ∈ F, ∀ b ∈ F, ¬ Relation.TransGen G.Adj a b) → ∑ a ∈ F, r a ≤ R)
    {y : V → V → ℝ} (hy_nonneg : ∀ i j, 0 ≤ y i j)
    (hy_imp : ∀ i j, Relation.TransGen G.Adj i j → y i j = 1) :
    ∃ f : V → V → ℝ, IsSingleResourceFlow y source sink r f ∧
      ∀ i j, f i j ≤ min (r i) (r j) * y i j := by
  classical
  let E_y := {e : V × V // Relation.TransGen G.Adj e.1 e.2}
  let I_in := Finset.univ.erase source
  let I_out := Finset.univ.erase sink
  let M : Matrix (↥I_in ⊕ ↥I_out) E_y ℝ :=
    Matrix.of fun row e ↦ match row with
      | Sum.inl j => if e.1.2 = j.1 then 1 else 0
      | Sum.inr i => if e.1.1 = i.1 then 1 else 0
  let b : ↥I_in ⊕ ↥I_out → ℝ := Sum.elim (fun j ↦ r j.1) (fun i ↦ r i.1)
  have hbal : ∑ j ∈ I_in, r j = ∑ i ∈ I_out, r i :=
    sum_erase_source_eq_sum_erase_sink hne hr_source hr_sink
  have hdual : ∀ w : ↥I_in ⊕ ↥I_out → ℝ, 0 ≤ Mᵀ *ᵥ w → 0 ≤ b ⬝ᵥ w := by
    intro w hw
    let u : V → ℝ := fun j ↦ if hj : j ∈ I_in then w (Sum.inl ⟨j, hj⟩) else 0
    let v : V → ℝ := fun i ↦ if hi : i ∈ I_out then w (Sum.inr ⟨i, hi⟩) else 0
    have hMt_eval : ∀ (i j : V) (hij : Relation.TransGen G.Adj i j),
        (Mᵀ *ᵥ w) ⟨(i, j), hij⟩ = u j + v i := by
      intro i j hij
      have hi_mem : i ∈ I_out := mem_erase.mpr ⟨ne_sink_of_transGen hacyc hsink hij, mem_univ i⟩
      have hj_mem : j ∈ I_in := mem_erase.mpr ⟨ne_source_of_transGen hacyc hsource hij, mem_univ j⟩
      have hu_eq : u j = w (Sum.inl ⟨j, hj_mem⟩) := by
        dsimp [u]
        split_ifs
        rfl
      have hv_eq : v i = w (Sum.inr ⟨i, hi_mem⟩) := by
        dsimp [v]
        split_ifs
        rfl
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      have h1 : (∑ j' : ↥I_in, Mᵀ ⟨(i, j), hij⟩ (Sum.inl j') * w (Sum.inl j')) =
          w (Sum.inl ⟨j, hj_mem⟩) := by
        have hstep : ∀ j' : ↥I_in,
            Mᵀ ⟨(i, j), hij⟩ (Sum.inl j') * w (Sum.inl j') =
              if j' = ⟨j, hj_mem⟩ then w (Sum.inl ⟨j, hj_mem⟩) else 0 := by
          intro j'
          simp only [Matrix.transpose_apply, M, Matrix.of_apply]
          by_cases heq : j = j'.1
          · have hsub : j' = ⟨j, hj_mem⟩ := Subtype.ext heq.symm
            subst hsub
            simp
          · have hsub : j' ≠ ⟨j, hj_mem⟩ := fun h ↦ heq (congrArg Subtype.val h).symm
            simp [heq, hsub]
        rw [Finset.sum_congr rfl fun j' _ ↦ hstep j']
        simp
      have h2 : (∑ i' : ↥I_out, Mᵀ ⟨(i, j), hij⟩ (Sum.inr i') * w (Sum.inr i')) =
          w (Sum.inr ⟨i, hi_mem⟩) := by
        have hstep : ∀ i' : ↥I_out,
            Mᵀ ⟨(i, j), hij⟩ (Sum.inr i') * w (Sum.inr i') =
              if i' = ⟨i, hi_mem⟩ then w (Sum.inr ⟨i, hi_mem⟩) else 0 := by
          intro i'
          simp only [Matrix.transpose_apply, M, Matrix.of_apply]
          by_cases heq : i = i'.1
          · have hsub : i' = ⟨i, hi_mem⟩ := Subtype.ext heq.symm
            subst hsub
            simp
          · have hsub : i' ≠ ⟨i, hi_mem⟩ := fun h ↦ heq (congrArg Subtype.val h).symm
            simp [heq, hsub]
        rw [Finset.sum_congr rfl fun i' _ ↦ hstep i']
        simp
      rw [h1, h2, hu_eq, hv_eq]
    have hdot_eval : b ⬝ᵥ w = (∑ j ∈ I_in, r j * u j) + ∑ i ∈ I_out, r i * v i := by
      rw [dotProduct, Fintype.sum_sum_type]
      have h1 : (∑ j : ↥I_in, b (Sum.inl j) * w (Sum.inl j)) = ∑ j ∈ I_in, r j * u j := by
        rw [← Finset.sum_coe_sort I_in]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [b, u, j.2]
      have h2 : (∑ i : ↥I_out, b (Sum.inr i) * w (Sum.inr i)) = ∑ i ∈ I_out, r i * v i := by
        rw [← Finset.sum_coe_sort I_out]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [b, v, i.2]
      rw [h1, h2]
    let u' : V → ℝ := fun j ↦ -u j
    have hdual_edge : ∀ i j, Relation.TransGen G.Adj i j → u' j ≤ v i := by
      intro i j hij
      have hnonneg := hw ⟨(i, j), hij⟩
      change 0 ≤ (Mᵀ *ᵥ w) ⟨(i, j), hij⟩ at hnonneg
      rw [hMt_eval i j hij] at hnonneg
      dsimp [u']
      linarith
    let C : ℝ := ∑ x : V, (|u' x| + |v x|)
    let p : V → ℝ := fun j ↦ u' j + C
    let q : V → ℝ := fun i ↦ v i + C
    have hp_nonneg : ∀ x, 0 ≤ p x := by
      intro x
      have hle : |u' x| ≤ C :=
        Finset.single_le_sum (fun y _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
          (mem_univ x) |>.trans' (le_add_of_nonneg_right (abs_nonneg _))
      linarith [neg_abs_le (u' x)]
    have hq_nonneg : ∀ x, 0 ≤ q x := by
      intro x
      have hle : |v x| ≤ C :=
        Finset.single_le_sum (fun y _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
          (mem_univ x) |>.trans' (le_add_of_nonneg_left (abs_nonneg _))
      linarith [neg_abs_le (v x)]
    have hpq_edge : ∀ i j, Relation.TransGen G.Adj i j → p j ≤ q i := by
      intro i j hij
      dsimp [p, q]
      linarith [hdual_edge i j hij]
    have hthresh : ∀ t : ℝ, 0 ≤ t →
        ∑ j ∈ I_in.filter (fun j ↦ t < p j), r j ≤
          ∑ i ∈ I_out.filter (fun i ↦ t < q i), r i := by
      intro t _
      let T : Finset V := I_in.filter (fun j ↦ t < p j)
      let S : Finset V := I_out.filter (fun i ↦ t < q i)
      change ∑ j ∈ T, r j ≤ ∑ i ∈ S, r i
      by_cases hsink_T : sink ∈ T
      · have hp_sink : t < p sink := (mem_filter.mp hsink_T).2
        have hS_eq : S = I_out := by
          ext i
          refine ⟨fun hi ↦ (mem_filter.mp hi).1, fun hi ↦ mem_filter.mpr ⟨hi, ?_⟩⟩
          have hi_ne : i ≠ sink := (mem_erase.mp hi).1
          exact lt_of_lt_of_le hp_sink (hpq_edge i sink (hsink i hi_ne))
        rw [hS_eq, ← hbal]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I_in)
          fun _ _ _ ↦ hr_nonneg _
      · by_cases hT_ne : T.Nonempty
        · let B : Finset V := T.filter fun b ↦ ¬ ∃ c ∈ T, Relation.TransGen G.Adj b c
          have hB_ne : B.Nonempty := by
            have : IsTrans V (flip (Relation.TransGen G.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
            have : Std.Irrefl (flip (Relation.TransGen G.Adj)) := ⟨hacyc⟩
            obtain ⟨b, hbT, hb_max⟩ :=
              (Finite.wellFounded_of_trans_of_irrefl (flip (Relation.TransGen G.Adj))).has_min
                (T : Set V) hT_ne
            refine ⟨b, mem_filter.mpr ⟨hbT, ?_⟩⟩
            rintro ⟨c, hcT, hbc⟩
            exact hb_max c hcT hbc
          have hB_src : source ∉ B := fun h ↦
            (mem_erase.mp (mem_filter.mp (mem_filter.mp h).1).1).1 rfl
          have hB_snk : sink ∉ B := fun h ↦ hsink_T (mem_filter.mp h).1
          have hB_anti : ∀ a ∈ B, ∀ b ∈ B, ¬ Relation.TransGen G.Adj a b := by
            intro a ha b hb hab
            exact (mem_filter.mp ha).2 ⟨b, (mem_filter.mp hb).1, hab⟩
          have hB_bound : ∑ b ∈ B, r b ≤ r source := by
            rw [hr_source]
            exact hanti_bound B hB_src hB_snk hB_anti
          have hTB_sub_S : T \ B ⊆ S := by
            intro x hx
            rcases mem_sdiff.mp hx with ⟨hxT, hxB⟩
            have hx_ne_snk : x ≠ sink := fun h ↦ hsink_T (h ▸ hxT)
            have hx_out : x ∈ I_out := mem_erase.mpr ⟨hx_ne_snk, mem_univ x⟩
            have hex : ∃ c ∈ T, Relation.TransGen G.Adj x c := by
              by_contra hnot
              exact hxB (mem_filter.mpr ⟨hxT, hnot⟩)
            obtain ⟨c, hcT, hxc⟩ := hex
            have htc : t < p c := (mem_filter.mp hcT).2
            exact mem_filter.mpr ⟨hx_out, lt_of_lt_of_le htc (hpq_edge x c hxc)⟩
          have hsrc_S : source ∈ S := by
            obtain ⟨b₀, hb₀B⟩ := hB_ne
            have hb₀T : b₀ ∈ T := (mem_filter.mp hb₀B).1
            have hb₀_ne : b₀ ≠ source := (mem_erase.mp (mem_filter.mp hb₀T).1).1
            have hsrc_out : source ∈ I_out := mem_erase.mpr ⟨hne, mem_univ source⟩
            have htb₀ : t < p b₀ := (mem_filter.mp hb₀T).2
            exact mem_filter.mpr
              ⟨hsrc_out, lt_of_lt_of_le htb₀ (hpq_edge source b₀ (hsource b₀ hb₀_ne))⟩
          have hsrc_not_TB : source ∉ T \ B := fun h ↦
            (mem_erase.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1 rfl
          have hins_sub_S : insert source (T \ B) ⊆ S :=
            Finset.insert_subset_iff.mpr ⟨hsrc_S, hTB_sub_S⟩
          have hB_sub_T : B ⊆ T := Finset.filter_subset _ T
          calc
            ∑ j ∈ T, r j = (∑ x ∈ T \ B, r x) + ∑ b ∈ B, r b :=
              (Finset.sum_sdiff hB_sub_T).symm
            _ ≤ (∑ x ∈ T \ B, r x) + r source := by linarith
            _ = ∑ i ∈ insert source (T \ B), r i := by
              rw [Finset.sum_insert hsrc_not_TB, add_comm]
            _ ≤ ∑ i ∈ S, r i :=
              Finset.sum_le_sum_of_subset_of_nonneg hins_sub_S fun _ _ _ ↦ hr_nonneg _
        · have hT_empty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT_ne
          rw [hT_empty, Finset.sum_empty]
          exact Finset.sum_nonneg fun _ _ ↦ hr_nonneg _
    have hweighted := sum_weighted_le_of_forall_threshold_le I_in I_out r hr_nonneg p q
      hp_nonneg hq_nonneg hthresh
    have hp_sum : ∑ j ∈ I_in, r j * p j =
        (∑ j ∈ I_in, r j * u' j) + C * ∑ j ∈ I_in, r j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [p]
      ring
    have hq_sum : ∑ i ∈ I_out, r i * q i =
        (∑ i ∈ I_out, r i * v i) + C * ∑ i ∈ I_out, r i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [q]
      ring
    rw [hp_sum, hq_sum, hbal] at hweighted
    have hlin : ∑ j ∈ I_in, r j * u' j ≤ ∑ i ∈ I_out, r i * v i := by linarith
    have hu'_sum : ∑ j ∈ I_in, r j * u' j = -∑ j ∈ I_in, r j * u j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [u']
      ring
    rw [hdot_eval]
    linarith
  obtain ⟨x, hx_nonneg, hMx⟩ := (Matrix.exists_nonneg_mulVec_eq_iff M b).mpr hdual
  let f : V → V → ℝ := fun i j ↦ if h : Relation.TransGen G.Adj i j then x ⟨(i, j), h⟩ else 0
  have hf_nonneg : ∀ i j, 0 ≤ f i j := by
    intro i j
    dsimp [f]
    split_ifs with h
    · exact hx_nonneg ⟨(i, j), h⟩
    · exact le_rfl
  have hf_support : ∀ i j, i = sink ∨ j = source ∨ y i j ≠ 1 → f i j = 0 := by
    intro i j hcases
    dsimp [f]
    split_ifs with h
    · exfalso
      rcases hcases with rfl | rfl | hyne
      · exact ne_sink_of_transGen hacyc hsink h rfl
      · exact ne_source_of_transGen hacyc hsource h rfl
      · exact hyne (hy_imp i j h)
    · rfl
  have hsum_Ey_in : ∀ (j : V) (hj : j ∈ I_in),
      (M *ᵥ x) (Sum.inl ⟨j, hj⟩) = ∑ i ∈ I_out, f i j := by
    intro j hj
    rw [Matrix.mulVec, dotProduct]
    have h1 : (∑ e : E_y, M (Sum.inl ⟨j, hj⟩) e * x e) =
        ∑ e : E_y, if e.1.2 = j then f e.1.1 e.1.2 else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [M, Matrix.of_apply]
      by_cases he : e.1.2 = j
      · have hfe : f e.1.1 e.1.2 = x e := by
          dsimp [f]
          split_ifs with h
          · rfl
          · exact (h e.2).elim
        split_ifs
        rw [one_mul, hfe]
      · simp [he]
    have h2 : (∑ e : E_y, if e.1.2 = j then f e.1.1 e.1.2 else 0) =
        ∑ p : V × V, if p.2 = j then f p.1 p.2 else 0 := by
      have hsub := Fintype.sum_subtype_add_sum_subtype
        (fun p : V × V ↦ Relation.TransGen G.Adj p.1 p.2)
        (fun p : V × V ↦ if p.2 = j then f p.1 p.2 else 0)
      have hrest : (∑ e : {p : V × V // ¬ Relation.TransGen G.Adj p.1 p.2},
          if e.1.2 = j then f e.1.1 e.1.2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hf0 : f e.1.1 e.1.2 = 0 := by
          dsimp [f]
          split_ifs with h
          · exact (e.2 h).elim
          · rfl
        simp [hf0]
      rw [hrest, add_zero] at hsub
      exact hsub
    have h3 : (∑ p : V × V, if p.2 = j then f p.1 p.2 else 0) = ∑ i : V, f i j := by
      rw [Fintype.sum_prod_type]
      simp
    have h4 : ∑ i : V, f i j = ∑ i ∈ I_out, f i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f i j) (mem_univ sink)]
      have hsnk0 : f sink j = 0 := hf_support sink j (Or.inl rfl)
      simp [hsnk0, I_out]
    rw [h1, h2, h3, h4]
  have hsum_Ey_out : ∀ (i : V) (hi : i ∈ I_out),
      (M *ᵥ x) (Sum.inr ⟨i, hi⟩) = ∑ j ∈ I_in, f i j := by
    intro i hi
    rw [Matrix.mulVec, dotProduct]
    have h1 : (∑ e : E_y, M (Sum.inr ⟨i, hi⟩) e * x e) =
        ∑ e : E_y, if e.1.1 = i then f e.1.1 e.1.2 else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [M, Matrix.of_apply]
      by_cases he : e.1.1 = i
      · have hfe : f e.1.1 e.1.2 = x e := by
          dsimp [f]
          split_ifs with h
          · rfl
          · exact (h e.2).elim
        split_ifs
        rw [one_mul, hfe]
      · simp [he]
    have h2 : (∑ e : E_y, if e.1.1 = i then f e.1.1 e.1.2 else 0) =
        ∑ p : V × V, if p.1 = i then f p.1 p.2 else 0 := by
      have hsub := Fintype.sum_subtype_add_sum_subtype
        (fun p : V × V ↦ Relation.TransGen G.Adj p.1 p.2)
        (fun p : V × V ↦ if p.1 = i then f p.1 p.2 else 0)
      have hrest : (∑ e : {p : V × V // ¬ Relation.TransGen G.Adj p.1 p.2},
          if e.1.1 = i then f e.1.1 e.1.2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hf0 : f e.1.1 e.1.2 = 0 := by
          dsimp [f]
          split_ifs with h
          · exact (e.2 h).elim
          · rfl
        simp [hf0]
      rw [hrest, add_zero] at hsub
      exact hsub
    have h3 : (∑ p : V × V, if p.1 = i then f p.1 p.2 else 0) = ∑ j : V, f i j := by
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_ite_eq']
    have h4 : ∑ j : V, f i j = ∑ j ∈ I_in, f i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f i j) (mem_univ source)]
      have hsrc0 : f i source = 0 := hf_support i source (Or.inr (Or.inl rfl))
      simp [hsrc0, I_in]
    rw [h1, h2, h3, h4]
  have hf_in : ∀ j, j ≠ source → ∑ i ∈ Finset.univ.erase sink, f i j = r j := by
    intro j hj
    have hj_mem : j ∈ I_in := mem_erase.mpr ⟨hj, mem_univ j⟩
    have hrow := congrFun hMx (Sum.inl ⟨j, hj_mem⟩)
    rw [hsum_Ey_in j hj_mem] at hrow
    exact hrow
  have hf_out : ∀ i, i ≠ sink → ∑ j ∈ Finset.univ.erase source, f i j = r i := by
    intro i hi
    have hi_mem : i ∈ I_out := mem_erase.mpr ⟨hi, mem_univ i⟩
    have hrow := congrFun hMx (Sum.inr ⟨i, hi_mem⟩)
    rw [hsum_Ey_out i hi_mem] at hrow
    exact hrow
  let hf : IsSingleResourceFlow y source sink r f :=
    ⟨hf_nonneg, hf_support, hf_in, hf_out⟩
  exact ⟨f, hf, hf.le_min_mul hne hy_nonneg⟩

/-- **Completeness of single-resource flows (canonical transitive-closure indicator)**: suppose `G`
is acyclic with `source ≠ sink`, `source` reaching every other vertex, every other vertex reaching
`sink`, nonnegative demands `r` with `r source = R` and `r sink = R`, and every antichain
`F ⊆ V \ {source, sink}` satisfying `∑ a ∈ F, r a ≤ R`. Then there exists a single-resource flow
`f` for `y := transClosureIndicator G` satisfying `f i j ≤ min (r i) (r j) * y i j`. -/
theorem exists_isSingleResourceFlow_of_no_forbidden_antichain
    {G : Digraph V} (hacyc : G.IsAcyclic) {source sink : V} (hne : source ≠ sink)
    (hsource : ∀ i, i ≠ source → Relation.TransGen G.Adj source i)
    (hsink : ∀ i, i ≠ sink → Relation.TransGen G.Adj i sink)
    {r : V → ℝ} (hr_nonneg : ∀ i, 0 ≤ r i) {R : ℝ}
    (hr_source : r source = R) (hr_sink : r sink = R)
    (hanti_bound : ∀ F : Finset V, source ∉ F → sink ∉ F →
      (∀ a ∈ F, ∀ b ∈ F, ¬ Relation.TransGen G.Adj a b) → ∑ a ∈ F, r a ≤ R) :
    let y : V → V → ℝ := transClosureIndicator G
    ∃ f : V → V → ℝ, IsSingleResourceFlow y source sink r f ∧
      ∀ i j, f i j ≤ min (r i) (r j) * y i j :=
  exists_isSingleResourceFlow_of_no_forbidden_antichain_of_imp
    hacyc hne hsource hsink hr_nonneg hr_source hr_sink hanti_bound
    (transClosureIndicator_nonneg G) (fun _ _ hij ↦ transClosureIndicator_of_transGen hij)

/-- **Resource-flow / forbidden-antichain equivalence**: on an acyclic project network `G` with
`source ≠ sink`, universal source/sink reachability, and nonnegative demands `r` with
`r source = r sink = R`, a single-resource flow bounded by `min (r i) (r j) * y i j` exists on the
transitive closure `y := transClosureIndicator G` if and only if every antichain `F` avoiding
`source` and `sink` satisfies `∑ a ∈ F, r a ≤ R`. -/
theorem exists_isSingleResourceFlow_iff_no_forbidden_antichain
    {G : Digraph V} (hacyc : G.IsAcyclic) {source sink : V} (hne : source ≠ sink)
    (hsource : ∀ i, i ≠ source → Relation.TransGen G.Adj source i)
    (hsink : ∀ i, i ≠ sink → Relation.TransGen G.Adj i sink)
    {r : V → ℝ} (hr_nonneg : ∀ i, 0 ≤ r i) {R : ℝ}
    (hr_source : r source = R) (hr_sink : r sink = R) :
    (∃ f : V → V → ℝ, IsSingleResourceFlow (transClosureIndicator G) source sink r f ∧
        ∀ i j, f i j ≤ min (r i) (r j) * transClosureIndicator G i j) ↔
      (∀ F : Finset V, source ∉ F → sink ∉ F →
        (∀ a ∈ F, ∀ b ∈ F, ¬ Relation.TransGen G.Adj a b) → ∑ a ∈ F, r a ≤ R) := by
  constructor
  · rintro ⟨f, hf, _⟩ F hF_src hF_snk hanti
    rw [← hr_source]
    refine no_forbidden_antichain_of_isSingleResourceFlow hacyc hne hsource hsink hf
      (fun _ _ hy _ _ _ ↦ transClosureIndicator_eq_one_iff.mp hy)
      (fun i _ _ ↦ transClosureIndicator_self_eq_zero hacyc i)
      hF_src hF_snk hanti
  · exact exists_isSingleResourceFlow_of_no_forbidden_antichain
      hacyc hne hsource hsink hr_nonneg hr_source hr_sink

/-- **Resource-flow / forbidden-antichain equivalence (general binary-matrix form)**: for any
matrix `y : V → V → ℝ` encoding `transClosureDigraph G` away from `source` and `sink` (with
`y i i = 0` for `i ∉ {source, sink}` and `0 ≤ y`), a single-resource flow bounded by
`min (r i) (r j) * y i j` exists if and only if no antichain `F ⊆ V \ {source, sink}` exceeds
demand `R`. -/
theorem exists_isSingleResourceFlow_iff_no_forbidden_antichain_of_y
    {G : Digraph V} (hacyc : G.IsAcyclic) {source sink : V} (hne : source ≠ sink)
    (hsource : ∀ i, i ≠ source → Relation.TransGen G.Adj source i)
    (hsink : ∀ i, i ≠ sink → Relation.TransGen G.Adj i sink)
    {r : V → ℝ} (hr_nonneg : ∀ i, 0 ≤ r i) {R : ℝ}
    (hr_source : r source = R) (hr_sink : r sink = R)
    {y : V → V → ℝ} (hy_nonneg : ∀ i j, 0 ≤ y i j)
    (hy_imp : ∀ i j, Relation.TransGen G.Adj i j → y i j = 1)
    (hy_trans : ∀ i j, y i j = 1 → i ≠ sink → j ≠ source → i ≠ j →
      Relation.TransGen G.Adj i j)
    (hy_diag : ∀ i, i ≠ source → i ≠ sink → y i i = 0) :
    (∃ f : V → V → ℝ, IsSingleResourceFlow y source sink r f ∧
        ∀ i j, f i j ≤ min (r i) (r j) * y i j) ↔
      (∀ F : Finset V, source ∉ F → sink ∉ F →
        (∀ a ∈ F, ∀ b ∈ F, ¬ Relation.TransGen G.Adj a b) → ∑ a ∈ F, r a ≤ R) := by
  constructor
  · rintro ⟨f, hf, _⟩ F hF_src hF_snk hanti
    rw [← hr_source]
    exact no_forbidden_antichain_of_isSingleResourceFlow
      hacyc hne hsource hsink hf hy_trans hy_diag hF_src hF_snk hanti
  · exact fun hanti ↦ exists_isSingleResourceFlow_of_no_forbidden_antichain_of_imp
      hacyc hne hsource hsink hr_nonneg hr_source hr_sink hanti hy_nonneg hy_imp

end Completeness

section Witnesses

/-- Nontrivial positive, separation, and transitive-closure benchmark witnesses on `Fin 4`:
1. Parallel diamond `0 → {1, 2} → 3` with demands `![2, 1, 1, 2]` admits an explicit
   single-resource flow (jointly satisfying all hypotheses of the equivalence theorem).
2. Increasing job `1`'s demand to `2` (`![2, 2, 1, 2]`) creates the forbidden antichain `{1, 2}` of
   weight `3 > 2`, certifying infeasibility of any single-resource flow.
3. On the 4-vertex path `0 → 1 → 2 → 3` with demands `![2, 1, 1, 2]`, a single-resource flow
   exists on `transClosureIndicator G` using transitive arcs `(0, 2)` and `(1, 3)`, whereas no flow
   supported solely on direct arcs of `G` exists. -/
theorem exists_fin_four_resourceFlow_benchmarks :
    (∃ (G : Digraph (Fin 4)) (r : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ),
      G.IsAcyclic ∧
      IsSingleResourceFlow (transClosureIndicator G) (0 : Fin 4) 3 r f ∧
      (∀ i j, f i j ≤ min (r i) (r j) * transClosureIndicator G i j)) ∧
    (∃ (G : Digraph (Fin 4)) (r : Fin 4 → ℝ) (F : Finset (Fin 4)),
      G.IsAcyclic ∧ (0 : Fin 4) ∉ F ∧ (3 : Fin 4) ∉ F ∧
      (∀ a ∈ F, ∀ b ∈ F, ¬ Relation.TransGen G.Adj a b) ∧ r 0 < ∑ a ∈ F, r a ∧
      ¬ ∃ f : Fin 4 → Fin 4 → ℝ,
        IsSingleResourceFlow (transClosureIndicator G) (0 : Fin 4) 3 r f) ∧
    (∃ (G : Digraph (Fin 4)) (r : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ),
      G.IsAcyclic ∧
      IsSingleResourceFlow (transClosureIndicator G) (0 : Fin 4) 3 r f ∧
      ¬ ∃ g : Fin 4 → Fin 4 → ℝ,
        IsSingleResourceFlow (fun i j ↦ @ite ℝ (G.Adj i j) (Classical.dec _) 1 0)
          (0 : Fin 4) 3 r g) := by
  let Gpar : Digraph (Fin 4) :=
    ⟨fun i j ↦ (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 3)⟩
  have hGpar_lt : ∀ {u v : Fin 4}, Gpar.Adj u v → u < v := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [Gpar]
  have hGpar_acyc : Gpar.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ hGpar_lt h⟩
  have hGpar_src : ∀ i : Fin 4, i ≠ 0 → Relation.TransGen Gpar.Adj 0 i := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact Relation.TransGen.single (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Relation.TransGen.single (Or.inl ⟨rfl, Or.inr rfl⟩)
    · have h01 : Gpar.Adj 0 1 := Or.inl ⟨rfl, Or.inl rfl⟩
      have h13 : Gpar.Adj 1 3 := Or.inr ⟨Or.inl rfl, rfl⟩
      exact (Relation.TransGen.single h01).tail h13
  have hGpar_snk : ∀ i : Fin 4, i ≠ 3 → Relation.TransGen Gpar.Adj i 3 := by
    intro i hi
    fin_cases i
    · have h01 : Gpar.Adj 0 1 := Or.inl ⟨rfl, Or.inl rfl⟩
      have h13 : Gpar.Adj 1 3 := Or.inr ⟨Or.inl rfl, rfl⟩
      exact (Relation.TransGen.single h01).tail h13
    · exact Relation.TransGen.single (Or.inr ⟨Or.inl rfl, rfl⟩)
    · exact Relation.TransGen.single (Or.inr ⟨Or.inr rfl, rfl⟩)
    · exact (hi rfl).elim
  let r₁ : Fin 4 → ℝ := ![2, 1, 1, 2]
  let f₁ : Fin 4 → Fin 4 → ℝ := fun i j ↦
    if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 3) then 1 else 0
  have herase3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  have herase0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have hf₁ : IsSingleResourceFlow (transClosureIndicator Gpar) (0 : Fin 4) 3 r₁ f₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [f₁]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f₁, Fin.isValue]
      any_goals exact rfl
      all_goals
        rcases hij with h | h | h
        · simp at h
        · simp at h
        · exfalso
          apply h
          apply transClosureIndicator_of_transGen
          first
          | exact Relation.TransGen.single (Or.inl ⟨rfl, Or.inl rfl⟩)
          | exact Relation.TransGen.single (Or.inl ⟨rfl, Or.inr rfl⟩)
          | exact Relation.TransGen.single (Or.inr ⟨Or.inl rfl, rfl⟩)
          | exact Relation.TransGen.single (Or.inr ⟨Or.inr rfl, rfl⟩)
    · intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · rw [herase3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        norm_num [f₁, r₁]
      · rw [herase3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        norm_num [f₁, r₁]
      · rw [herase3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        norm_num [f₁, r₁]
    · intro i hi
      fin_cases i
      · rw [herase0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        norm_num [f₁, r₁]
      · rw [herase0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        norm_num [f₁, r₁]
      · rw [herase0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        norm_num [f₁, r₁]
      · exact (hi rfl).elim
  have h1 : ∃ (G : Digraph (Fin 4)) (r : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ),
      G.IsAcyclic ∧
      IsSingleResourceFlow (transClosureIndicator G) (0 : Fin 4) 3 r f ∧
      (∀ i j, f i j ≤ min (r i) (r j) * transClosureIndicator G i j) :=
    ⟨Gpar, r₁, f₁, hGpar_acyc, hf₁,
      hf₁.le_min_mul (by decide) (transClosureIndicator_nonneg Gpar)⟩
  let r₂ : Fin 4 → ℝ := ![2, 2, 1, 2]
  let F₂ : Finset (Fin 4) := {1, 2}
  have hF₂_anti : ∀ a ∈ F₂, ∀ b ∈ F₂, ¬ Relation.TransGen Gpar.Adj a b := by
    have hle_rtr : ∀ {u v : Fin 4}, Relation.ReflTransGen Gpar.Adj u v → u ≤ v := by
      intro u v h
      induction h with
      | refl => exact le_rfl
      | tail _ hadj ih => exact ih.trans (hGpar_lt hadj).le
    intro a ha b hb hab
    have ha12 : a = 1 ∨ a = 2 := by simpa [F₂] using ha
    have hb12 : b = 1 ∨ b = 2 := by simpa [F₂] using hb
    rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
    · exact hGpar_acyc 1 hab
    · obtain ⟨w, hw, hw2⟩ := Relation.TransGen.head'_iff.mp hab
      have h3 : w = 3 := by
        fin_cases w <;> simp_all [Gpar]
      subst h3
      exact absurd (hle_rtr hw2) (by decide)
    · obtain ⟨w, hw, hw1⟩ := Relation.TransGen.head'_iff.mp hab
      have h3 : w = 3 := by
        fin_cases w <;> simp_all [Gpar]
      subst h3
      exact absurd (hle_rtr hw1) (by decide)
    · exact hGpar_acyc 2 hab
  have h2 : ∃ (G : Digraph (Fin 4)) (r : Fin 4 → ℝ) (F : Finset (Fin 4)),
      G.IsAcyclic ∧ (0 : Fin 4) ∉ F ∧ (3 : Fin 4) ∉ F ∧
      (∀ a ∈ F, ∀ b ∈ F, ¬ Relation.TransGen G.Adj a b) ∧ r 0 < ∑ a ∈ F, r a ∧
      ¬ ∃ f : Fin 4 → Fin 4 → ℝ,
        IsSingleResourceFlow (transClosureIndicator G) (0 : Fin 4) 3 r f := by
    refine ⟨Gpar, r₂, F₂, hGpar_acyc, by decide, by decide, hF₂_anti, ?_, ?_⟩
    · norm_num [F₂, r₂]
    · rintro ⟨f, hf⟩
      have hle := no_forbidden_antichain_of_isSingleResourceFlow hGpar_acyc (by decide)
        hGpar_src hGpar_snk hf
        (fun _ _ hy _ _ _ ↦ transClosureIndicator_eq_one_iff.mp hy)
        (fun i _ _ ↦ transClosureIndicator_self_eq_zero hGpar_acyc i)
        (by decide : (0 : Fin 4) ∉ F₂) (by decide : (3 : Fin 4) ∉ F₂) hF₂_anti
      norm_num [F₂, r₂] at hle
  let Gpath : Digraph (Fin 4) := ⟨fun i j ↦ i.1 + 1 = j.1⟩
  have hGpath_acyc : Gpath.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by omega)⟩
  have hf_path : IsSingleResourceFlow (transClosureIndicator Gpath) (0 : Fin 4) 3 r₁ f₁ := by
    refine ⟨hf₁.nonneg, ?_, hf₁.inflow_eq, hf₁.outflow_eq⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f₁, Fin.isValue]
    any_goals exact rfl
    all_goals
      rcases hij with h | h | h
      · simp at h
      · simp at h
      · exfalso
        apply h
        apply transClosureIndicator_of_transGen
        first
        | exact Relation.TransGen.single (by decide)
        | exact (Relation.TransGen.single (by decide : Gpath.Adj 0 1)).tail
            (by decide : Gpath.Adj 1 2)
        | exact (Relation.TransGen.single (by decide : Gpath.Adj 1 2)).tail
            (by decide : Gpath.Adj 2 3)
  have hno_direct : ¬ ∃ g : Fin 4 → Fin 4 → ℝ,
      IsSingleResourceFlow (fun i j ↦ @ite ℝ (Gpath.Adj i j) (Classical.dec _) 1 0)
        (0 : Fin 4) 3 r₁ g := by
    rintro ⟨g, hg⟩
    have hzero_arc : ∀ i j, ¬ Gpath.Adj i j → g i j = 0 := by
      intro i j hij
      refine hg.eq_zero_of_ne_one ?_
      rw [@ite_eq_right_of_eq_false ℝ (Gpath.Adj i j) (Classical.dec _) 1 0 (eq_false hij)]
      exact zero_ne_one
    have hout0 : ∑ j ∈ Finset.univ.erase (0 : Fin 4), g 0 j = r₁ 0 := hg.outflow_eq 0 (by decide)
    have h02 : g 0 2 = 0 := hzero_arc 0 2 (by decide)
    have h03 : g 0 3 = 0 := hzero_arc 0 3 (by decide)
    have hin1 : ∑ i ∈ Finset.univ.erase (3 : Fin 4), g i 1 = r₁ 1 := hg.inflow_eq 1 (by decide)
    have h11 : g 1 1 = 0 := hzero_arc 1 1 (by decide)
    have h21 : g 2 1 = 0 := hzero_arc 2 1 (by decide)
    have hg01_out : g 0 1 = 2 := by
      have : ∑ j ∈ Finset.univ.erase (0 : Fin 4), g 0 j = g 0 1 + g 0 2 + g 0 3 := by
        rw [herase0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        ring
      rw [this, h02, h03] at hout0
      norm_num [r₁] at hout0
      linarith
    have hg01_in : g 0 1 = 1 := by
      have : ∑ i ∈ Finset.univ.erase (3 : Fin 4), g i 1 = g 0 1 + g 1 1 + g 2 1 := by
        rw [herase3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        ring
      rw [this, h11, h21] at hin1
      norm_num [r₁] at hin1
      linarith
    linarith
  exact ⟨h1, h2, Gpath, r₁, f₁, hGpath_acyc, hf_path, hno_direct⟩

end Witnesses

end Papers.arxiv_2203_06983
