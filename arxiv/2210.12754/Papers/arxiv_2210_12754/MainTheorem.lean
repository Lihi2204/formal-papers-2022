module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Michael Krivelevich, Wojciech
   Samotij, "Largest subgraph from a hereditary property in a random graph", arXiv:2210.12754,
   https://arxiv.org/abs/2210.12754, DOI: https://doi.org/10.1016/j.disc.2023.113480. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12754.Defs
public import Papers.arxiv_2210_12754.EdgeInducedCopies
public import Papers.arxiv_2210_12754.Examples

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SupersaturatedTuran
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2210_12754.SparseInducedTuran
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Proof of Theorem 1.1: Double-Counting Induced Copies and Corollaries

This module completes the formalization of **Theorem 1.1** and the Section 3
consequences of Alon, Krivelevich, and Samotij, *"Largest subgraph from a hereditary property in a
random graph"* (`arXiv:2210.12754`, `exher8.tex` lines 104–115,
134–139, and 271–368):

1. **Double-counting incidence set $S$ and equations `(2)`–`(4)`**: `edgeInducedPairs` ($S$),
   lower bound `\eqref{e22}` (`card_edgeInducedPairs_ge`), hereditary induced-subgraph upper bound
   `\eqref{e23}` (`card_edgeInducedPairs_le`), total copy-edge upper bound `\eqref{e24}`
   (`inducedCopyCount_mul_edgeSet_ncard_le`), and combined deterministic subgraph edge bounds
   (`ncard_edgeSet_le_of_inducedCopyCountThrough_bounds`,
   `ncard_edgeSet_lt_of_inducedCopyCountThrough_bounds`).
2. **High-probability upper bound and Theorem 1.1**: combining Corollary 2.3
   (`exists_graph_extremalEdges_lt`), Lemma 2.4
   (`tendsto_binomialRandom_inducedCopyCountThrough`), edge-count concentration in $G(n, p)$, and
   the lower bound `\eqref{e21}` (`tendsto_binomialRandom_extremalEdges_ge`) to prove
   `tendsto_binomialRandom_extremalEdges_le` and **Theorem 1.1**
   (`tendsto_binomialRandom_extremalEdges`).
3. **Bipartite $o(n^2)$ corollary and non-monotone specializations**: when $\mathcal{P}$ misses a
   bipartite graph ($k(\mathcal{P}) = 2$), $\mathrm{ex}(G(n, p), \mathcal{P}) = o(n^2)$ whp
   (`tendsto_binomialRandom_extremalEdges_of_misses_bipartite`), together with explicit
   instantiations for odd holes $\mathcal{F}_{C_{2m+1}}$ ($C_5$ and $C_{57}$) and even cycles
   $\mathcal{F}_{C_{2m}}$ (including the $G(n, 1/2)$ edge-deletion asymptotic
   $(1/4 + o(1)) n^2$).

## Main declarations

- `Papers.arxiv_2210_12754.edgeInducedPairs`,
  `Papers.arxiv_2210_12754.card_edgeInducedPairs_ge`,
  `Papers.arxiv_2210_12754.card_edgeInducedPairs_le`,
  `Papers.arxiv_2210_12754.inducedCopyCount_mul_edgeSet_ncard_le`,
  `Papers.arxiv_2210_12754.ncard_edgeSet_le_of_inducedCopyCountThrough_bounds`.
- `Papers.arxiv_2210_12754.tendsto_binomialRandom_extremalEdges_le`,
  `Papers.arxiv_2210_12754.tendsto_binomialRandom_extremalEdges`.
- `Papers.arxiv_2210_12754.tendsto_binomialRandom_extremalEdges_of_misses_bipartite`, plus
`Papers.arxiv_2210_12754.tendsto_binomialRandom_extremalEdges_inducedFreeFamily_cycleGraph_five`
  and
`Papers.arxiv_2210_12754.tendsto_binomialRandom_extremalEdges_inducedFreeFamily_even_cycleGraph`
  (with `G(n, 1 / 2)` edge deletion
`Papers.arxiv_2210_12754.tendsto_binomialRandom_edgeDeletion_inducedFreeFamily_even_cycleGraph`
  ).

## Source correspondence

Corresponds to `exher8.tex` (`arXiv:2210.12754`):
- `exher8.tex` lines 283–320: `edgeInducedPairs`,
  `card_edgeInducedPairs_ge`, `card_edgeInducedPairs_le`,
  `inducedCopyCount_mul_edgeSet_ncard_le`, `ncard_edgeSet_le_of_inducedCopyCountThrough_bounds`,
  `ncard_edgeSet_lt_of_inducedCopyCountThrough_bounds`.
- `exher8.tex` lines 104–115 and 322–329:
  `tendsto_binomialRandom_extremalEdges_le`, `tendsto_binomialRandom_extremalEdges`.
- `exher8.tex` lines 135–138 and 348–364: `minMissingChromatic_eq_two_of_misses_bipartite`,
  `tendsto_binomialRandom_extremalEdges_of_misses_bipartite`,
  `tendsto_binomialRandom_extremalEdges_inducedFreeFamily_odd_cycleGraph`,
  `tendsto_binomialRandom_extremalEdges_inducedFreeFamily_cycleGraph_five`,
  `tendsto_binomialRandom_extremalEdges_inducedFreeFamily_cycleGraph_57`,
  `tendsto_binomialRandom_extremalEdges_inducedFreeFamily_even_cycleGraph`,
  `tendsto_binomialRandom_edgeDeletion_inducedFreeFamily_even_cycleGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12754

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

/-! ### 1. Double-Counting Incidence Set $S$ and Deterministic Bounds `(2)`–`(4)` -/

/-- The double-counting incidence set $S = \{(e, H_i) \mid e \in E(G'),\, H_i \in \mathcal{H},\,
e \in E(H_i)\}$ of ordered pairs consisting of an edge of `G'` and an induced copy of `H` in `G`
containing that edge (`exher8.tex:283-284`). -/
noncomputable def edgeInducedPairs {V W : Type*} [Fintype V] (G G' : SimpleGraph V)
    (H : SimpleGraph W) : Finset (Sym2 V × G.Subgraph) := by
  classical
  exact (G'.edgeFinset ×ˢ inducedSubgraphCopies G H).filter fun x ↦ x.1 ∈ x.2.edgeSet

/-- Definitional unfolding of `edgeInducedPairs`. -/
theorem edgeInducedPairs_def {V W : Type*} [Fintype V] (G G' : SimpleGraph V)
    (H : SimpleGraph W) :
    edgeInducedPairs G G' H =
      (by classical exact
        (G'.edgeFinset ×ˢ inducedSubgraphCopies G H).filter fun x ↦ x.1 ∈ x.2.edgeSet) := by
  rfl

/-- Membership in `edgeInducedPairs G G' H` holds iff the first coordinate is an edge of `G'`, the
second coordinate is an induced subgraph of `G` isomorphic to `H`, and the edge belongs to that
subgraph. -/
@[simp, grind =]
theorem mem_edgeInducedPairs {V W : Type*} [Fintype V] {G G' : SimpleGraph V}
    {H : SimpleGraph W} {x : Sym2 V × G.Subgraph} :
    x ∈ edgeInducedPairs G G' H ↔
      (x.1 ∈ G'.edgeSet ∧ x.2.IsInduced ∧ Nonempty (H ≃g x.2.coe)) ∧ x.1 ∈ x.2.edgeSet := by
  classical
  simp [edgeInducedPairs, mem_edgeFinset]

private lemma card_edgeInducedPairs_eq_sum_edges {V W : Type*} [Fintype V]
    (G G' : SimpleGraph V) [Fintype G'.edgeSet] (H : SimpleGraph W) :
    #(edgeInducedPairs G G' H) = ∑ e ∈ G'.edgeFinset, inducedCopyCountThrough G H e := by
  rw [edgeInducedPairs_def, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr (congrArg (@SimpleGraph.edgeFinset V G') (Subsingleton.elim _ _))
    fun e _ ↦ ?_
  rw [inducedCopyCountThrough_def]
  classical
  rw [Finset.card_filter]

/-- **Equation `(2)` (`\eqref{e22}`, `exher8.tex:287-290`)**: if `G' ≤ G` and every edge of `G`
belongs to at least `(1 - ε) * μ` induced copies of `H` in `G`, then
`|E(G')| (1 - ε) μ ≤ |S|`. -/
theorem card_edgeInducedPairs_ge {V W : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hG' : G' ≤ G) (H : SimpleGraph W) {ε μ : ℝ}
    (hlow : ∀ e ∈ G.edgeSet, (1 - ε) * μ ≤ (inducedCopyCountThrough G H e : ℝ)) :
    (G'.edgeSet.ncard : ℝ) * (1 - ε) * μ ≤ (#(edgeInducedPairs G G' H) : ℝ) := by
  classical
  have hsum :
      (#(edgeInducedPairs G G' H) : ℝ) =
        ∑ e ∈ G'.edgeFinset, (inducedCopyCountThrough G H e : ℝ) := by
    exact_mod_cast card_edgeInducedPairs_eq_sum_edges G G' H
  have hcard : (#G'.edgeFinset : ℝ) = (G'.edgeSet.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  calc
    (G'.edgeSet.ncard : ℝ) * (1 - ε) * μ
        = (#G'.edgeFinset : ℝ) * ((1 - ε) * μ) := by rw [hcard]; ring
    _ = ∑ _ ∈ G'.edgeFinset, (1 - ε) * μ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ G'.edgeFinset, (inducedCopyCountThrough G H e : ℝ) :=
          Finset.sum_le_sum fun e he ↦ hlow e (edgeSet_mono hG' (mem_edgeFinset.mp he))
    _ = (#(edgeInducedPairs G G' H) : ℝ) := hsum.symm

/-- **Equation `(3)` (`\eqref{e23}`, `exher8.tex:292-303`)**: for a non-trivial hereditary graph
family `P`, if `extremalEdges H P ≤ α * |E(H)|`, `G' ≤ G`, and `G'` belongs to `P`, then for every
induced copy `H_i` of `H` in `G`, `(V(H_i), E(G') ∩ E(H_i))` is an induced subgraph of `G'` (hence
in `P`) and a subgraph of `H_i.coe ≃g H`, yielding `|S| ≤ |\mathcal{H}| α |E(H)|`. -/
theorem card_edgeInducedPairs_le {V W : Type*} [Fintype V]
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    {G G' : SimpleGraph V} {H : SimpleGraph W} {α : ℝ}
    (hH_ex : (extremalEdges H P : ℝ) ≤ α * (H.edgeSet.ncard : ℝ))
    (hG' : G' ≤ G) (hG'P : MemGraphFamily G' P) :
    (#(edgeInducedPairs G G' H) : ℝ) ≤
      (inducedCopyCount G H : ℝ) * α * (H.edgeSet.ncard : ℝ) := by
  classical
  have hdouble :
      (#(edgeInducedPairs G G' H) : ℝ) =
        ∑ H_i ∈ inducedSubgraphCopies G H, ((G'.edgeSet ∩ H_i.edgeSet).ncard : ℝ) := by
    exact_mod_cast (card_edgeInducedPairs_eq_sum_edges G G' H).trans
      (sum_subgraph_inducedCopyCountThrough_eq G G' hG' H)
  have hterm : ∀ H_i ∈ inducedSubgraphCopies G H,
      ((G'.edgeSet ∩ H_i.edgeSet).ncard : ℝ) ≤ α * (H.edgeSet.ncard : ℝ) := by
    intro H_i hHi
    obtain ⟨hHi_ind, ⟨φ⟩⟩ := mem_inducedSubgraphCopies.mp hHi
    have hind_mem : MemGraphFamily (G'.induce H_i.verts) P :=
      hP.isHereditaryGraphFamily.memGraphFamily_induce H_i.verts hG'P
    have hind_le : G'.induce H_i.verts ≤ H_i.coe :=
      induce_verts_le_coe_of_le_of_isInduced hG' hHi_ind
    have hncard_le : (G'.edgeSet ∩ H_i.edgeSet).ncard ≤ extremalEdges H P := by
      rw [← ncard_edgeSet_induce_verts_eq_inter hG' hHi_ind, Iso.extremalEdges_eq φ]
      exact le_extremalEdges_of_le hind_le hind_mem
    exact (Nat.cast_le.mpr hncard_le).trans hH_ex
  calc
    (#(edgeInducedPairs G G' H) : ℝ)
        = ∑ H_i ∈ inducedSubgraphCopies G H, ((G'.edgeSet ∩ H_i.edgeSet).ncard : ℝ) := hdouble
    _ ≤ ∑ _ ∈ inducedSubgraphCopies G H, α * (H.edgeSet.ncard : ℝ) := Finset.sum_le_sum hterm
    _ = (#(inducedSubgraphCopies G H) : ℝ) * (α * (H.edgeSet.ncard : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (inducedCopyCount G H : ℝ) * α * (H.edgeSet.ncard : ℝ) := by
          rw [← inducedCopyCount_def]; ring

/-- **Equation `(4)` (`\eqref{e24}`, `exher8.tex:304-309`)**: if every edge of `G` belongs to at
most `(1 + ε) * μ` induced copies of `H` in `G`, then
`|\mathcal{H}| |E(H)| ≤ |E(G)| (1 + ε) μ`. -/
theorem inducedCopyCount_mul_edgeSet_ncard_le {V W : Type*} [Fintype V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) {ε μ : ℝ}
    (hhigh : ∀ e ∈ G.edgeSet, (inducedCopyCountThrough G H e : ℝ) ≤ (1 + ε) * μ) :
    (inducedCopyCount G H : ℝ) * (H.edgeSet.ncard : ℝ) ≤
      (G.edgeSet.ncard : ℝ) * (1 + ε) * μ := by
  classical
  have hsum :
      (inducedCopyCount G H : ℝ) * (H.edgeSet.ncard : ℝ) =
        ∑ e ∈ G.edgeFinset, (inducedCopyCountThrough G H e : ℝ) := by
    exact_mod_cast (sum_inducedCopyCountThrough_eq_mul G H).symm
  have hcard : (#G.edgeFinset : ℝ) = (G.edgeSet.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  calc
    (inducedCopyCount G H : ℝ) * (H.edgeSet.ncard : ℝ)
        = ∑ e ∈ G.edgeFinset, (inducedCopyCountThrough G H e : ℝ) := hsum
    _ ≤ ∑ _ ∈ G.edgeFinset, (1 + ε) * μ :=
          Finset.sum_le_sum fun e he ↦ hhigh e (mem_edgeFinset.mp he)
    _ = (#G.edgeFinset : ℝ) * ((1 + ε) * μ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (G.edgeSet.ncard : ℝ) * (1 + ε) * μ := by rw [hcard]; ring

/-- **Combined deterministic double-counting bound** (`exher8.tex:311-319`): combining
`\eqref{e22}`, `\eqref{e23}`, and `\eqref{e24}`, if `0 < ε < 1`, `0 < μ`, `0 < |E(H)|`,
`extremalEdges H P ≤ (1 - 1 / (k(P) - 1) + ε) |E(H)|`, and every edge of `G` belongs to between
`(1 - ε) μ` and `(1 + ε) μ` induced copies of `H`, then every subgraph `G' ≤ G` in `P` satisfies
`|E(G')| ≤ (1 - 1 / (k(P) - 1) + ε) * ((1 + ε) / (1 - ε)) * |E(G)|`. -/
theorem ncard_edgeSet_le_of_inducedCopyCountThrough_bounds {V W : Type*} [Fintype V] [Finite W]
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    {G G' : SimpleGraph V} {H : SimpleGraph W} {ε μ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hμ : 0 < μ) (hH_pos : 0 < H.edgeSet.ncard)
    (hH_ex : (extremalEdges H P : ℝ) ≤
      (1 - 1 / ((minMissingChromatic P : ℝ) - 1) + ε) * (H.edgeSet.ncard : ℝ))
    (hG' : G' ≤ G) (hG'P : MemGraphFamily G' P)
    (hbounds : ∀ e ∈ G.edgeSet,
      (1 - ε) * μ ≤ (inducedCopyCountThrough G H e : ℝ) ∧
        (inducedCopyCountThrough G H e : ℝ) ≤ (1 + ε) * μ) :
    (G'.edgeSet.ncard : ℝ) ≤
      (1 - 1 / ((minMissingChromatic P : ℝ) - 1) + ε) * ((1 + ε) / (1 - ε)) *
        (G.edgeSet.ncard : ℝ) := by
  set α : ℝ := 1 - 1 / ((minMissingChromatic P : ℝ) - 1) + ε
  have hk2 : (2 : ℝ) ≤ (minMissingChromatic P : ℝ) := by
    exact_mod_cast two_le_minMissingChromatic hP
  have hdiv_le_one : 1 / ((minMissingChromatic P : ℝ) - 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hH_pos' : (0 : ℝ) < (H.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr hH_pos
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hdenom_pos : 0 < (1 - ε) * μ := mul_pos h1ε_pos hμ
  have he22 := card_edgeInducedPairs_ge hG' H fun e he ↦ (hbounds e he).1
  have he23 := card_edgeInducedPairs_le hP hH_ex hG' hG'P
  have he24 := inducedCopyCount_mul_edgeSet_ncard_le G H fun e he ↦ (hbounds e he).2
  have hcopies_le :
      (inducedCopyCount G H : ℝ) ≤
        (G.edgeSet.ncard : ℝ) * (1 + ε) * μ / (H.edgeSet.ncard : ℝ) :=
    (le_div_iff₀ hH_pos').mpr he24
  have hprod_le :
      (G'.edgeSet.ncard : ℝ) * ((1 - ε) * μ) ≤
        (α * ((1 + ε) / (1 - ε)) * (G.edgeSet.ncard : ℝ)) * ((1 - ε) * μ) := by
    calc
      (G'.edgeSet.ncard : ℝ) * ((1 - ε) * μ)
          = (G'.edgeSet.ncard : ℝ) * (1 - ε) * μ := by ring
      _ ≤ (#(edgeInducedPairs G G' H) : ℝ) := he22
      _ ≤ (inducedCopyCount G H : ℝ) * α * (H.edgeSet.ncard : ℝ) := he23
      _ ≤ ((G.edgeSet.ncard : ℝ) * (1 + ε) * μ / (H.edgeSet.ncard : ℝ)) *
            α * (H.edgeSet.ncard : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcopies_le hα_pos.le) hH_pos'.le
      _ = α * (G.edgeSet.ncard : ℝ) * (1 + ε) * μ := by
            field_simp [hH_pos'.ne']
      _ = (α * ((1 + ε) / (1 - ε)) * (G.edgeSet.ncard : ℝ)) * ((1 - ε) * μ) := by
            field_simp [h1ε_pos.ne']
  exact le_of_mul_le_mul_right hprod_le hdenom_pos

private lemma factor_lt_add_four_mul {γ ε : ℝ} (hγ : γ ≤ 1) (hε0 : 0 < ε) (hε6 : ε ≤ 1 / 6) :
    (γ + ε) * ((1 + ε) / (1 - ε)) < γ + 4 * ε := by
  have h1ε : 0 < 1 - ε := by linarith
  rw [mul_div_assoc', div_lt_iff₀ h1ε]
  have hdiff : (γ + 4 * ε) * (1 - ε) - (γ + ε) * (1 + ε) = ε * (3 - 2 * γ - 5 * ε) := by ring
  have hinner : 0 < 3 - 2 * γ - 5 * ε := by linarith
  nlinarith

/-- Strict `4 ε` linearisation of the deterministic double-counting bound (`exher8.tex:319-320`):
for `0 < ε ≤ 1 / 6` and `G.edgeSet.Nonempty`, every subgraph `G' ≤ G` in `P` satisfies
`|E(G')| < (1 - 1 / (k(P) - 1) + 4 ε) |E(G)|`. -/
theorem ncard_edgeSet_lt_of_inducedCopyCountThrough_bounds {V W : Type*} [Fintype V] [Finite W]
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    {G G' : SimpleGraph V} (hG_ne : G.edgeSet.Nonempty) {H : SimpleGraph W} {ε μ : ℝ}
    (hε0 : 0 < ε) (hε6 : ε ≤ 1 / 6) (hμ : 0 < μ) (hH_pos : 0 < H.edgeSet.ncard)
    (hH_ex : (extremalEdges H P : ℝ) ≤
      (1 - 1 / ((minMissingChromatic P : ℝ) - 1) + ε) * (H.edgeSet.ncard : ℝ))
    (hG' : G' ≤ G) (hG'P : MemGraphFamily G' P)
    (hbounds : ∀ e ∈ G.edgeSet,
      (1 - ε) * μ ≤ (inducedCopyCountThrough G H e : ℝ) ∧
        (inducedCopyCountThrough G H e : ℝ) ≤ (1 + ε) * μ) :
    (G'.edgeSet.ncard : ℝ) <
      (1 - 1 / ((minMissingChromatic P : ℝ) - 1) + 4 * ε) * (G.edgeSet.ncard : ℝ) := by
  have hle :=
    ncard_edgeSet_le_of_inducedCopyCountThrough_bounds hP hε0 (by linarith) hμ hH_pos hH_ex hG'
      hG'P hbounds
  set γ : ℝ := 1 - 1 / ((minMissingChromatic P : ℝ) - 1)
  have hk2 : (2 : ℝ) ≤ (minMissingChromatic P : ℝ) := by
    exact_mod_cast two_le_minMissingChromatic hP
  have hdiv_pos : 0 < 1 / ((minMissingChromatic P : ℝ) - 1) := div_pos one_pos (by linarith)
  have hγ_le : γ ≤ 1 := by dsimp [γ]; linarith
  have hG_pos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite G.edgeSet)).mpr hG_ne)
  exact hle.trans_lt (mul_lt_mul_of_pos_right (factor_lt_add_four_mul hγ_le hε0 hε6) hG_pos)

/-! ### 2. High-Probability Upper Bound and Proof of Theorem 1.1 -/

private lemma tendsto_binomialRandom_iff_compl {p : ℕ → unitInterval}
    {A : (n : ℕ) → Set (SimpleGraph (Fin n))} :
    Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) Filter.atTop (nhds 1) ↔
      Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)ᶜ) Filter.atTop (nhds 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)ᶜ) =
        fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (A n) :=
      funext fun _ ↦ probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) =
        fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (A n)ᶜ := by
      ext n; rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; ring
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

private lemma tendsto_binomialRandom_inter {p : ℕ → unitInterval}
    {A B : (n : ℕ) → Set (SimpleGraph (Fin n))}
    (hA : Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) Filter.atTop (nhds 1))
    (hB : Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (B n)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n ∩ B n)) Filter.atTop (nhds 1) := by
  rw [tendsto_binomialRandom_iff_compl] at hA hB ⊢
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using hA.add hB)
  rw [Set.compl_inter]
  exact measureReal_union_le (A n)ᶜ (B n)ᶜ

private lemma tendsto_const_mul_sq_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ 2) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge (b / c)
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : b / c ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N 1).trans hn
  have hbn : b ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp hnN
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hcsq : c * (n : ℝ) ≤ c * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hnsq hc.le
  linarith

/-- **High-probability upper bound in $G(n, p)$** (`exher8.tex:322-327`): for every non-trivial
hereditary graph family `P`, fixed edge probability `p ∈ (0, 1)`, and `0 < ε`, with probability
tending to `1` as `n → ∞`,
`extremalEdges G P ≤ (1 - 1 / (minMissingChromatic P - 1) + ε) * p * n.choose 2`. -/
theorem tendsto_binomialRandom_extremalEdges_le
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          (extremalEdges G P : ℝ) ≤
            (1 - 1 / ((minMissingChromatic P : ℝ) - 1) + ε) * (p : ℝ) * (n.choose 2 : ℝ)})
      Filter.atTop (nhds 1) := by
  set γ : ℝ := 1 - 1 / ((minMissingChromatic P : ℝ) - 1)
  have hk2 : (2 : ℝ) ≤ (minMissingChromatic P : ℝ) := by
    exact_mod_cast two_le_minMissingChromatic hP
  have hdiv_pos : 0 < 1 / ((minMissingChromatic P : ℝ) - 1) := div_pos one_pos (by linarith)
  have hdiv_le : 1 / ((minMissingChromatic P : ℝ) - 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ_le : γ ≤ 1 := by dsimp [γ]; linarith
  set η : ℝ := min (ε / 6) (1 / 6)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_eps6 : η ≤ ε / 6 := min_le_left _ _
  have hη_le_six : η ≤ 1 / 6 := min_le_right _ _
  obtain ⟨m, H, hH_lt⟩ := exists_graph_extremalEdges_lt hP hη_pos
  have hH_ne : H.edgeSet.Nonempty := edgeSet_nonempty_of_extremalEdges_lt hH_lt
  have hH_pos : 0 < H.edgeSet.ncard := (Set.ncard_pos (Set.toFinite H.edgeSet)).mpr hH_ne
  have hE₁ := tendsto_binomialRandom_inducedCopyCountThrough H hη_pos hp0 hp1
  have hE₂ :=
    SimpleGraph.tendsto_binomialRandom_edgeSet_ncard_abs_sub_le
      (p := fun _ : ℕ ↦ p) (tendsto_const_mul_sq_atTop hp0) hη_pos
  have hinter := tendsto_binomialRandom_inter hE₁ hE₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [Filter.eventually_ge_atTop m] with n hnm
  refine measureReal_mono (fun G ⟨hG₁, hG₂⟩ ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hG₁ hG₂ ⊢
  have hn_card : Nat.card (Fin m) ≤ n := by simpa using hnm
  have hμ_pos : 0 < expectedInducedCopiesThrough H n p :=
    expectedInducedCopiesThrough_pos_of_edgeSet_nonempty hH_ne hn_card hp0 hp1
  obtain ⟨G', hG'le, hG'P, hG'card⟩ := exists_subgraph_extremalEdges G hP
  have hG'_ub :=
    ncard_edgeSet_le_of_inducedCopyCountThrough_bounds hP hη_pos (by linarith) hμ_pos hH_pos
      hH_lt.le hG'le hG'P hG₁
  have hfac_le : (γ + η) * ((1 + η) / (1 - η)) ≤ γ + 4 * η :=
    (factor_lt_add_four_mul hγ_le hη_pos hη_le_six).le
  have hedge_ub : (G.edgeSet.ncard : ℝ) ≤ (1 + η) * ((p : ℝ) * (n.choose 2 : ℝ)) := by
    have habs : (G.edgeSet.ncard : ℝ) - (p : ℝ) * (n.choose 2 : ℝ) ≤
        η * ((p : ℝ) * (n.choose 2 : ℝ)) :=
      (le_abs_self _).trans (by simpa [mul_assoc] using hG₂)
    linarith
  have hcoef_le : (γ + 4 * η) * (1 + η) ≤ γ + ε := by
    have hγη : γ * η ≤ η := by nlinarith
    have h4η2 : 4 * η ^ 2 ≤ η := by nlinarith
    nlinarith
  have hmn_nn : 0 ≤ (p : ℝ) * (n.choose 2 : ℝ) :=
    mul_nonneg hp0.le (Nat.cast_nonneg _)
  calc
    (extremalEdges G P : ℝ)
        = (G'.edgeSet.ncard : ℝ) := by exact_mod_cast hG'card.symm
    _ ≤ (γ + η) * ((1 + η) / (1 - η)) * (G.edgeSet.ncard : ℝ) := hG'_ub
    _ ≤ (γ + 4 * η) * (G.edgeSet.ncard : ℝ) :=
          mul_le_mul_of_nonneg_right hfac_le (Nat.cast_nonneg _)
    _ ≤ (γ + 4 * η) * ((1 + η) * ((p : ℝ) * (n.choose 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hedge_ub (by linarith)
    _ = ((γ + 4 * η) * (1 + η)) * ((p : ℝ) * (n.choose 2 : ℝ)) := by ring
    _ ≤ (γ + ε) * ((p : ℝ) * (n.choose 2 : ℝ)) := mul_le_mul_of_nonneg_right hcoef_le hmn_nn
    _ = (γ + ε) * (p : ℝ) * (n.choose 2 : ℝ) := by ring

/-- **Theorem 1.1** (`\label{t11}`, `exher8.tex:104-115`): let `P` be a non-trivial hereditary
property of graphs and let `k = minMissingChromatic P ≥ 2` be the minimum chromatic number of a
graph excluded from `P`. For every fixed `p ∈ (0, 1)` and `ε > 0`, the random graph `G(Fin n, p)`
satisfies
`|(extremalEdges G P : ℝ) - (1 - 1 / (k - 1)) * p * n.choose 2| ≤ ε * p * n.choose 2`
with probability tending to `1` as `n → ∞`. -/
theorem tendsto_binomialRandom_extremalEdges
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          |(extremalEdges G P : ℝ) -
              (1 - 1 / ((minMissingChromatic P : ℝ) - 1)) * (p : ℝ) * (n.choose 2 : ℝ)| ≤
            ε * (p : ℝ) * (n.choose 2 : ℝ)})
      Filter.atTop (nhds 1) := by
  have hlo :=
    tendsto_binomialRandom_extremalEdges_ge hP (p := fun _ : ℕ ↦ p)
      (tendsto_const_mul_sq_atTop hp0) hε
  have hhi := tendsto_binomialRandom_extremalEdges_le hP hp0 hp1 hε
  have hinter := tendsto_binomialRandom_inter hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinter tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  refine measureReal_mono (fun G ⟨hG_lo, hG_hi⟩ ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hG_lo hG_hi ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 3. Concluding Bipartite Corollary and Non-Monotone Specializations -/

/-- If a non-trivial hereditary graph family `P` excludes a finite bipartite graph `B`, then its
minimum missing chromatic number equals `2` (`exher8.tex:348-350`). -/
theorem minMissingChromatic_eq_two_of_misses_bipartite
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    {W : Type*} [Finite W] {B : SimpleGraph W} (hB_bip : B.IsBipartite)
    (hB_miss : ¬ MemGraphFamily B P) :
    minMissingChromatic P = 2 := by
  apply le_antisymm _ (two_le_minMissingChromatic hP)
  have hle := minMissingChromatic_le_of_not_memGraphFamily hP hB_miss
  cases nonempty_fintype W
  have hne : B.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card W, B.colorable_of_fintype⟩
  have hc : B.chromaticNumber ≤ (2 : ℕ) := hB_bip.chromaticNumber_le
  rw [← ENat.natCast_toNat hne] at hc
  have h2 : B.chromaticNumber.toNat ≤ 2 := by exact_mod_cast hc
  exact hle.trans h2

private lemma choose_two_le_sq_div_two (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hnat : 2 * n.choose 2 ≤ n * n := by
    rw [h2]
    exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hreal : ((2 * n.choose 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith [sq (n : ℝ)]

/-- **Concluding bipartite $o(n^2)$ corollary** (`exher8.tex:348-350`): if a non-trivial
hereditary property `P` misses a finite bipartite graph `B`, then for every fixed `p ∈ (0, 1)` and
`ε > 0`, `extremalEdges G P ≤ ε * n ^ 2` holds whp in `G(Fin n, p)`. -/
theorem tendsto_binomialRandom_extremalEdges_of_misses_bipartite
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    {W : Type*} [Finite W] {B : SimpleGraph W} (hB_bip : B.IsBipartite)
    (hB_miss : ¬ MemGraphFamily B P)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | (extremalEdges G P : ℝ) ≤ ε * (n : ℝ) ^ 2})
      Filter.atTop (nhds 1) := by
  have hk2 := minMissingChromatic_eq_two_of_misses_bipartite hP hB_bip hB_miss
  have hhi := tendsto_binomialRandom_extremalEdges_le hP hp0 hp1 hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hhi tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hG ⊢
  rw [hk2] at hG
  have hc2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    linarith [choose_two_le_sq_div_two n, sq_nonneg (n : ℝ)]
  have hp_le : (p : ℝ) ≤ 1 := hp1.le
  calc
    (extremalEdges G P : ℝ)
        ≤ (1 - 1 / ((2 : ℝ) - 1) + ε) * (p : ℝ) * (n.choose 2 : ℝ) := by exact_mod_cast hG
    _ = ε * ((p : ℝ) * (n.choose 2 : ℝ)) := by norm_num; ring
    _ ≤ ε * (1 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hp_le hc2 (Nat.cast_nonneg _) zero_le_one) hε.le
    _ = ε * (n : ℝ) ^ 2 := by ring

/-- Specialization of Theorem 1.1 to the non-monotone odd-hole-free family
`inducedFreeFamily (SimpleGraph.cycleGraph (2 * m + 1))` (`m ≥ 2`): since
`minMissingChromatic = 3`, with probability tending to `1` in `G(Fin n, p)`,
`extremalEdges` is `(1 / 2 + o(1)) * p * n.choose 2`. -/
theorem tendsto_binomialRandom_extremalEdges_inducedFreeFamily_odd_cycleGraph
    {m : ℕ} (hm : 2 ≤ m) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          |(extremalEdges G (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m + 1))) : ℝ) -
              (1 / 2) * (p : ℝ) * (n.choose 2 : ℝ)| ≤
            ε * (p : ℝ) * (n.choose 2 : ℝ)})
      Filter.atTop (nhds 1) := by
  have h :=
    tendsto_binomialRandom_extremalEdges
      (isNontrivialHereditary_inducedFreeFamily_odd_cycleGraph hm) hp0 hp1 hε
  rw [minMissingChromatic_inducedFreeFamily_odd_cycleGraph hm] at h
  convert h using 5
  norm_num

/-- Non-monotone odd-hole specialization at `C_5` (`\mathcal{F}_{C_5}`): for fixed `p ∈ (0, 1)`
and `ε > 0`, with probability tending to `1` in `G(Fin n, p)`, the largest induced-`C_5`-free
subgraph has `(1 / 2 ± ε) * p * n.choose 2` edges. -/
theorem tendsto_binomialRandom_extremalEdges_inducedFreeFamily_cycleGraph_five
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          |(extremalEdges G (inducedFreeFamily (SimpleGraph.cycleGraph 5)) : ℝ) -
              (1 / 2) * (p : ℝ) * (n.choose 2 : ℝ)| ≤
            ε * (p : ℝ) * (n.choose 2 : ℝ)})
      Filter.atTop (nhds 1) := by
  have h :=
    tendsto_binomialRandom_extremalEdges isNontrivialHereditary_inducedFreeFamily_cycleGraph_five
      hp0 hp1 hε
  rw [minMissingChromatic_inducedFreeFamily_cycleGraph_five] at h
  convert h using 5
  norm_num

/-- Non-monotone specialization to graphs with no induced hole of length `57`
(`exher8.tex:136-137`): with probability tending to `1` in `G(Fin n, p)`, the largest
induced-`C_{57}`-free subgraph has `(1 / 2 ± ε) * p * n.choose 2` edges. -/
theorem tendsto_binomialRandom_extremalEdges_inducedFreeFamily_cycleGraph_57
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          |(extremalEdges G (inducedFreeFamily (SimpleGraph.cycleGraph 57)) : ℝ) -
              (1 / 2) * (p : ℝ) * (n.choose 2 : ℝ)| ≤
            ε * (p : ℝ) * (n.choose 2 : ℝ)})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_extremalEdges_inducedFreeFamily_odd_cycleGraph (m := 28) (by decide)
    hp0 hp1 hε

/-- Even-cycle specialization (`exher8.tex:359-364`): for `2 ≤ m`, since `C_{2m}` is bipartite and
excluded from `inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))`, whp in `G(Fin n, p)`,
`extremalEdges G (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))) ≤ ε * n ^ 2`. -/
theorem tendsto_binomialRandom_extremalEdges_inducedFreeFamily_even_cycleGraph
    {m : ℕ} (hm : 2 ≤ m) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          (extremalEdges G (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))) : ℝ) ≤
            ε * (n : ℝ) ^ 2})
      Filter.atTop (nhds 1) := by
  have hbip : (SimpleGraph.cycleGraph (2 * m)).IsBipartite :=
    IsBipartite.cycleGraph_of_even ⟨m, by omega⟩
  have hmiss :
      ¬ MemGraphFamily (SimpleGraph.cycleGraph (2 * m))
          (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))) := by
    rw [memGraphFamily_inducedFreeFamily_iff, not_not]
  exact tendsto_binomialRandom_extremalEdges_of_misses_bipartite
    (isNontrivialHereditary_inducedFreeFamily_even_cycleGraph hm) hbip hmiss hp0 hp1 hε

/-- Edge-deletion consequence for `G(n, 1 / 2)` avoiding induced `C_{2m}` (`exher8.tex:361-364`):
for `2 ≤ m` and `ε > 0`, with probability tending to `1` in `G(Fin n, 1 / 2)`, the minimum number
`G.edgeSet.ncard - extremalEdges G (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m)))` of edges
that must be deleted from `G` to eliminate all induced copies of `C_{2m}` lies within `ε * n ^ 2`
of `(1 / 4) * n ^ 2`. -/
theorem tendsto_binomialRandom_edgeDeletion_inducedFreeFamily_even_cycleGraph
    {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (G(Fin n, ⟨1 / 2, by norm_num, by norm_num⟩)).real
          {G : SimpleGraph (Fin n) |
            |((G.edgeSet.ncard -
                extremalEdges G (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))) : ℕ) : ℝ) -
                (1 / 4) * (n : ℝ) ^ 2| ≤
              ε * (n : ℝ) ^ 2})
      Filter.atTop (nhds 1) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp0 : 0 < (pHalf : ℝ) := by norm_num [pHalf]
  have hp1 : (pHalf : ℝ) < 1 := by norm_num [pHalf]
  have hε3 : 0 < ε / 3 := by positivity
  have hex :=
    tendsto_binomialRandom_extremalEdges_inducedFreeFamily_even_cycleGraph hm hp0 hp1 hε3
  have hedge :=
    SimpleGraph.tendsto_binomialRandom_edgeSet_ncard_abs_sub_le
      (p := fun _ : ℕ ↦ pHalf) (tendsto_const_mul_sq_atTop hp0) hε3
  have hinter := tendsto_binomialRandom_inter hex hedge
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  have hlin_ev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ≤ (4 * ε / 3) * (n : ℝ) ^ 2 := by
    obtain ⟨N, hN⟩ := exists_nat_ge (3 / (4 * ε))
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hnN : (3 / (4 * ε) : ℝ) ≤ (n : ℝ) :=
      hN.trans (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
    have h1 : 1 ≤ (4 * ε / 3) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hnN (by positivity : (0 : ℝ) ≤ 4 * ε / 3)
      field_simp [hε.ne'] at this ⊢
      linarith
    nlinarith
  filter_upwards [Filter.eventually_ge_atTop 1, hlin_ev] with n hn1 hlin
  refine measureReal_mono (fun G ⟨hG_ex, hG_ed⟩ ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hG_ex hG_ed ⊢
  have hex_le_ed :
      extremalEdges G (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))) ≤ G.edgeSet.ncard :=
    extremalEdges_le_edgeSet_ncard G _
  rw [Nat.cast_sub hex_le_ed]
  have hc2_eq : (n.choose 2 : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hr : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one] at hr
    linarith [sq (n : ℝ)]
  have hpHalf_val : (pHalf : ℝ) = 1 / 2 := rfl
  rw [hpHalf_val, hc2_eq] at hG_ed
  have hc2_le : ((n : ℝ) ^ 2 - (n : ℝ)) / 2 ≤ (n : ℝ) ^ 2 / 2 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hed_hi :
      (G.edgeSet.ncard : ℝ) - (1 / 4) * (n : ℝ) ^ 2 ≤ (ε / 6) * (n : ℝ) ^ 2 := by
    have h1 := (le_abs_self _).trans hG_ed
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hed_lo :
      -((ε / 2) * (n : ℝ) ^ 2) ≤ (G.edgeSet.ncard : ℝ) - (1 / 4) * (n : ℝ) ^ 2 := by
    have h1 := (neg_le_abs _).trans hG_ed
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hex_nn :
      (0 : ℝ) ≤ (extremalEdges G (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))) : ℝ) :=
    Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

end Papers.arxiv_2210_12754
