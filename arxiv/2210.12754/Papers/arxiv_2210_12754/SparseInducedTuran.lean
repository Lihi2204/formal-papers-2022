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

public import PaperLib.Combinatorics.SimpleGraph.TwoDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2210_12754.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Ramsey
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SupersaturatedTuran
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Sparse Induced Random Turán Upper Bound and Extremal Witness Graph

This module formalizes the sparse induced random Turán upper bound and the existence of a finite
witness graph beating the chromatic Turán density from Alon, Krivelevich, and Samotij,
*"Largest subgraph from a hereditary property in a random graph"*
(`arXiv:2210.12754`, `exher8.tex` lines 160–234):

1. **Supersaturated random Turán theorem**: `supersaturated_turan`, packaging the sparse
   supersaturated Erdős–Stone–Simonovits theorem in $G(n, p)$ above the $2$-density threshold
   $p(n) n^{1 / m_2(L)} \to \infty$ (Conlon–Gowers 2016; Schacht 2016;
   Conlon–Gowers–Samotij–Schacht 2014).
2. **Strict-supergraph copy bound and Markov tail estimate**: deterministic injection bound
   `copyCount_le_sum_strictSupergraph_labelledCopyCount` bounding unlabelled copies of $L$ in any
   induced-$L$-free subgraph $G' \le G$ by labelled copies in $G$ of strict supergraphs $L < L'$
   on the same vertex set, together with the expectation bound
   `integral_sum_strictSupergraph_labelledCopyCount_le` and $\sqrt{p}$-Markov tail bound
   `binomialRandom_real_sum_strictSupergraph_gt_le_sqrt`.
3. **Sparse induced random Turán proposition**:
   `tendsto_binomialRandom_extremalEdges_inducedFreeFamily_le`, proving that when
   $n^{-1 / m_2(L)} \ll p(n) \ll 1$, with probability tending to $1$ in $G(n, p(n))$,
   $\mathrm{ex}(G, \mathcal{F}_L) \le
   (1 - \frac{1}{\chi(L) - 1} + \varepsilon) p(n) \binom{n}{2}$.
4. **Finite witness graph below the chromatic threshold**: `exists_graph_extremalEdges_lt` and
   `edgeSet_nonempty_of_extremalEdges_lt`, instantiating $p(n) = n^{-1 / (2 m_2(L))}$ on a
   minimal-chromatic excluded graph $L \notin \mathcal{P}$ to obtain a finite nonempty graph $H$
   with $\mathrm{ex}(H, \mathcal{P}) < (1 - \frac{1}{k(\mathcal{P}) - 1} + \varepsilon) |E(H)|$.

## Main declarations

- `Papers.arxiv_2210_12754.supersaturated_turan`.
- `Papers.arxiv_2210_12754.copyCount_le_sum_strictSupergraph_labelledCopyCount`,
  `Papers.arxiv_2210_12754.integral_sum_strictSupergraph_labelledCopyCount_le`,
  `Papers.arxiv_2210_12754.binomialRandom_real_sum_strictSupergraph_gt_le_sqrt`.
- `Papers.arxiv_2210_12754.tendsto_binomialRandom_extremalEdges_inducedFreeFamily_le`.
- `Papers.arxiv_2210_12754.edgeSet_nonempty_of_extremalEdges_lt`,
  `Papers.arxiv_2210_12754.exists_graph_extremalEdges_lt`.

## Source correspondence

Corresponds to `exher8.tex` (`arXiv:2210.12754`):
- `exher8.tex` lines 189–198: `supersaturated_turan`.
- `exher8.tex` lines 211–220 (proof of `\label{prop:sparse-induced-Turan}`):
  `copyCount_le_sum_strictSupergraph_labelledCopyCount`,
  `integral_sum_strictSupergraph_labelledCopyCount_le`,
  `binomialRandom_real_sum_strictSupergraph_gt_le_sqrt`.
- `exher8.tex` lines 176–183:
  `tendsto_binomialRandom_extremalEdges_inducedFreeFamily_le`.
- `exher8.tex` lines 227–233: `edgeSet_nonempty_of_extremalEdges_lt`,
  `exists_graph_extremalEdges_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12754

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

/-! ### 1. Supersaturated Random Turán Theorem -/

/-- **Supersaturated random Turán theorem** (Conlon–Gowers 2016; Schacht 2016;
Conlon–Gowers–Samotij–Schacht 2014): for every finite graph `L` with at least one edge and every
`0 < ε`, there exists `0 < δ` such that along any edge-probability sequence `p : ℕ → unitInterval`
satisfying `(p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity) → +∞`, with probability tending to `1` in
`G(Fin n, p n)`, every subgraph `G' ≤ G` with at least
`(1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) * (p n : ℝ) * (n.choose 2 : ℝ)` edges contains
at least `δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard` unlabelled copies of `L`. -/
theorem supersaturated_turan {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL : L.edgeSet.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℕ → unitInterval,
        Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity))
          Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun n : ℕ ↦ (G(Fin n, p n)).real
            {G : SimpleGraph (Fin n) |
              ∀ G' : SimpleGraph (Fin n), G' ≤ G →
                (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
                    (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
                δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard ≤
                  (G'.copyCount L : ℝ)})
          Filter.atTop (nhds 1) :=
  SimpleGraph.supersaturated_random_turan hL hε

/-! ### 2. Strict-Supergraph Copy Bound and Markov Estimate -/

section StrictSupergraph

attribute [local instance] Classical.propDecidable

private lemma labelledCopyCount_eq_sum_le_comap {V W : Type*} [Fintype V] [Fintype W]
    (K : SimpleGraph V) (H : SimpleGraph W) :
    K.labelledCopyCount H = ∑ ι : W ↪ V, if H ≤ K.comap ι then 1 else 0 := by
  rw [← card_injective_hom_eq_labelledCopyCount, card_injective_hom_eq_sum_map_le]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  by_cases hι : H ≤ K.comap ι <;> simp [map_le_iff_le_comap, hι]

private lemma integral_finset_sum_of_finite {ι Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → Ω → ℝ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

/-- If `G' ≤ G` does not contain `L` as an induced subgraph (`¬ (L ⊴ G')`), then every copy of
`L` in `G'` induces in `G` a strict supergraph `L < M` on `W`, so `G'.copyCount L` is bounded
above by the sum of `G.labelledCopyCount L'` over all strict supergraphs `L < L'` on `W`. -/
theorem copyCount_le_sum_strictSupergraph_labelledCopyCount {V W : Type*} [Fintype V] [Fintype W]
    {G G' : SimpleGraph V} (hG' : G' ≤ G) {L : SimpleGraph W} (hfree : ¬ (L ⊴ G')) :
    G'.copyCount L ≤
      ∑ L' ∈ Finset.univ.filter (fun M : SimpleGraph W ↦ L < M), G.labelledCopyCount L' := by
  let S : Finset (SimpleGraph W) := Finset.univ.filter (fun M : SimpleGraph W ↦ L < M)
  refine copyCount_le_labelledCopyCount.trans ?_
  rw [labelledCopyCount_eq_sum_le_comap G' L]
  have hcomm :
      (∑ L' ∈ S, G.labelledCopyCount L') =
        ∑ ι : W ↪ V, ∑ L' ∈ S, if L' ≤ G.comap ι then 1 else 0 := by
    simp_rw [labelledCopyCount_eq_sum_le_comap G]
    exact Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_le_sum fun ι _ ↦ ?_
  split_ifs with hι
  · have hcomap_mono : G'.comap ι ≤ G.comap ι := fun _ _ huv ↦ hG' huv
    have hlt_G' : L < G'.comap ι :=
      lt_of_le_of_ne hι fun heq ↦ hfree (isIndContained_iff_exists_comap_eq.mpr ⟨ι, heq.symm⟩)
    have hmem : G.comap ι ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_G'.trans_le hcomap_mono⟩
    exact (by simp : 1 = if G.comap ι ≤ G.comap ι then 1 else 0).trans_le
      (Finset.single_le_sum (f := fun L' : SimpleGraph W ↦ if L' ≤ G.comap ι then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hmem)
  · exact Nat.zero_le _

/-- Under `G(Fin n, p)`, the expected total number of labelled copies of all strict supergraphs
`L < L'` on `W` is at most
`2 ^ (Fintype.card W).choose 2 * n ^ Fintype.card W * p ^ (L.edgeSet.ncard + 1)`. -/
theorem integral_sum_strictSupergraph_labelledCopyCount_le {W : Type*} [Fintype W]
    (L : SimpleGraph W) (n : ℕ) (p : unitInterval) :
    (∫ G, (∑ L' ∈ Finset.univ.filter (fun M : SimpleGraph W ↦ L < M),
        (G.labelledCopyCount L' : ℝ)) ∂G(Fin n, p)) ≤
      (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
        (p : ℝ) ^ (L.edgeSet.ncard + 1) := by
  let S : Finset (SimpleGraph W) := Finset.univ.filter (fun M : SimpleGraph W ↦ L < M)
  rw [integral_finset_sum_of_finite (G(Fin n, p)) S]
  have hterm : ∀ L' ∈ S,
      (∫ G, (G.labelledCopyCount L' : ℝ) ∂G(Fin n, p)) ≤
        (n : ℝ) ^ Fintype.card W * (p : ℝ) ^ (L.edgeSet.ncard + 1) := by
    intro L' hL'
    have hlt : L < L' := (Finset.mem_filter.mp hL').2
    have hssub : L.edgeSet ⊂ L'.edgeSet :=
      ssubset_of_subset_of_ne (edgeSet_mono hlt.le) (mt edgeSet_inj.mp hlt.ne)
    have hedge_lt : L.edgeSet.ncard < L'.edgeSet.ncard :=
      Set.ncard_lt_ncard hssub (Set.toFinite L'.edgeSet)
    have hpow_le : (p : ℝ) ^ L'.edgeSet.ncard ≤ (p : ℝ) ^ (L.edgeSet.ncard + 1) :=
      pow_le_pow_of_le_one p.2.1 p.2.2 hedge_lt
    have hdesc_le :
        ((Fintype.card (Fin n)).descFactorial (Fintype.card W) : ℝ) ≤
          (n : ℝ) ^ Fintype.card W := by
      rw [Fintype.card_fin]
      exact_mod_cast Nat.descFactorial_le_pow n (Fintype.card W)
    rw [integral_labelledCopyCount_binomialRandom]
    exact mul_le_mul hdesc_le hpow_le (pow_nonneg p.2.1 _) (by positivity)
  have hcard_S : (#S : ℝ) ≤ (2 : ℝ) ^ (Fintype.card W).choose 2 := by
    have hle : #S ≤ Nat.card (SimpleGraph W) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ S)
    rw [natCard_simpleGraph W] at hle
    exact_mod_cast hle
  calc
    (∑ L' ∈ S, ∫ G, (G.labelledCopyCount L' : ℝ) ∂G(Fin n, p))
        ≤ ∑ _ ∈ S, ((n : ℝ) ^ Fintype.card W * (p : ℝ) ^ (L.edgeSet.ncard + 1)) :=
          Finset.sum_le_sum hterm
    _ = (#S : ℝ) * ((n : ℝ) ^ Fintype.card W * (p : ℝ) ^ (L.edgeSet.ncard + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (Fintype.card W).choose 2 *
          ((n : ℝ) ^ Fintype.card W * (p : ℝ) ^ (L.edgeSet.ncard + 1)) :=
          mul_le_mul_of_nonneg_right hcard_S (mul_nonneg (by positivity) (pow_nonneg p.2.1 _))
    _ = (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
          (p : ℝ) ^ (L.edgeSet.ncard + 1) := by ring

/-- Markov's inequality bound for strict-supergraph copies: when `0 < (p : ℝ)`, the probability
under `G(Fin n, p)` that the total number of labelled copies of strict supergraphs `L < L'`
exceeds `2 ^ (Fintype.card W).choose 2 * n ^ Fintype.card W * p ^ L.edgeSet.ncard * √p` is at most
`√p`. -/
theorem binomialRandom_real_sum_strictSupergraph_gt_le_sqrt {W : Type*} [Fintype W]
    (L : SimpleGraph W) (n : ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
              (p : ℝ) ^ L.edgeSet.ncard * Real.sqrt (p : ℝ) <
            ∑ L' ∈ Finset.univ.filter (fun M : SimpleGraph W ↦ L < M),
              (G.labelledCopyCount L' : ℝ)} ≤
      Real.sqrt (p : ℝ) := by
  let S : Finset (SimpleGraph W) := Finset.univ.filter (fun M : SimpleGraph W ↦ L < M)
  let Y : SimpleGraph (Fin n) → ℝ := fun G ↦ ∑ L' ∈ S, (G.labelledCopyCount L' : ℝ)
  set c : ℝ :=
    (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
      (p : ℝ) ^ L.edgeSet.ncard * Real.sqrt (p : ℝ)
  let A : Set (SimpleGraph (Fin n)) := {G | c < Y G}
  by_cases hn_pow : (n : ℝ) ^ Fintype.card W = 0
  · have hW_ne : Fintype.card W ≠ 0 := fun h0 ↦ by simp [h0] at hn_pow
    have hn_zero : n = 0 := by
      rcases eq_or_ne n 0 with h | h
      · exact h
      · exact absurd hn_pow (pow_ne_zero _ (Nat.cast_ne_zero.mpr h))
    subst hn_zero
    have hW_pos : 0 < Fintype.card W := Nat.pos_of_ne_zero hW_ne
    have : Nonempty W := Fintype.card_pos_iff.mp hW_pos
    have hY_zero : ∀ G : SimpleGraph (Fin 0), Y G = 0 := by
      intro G
      refine Finset.sum_eq_zero fun L' _ ↦ ?_
      have hfree : L'.Free G := fun ⟨f⟩ ↦ Fin.elim0 (f (Classical.arbitrary W))
      simp [labelledCopyCount_eq_zero.mpr hfree]
    have hc_zero : c = 0 := by simp [c]
    have hA_empty : A = ∅ := by
      ext G
      simp [A, hc_zero, hY_zero G]
    change (G(Fin 0, p)).real A ≤ Real.sqrt (p : ℝ)
    rw [hA_empty, measureReal_empty]
    exact Real.sqrt_nonneg (p : ℝ)
  · have hn_pow_pos : 0 < (n : ℝ) ^ Fintype.card W :=
      lt_of_le_of_ne (by positivity) (Ne.symm hn_pow)
    have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
    have hc_pos : 0 < c := by positivity
    have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
    have hpointwise : ∀ G : SimpleGraph (Fin n),
        c * A.indicator (1 : SimpleGraph (Fin n) → ℝ) G ≤ Y G := by
      intro G
      by_cases hG : G ∈ A
      · simp only [Set.indicator_of_mem hG, Pi.one_apply, mul_one]
        exact hG.le
      · simp only [Set.indicator_of_notMem hG, mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hint_le : c * (G(Fin n, p)).real A ≤ ∫ G, Y G ∂G(Fin n, p) := by
      calc
        c * (G(Fin n, p)).real A
            = c * ∫ G, A.indicator (1 : SimpleGraph (Fin n) → ℝ) G ∂G(Fin n, p) := by
              rw [integral_indicator_one hmA]
        _ = ∫ G, c * A.indicator (1 : SimpleGraph (Fin n) → ℝ) G ∂G(Fin n, p) :=
              (integral_const_mul c _).symm
        _ ≤ ∫ G, Y G ∂G(Fin n, p) :=
              integral_mono Integrable.of_finite Integrable.of_finite hpointwise
    have hexp_le := integral_sum_strictSupergraph_labelledCopyCount_le L n p
    have hrhs_eq :
        (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
            (p : ℝ) ^ (L.edgeSet.ncard + 1) = c * Real.sqrt (p : ℝ) := by
      calc
        (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
            (p : ℝ) ^ (L.edgeSet.ncard + 1)
            = (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
                (p : ℝ) ^ L.edgeSet.ncard * (p : ℝ) := by
              rw [pow_succ]; ring
        _ = (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
              (p : ℝ) ^ L.edgeSet.ncard * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by
              rw [Real.mul_self_sqrt hp0.le]
        _ = c * Real.sqrt (p : ℝ) := by dsimp [c]; ring
    exact le_of_mul_le_mul_left (hint_le.trans (hexp_le.trans_eq hrhs_eq)) hc_pos

end StrictSupergraph

/-! ### 3. Sparse Induced Random Turán Upper Bound -/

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

/-- **Sparse induced random Turán upper bound**: for every finite graph `L` with at least one
edge, edge-probability sequence `p : ℕ → unitInterval` satisfying
`(p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity) → +∞` and `(p n : ℝ) → 0`, and `0 < ε`, the random graph
`G(Fin n, p n)` satisfies
`extremalEdges G (inducedFreeFamily L) ≤
(1 - 1 / (L.chromaticNumber.toNat - 1) + ε) * p n * n.choose 2`
with probability tending to `1`. -/
theorem tendsto_binomialRandom_extremalEdges_inducedFreeFamily_le {W : Type*} [Finite W]
    {L : SimpleGraph W} (hL : L.edgeSet.Nonempty) {p : ℕ → unitInterval}
    (hp_low : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity))
      Filter.atTop Filter.atTop)
    (hp_high : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) |
          (extremalEdges G (inducedFreeFamily L) : ℝ) ≤
            (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
              (p n : ℝ) * (n.choose 2 : ℝ)})
      Filter.atTop (nhds 1) := by
  classical
  cases nonempty_fintype W
  obtain ⟨δ, hδ, hsup_all⟩ := supersaturated_turan hL hε
  have hsup := hsup_all p hp_low
  let S : Finset (SimpleGraph W) := Finset.univ.filter (fun M : SimpleGraph W ↦ L < M)
  let E₂ : (n : ℕ) → Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) |
      ∑ L' ∈ S, (G.labelledCopyCount L' : ℝ) ≤
        (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
          (p n : ℝ) ^ L.edgeSet.ncard * Real.sqrt (p n : ℝ)}
  have hp_pos_ev : ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ) := by
    filter_upwards [hp_low.eventually_gt_atTop 0] with n hn
    by_contra hle
    have hp0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (p n).2.1
    simp [hp0] at hn
  have hsqrt_lim : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (p n : ℝ)) Filter.atTop (nhds 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hp_high
  have hE₂_compl :
      Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (E₂ n)ᶜ) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_lim
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hp_pos_ev] with n hpn_pos
    have hcompl_eq : (E₂ n)ᶜ =
        {G : SimpleGraph (Fin n) |
          (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
              (p n : ℝ) ^ L.edgeSet.ncard * Real.sqrt (p n : ℝ) <
            ∑ L' ∈ S, (G.labelledCopyCount L' : ℝ)} := by
      ext G; simp [E₂, not_le]
    rw [hcompl_eq]
    exact binomialRandom_real_sum_strictSupergraph_gt_le_sqrt L n hpn_pos
  have hinter :=
    tendsto_binomialRandom_inter hsup (tendsto_binomialRandom_iff_compl.mpr hE₂_compl)
  have hsmall_ev :
      ∀ᶠ n in Filter.atTop, (2 : ℝ) ^ (Fintype.card W).choose 2 * Real.sqrt (p n : ℝ) < δ := by
    have hmul_zero :
        Filter.Tendsto
          (fun n : ℕ ↦ (2 : ℝ) ^ (Fintype.card W).choose 2 * Real.sqrt (p n : ℝ))
          Filter.atTop (nhds 0) := by
      simpa using hsqrt_lim.const_mul ((2 : ℝ) ^ (Fintype.card W).choose 2)
    exact hmul_zero.eventually (gt_mem_nhds hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [Filter.eventually_ge_atTop 1, hp_pos_ev, hsmall_ev] with n hn1 hpn_pos hsmall
  refine measureReal_mono (fun G ⟨hG₁, hG₂⟩ ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq]
  by_contra! hgt
  obtain ⟨G', hG'le, hG'mem, hG'card⟩ :=
    exists_subgraph_extremalEdges G (isNontrivialHereditary_inducedFreeFamily hL)
  have hG'free : ¬ (L ⊴ G') := memGraphFamily_inducedFreeFamily_iff.mp hG'mem
  have hedge_ge :
      (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) * (p n : ℝ) * (n.choose 2 : ℝ) ≤
        (G'.edgeSet.ncard : ℝ) := by
    rw [hG'card]; exact hgt.le
  have hcopy_lb := hG₁ G' hG'le hedge_ge
  rw [Nat.card_eq_fintype_card] at hcopy_lb
  have hcopy_ub : (G'.copyCount L : ℝ) ≤ ∑ L' ∈ S, (G.labelledCopyCount L' : ℝ) := by
    exact_mod_cast copyCount_le_sum_strictSupergraph_labelledCopyCount hG'le hG'free
  have hchain :
      δ * (n : ℝ) ^ Fintype.card W * (p n : ℝ) ^ L.edgeSet.ncard ≤
        (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
          (p n : ℝ) ^ L.edgeSet.ncard * Real.sqrt (p n : ℝ) :=
    (hcopy_lb.trans hcopy_ub).trans hG₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hscale_pos : 0 < (n : ℝ) ^ Fintype.card W * (p n : ℝ) ^ L.edgeSet.ncard := by positivity
  have hstrict :
      (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
          (p n : ℝ) ^ L.edgeSet.ncard * Real.sqrt (p n : ℝ) <
        δ * (n : ℝ) ^ Fintype.card W * (p n : ℝ) ^ L.edgeSet.ncard := by
    calc
      (2 : ℝ) ^ (Fintype.card W).choose 2 * (n : ℝ) ^ Fintype.card W *
          (p n : ℝ) ^ L.edgeSet.ncard * Real.sqrt (p n : ℝ)
          = ((2 : ℝ) ^ (Fintype.card W).choose 2 * Real.sqrt (p n : ℝ)) *
              ((n : ℝ) ^ Fintype.card W * (p n : ℝ) ^ L.edgeSet.ncard) := by ring
      _ < δ * ((n : ℝ) ^ Fintype.card W * (p n : ℝ) ^ L.edgeSet.ncard) :=
            mul_lt_mul_of_pos_right hsmall hscale_pos
      _ = δ * (n : ℝ) ^ Fintype.card W * (p n : ℝ) ^ L.edgeSet.ncard := by ring
  exact hchain.not_gt hstrict

/-! ### 4. Witness Graph Below the Chromatic Turán Density -/

/-- Any graph `H` satisfying
`extremalEdges H P < (1 - 1 / (minMissingChromatic P - 1) + ε) * H.edgeSet.ncard` necessarily has
at least one edge (`H.edgeSet.Nonempty`). -/
theorem edgeSet_nonempty_of_extremalEdges_lt {V : Type*} {H : SimpleGraph V}
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} {ε : ℝ}
    (hlt : (extremalEdges H P : ℝ) <
      (1 - 1 / ((minMissingChromatic P : ℝ) - 1) + ε) * (H.edgeSet.ncard : ℝ)) :
    H.edgeSet.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  rw [hempty, Set.ncard_empty, Nat.cast_zero, mul_zero] at hlt
  exact (Nat.cast_nonneg (extremalEdges H P)).not_gt hlt

/-- For every non-trivial hereditary graph family `P` and every `0 < ε`, there exists a finite
graph `H` on `Fin m` such that
`extremalEdges H P < (1 - 1 / (minMissingChromatic P - 1) + ε) * H.edgeSet.ncard`. -/
theorem exists_graph_extremalEdges_lt
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      (extremalEdges H P : ℝ) <
        (1 - 1 / ((minMissingChromatic P : ℝ) - 1) + ε) * (H.edgeSet.ncard : ℝ) := by
  obtain ⟨m₀, L, hLP_not, hL_ne, hL_chrom⟩ :=
    exists_notMem_chromaticNumber_eq_minMissingChromatic hP
  have hL_notMem : ¬ MemGraphFamily L P :=
    mt hP.isHereditaryGraphFamily.memGraphFamily_fin_iff.mp hLP_not
  have hd_half : 1 / 2 ≤ L.twoDensity := one_half_le_twoDensity_of_edgeSet_nonempty hL_ne
  have hd_pos : 0 < L.twoDensity := by linarith
  set α : ℝ := 1 / (2 * L.twoDensity)
  have hα_pos : 0 < α := by positivity
  have hα_le_one : α ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let p : ℕ → unitInterval := fun n ↦
    if hn : n = 0 then 0
    else ⟨(n : ℝ) ^ (-α), Real.rpow_nonneg (Nat.cast_nonneg n) (-α), by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_zero _)⟩
  have hp_eq : ∀ {n : ℕ}, 1 ≤ n → (p n : ℝ) = (n : ℝ) ^ (-α) := by
    intro n hn1
    have hn0 : n ≠ 0 := by omega
    simp [p, hn0]
  have hp_high : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds 0) := by
    refine ((tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    exact (hp_eq hn1).symm
  have hp_low :
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity))
        Filter.atTop Filter.atTop := by
    refine ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hexp : -α + 1 / L.twoDensity = α := by
      dsimp [α]
      field_simp [hd_pos.ne']
      ring
    rw [Function.comp_apply, hp_eq hn1, ← Real.rpow_add hn_pos, hexp]
  have hp_quad :
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ 2) Filter.atTop Filter.atTop := by
    have h2α_pos : 0 < 2 - α := by linarith
    refine ((tendsto_rpow_atTop h2α_pos).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [Function.comp_apply, hp_eq hn1, ← Real.rpow_two, ← Real.rpow_add hn_pos]
    congr 1
    ring
  set γ : ℝ := 1 - 1 / ((minMissingChromatic P : ℝ) - 1)
  have hk2 : (2 : ℝ) ≤ (minMissingChromatic P : ℝ) := by
    exact_mod_cast two_le_minMissingChromatic hP
  have hdiv_pos : 0 < 1 / ((minMissingChromatic P : ℝ) - 1) := div_pos one_pos (by linarith)
  have hdiv_le_one : 1 / ((minMissingChromatic P : ℝ) - 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ_le_one : γ ≤ 1 := by dsimp [γ]; linarith
  set η : ℝ := ε / 3
  set θ : ℝ := ε / (3 * (1 + ε))
  have hη_pos : 0 < η := by positivity
  have hθ_pos : 0 < θ := by positivity
  have hA₁ :=
    tendsto_binomialRandom_extremalEdges_inducedFreeFamily_le hL_ne hp_low hp_high hη_pos
  have hA₂ := SimpleGraph.tendsto_binomialRandom_edgeSet_ncard_abs_sub_le hp_quad hθ_pos
  have hinter := tendsto_binomialRandom_inter hA₁ hA₂
  obtain ⟨m, hm_prob, hm2⟩ :=
    ((hinter.eventually (Ioi_mem_nhds zero_lt_one)).and (Filter.eventually_ge_atTop 2)).exists
  have hne_inter :
      ({G : SimpleGraph (Fin m) |
          (extremalEdges G (inducedFreeFamily L) : ℝ) ≤
            (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + η) *
              (p m : ℝ) * (m.choose 2 : ℝ)} ∩
        {G : SimpleGraph (Fin m) |
          |(G.edgeSet.ncard : ℝ) - (p m : ℝ) * (m.choose 2 : ℝ)| ≤
            θ * (p m : ℝ) * (m.choose 2 : ℝ)}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measureReal_empty] at hm_prob
    exact lt_irrefl 0 hm_prob
  obtain ⟨H, hH₁, hH₂⟩ := hne_inter
  rw [Set.mem_ofPred_eq, hL_chrom] at hH₁
  rw [Set.mem_ofPred_eq] at hH₂
  set M : ℝ := (p m : ℝ) * (m.choose 2 : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpm_pos : 0 < (p m : ℝ) := by
    rw [hp_eq (by omega)]
    exact Real.rpow_pos_of_pos hm_pos (-α)
  have hc2_pos : (0 : ℝ) < (m.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hm2
  have hM_pos : 0 < M := mul_pos hpm_pos hc2_pos
  have hedge_lb : (1 - θ) * M ≤ (H.edgeSet.ncard : ℝ) := by
    have hsub : M - (H.edgeSet.ncard : ℝ) ≤ θ * M := by
      calc
        M - (H.edgeSet.ncard : ℝ) = -((H.edgeSet.ncard : ℝ) - M) := by ring
        _ ≤ |(H.edgeSet.ncard : ℝ) - M| := neg_le_abs _
        _ ≤ θ * M := by simpa [M, mul_assoc] using hH₂
    linarith
  have hθ_prod : θ * (γ + ε) ≤ ε / 3 := by
    calc
      θ * (γ + ε) ≤ θ * (1 + ε) := mul_le_mul_of_nonneg_left (by linarith) hθ_pos.le
      _ = ε / 3 := by
            dsimp [θ]
            field_simp [(by positivity : (1 : ℝ) + ε ≠ 0)]
  have hcoef_lt : γ + η < (γ + ε) * (1 - θ) := by
    have hexpand : (γ + ε) * (1 - θ) = γ + ε - θ * (γ + ε) := by ring
    linarith [show η = ε / 3 from rfl]
  have hex_le_L : (extremalEdges H P : ℝ) ≤ (extremalEdges H (inducedFreeFamily L) : ℝ) := by
    exact_mod_cast extremalEdges_le_inducedFreeFamily H hP hL_notMem
  refine ⟨m, H, ?_⟩
  calc
    (extremalEdges H P : ℝ)
        ≤ (extremalEdges H (inducedFreeFamily L) : ℝ) := hex_le_L
    _ ≤ (γ + η) * M := by simpa [γ, M, mul_assoc] using hH₁
    _ < ((γ + ε) * (1 - θ)) * M := mul_lt_mul_of_pos_right hcoef_lt hM_pos
    _ = (γ + ε) * ((1 - θ) * M) := by ring
    _ ≤ (γ + ε) * (H.edgeSet.ncard : ℝ) := mul_le_mul_of_nonneg_left hedge_lb (by linarith)

end Papers.arxiv_2210_12754
