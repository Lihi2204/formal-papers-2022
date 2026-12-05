module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyuan Wang, Lin Dai, Lu Yang, Bo Bai,
   "Clustered Cell-Free Networking: A Graph Partitioning Approach", arXiv:2207.11641 (v1),
   https://arxiv.org/abs/2207.11641. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11641.Defs
public import PaperLib.Combinatorics.SimpleGraph.WeightedLaplacian
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Meganode Graph Reduction, Case-1 Alignment Discrepancy, and Spectral Embedding

This module formalizes the meganode contraction from bipartite graph partitioning ($\mathcal{P}3$)
to reduced graph partitioning ($\mathcal{P}4$), exhibits the Case-1 counterexample showing that
$\mathcal{P}3$ and $\mathcal{P}4$ are not equivalent without best-beam alignment, proves the sharp
repair via best-beam-aligned partitions, verifies the Fig. 2 toy example, and formalizes the
reduced graph Laplacian and spectral embedding.

## Main declarations

- `Papers.arxiv_2207_11641.isBeamPartition_liftCutLabel`,
  `Papers.arxiv_2207_11641.bipartiteCut_liftCutLabel_eq_reducedCut`,
  `Papers.arxiv_2207_11641.optimalP3Cut_le_optimalP4Cut`:
  Appendix A forward reduction from $\mathcal{P}4$ to $\mathcal{P}3$.
- `Papers.arxiv_2207_11641.exists_counterexample_P3_strict_lt_P4`:
  explicit $3$-user, $3$-beam, $2$-subnetwork counterexample with strictly positive complex channel
  gains where $\mathcal{P}3 < \mathcal{P}4$.
- `Papers.arxiv_2207_11641.alignedProperCutEquiv`,
  `Papers.arxiv_2207_11641.optimalP3AlignedCut_eq_optimalP4Cut`:
  sharp repair showing exact equivalence when $\mathcal{P}3$ is restricted to best-beam-aligned
  partitions.
- `Papers.arxiv_2207_11641.toyExample_reducedWeightMatrix`:
  verification of the reduced edge weights in Fig. 2.
- `Papers.arxiv_2207_11641.reducedDegree`, `Papers.arxiv_2207_11641.reducedDegreeMatrix`,
  `Papers.arxiv_2207_11641.reducedLaplacian`,
  `Papers.arxiv_2207_11641.reducedLaplacian_eq_edgeWeightLapMatrix`,
  `Papers.arxiv_2207_11641.reducedLaplacian_indicator_eq_reducedCut`:
  Laplacian construction and cut quadratic form identity.
- `Papers.arxiv_2207_11641.spectralEmbedding`,
  `Papers.arxiv_2207_11641.spectralEmbedding_orthonormal_cols`,
  `Papers.arxiv_2207_11641.spectralEmbedding_trace_eq_sum_smallest_eigenvalues`,
  `Papers.arxiv_2207_11641.recoveredPartition`:
  spectral embedding matrix $\mathbf{Y}$ and cluster recovery.

## Source correspondence

- `Clustered_cell_free_networking.tex` Section III.B.1,
  eqs. `\label{meganode}`--`\label{opt-Cm-final}`
- `Clustered_cell_free_networking.tex` Fig. 2 (`toy_example.pdf`)
- `Clustered_cell_free_networking.tex` Appendix A, eqs. `\label{Cm'}`--`\label{cut-cut-new}`

## Formalization Notes

Section III.B.1 and Appendix A of
`Clustered_cell_free_networking.tex`
(`arXiv:2207.11641v1`) claim that $\mathcal{P}3$ is equivalent to $\mathcal{P}4$. In general
$\mathcal{P}3$ can attain a strictly smaller minimum sumcut than $\mathcal{P}4$
(`exists_counterexample_P3_strict_lt_P4`), because $\mathcal{P}3$ allows a user to be separated
from its best beam. Restricting $\mathcal{P}3$ to `IsBestBeamAligned` partitions gives the exact
equivalence (`optimalP3AlignedCut_eq_optimalP4Cut`).
-/

public section

namespace Papers.arxiv_2207_11641

open Finset Matrix SimpleGraph PaperLib

/-! ### 1. Appendix A Forward Reduction -/

section AppendixAReduction

variable {U B : Type*} {M : ℕ}

/-- Lifting any proper $M$-cut of the meganode graph produces a beam-constrained $M$-partition of
the bipartite graph. -/
theorem isBeamPartition_liftCutLabel [Fintype B] {bestBeam : U → B} {c : B → Fin M}
    (hc : SimpleGraph.IsProperCut c) :
    IsBeamPartition (liftCutLabel bestBeam c) := by
  rw [isBeamPartition_iff]
  intro m
  obtain ⟨b, hb⟩ := (SimpleGraph.isProperCut_iff_surjective c).mp hc m
  exact ⟨b, by simp [hb]⟩

/-- Every lifted meganode partition is automatically best-beam-aligned. -/
lemma isBestBeamAligned_liftCutLabel (bestBeam : U → B) (c : B → Fin M) :
    IsBestBeamAligned bestBeam (liftCutLabel bestBeam c) := by
  rw [isBestBeamAligned_iff]
  intro u
  simp

lemma mem_segment_liftCutLabel_inl [Fintype U] [Fintype B] (bestBeam : U → B)
    (c : B → Fin M) (m : Fin M) (u : U) :
    Sum.inl u ∈ SimpleGraph.segment (liftCutLabel bestBeam c) m ↔
      bestBeam u ∈ SimpleGraph.segment c m := by
  simp [SimpleGraph.mem_segment_iff]

lemma mem_segment_liftCutLabel_inr [Fintype U] [Fintype B] (bestBeam : U → B)
    (c : B → Fin M) (m : Fin M) (b : B) :
    Sum.inr b ∈ SimpleGraph.segment (liftCutLabel bestBeam c) m ↔
      b ∈ SimpleGraph.segment c m := by
  simp [SimpleGraph.mem_segment_iff]

/-- Expansion of each bipartite cluster $C_m = \bigcup_{\tilde{v}_i \in \tilde{\mathcal{C}}_m}
\tilde{v}_i$ into beam vertices and meganode users. -/
theorem segment_liftCutLabel_eq [Fintype U] [Fintype B] [DecidableEq U] [DecidableEq B]
    (bestBeam : U → B) (c : B → Fin M) (m : Fin M) :
    SimpleGraph.segment (liftCutLabel bestBeam c) m =
      (SimpleGraph.segment c m).map Function.Embedding.inr ∪
        ((SimpleGraph.segment c m).biUnion (meganodeUsers bestBeam)).map
          Function.Embedding.inl := by
  ext x
  cases x with
  | inl u =>
    simp only [mem_segment_liftCutLabel_inl, Finset.mem_union, Finset.mem_map,
      Function.Embedding.inr_apply, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
      Function.Embedding.inl_apply, Finset.mem_biUnion, mem_meganodeUsers_iff, false_or]
    exact ⟨fun hu ↦ ⟨u, ⟨bestBeam u, hu, rfl⟩, rfl⟩,
      fun ⟨_, ⟨i, hi, hbi⟩, hu⟩ ↦ hu ▸ hbi ▸ hi⟩
  | inr b =>
    simp

/-- Expansion of `reducedCut W bestBeam S` as a double sum over `i ∈ S` and `j ∈ Sᶜ`. -/
theorem reducedCut_eq_sum [Fintype U] [Fintype B] [DecidableEq B] {R : Type*}
    [AddCommMonoid R] (W : Matrix U B R) (bestBeam : U → B) (S : Finset B) :
    reducedCut W bestBeam S = ∑ i ∈ S, ∑ j ∈ Sᶜ, reducedWeightMatrix W bestBeam i j := by
  classical
  rw [reducedCut_eq_cutBoundary, SimpleGraph.cutBoundary_eq_sum_neighborFinset]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfilter : ((⊤ : SimpleGraph B).neighborFinset i).filter (· ∉ S) = Sᶜ := by
    ext j
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj,
      Finset.mem_compl]
    exact ⟨fun h ↦ h.2, fun hj ↦ ⟨fun hij ↦ hj (hij ▸ hi), hj⟩⟩
  rw [hfilter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Cut identity under meganode lifting:
$\mathrm{cut}(C_m) = \mathrm{cut}(\tilde{\mathcal{C}}_m)$. -/
theorem bipartiteCut_liftCutLabel_eq_reducedCut [Fintype U] [Fintype B] {R : Type*}
    [AddCommMonoid R] (W : Matrix U B R) (bestBeam : U → B) (c : B → Fin M) (m : Fin M) :
    bipartiteCut W (SimpleGraph.segment (liftCutLabel bestBeam c) m) =
      reducedCut W bestBeam (SimpleGraph.segment c m) := by
  classical
  let T : Finset B := SimpleGraph.segment c m
  rw [bipartiteCut_eq_bipartite_sums, reducedCut_eq_sum]
  have h1 :
      (∑ u : U with Sum.inl u ∈ SimpleGraph.segment (liftCutLabel bestBeam c) m,
          ∑ b : B with Sum.inr b ∉ SimpleGraph.segment (liftCutLabel bestBeam c) m, W u b) =
        ∑ i ∈ T, ∑ j ∈ Tᶜ, ∑ u ∈ meganodeUsers bestBeam i, W u j := by
    have hfilt1 :
        (Finset.univ.filter fun u : U ↦
            Sum.inl u ∈ SimpleGraph.segment (liftCutLabel bestBeam c) m) =
          T.biUnion (meganodeUsers bestBeam) := by
      ext u
      simp [T]
    have hfilt2 :
        (Finset.univ.filter fun b : B ↦
            Sum.inr b ∉ SimpleGraph.segment (liftCutLabel bestBeam c) m) = Tᶜ := by
      ext b
      simp [T]
    rw [hfilt1, hfilt2, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.sum_comm
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hui huj
      rw [mem_meganodeUsers_iff] at hui huj
      exact hij (hui.symm.trans huj)
  have h2 :
      (∑ b : B with Sum.inr b ∈ SimpleGraph.segment (liftCutLabel bestBeam c) m,
          ∑ u : U with Sum.inl u ∉ SimpleGraph.segment (liftCutLabel bestBeam c) m, W u b) =
        ∑ i ∈ T, ∑ j ∈ Tᶜ, ∑ u ∈ meganodeUsers bestBeam j, W u i := by
    have hfilt1 :
        (Finset.univ.filter fun b : B ↦
            Sum.inr b ∈ SimpleGraph.segment (liftCutLabel bestBeam c) m) = T := by
      ext b
      simp [T]
    have hfilt2 :
        (Finset.univ.filter fun u : U ↦
            Sum.inl u ∉ SimpleGraph.segment (liftCutLabel bestBeam c) m) =
          Tᶜ.biUnion (meganodeUsers bestBeam) := by
      ext u
      simp [T]
    rw [hfilt1, hfilt2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_biUnion]
    intro j₁ _ j₂ _ hj
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [mem_meganodeUsers_iff] at hu₁ hu₂
    exact hj (hu₁.symm.trans hu₂)
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hi)
  exact (reducedWeightMatrix_of_ne W bestBeam hij).symm

/-- Sumcut identity between the lifted bipartite partition and the reduced meganode partition. -/
theorem sum_bipartiteCut_liftCutLabel_eq_sum_reducedCut [Fintype U] [Fintype B] {R : Type*}
    [AddCommMonoid R] (W : Matrix U B R) (bestBeam : U → B) (c : B → Fin M) :
    ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment (liftCutLabel bestBeam c) m) =
      ∑ m : Fin M, reducedCut W bestBeam (SimpleGraph.segment c m) :=
  Finset.sum_congr rfl fun m _ ↦ bipartiteCut_liftCutLabel_eq_reducedCut W bestBeam c m

/-- Lifted bipartite sumcut expressed via `SimpleGraph.cutValue` on the reduced complete graph. -/
theorem sum_bipartiteCut_liftCutLabel_eq_two_mul_cutValue [Fintype U] [Fintype B] {R : Type*}
    [Semiring R] [DecidableRel (⊤ : SimpleGraph B).Adj]
    (W : Matrix U B R) (bestBeam : U → B) (c : B → Fin M) :
    ∑ m : Fin M, bipartiteCut W (SimpleGraph.segment (liftCutLabel bestBeam c) m) =
      2 * SimpleGraph.cutValue (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) c := by
  rw [sum_bipartiteCut_liftCutLabel_eq_sum_reducedCut]
  simp_rw [reducedCut_eq_cutBoundary]
  exact (SimpleGraph.two_mul_cutValue_eq_sum_cutBoundary (⊤ : SimpleGraph B)
    (reducedPairWeight W bestBeam) c).symm

/-- Appendix A forward inequality: every feasible meganode partition lifts to a beam-constrained
bipartite partition with equal sumcut, so $\mathcal{P}3 \le \mathcal{P}4$. -/
theorem optimalP3Cut_le_optimalP4Cut [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    optimalP3Cut W hM hMB ≤ optimalP4Cut W bestBeam hM hMB := by
  classical
  rw [optimalP4Cut_eq_optimalMinCut, SimpleGraph.optimalMinCut_def]
  obtain ⟨c, hmem, heq⟩ := Finset.exists_mem_eq_inf'
    ((SimpleGraph.properCuts_nonempty_iff (V := B) hM).mpr hMB)
    fun c ↦ SimpleGraph.cutValue (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) c
  have hc : SimpleGraph.IsProperCut c := SimpleGraph.mem_properCuts_iff.mp hmem
  rw [heq, ← sum_bipartiteCut_liftCutLabel_eq_two_mul_cutValue W bestBeam c]
  exact optimalP3Cut_le_of_isBeamPartition W hM hMB (isBeamPartition_liftCutLabel hc)

end AppendixAReduction

/-! ### 2. Case-1 Counterexample, Sharp Repair, and Fig. 2 Verification -/

section CounterexampleAndRepair

private noncomputable def counterexampleWeight (u b : Fin 3) : ℝ :=
  if u = 0 then (if b = 0 then 1 else 4 / 5)
  else if b = 0 then 1 / 100
  else if u = b then 1
  else 9 / 10

private lemma counterexampleWeight_pos (u b : Fin 3) :
    0 < counterexampleWeight u b := by
  fin_cases u <;> fin_cases b <;> simp [counterexampleWeight]

private lemma counterexampleWeight_le_one (u b : Fin 3) :
    counterexampleWeight u b ≤ 1 := by
  fin_cases u <;> fin_cases b <;> simp [counterexampleWeight]
  all_goals norm_num

private lemma counterexampleWeight_self (u : Fin 3) :
    counterexampleWeight u u = 1 := by
  fin_cases u <;> simp [counterexampleWeight]

private noncomputable def counterexampleChannel (u b : Fin 3) : ℂ :=
  ((Real.sqrt (counterexampleWeight u b) : ℝ) : ℂ)

private lemma counterexampleChannel_norm_sq (u b : Fin 3) :
    ‖counterexampleChannel u b‖ ^ 2 = counterexampleWeight u b := by
  rw [counterexampleChannel, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (counterexampleWeight_pos u b).le]

private lemma normalizedWeight_counterexample (u b : Fin 3) :
    normalizedWeight counterexampleChannel id u b = counterexampleWeight u b := by
  rw [normalizedWeight_apply, counterexampleChannel_norm_sq, counterexampleChannel_norm_sq,
    id_eq, counterexampleWeight_self, div_one]

/-- Case-1 counterexample refuting the unqualified $\mathcal{P}3 \Leftrightarrow \mathcal{P}4$
equivalence claimed in Section III.B.1 and Appendix A: with $K = 3$ users, $N = 3$ beams,
$M = 2$ subnetworks, and strictly positive complex channels, a non-aligned partition separating
user $0$ from its best beam $0$ achieves sumcut $51/25 = 2.04$, whereas every proper meganode
partition has sumcut at least $81/25 = 3.24$. -/
theorem exists_counterexample_P3_strict_lt_P4 :
    let hM : 0 < 2 := by decide
    let hMB : 2 ≤ Fintype.card (Fin 3) := by decide
    ∃ (P_t σSq : ℝ) (g : Fin 3 → Fin 3 → ℂ) (bestBeam : Fin 3 → Fin 3),
      0 < P_t ∧ 0 < σSq ∧ (∀ u b, g u b ≠ 0) ∧ IsBestBeam g bestBeam ∧
        optimalP3Cut (normalizedWeight g bestBeam) hM hMB ≤ 51 / 25 ∧
        81 / 25 ≤ optimalP4Cut (normalizedWeight g bestBeam) bestBeam hM hMB ∧
        optimalP3Cut (normalizedWeight g bestBeam) hM hMB <
          optimalP4Cut (normalizedWeight g bestBeam) bestBeam hM hMB := by
  intro hM hMB
  have h3 : optimalP3Cut (normalizedWeight counterexampleChannel id) hM hMB ≤ 51 / 25 := by
    let label : Fin 3 ⊕ Fin 3 → Fin 2 := Sum.elim (fun _ ↦ 1) (fun b ↦ if b = 0 then 0 else 1)
    have hpart : IsBeamPartition label := by
      rw [isBeamPartition_iff]
      intro m
      fin_cases m
      · exact ⟨0, by simp [label]⟩
      · exact ⟨1, by simp [label]⟩
    have hcut := optimalP3Cut_le_of_isBeamPartition (normalizedWeight counterexampleChannel id)
      hM hMB hpart
    have hval :
        ∑ m : Fin 2,
            bipartiteCut (normalizedWeight counterexampleChannel id)
              (SimpleGraph.segment label m) = 51 / 25 := by
      rw [sum_bipartiteCut_eq_two_mul_sum]
      simp_rw [normalizedWeight_counterexample, Fin.sum_univ_three, Finset.sum_filter]
      simp [label, counterexampleWeight]
      norm_num
    linarith
  have h4 : (81 / 25 : ℝ) ≤
      optimalP4Cut (normalizedWeight counterexampleChannel id) id hM hMB := by
    rw [optimalP4Cut_eq_optimalMinCut, SimpleGraph.optimalMinCut_def]
    have hle : (81 / 50 : ℝ) ≤
        (SimpleGraph.properCuts (Fin 3) 2).inf'
          ((SimpleGraph.properCuts_nonempty_iff (V := Fin 3) hM).mpr hMB)
          fun c ↦ SimpleGraph.cutValue (⊤ : SimpleGraph (Fin 3))
            (reducedPairWeight (normalizedWeight counterexampleChannel id) id) c := by
      refine Finset.le_inf' _ _ fun c hc ↦ ?_
      have hsurj := (SimpleGraph.isProperCut_iff_surjective c).mp
        (SimpleGraph.mem_properCuts_iff.mp hc)
      have h2 := sum_bipartiteCut_liftCutLabel_eq_two_mul_cutValue
        (normalizedWeight counterexampleChannel id) id c
      rw [sum_bipartiteCut_eq_two_mul_sum] at h2
      have hsum_eq :
          SimpleGraph.cutValue (⊤ : SimpleGraph (Fin 3))
              (reducedPairWeight (normalizedWeight counterexampleChannel id) id) c =
            ∑ u : Fin 3, ∑ b : Fin 3 with c u ≠ c b, counterexampleWeight u b := by
        have h' :
            (∑ u : Fin 3, ∑ b : Fin 3 with
                liftCutLabel id c (.inl u) ≠ liftCutLabel id c (.inr b),
                normalizedWeight counterexampleChannel id u b) =
              SimpleGraph.cutValue (⊤ : SimpleGraph (Fin 3))
                (reducedPairWeight (normalizedWeight counterexampleChannel id) id) c := by
          linarith
        rw [← h']
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr (by ext b; simp) fun b _ ↦ ?_
        exact normalizedWeight_counterexample u b
      rw [hsum_eq]
      simp only [Finset.sum_filter, Fin.sum_univ_three]
      generalize hc0 : c 0 = v0
      generalize hc1 : c 1 = v1
      generalize hc2 : c 2 = v2
      fin_cases v0 <;> fin_cases v1 <;> fin_cases v2
      · exfalso; obtain ⟨i, hi⟩ := hsurj 1; fin_cases i <;> simp_all
      · simp [counterexampleWeight]; norm_num
      · simp [counterexampleWeight]; norm_num
      · simp [counterexampleWeight]; norm_num
      · simp [counterexampleWeight]; norm_num
      · simp [counterexampleWeight]; norm_num
      · simp [counterexampleWeight]; norm_num
      · exfalso; obtain ⟨i, hi⟩ := hsurj 0; fin_cases i <;> simp_all
    linarith
  refine ⟨1, 1 / 10, counterexampleChannel, id, by norm_num, by norm_num, ?_, ?_, h3, h4, ?_⟩
  · intro u b
    rw [counterexampleChannel, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (counterexampleWeight_pos u b)).ne'
  · rw [isBestBeam_iff]
    intro u b
    rw [counterexampleChannel_norm_sq, counterexampleChannel_norm_sq, id_eq,
      counterexampleWeight_self]
    exact counterexampleWeight_le_one u b
  · linarith

variable {U B : Type*} {M : ℕ}

/-- Every best-beam-aligned bipartite labeling is uniquely determined by its restriction to
beams. -/
theorem liftCutLabel_inj_of_aligned {bestBeam : U → B} {label : U ⊕ B → Fin M}
    (halign : IsBestBeamAligned bestBeam label) :
    label = liftCutLabel bestBeam (fun b ↦ label (.inr b)) := by
  rw [isBestBeamAligned_iff] at halign
  funext x
  cases x with
  | inl u => simp [halign u]
  | inr b => simp

/-- Lifting from meganode labels to bipartite labels is injective. -/
theorem liftCutLabel_injective (bestBeam : U → B) :
    Function.Injective (liftCutLabel bestBeam (M := M)) := by
  intro c₁ c₂ h
  funext b
  simpa using congr_fun h (.inr b)

/-- Restricting any beam-constrained $M$-partition to the beam vertices produces a proper $M$-cut
of the meganode graph. -/
theorem isProperCut_restrict_of_isBeamPartition [Fintype B] {label : U ⊕ B → Fin M}
    (hpart : IsBeamPartition label) :
    SimpleGraph.IsProperCut (fun b ↦ label (.inr b)) := by
  rw [SimpleGraph.isProperCut_iff_surjective]
  exact isBeamPartition_iff label |>.mp hpart

/-- Exact equivalence between best-beam-aligned beam partitions of $U \sqcup B$ and proper
$M$-cuts of the meganode graph $\tilde{G}$. -/
def alignedProperCutEquiv [Fintype B] (bestBeam : U → B) (M : ℕ) :
    {label : U ⊕ B → Fin M // IsBeamPartition label ∧ IsBestBeamAligned bestBeam label} ≃
      {c : B → Fin M // SimpleGraph.IsProperCut c} where
  toFun x := ⟨fun b ↦ x.1 (.inr b), isProperCut_restrict_of_isBeamPartition x.2.1⟩
  invFun y := ⟨liftCutLabel bestBeam y.1, isBeamPartition_liftCutLabel y.2,
    isBestBeamAligned_liftCutLabel bestBeam y.1⟩
  left_inv x := Subtype.ext (liftCutLabel_inj_of_aligned x.2.2).symm
  right_inv y := Subtype.ext (funext fun b ↦ liftCutLabel_inr bestBeam y.1 b)

lemma alignedProperCutEquiv_def [Fintype B] (bestBeam : U → B) (M : ℕ)
    (x : {label : U ⊕ B → Fin M // IsBeamPartition label ∧ IsBestBeamAligned bestBeam label}) :
    alignedProperCutEquiv bestBeam M x =
      ⟨fun b ↦ x.1 (.inr b), isProperCut_restrict_of_isBeamPartition x.2.1⟩ := by
  unfold alignedProperCutEquiv; rfl

@[simp, grind =]
lemma alignedProperCutEquiv_apply [Fintype B] (bestBeam : U → B) (M : ℕ)
    (x : {label : U ⊕ B → Fin M // IsBeamPartition label ∧ IsBestBeamAligned bestBeam label}) :
    (alignedProperCutEquiv bestBeam M x).1 = fun b ↦ x.1 (.inr b) := by
  unfold alignedProperCutEquiv; rfl

@[simp, grind =]
lemma alignedProperCutEquiv_symm_apply [Fintype B] (bestBeam : U → B) (M : ℕ)
    (y : {c : B → Fin M // SimpleGraph.IsProperCut c}) :
    ((alignedProperCutEquiv bestBeam M).symm y).1 = liftCutLabel bestBeam y.1 := by
  unfold alignedProperCutEquiv; rfl

/-- Unaligned $\mathcal{P}3$ is always at most the best-beam-aligned $\mathcal{P}3$ optimum. -/
theorem optimalP3Cut_le_optimalP3AlignedCut [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    optimalP3Cut W hM hMB ≤ optimalP3AlignedCut W bestBeam hM hMB := by
  obtain ⟨label, hpart, _, heq⟩ :=
    exists_alignedBeamPartition_eq_optimalP3AlignedCut W bestBeam hM hMB
  rw [heq]
  exact optimalP3Cut_le_of_isBeamPartition W hM hMB hpart

/-- Sharp repair of Appendix A: restricting $\mathcal{P}3$ to best-beam-aligned partitions
yields exact equality with the meganode mincut problem $\mathcal{P}4$. -/
theorem optimalP3AlignedCut_eq_optimalP4Cut [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    optimalP3AlignedCut W bestBeam hM hMB = optimalP4Cut W bestBeam hM hMB := by
  classical
  refine le_antisymm ?_ ?_
  · rw [optimalP4Cut_eq_optimalMinCut, SimpleGraph.optimalMinCut_def]
    obtain ⟨c, hmem, heq⟩ := Finset.exists_mem_eq_inf'
      ((SimpleGraph.properCuts_nonempty_iff (V := B) hM).mpr hMB)
      fun c ↦ SimpleGraph.cutValue (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) c
    have hc : SimpleGraph.IsProperCut c := SimpleGraph.mem_properCuts_iff.mp hmem
    rw [heq, ← sum_bipartiteCut_liftCutLabel_eq_two_mul_cutValue W bestBeam c]
    exact optimalP3AlignedCut_le_of_aligned W bestBeam hM hMB
      (isBeamPartition_liftCutLabel hc) (isBestBeamAligned_liftCutLabel bestBeam c)
  · obtain ⟨label, hpart, halign, heq⟩ :=
      exists_alignedBeamPartition_eq_optimalP3AlignedCut W bestBeam hM hMB
    let c : B → Fin M := fun b ↦ label (.inr b)
    have hc : SimpleGraph.IsProperCut c := isProperCut_restrict_of_isBeamPartition hpart
    rw [optimalP4Cut_eq_optimalMinCut]
    have hmin := SimpleGraph.optimalMinCut_le_of_isProperCut (⊤ : SimpleGraph B)
      (reducedPairWeight W bestBeam) hM hMB hc
    have h2 :
        2 * SimpleGraph.cutValue (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) c =
          optimalP3AlignedCut W bestBeam hM hMB := by
      rw [← sum_bipartiteCut_liftCutLabel_eq_two_mul_cutValue W bestBeam c, heq]
      have hlab : liftCutLabel bestBeam c = label := (liftCutLabel_inj_of_aligned halign).symm
      rw [hlab]
    linarith

/-- Verification of the Fig. 2 toy example (`toy_example.pdf`) with $K = 3$ users, $N = 4$ beams,
and best-beam assignment $[0, 0, 2]$ (0-indexed). -/
theorem toyExample_reducedWeightMatrix {R : Type*} [AddCommMonoid R]
    (W : Matrix (Fin 3) (Fin 4) R) :
    let bestBeam : Fin 3 → Fin 4 := ![0, 0, 2]
    let Wt := reducedWeightMatrix W bestBeam
    Wt 0 1 = W 0 1 + W 1 1 ∧
      Wt 0 2 = W 0 2 + W 1 2 + W 2 0 ∧
      Wt 0 3 = W 0 3 + W 1 3 ∧
      Wt 1 2 = W 2 1 ∧
      Wt 2 3 = W 2 3 ∧
      Wt 1 3 = 0 := by
  intro bestBeam Wt
  dsimp only [Wt]
  have hm0 : meganodeUsers bestBeam 0 = {0, 1} := by ext u; fin_cases u <;> simp [bestBeam]
  have hm1 : meganodeUsers bestBeam 1 = ∅ := by ext u; fin_cases u <;> simp [bestBeam]
  have hm2 : meganodeUsers bestBeam 2 = {2} := by ext u; fin_cases u <;> simp [bestBeam]
  have hm3 : meganodeUsers bestBeam 3 = ∅ := by ext u; fin_cases u <;> simp [bestBeam]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reducedWeightMatrix_of_ne W bestBeam (by decide), hm0, hm1]; simp
  · rw [reducedWeightMatrix_of_ne W bestBeam (by decide), hm0, hm2]; simp [add_assoc]
  · rw [reducedWeightMatrix_of_ne W bestBeam (by decide), hm0, hm3]; simp
  · rw [reducedWeightMatrix_of_ne W bestBeam (by decide), hm1, hm2]; simp
  · rw [reducedWeightMatrix_of_ne W bestBeam (by decide), hm2, hm3]; simp
  · rw [reducedWeightMatrix_of_ne W bestBeam (by decide), hm1, hm3]; simp

end CounterexampleAndRepair

/-! ### 3. Reduced Graph Laplacian and Spectral Embedding -/

section LaplacianAndSpectral

variable {U B : Type*} {M : ℕ}

/-- Meganode degree $d_i = \sum_{j=1}^N \tilde{w}_{i,j}$. -/
noncomputable def reducedDegree [Fintype U] [Fintype B] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) (i : B) : R :=
  ∑ j : B, reducedWeightMatrix W bestBeam i j

lemma reducedDegree_def [Fintype U] [Fintype B] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) :
    reducedDegree W bestBeam = fun i ↦ ∑ j : B, reducedWeightMatrix W bestBeam i j := by
  unfold reducedDegree; rfl

@[simp, grind =]
lemma reducedDegree_apply [Fintype U] [Fintype B] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) (i : B) :
    reducedDegree W bestBeam i = ∑ j : B, reducedWeightMatrix W bestBeam i j := by
  unfold reducedDegree; rfl

lemma reducedDegree_nonneg [Fintype U] [Fintype B] {R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] {W : Matrix U B R} (hW : ∀ u b, 0 ≤ W u b) (bestBeam : U → B)
    (i : B) :
    0 ≤ reducedDegree W bestBeam i := by
  rw [reducedDegree_apply]
  exact Finset.sum_nonneg fun j _ ↦ reducedWeightMatrix_nonneg hW bestBeam i j

/-- Meganode degree matrix $\mathbf{D} = \mathrm{diag}(d_1, \dots, d_N)$. -/
noncomputable def reducedDegreeMatrix [Fintype U] [Fintype B] [DecidableEq B] {R : Type*}
    [AddCommMonoid R] (W : Matrix U B R) (bestBeam : U → B) : Matrix B B R :=
  Matrix.diagonal (reducedDegree W bestBeam)

lemma reducedDegreeMatrix_def [Fintype U] [Fintype B] [DecidableEq B] {R : Type*}
    [AddCommMonoid R] (W : Matrix U B R) (bestBeam : U → B) :
    reducedDegreeMatrix W bestBeam = Matrix.diagonal (reducedDegree W bestBeam) := by
  unfold reducedDegreeMatrix; rfl

@[simp, grind =]
lemma reducedDegreeMatrix_apply [Fintype U] [Fintype B] [DecidableEq B] {R : Type*}
    [AddCommMonoid R] (W : Matrix U B R) (bestBeam : U → B) (i j : B) :
    reducedDegreeMatrix W bestBeam i j = if i = j then reducedDegree W bestBeam i else 0 := by
  unfold reducedDegreeMatrix
  exact Matrix.diagonal_apply (reducedDegree W bestBeam) i j

/-- Unnormalized graph Laplacian $\mathbf{L} = \mathbf{D} - \tilde{\mathbf{W}}$ of the reduced
meganode graph $\tilde{G}$. -/
noncomputable def reducedLaplacian [Fintype U] [Fintype B] [DecidableEq B] {R : Type*}
    [AddCommGroup R] (W : Matrix U B R) (bestBeam : U → B) : Matrix B B R :=
  reducedDegreeMatrix W bestBeam - reducedWeightMatrix W bestBeam

lemma reducedLaplacian_def [Fintype U] [Fintype B] [DecidableEq B] {R : Type*}
    [AddCommGroup R] (W : Matrix U B R) (bestBeam : U → B) :
    reducedLaplacian W bestBeam =
      reducedDegreeMatrix W bestBeam - reducedWeightMatrix W bestBeam := by
  unfold reducedLaplacian; rfl

/-- `reducedLaplacian` coincides with `SimpleGraph.edgeWeightLapMatrix` on the reduced weight
matrix $\tilde{\mathbf{W}}$. -/
theorem reducedLaplacian_eq_edgeWeightLapMatrix [Fintype U] [Fintype B] [DecidableEq B]
    {R : Type*} [AddCommGroup R] (W : Matrix U B R) (bestBeam : U → B) :
    reducedLaplacian W bestBeam =
      SimpleGraph.edgeWeightLapMatrix (reducedWeightMatrix W bestBeam) := by
  ext i j
  rw [reducedLaplacian_def, Matrix.sub_apply, reducedDegreeMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hdiag := SimpleGraph.edgeWeightLapMatrix_apply_self (reducedWeightMatrix W bestBeam) i
    rw [hdiag, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, reducedDegree_apply,
      reducedWeightMatrix_diag, sub_zero,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ reducedWeightMatrix W bestBeam i k)
        (Finset.mem_univ i),
      reducedWeightMatrix_diag, zero_add]
  · have hoff := SimpleGraph.edgeWeightLapMatrix_apply_of_ne (reducedWeightMatrix W bestBeam) hij
    rw [hoff, ite_eq_right_iff.mpr fun h ↦ absurd h hij, zero_sub]

private lemma reducedWeightMatrix_symm_fn [Fintype U] {R : Type*} [AddCommMonoid R]
    (W : Matrix U B R) (bestBeam : U → B) (i j : B) :
    reducedWeightMatrix W bestBeam i j = reducedWeightMatrix W bestBeam j i := by
  have hs := isSymm_reducedWeightMatrix W bestBeam
  simpa [Matrix.IsSymm] using congrFun (congrFun hs j) i

/-- `reducedLaplacian W bestBeam` is symmetric. -/
theorem isSymm_reducedLaplacian [Fintype U] [Fintype B] [DecidableEq B] {R : Type*}
    [AddCommGroup R] (W : Matrix U B R) (bestBeam : U → B) :
    (reducedLaplacian W bestBeam).IsSymm := by
  rw [reducedLaplacian_eq_edgeWeightLapMatrix]
  exact SimpleGraph.isSymm_edgeWeightLapMatrix (reducedWeightMatrix_symm_fn W bestBeam)

/-- Real `reducedLaplacian W bestBeam` is Hermitian. -/
theorem isHermitian_reducedLaplacian [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) :
    (reducedLaplacian W bestBeam).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_reducedLaplacian W bestBeam

/-- `reducedLaplacian W bestBeam` is positive semidefinite for nonnegative weights. -/
theorem posSemidef_reducedLaplacian [Fintype U] [Fintype B] [DecidableEq B] {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]
    {W : Matrix U B R} (hW : ∀ u b, 0 ≤ W u b) (bestBeam : U → B) :
    (reducedLaplacian W bestBeam).PosSemidef := by
  rw [reducedLaplacian_eq_edgeWeightLapMatrix]
  exact SimpleGraph.posSemidef_edgeWeightLapMatrix (reducedWeightMatrix_symm_fn W bestBeam)
    (reducedWeightMatrix_nonneg hW bestBeam)

/-- The all-ones vector lies in the kernel of `reducedLaplacian W bestBeam`. -/
theorem reducedLaplacian_mulVec_one_eq_zero [Fintype U] [Fintype B] [DecidableEq B] {R : Type*}
    [CommRing R] (W : Matrix U B R) (bestBeam : U → B) :
    reducedLaplacian W bestBeam *ᵥ (1 : B → R) = 0 := by
  rw [reducedLaplacian_eq_edgeWeightLapMatrix]
  exact SimpleGraph.edgeWeightLapMatrix_mulVec_one_eq_zero _

/-- Quadratic form identity for `reducedLaplacian`:
$x^\top \mathbf{L} x = \frac{1}{2} \sum_{i,j} \tilde{w}_{i,j} (x_i - x_j)^2$. -/
theorem reducedLaplacian_quadForm_eq [Fintype U] [Fintype B] [DecidableEq B] {R : Type*}
    [Field R] [CharZero R] (W : Matrix U B R) (bestBeam : U → B) (x : B → R) :
    Matrix.toLinearMap₂' R (reducedLaplacian W bestBeam) x x =
      (∑ i : B, ∑ j : B, reducedWeightMatrix W bestBeam i j * (x i - x j) ^ 2) / 2 := by
  rw [reducedLaplacian_eq_edgeWeightLapMatrix]
  exact SimpleGraph.edgeWeightLapMatrix_toLinearMap₂' (reducedWeightMatrix_symm_fn W bestBeam) x

/-- On any subset indicator vector $\mathbf{1}_S$, the quadratic form of `reducedLaplacian` equals
the reduced graph cut weight $\mathrm{cut}(S)$ (`\label{L}`--`\label{di}`). -/
theorem reducedLaplacian_indicator_eq_reducedCut [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (S : Finset B) :
    Matrix.toLinearMap₂' ℝ (reducedLaplacian W bestBeam)
        (Set.indicator (S : Set B) (fun _ ↦ (1 : ℝ)))
        (Set.indicator (S : Set B) (fun _ ↦ (1 : ℝ))) =
      reducedCut W bestBeam S := by
  classical
  let x : B → ℝ := Set.indicator (S : Set B) (fun _ ↦ (1 : ℝ))
  change Matrix.toLinearMap₂' ℝ (reducedLaplacian W bestBeam) x x = reducedCut W bestBeam S
  rw [reducedLaplacian_quadForm_eq, reducedCut_eq_sum]
  have hx_sq : ∀ i j : B,
      (x i - x j) ^ 2 =
        if (i ∈ S ∧ j ∈ Sᶜ) ∨ (i ∈ Sᶜ ∧ j ∈ S) then (1 : ℝ) else 0 := by
    intro i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [x, hi, hj]
  have hsplit :
      (∑ i : B, ∑ j : B, reducedWeightMatrix W bestBeam i j * (x i - x j) ^ 2) =
        (∑ i ∈ S, ∑ j ∈ Sᶜ, reducedWeightMatrix W bestBeam i j) +
          (∑ i ∈ Sᶜ, ∑ j ∈ S, reducedWeightMatrix W bestBeam i j) := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_add_sum_compl S]
      have hSS : (∑ j ∈ S, reducedWeightMatrix W bestBeam i j * (x i - x j) ^ 2) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hx_sq i j, hi, hj]
      have hSc : (∑ j ∈ Sᶜ, reducedWeightMatrix W bestBeam i j * (x i - x j) ^ 2) =
          ∑ j ∈ Sᶜ, reducedWeightMatrix W bestBeam i j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hx_sq i j, hi, hj]
      rw [hSS, zero_add, hSc]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_add_sum_compl S]
      have hi' : i ∉ S := Finset.mem_compl.mp hi
      have hSc : (∑ j ∈ Sᶜ, reducedWeightMatrix W bestBeam i j * (x i - x j) ^ 2) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj' : j ∉ S := Finset.mem_compl.mp hj
          simp [hx_sq i j, hi', hj']
      have hS : (∑ j ∈ S, reducedWeightMatrix W bestBeam i j * (x i - x j) ^ 2) =
          ∑ j ∈ S, reducedWeightMatrix W bestBeam i j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hx_sq i j, hi, hj]
      rw [hS, hSc, add_zero]
  have hsymm_sum :
      (∑ i ∈ Sᶜ, ∑ j ∈ S, reducedWeightMatrix W bestBeam i j) =
        ∑ i ∈ S, ∑ j ∈ Sᶜ, reducedWeightMatrix W bestBeam i j := by
    rw [Finset.sum_comm (f := fun i j ↦ reducedWeightMatrix W bestBeam i j)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact reducedWeightMatrix_symm_fn W bestBeam j i
  rw [hsplit, hsymm_sum, ← two_mul, mul_div_cancel_left₀ _ (by norm_num)]

/-- Index in `B` corresponding to the `m`-th smallest eigenvalue of a Hermitian matrix on `B`,
exploiting that `Matrix.IsHermitian.eigenvalues₀` is sorted in descending order. -/
noncomputable def smallestEigenIdx (B : Type*) [Fintype B] {M : ℕ} (hMB : M ≤ Fintype.card B)
    (m : Fin M) : B :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card B)))
    ⟨Fintype.card B - 1 - m.val, by omega⟩

lemma smallestEigenIdx_def (B : Type*) [Fintype B] {M : ℕ} (hMB : M ≤ Fintype.card B)
    (m : Fin M) :
    smallestEigenIdx B hMB m =
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card B)))
        ⟨Fintype.card B - 1 - m.val, by omega⟩ := by
  unfold smallestEigenIdx; rfl

lemma smallestEigenIdx_injective (B : Type*) [Fintype B] {M : ℕ} (hMB : M ≤ Fintype.card B) :
    Function.Injective (smallestEigenIdx B hMB) := by
  intro m₁ m₂ h
  rw [smallestEigenIdx_def, smallestEigenIdx_def] at h
  have hfin := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card B))).injective h
  have hval : Fintype.card B - 1 - m₁.val = Fintype.card B - 1 - m₂.val :=
    congrArg Fin.val hfin
  ext
  omega

lemma eigenvalues_smallestEigenIdx [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B) (m : Fin M) :
    (isHermitian_reducedLaplacian W bestBeam).eigenvalues (smallestEigenIdx B hMB m) =
      (isHermitian_reducedLaplacian W bestBeam).eigenvalues₀
        ⟨Fintype.card B - 1 - m.val, by omega⟩ := by
  rw [Matrix.IsHermitian.eigenvalues, smallestEigenIdx_def, Equiv.symm_apply_apply]

/-- All eigenvalues of `reducedLaplacian W bestBeam` are nonnegative when `W` has nonnegative
entries. -/
theorem reducedLaplacian_eigenvalues_nonneg [Fintype U] [Fintype B] [DecidableEq B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b) (bestBeam : U → B) (i : B) :
    0 ≤ (isHermitian_reducedLaplacian W bestBeam).eigenvalues i := by
  let hL := isHermitian_reducedLaplacian W bestBeam
  rw [Matrix.IsHermitian.eigenvalues_eq]
  exact (posSemidef_reducedLaplacian hW bestBeam).dotProduct_mulVec_nonneg
    ⇑(hL.eigenvectorBasis i)

/-- Spectral embedding matrix $\mathbf{Y} = [\mathbf{p}_1, \dots, \mathbf{p}_M] \in \mathbb{R}^{N
\times M}$ whose columns are orthonormal eigenvectors for the $M$ smallest eigenvalues of
$\mathbf{L}$. -/
noncomputable def spectralEmbedding [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B) :
    Matrix B (Fin M) ℝ :=
  Matrix.of fun i m ↦
    ⇑((isHermitian_reducedLaplacian W bestBeam).eigenvectorBasis
      (smallestEigenIdx B hMB m)) i

lemma spectralEmbedding_def [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B) :
    spectralEmbedding W bestBeam hMB =
      Matrix.of fun i m ↦
        ⇑((isHermitian_reducedLaplacian W bestBeam).eigenvectorBasis
          (smallestEigenIdx B hMB m)) i := by
  unfold spectralEmbedding; rfl

@[simp, grind =]
lemma spectralEmbedding_apply [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B)
    (i : B) (m : Fin M) :
    spectralEmbedding W bestBeam hMB i m =
      ⇑((isHermitian_reducedLaplacian W bestBeam).eigenvectorBasis
        (smallestEigenIdx B hMB m)) i := by
  unfold spectralEmbedding; rfl

/-- Row vector $\mathbf{y}_i^r \in \mathbb{R}^M$ of the spectral embedding matrix $\mathbf{Y}$
for meganode $\tilde{v}_i$. -/
noncomputable def spectralEmbeddingRow [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B) (i : B) :
    Fin M → ℝ :=
  spectralEmbedding W bestBeam hMB i

lemma spectralEmbeddingRow_def [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B) :
    spectralEmbeddingRow W bestBeam hMB = fun i ↦ spectralEmbedding W bestBeam hMB i := by
  unfold spectralEmbeddingRow; rfl

@[simp, grind =]
lemma spectralEmbeddingRow_apply [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B)
    (i : B) (m : Fin M) :
    spectralEmbeddingRow W bestBeam hMB i m = spectralEmbedding W bestBeam hMB i m := by
  unfold spectralEmbeddingRow; rfl

/-- The columns of `spectralEmbedding W bestBeam hMB` are orthonormal:
$\mathbf{Y}^\top \mathbf{Y} = \mathbf{I}_M$. -/
theorem spectralEmbedding_orthonormal_cols [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B) :
    (spectralEmbedding W bestBeam hMB)ᵀ * spectralEmbedding W bestBeam hMB = 1 := by
  let hL := isHermitian_reducedLaplacian W bestBeam
  have horth := orthonormal_iff_ite.mp hL.eigenvectorBasis.orthonormal
  ext m₁ m₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ i : B,
          (spectralEmbedding W bestBeam hMB)ᵀ m₁ i * spectralEmbedding W bestBeam hMB i m₂) =
        @inner ℝ (EuclideanSpace ℝ B) _
          (hL.eigenvectorBasis (smallestEigenIdx B hMB m₁))
          (hL.eigenvectorBasis (smallestEigenIdx B hMB m₂)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hsum, horth (smallestEigenIdx B hMB m₁) (smallestEigenIdx B hMB m₂)]
  simp only [(smallestEigenIdx_injective B hMB).eq_iff]

/-- Spectral trace identity: $\mathrm{tr}(\mathbf{Y}^\top \mathbf{L} \mathbf{Y})$ equals the sum
of the $M$ smallest eigenvalues of $\mathbf{L}$. -/
theorem spectralEmbedding_trace_eq_sum_smallest_eigenvalues [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B) :
    Matrix.trace
        ((spectralEmbedding W bestBeam hMB)ᵀ * reducedLaplacian W bestBeam *
          spectralEmbedding W bestBeam hMB) =
      ∑ m : Fin M,
        (isHermitian_reducedLaplacian W bestBeam).eigenvalues₀
          ⟨Fintype.card B - 1 - m.val, by omega⟩ := by
  let hL := isHermitian_reducedLaplacian W bestBeam
  let L := reducedLaplacian W bestBeam
  let Y := spectralEmbedding W bestBeam hMB
  change Matrix.trace (Yᵀ * L * Y) =
    ∑ m : Fin M, hL.eigenvalues₀ ⟨Fintype.card B - 1 - m.val, by omega⟩
  rw [Matrix.trace]
  dsimp [Matrix.diag]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hLY : ∀ i : B, (L * Y) i m =
      hL.eigenvalues (smallestEigenIdx B hMB m) * Y i m := fun i ↦ by
    have hmul : (L * Y) i m = (L *ᵥ ⇑(hL.eigenvectorBasis (smallestEigenIdx B hMB m))) i := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Y]
    rw [hmul, hL.mulVec_eigenvectorBasis]
    simp [Y]
  have hcol : ∑ i : B, Yᵀ m i * Y i m = 1 := by
    have horth := congrFun (congrFun (spectralEmbedding_orthonormal_cols W bestBeam hMB) m) m
    simpa [Y, Matrix.mul_apply] using horth
  calc
    (∑ i : B, Yᵀ m i * (L * Y) i m)
        = ∑ i : B, Yᵀ m i * (hL.eigenvalues (smallestEigenIdx B hMB m) * Y i m) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hLY i]
    _ = hL.eigenvalues (smallestEigenIdx B hMB m) * ∑ i : B, Yᵀ m i * Y i m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = hL.eigenvalues (smallestEigenIdx B hMB m) := by rw [hcol, mul_one]
    _ = hL.eigenvalues₀ ⟨Fintype.card B - 1 - m.val, by omega⟩ :=
          eigenvalues_smallestEigenIdx W bestBeam hMB m

/-- For nonnegative weights `W`, the embedded quadratic trace
$\mathrm{tr}(\mathbf{Y}^\top \mathbf{L} \mathbf{Y})$ is nonnegative. -/
theorem spectralEmbedding_trace_nonneg [Fintype U] [Fintype B] [DecidableEq B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b) (bestBeam : U → B)
    {M : ℕ} (hMB : M ≤ Fintype.card B) :
    0 ≤ Matrix.trace
      ((spectralEmbedding W bestBeam hMB)ᵀ * reducedLaplacian W bestBeam *
        spectralEmbedding W bestBeam hMB) := by
  rw [spectralEmbedding_trace_eq_sum_smallest_eigenvalues]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  rw [← eigenvalues_smallestEigenIdx W bestBeam hMB m]
  exact reducedLaplacian_eigenvalues_nonneg hW bestBeam (smallestEigenIdx B hMB m)

/-- Bipartite network partition recovered from a clustering map on the embedded meganode row
vectors. -/
noncomputable def recoveredPartition [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B)
    (cluster : (Fin M → ℝ) → Fin M) : U ⊕ B → Fin M :=
  liftCutLabel bestBeam fun i ↦ cluster (spectralEmbeddingRow W bestBeam hMB i)

lemma recoveredPartition_def [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B)
    (cluster : (Fin M → ℝ) → Fin M) :
    recoveredPartition W bestBeam hMB cluster =
      liftCutLabel bestBeam fun i ↦ cluster (spectralEmbeddingRow W bestBeam hMB i) := by
  unfold recoveredPartition; rfl

@[simp, grind =]
lemma recoveredPartition_inl [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B)
    (cluster : (Fin M → ℝ) → Fin M) (u : U) :
    recoveredPartition W bestBeam hMB cluster (.inl u) =
      cluster (spectralEmbeddingRow W bestBeam hMB (bestBeam u)) := by
  simp [recoveredPartition_def]

@[simp, grind =]
lemma recoveredPartition_inr [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B)
    (cluster : (Fin M → ℝ) → Fin M) (b : B) :
    recoveredPartition W bestBeam hMB cluster (.inr b) =
      cluster (spectralEmbeddingRow W bestBeam hMB b) := by
  simp [recoveredPartition_def]

/-- Exact segment decomposition of `recoveredPartition`:
$C_{m|M}^* = \{b_i : \tilde{v}_i \in \tilde{\mathcal{C}}_{m|M}^*\} \cup
\{u_k : u_k \in \tilde{v}_i,\, \tilde{v}_i \in \tilde{\mathcal{C}}_{m|M}^*\}$. -/
theorem segment_recoveredPartition_eq [Fintype U] [Fintype B] [DecidableEq U] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B)
    (cluster : (Fin M → ℝ) → Fin M) (m : Fin M) :
    SimpleGraph.segment (recoveredPartition W bestBeam hMB cluster) m =
      (SimpleGraph.segment
          (fun i : B ↦ cluster (spectralEmbeddingRow W bestBeam hMB i)) m).map
          Function.Embedding.inr ∪
        ((SimpleGraph.segment
            (fun i : B ↦ cluster (spectralEmbeddingRow W bestBeam hMB i)) m).biUnion
            (meganodeUsers bestBeam)).map
          Function.Embedding.inl := by
  rw [recoveredPartition_def]
  exact segment_liftCutLabel_eq bestBeam _ m

/-- When the spectral clustering assignment on meganode embeddings hits every cluster index, the
recovered bipartite partition satisfies the beam-presence constraint. -/
theorem isBeamPartition_recoveredPartition [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B)
    {cluster : (Fin M → ℝ) → Fin M}
    (hsurj : Function.Surjective fun i : B ↦ cluster (spectralEmbeddingRow W bestBeam hMB i)) :
    IsBeamPartition (recoveredPartition W bestBeam hMB cluster) := by
  rw [recoveredPartition_def]
  exact isBeamPartition_liftCutLabel ((SimpleGraph.isProperCut_iff_surjective _).mpr hsurj)

/-- Every spectral clustering partition `recoveredPartition` is best-beam-aligned. -/
theorem isBestBeamAligned_recoveredPartition [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hMB : M ≤ Fintype.card B)
    (cluster : (Fin M → ℝ) → Fin M) :
    IsBestBeamAligned bestBeam (recoveredPartition W bestBeam hMB cluster) := by
  rw [recoveredPartition_def]
  exact isBestBeamAligned_liftCutLabel bestBeam _

end LaplacianAndSpectral

end Papers.arxiv_2207_11641
