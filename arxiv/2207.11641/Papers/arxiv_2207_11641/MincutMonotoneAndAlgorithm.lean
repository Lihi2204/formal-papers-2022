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
public import Papers.arxiv_2207_11641.GraphReductionAndSpectral
public import Mathlib.Data.Nat.Log

import Papers.arxiv_2207_11641.RateReformulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mincut Monotonicity, Problem P5 Equivalence, and RC-NetDecomp Binary Search

This module establishes monotonicity of optimal $M$-way mincut objectives, the equivalence
between outer-loop problems $\mathcal{P}5$ and $\mathcal{P}2$, correctness and the logarithmic
iteration bound of the RC-NetDecomp binary search, and a joint non-vacuity witness, all proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_11641.bipartiteCut_disjoint_union_le`, `reducedCut_disjoint_union_le`
- `Papers.arxiv_2207_11641.mincut_monotone_P3`, `mincut_monotone_P4`,
  `mincut_monotone_P3Aligned`, `optimalP3Cut_mono`, `optimalP4Cut_mono`,
  `optimalP3AlignedCut_mono`, `optimalP3Cut_one_eq_zero`, `optimalP4Cut_one_eq_zero`
- `Papers.arxiv_2207_11641.IsP5Feasible`, `maxSubnetworksP5`,
  `maxSubnetworksP5_eq_maxSubnetworksP2`, `maxSubnetworksP5Reduced`,
  `maxSubnetworksP5Reduced_le_maxSubnetworksP5`
- `Papers.arxiv_2207_11641.rcNetDecompBinarySearch`, `rcNetDecompBinarySearch_correct`,
  `rcNetDecompBinarySearchSteps`, `rcNetDecompBinarySearch_steps_le`, `p5FeasibleBool`,
  `rcNetDecomp_exact_eq_maxSubnetworksP5`, `reducedGraph_card_le_bipartite`,
  `reducedGraph_card_lt_bipartite`
- `Papers.arxiv_2207_11641.joint_nonvacuity_witness`

## Source correspondence

- `Clustered_cell_free_networking.tex` Section III.B.2 (`\label{Prob-2}`--`\label{const-2}`,
  Algorithm `\label{Alg}`) & Section III.C (Complexity Analysis)
- `Clustered_cell_free_networking.tex` Appendix B (`\label{ApB-M}`--`\label{ApB-M-lb}`)
-/

public section

namespace Papers.arxiv_2207_11641

open Finset Matrix SimpleGraph PaperLib

/-! ### 1. Cut Subadditivity and Mincut Monotonicity -/

section MincutMonotonicity

variable {U B : Type*}

private lemma cutBoundary_disjoint_union_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ x y, G.Adj x y → 0 ≤ w s(x, y)) {X Y : Finset V} (hXY : Disjoint X Y) :
    SimpleGraph.cutBoundary G w (X ∪ Y) ≤
      SimpleGraph.cutBoundary G w X + SimpleGraph.cutBoundary G w Y := by
  have hineq := (SimpleGraph.isSymmSubmodular_cutBoundary G hw).submodular.apply X Y
  rw [Finset.disjoint_iff_inter_eq_empty.mp hXY,
    show SimpleGraph.cutBoundary G w ∅ = 0 by
      rw [SimpleGraph.cutBoundary_eq_sum_neighborFinset]; simp, add_zero] at hineq
  exact hineq

/-- On nonnegative bipartite weights, the bipartite cut function is subadditive on disjoint vertex
subsets. -/
theorem bipartiteCut_disjoint_union_le [Fintype U] [Fintype B] [DecidableEq U] [DecidableEq B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b)
    {X Y : Finset (U ⊕ B)} (hXY : Disjoint X Y) :
    bipartiteCut W (X ∪ Y) ≤ bipartiteCut W X + bipartiteCut W Y := by
  let _ := Classical.decRel (completeBipartiteGraph U B).Adj
  simpa only [bipartiteCut_eq_cutBoundary] using cutBoundary_disjoint_union_le
    (completeBipartiteGraph U B) (fun x y _ ↦ bipartitePairWeight_nonneg hW x y) hXY

/-- On nonnegative bipartite weights, the reduced-graph cut function is subadditive on disjoint
meganode subsets. -/
theorem reducedCut_disjoint_union_le [Fintype U] [Fintype B] [DecidableEq B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b) (bestBeam : U → B)
    {X Y : Finset B} (hXY : Disjoint X Y) :
    reducedCut W bestBeam (X ∪ Y) ≤ reducedCut W bestBeam X + reducedCut W bestBeam Y := by
  let _ := Classical.decRel (⊤ : SimpleGraph B).Adj
  simpa only [reducedCut_eq_cutBoundary] using cutBoundary_disjoint_union_le
    (⊤ : SimpleGraph B) (fun i j _ ↦ reducedPairWeight_nonneg hW bestBeam i j) hXY

private lemma segment_merge_castSucc {V : Type*} [Fintype V] {m₀ : ℕ}
    (label : V → Fin (m₀ + 2)) (i : Fin m₀) :
    SimpleGraph.segment (Fin.lastCases (Fin.last m₀) id ∘ label) i.castSucc =
      SimpleGraph.segment label i.castSucc.castSucc := by
  ext v; simp only [SimpleGraph.mem_segment_iff, Function.comp_apply]
  cases label v using Fin.lastCases with
  | last => simp [Fin.castSucc_ne_last, eq_comm]
  | cast j => simp [Fin.castSucc_inj]

private lemma segment_merge_last {V : Type*} [Fintype V] [DecidableEq V] {m₀ : ℕ}
    (label : V → Fin (m₀ + 2)) :
    SimpleGraph.segment (Fin.lastCases (Fin.last m₀) id ∘ label) (Fin.last m₀) =
      SimpleGraph.segment label (Fin.last m₀).castSucc ∪
        SimpleGraph.segment label (Fin.last (m₀ + 1)) := by
  ext v; simp only [Finset.mem_union, SimpleGraph.mem_segment_iff, Function.comp_apply]
  cases label v using Fin.lastCases with
  | last => simp
  | cast j =>
    simp only [Fin.lastCases_castSucc, id_eq, Fin.castSucc_inj]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hc ↦ False.elim (Fin.castSucc_ne_last j hc)⟩

private lemma sum_cut_merge_le {V : Type*} [Fintype V] [DecidableEq V] (cutFn : Finset V → ℝ)
    (hsub : ∀ X Y : Finset V, Disjoint X Y → cutFn (X ∪ Y) ≤ cutFn X + cutFn Y)
    {m₀ : ℕ} (label : V → Fin (m₀ + 2)) :
    ∑ m : Fin (m₀ + 1),
        cutFn (SimpleGraph.segment (Fin.lastCases (Fin.last m₀) id ∘ label) m) ≤
      ∑ m : Fin (m₀ + 2), cutFn (SimpleGraph.segment label m) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have htail := hsub _ _
    (SimpleGraph.disjoint_segment_of_ne label (Fin.castSucc_ne_last (Fin.last m₀)))
  have hinit : (∑ i : Fin m₀,
      cutFn (SimpleGraph.segment (Fin.lastCases (Fin.last m₀) id ∘ label) i.castSucc)) =
      ∑ i : Fin m₀, cutFn (SimpleGraph.segment label i.castSucc.castSucc) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg cutFn (segment_merge_castSucc label i)
  rw [hinit, segment_merge_last]; linarith

private lemma isBeamPartition_merge {m₀ : ℕ} {label : U ⊕ B → Fin (m₀ + 2)}
    (hpart : IsBeamPartition label) :
    IsBeamPartition (Fin.lastCases (Fin.last m₀) id ∘ label) := by
  rw [isBeamPartition_iff] at hpart ⊢
  intro m; obtain ⟨b, hb⟩ := hpart m.castSucc; exact ⟨b, by simp [hb]⟩

/-- Monotonicity of the optimal $M$-way mincut objective of $\mathcal{P}3$:
for nonnegative weights and $0 < M < M + 1 \le |B|$, merging two parts of an optimal
$(M + 1)$-partition produces an $M$-partition with no larger sumcut. -/
theorem mincut_monotone_P3 [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b)
    {M : ℕ} (hM : 0 < M) (hMB : M + 1 ≤ Fintype.card B) :
    optimalP3Cut W hM (Nat.le_of_succ_le hMB) ≤ optimalP3Cut W (Nat.succ_pos M) hMB := by
  classical
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  obtain ⟨label, hpart, heq⟩ := exists_isBeamPartition_eq_optimalP3Cut W (Nat.succ_pos _) hMB
  rw [heq]
  exact (optimalP3Cut_le_of_isBeamPartition W hM (Nat.le_of_succ_le hMB)
    (isBeamPartition_merge hpart)).trans (sum_cut_merge_le (bipartiteCut W)
      (fun _ _ h ↦ bipartiteCut_disjoint_union_le hW h) label)

private lemma exists_isProperCut_eq_optimalP4Cut [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    ∃ c : B → Fin M, SimpleGraph.IsProperCut c ∧
      optimalP4Cut W bestBeam hM hMB =
        ∑ m : Fin M, reducedCut W bestBeam (SimpleGraph.segment c m) := by
  let _ := Classical.decRel (⊤ : SimpleGraph B).Adj
  rw [optimalP4Cut_eq_optimalMinCut, SimpleGraph.optimalMinCut_def]
  obtain ⟨c, hmem, heq⟩ := Finset.exists_mem_eq_inf'
    ((SimpleGraph.properCuts_nonempty_iff hM).mpr hMB)
    fun c ↦ SimpleGraph.cutValue (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) c
  refine ⟨c, SimpleGraph.mem_properCuts_iff.mp hmem, ?_⟩
  rw [heq, SimpleGraph.two_mul_cutValue_eq_sum_cutBoundary]
  exact Finset.sum_congr rfl fun m _ ↦ (reducedCut_eq_cutBoundary W bestBeam _).symm

private lemma optimalP4Cut_le_of_isProperCut [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hM : 0 < M) (hMB : M ≤ Fintype.card B)
    {c : B → Fin M} (hprop : SimpleGraph.IsProperCut c) :
    optimalP4Cut W bestBeam hM hMB ≤
      ∑ m : Fin M, reducedCut W bestBeam (SimpleGraph.segment c m) := by
  let _ := Classical.decRel (⊤ : SimpleGraph B).Adj
  rw [optimalP4Cut_eq_optimalMinCut]
  have hmul := mul_le_mul_of_nonneg_left (SimpleGraph.optimalMinCut_le_of_isProperCut
    (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) hM hMB hprop) zero_le_two
  rw [SimpleGraph.two_mul_cutValue_eq_sum_cutBoundary] at hmul
  exact hmul.trans_eq
    (Finset.sum_congr rfl fun m _ ↦ (reducedCut_eq_cutBoundary W bestBeam _).symm)

private lemma isProperCut_merge {V : Type*} [Fintype V] {m₀ : ℕ} {c : V → Fin (m₀ + 2)}
    (hprop : SimpleGraph.IsProperCut c) :
    SimpleGraph.IsProperCut (Fin.lastCases (Fin.last m₀) id ∘ c) := by
  rw [SimpleGraph.isProperCut_iff_surjective] at hprop ⊢
  intro m; obtain ⟨v, hv⟩ := hprop m.castSucc; exact ⟨v, by simp [hv]⟩

/-- Monotonicity of the reduced-graph optimal $M$-way mincut objective of $\mathcal{P}4$. -/
theorem mincut_monotone_P4 [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b) (bestBeam : U → B)
    {M : ℕ} (hM : 0 < M) (hMB : M + 1 ≤ Fintype.card B) :
    optimalP4Cut W bestBeam hM (Nat.le_of_succ_le hMB) ≤
      optimalP4Cut W bestBeam (Nat.succ_pos M) hMB := by
  classical
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  obtain ⟨c, hprop, heq⟩ := exists_isProperCut_eq_optimalP4Cut W bestBeam (Nat.succ_pos _) hMB
  rw [heq]
  exact (optimalP4Cut_le_of_isProperCut W bestBeam hM (Nat.le_of_succ_le hMB)
    (isProperCut_merge hprop)).trans (sum_cut_merge_le (reducedCut W bestBeam)
      (fun _ _ h ↦ reducedCut_disjoint_union_le hW bestBeam h) c)

private lemma isBestBeamAligned_merge {m₀ : ℕ} {bestBeam : U → B}
    {label : U ⊕ B → Fin (m₀ + 2)} (halign : IsBestBeamAligned bestBeam label) :
    IsBestBeamAligned bestBeam (Fin.lastCases (Fin.last m₀) id ∘ label) := by
  rw [isBestBeamAligned_iff] at halign ⊢; intro u; simp [halign u]

/-- Monotonicity of the best-beam-aligned optimal $M$-way mincut objective. -/
theorem mincut_monotone_P3Aligned [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b) (bestBeam : U → B)
    {M : ℕ} (hM : 0 < M) (hMB : M + 1 ≤ Fintype.card B) :
    optimalP3AlignedCut W bestBeam hM (Nat.le_of_succ_le hMB) ≤
      optimalP3AlignedCut W bestBeam (Nat.succ_pos M) hMB := by
  classical
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  obtain ⟨label, hpart, halign, heq⟩ :=
    exists_alignedBeamPartition_eq_optimalP3AlignedCut W bestBeam (Nat.succ_pos _) hMB
  rw [heq]
  exact (optimalP3AlignedCut_le_of_aligned W bestBeam hM (Nat.le_of_succ_le hMB)
    (isBeamPartition_merge hpart) (isBestBeamAligned_merge halign)).trans
      (sum_cut_merge_le (bipartiteCut W) (fun _ _ h ↦ bipartiteCut_disjoint_union_le hW h) label)

private lemma real_mono_of_succ {N : ℕ} (f : ∀ M : ℕ, 0 < M → M ≤ N → ℝ)
    (hstep : ∀ M (hM : 0 < M) (hMB : M + 1 ≤ N),
      f M hM (Nat.le_of_succ_le hMB) ≤ f (M + 1) (Nat.succ_pos M) hMB)
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) (hM₂N : M₂ ≤ N) :
    f M₁ hM₁ (hM₁₂.trans hM₂N) ≤ f M₂ (lt_of_lt_of_le hM₁ hM₁₂) hM₂N := by
  induction M₂, hM₁₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (Nat.le_of_succ_le hM₂N)).trans (hstep k (lt_of_lt_of_le hM₁ hk) hM₂N)

/-- General monotonicity of `optimalP3Cut` for `M₁ ≤ M₂`. -/
theorem optimalP3Cut_mono [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b)
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) (hM₂B : M₂ ≤ Fintype.card B) :
    optimalP3Cut W hM₁ (hM₁₂.trans hM₂B) ≤
      optimalP3Cut W (lt_of_lt_of_le hM₁ hM₁₂) hM₂B :=
  real_mono_of_succ (fun _ ↦ optimalP3Cut W) (fun _ ↦ mincut_monotone_P3 hW) hM₁ hM₁₂ hM₂B

/-- General monotonicity of `optimalP4Cut` for `M₁ ≤ M₂`. -/
theorem optimalP4Cut_mono [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b) (bestBeam : U → B)
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) (hM₂B : M₂ ≤ Fintype.card B) :
    optimalP4Cut W bestBeam hM₁ (hM₁₂.trans hM₂B) ≤
      optimalP4Cut W bestBeam (lt_of_lt_of_le hM₁ hM₁₂) hM₂B :=
  real_mono_of_succ (fun _ ↦ optimalP4Cut W bestBeam)
    (fun _ ↦ mincut_monotone_P4 hW bestBeam) hM₁ hM₁₂ hM₂B

/-- General monotonicity of `optimalP3AlignedCut` for `M₁ ≤ M₂`. -/
theorem optimalP3AlignedCut_mono [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b) (bestBeam : U → B)
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) (hM₂B : M₂ ≤ Fintype.card B) :
    optimalP3AlignedCut W bestBeam hM₁ (hM₁₂.trans hM₂B) ≤
      optimalP3AlignedCut W bestBeam (lt_of_lt_of_le hM₁ hM₁₂) hM₂B :=
  real_mono_of_succ (fun _ ↦ optimalP3AlignedCut W bestBeam)
    (fun _ ↦ mincut_monotone_P3Aligned hW bestBeam) hM₁ hM₁₂ hM₂B

private lemma sum_bipartiteCut_finOne [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (label : U ⊕ B → Fin 1) :
    ∑ m : Fin 1, bipartiteCut W (SimpleGraph.segment label m) = 0 := by
  classical
  have hseg : SimpleGraph.segment label 0 = Finset.univ := by
    ext v; simp [Fin.eq_zero (label v)]
  rw [Fin.sum_univ_one, hseg, bipartiteCut_eq_matrix_sum]; simp

/-- For $M = 1$, the bipartite optimal mincut value vanishes identically. -/
theorem optimalP3Cut_one_eq_zero [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (h1 : 1 ≤ Fintype.card B) :
    optimalP3Cut W Nat.one_pos h1 = 0 := by
  rw [optimalP3Cut_def]; simp_rw [sum_bipartiteCut_finOne W]; exact Finset.inf'_const _ _

/-- For $M = 1$, the reduced-graph optimal mincut value vanishes identically. -/
theorem optimalP4Cut_one_eq_zero [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (h1 : 1 ≤ Fintype.card B) :
    optimalP4Cut W bestBeam Nat.one_pos h1 = 0 := by
  let _ := Classical.decRel (⊤ : SimpleGraph B).Adj
  have hzero : ∀ c : B → Fin 1,
      SimpleGraph.cutValue (⊤ : SimpleGraph B) (reducedPairWeight W bestBeam) c = 0 := fun c ↦ by
    have hempty : SimpleGraph.multiCutEdges (⊤ : SimpleGraph B) c = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro e he
      induction e using Sym2.inductionOn with | _ u v =>
        rw [SimpleGraph.mem_multiCutEdges_mk_iff] at he
        exact he.2 (Subsingleton.elim (c u) (c v))
    rw [SimpleGraph.cutValue_def, hempty, Finset.sum_empty]
  rw [optimalP4Cut_eq_optimalMinCut, SimpleGraph.optimalMinCut_def]
  simp_rw [hzero]; rw [Finset.inf'_const, mul_zero]

/-- For $M = 1$, the best-beam-aligned optimal mincut value vanishes identically. -/
theorem optimalP3AlignedCut_one_eq_zero [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (h1 : 1 ≤ Fintype.card B) :
    optimalP3AlignedCut W bestBeam Nat.one_pos h1 = 0 := by
  rw [optimalP3AlignedCut_def]; simp_rw [sum_bipartiteCut_finOne W]; exact Finset.inf'_const _ _

end MincutMonotonicity

/-! ### 2. Outer-Loop Problem $\mathcal{P}5$ and Equivalence with $\mathcal{P}2$ -/

section ProblemP5

variable {U B : Type*}

/-- Feasibility predicate for outer-loop problem $\mathcal{P}5$ at subnetwork count $M$. -/
noncomputable def IsP5Feasible [Fintype U] [Fintype B] (W : Matrix U B ℝ) (β R_th : ℝ)
    (M : ℕ) (hM : 0 < M) (hMB : M ≤ Fintype.card B) : Prop :=
  optimalP3Cut W hM hMB ≤ sumcutThreshold (Fintype.card U) β R_th

lemma isP5Feasible_def [Fintype U] [Fintype B] (W : Matrix U B ℝ) (β R_th : ℝ)
    (M : ℕ) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    IsP5Feasible W β R_th M hM hMB =
      (optimalP3Cut W hM hMB ≤ sumcutThreshold (Fintype.card U) β R_th) := by
  unfold IsP5Feasible; rfl

@[simp, grind =]
lemma isP5Feasible_iff [Fintype U] [Fintype B] (W : Matrix U B ℝ) (β R_th : ℝ)
    (M : ℕ) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    IsP5Feasible W β R_th M hM hMB ↔
      optimalP3Cut W hM hMB ≤ sumcutThreshold (Fintype.card U) β R_th := by
  unfold IsP5Feasible; exact Iff.rfl

/-- Problem $\mathcal{P}5$ feasibility is antitone in $M$ on $[1, |B|]$ for nonnegative
weights. -/
theorem isP5Feasible_antitone [Fintype U] [Fintype B] {W : Matrix U B ℝ}
    (hW : ∀ u b, 0 ≤ W u b) (β R_th : ℝ) {M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) (hM₂B : M₂ ≤ Fintype.card B)
    (hfeas : IsP5Feasible W β R_th M₂ (lt_of_lt_of_le hM₁ hM₁₂) hM₂B) :
    IsP5Feasible W β R_th M₁ hM₁ (hM₁₂.trans hM₂B) :=
  (optimalP3Cut_mono hW hM₁ hM₁₂ hM₂B).trans hfeas

/-- For $0 < M \le |B|$, $\mathcal{P}5$ feasibility at $M$ is equivalent to the existence of a
$\mathcal{P}2$-feasible $M$-partition. -/
theorem isP5Feasible_iff_exists_isP2Feasible [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (β R_th : ℝ) {M : ℕ} (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    IsP5Feasible W β R_th M hM hMB ↔
      ∃ label : U ⊕ B → Fin M, IsP2Feasible W β R_th label := by
  rw [isP5Feasible_iff]; constructor
  · intro hcut
    obtain ⟨label, hpart, heq⟩ := exists_isBeamPartition_eq_optimalP3Cut W hM hMB
    exact ⟨label, (isP2Feasible_iff W β R_th label).mpr ⟨hpart, heq ▸ hcut⟩⟩
  · rintro ⟨label, hfeas⟩
    obtain ⟨hpart, hcut⟩ := (isP2Feasible_iff W β R_th label).mp hfeas
    exact (optimalP3Cut_le_of_isBeamPartition W hM hMB hpart).trans hcut

/-- Optimal number of subnetworks in outer-loop problem $\mathcal{P}5$ over
$\{1, \dots, |B|\}$. -/
noncomputable def maxSubnetworksP5 [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (β R_th : ℝ) : ℕ :=
  let _ := Classical.decPred fun M : ℕ ↦
    ∃ (hM : 0 < M) (hMB : M ≤ Fintype.card B), IsP5Feasible W β R_th M hM hMB
  ((Finset.Icc 1 (Fintype.card B)).filter fun M : ℕ ↦
    ∃ (hM : 0 < M) (hMB : M ≤ Fintype.card B), IsP5Feasible W β R_th M hM hMB).sup id

lemma le_maxSubnetworksP5_of_feasible [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} {β R_th : ℝ} {M : ℕ}
    (hM : 0 < M) (hMB : M ≤ Fintype.card B) (hfeas : IsP5Feasible W β R_th M hM hMB) :
    M ≤ maxSubnetworksP5 W β R_th := by
  unfold maxSubnetworksP5; refine Finset.le_sup (f := id) ?_
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hM, hMB⟩, hM, hMB, hfeas⟩

lemma maxSubnetworksP5_le_card [Fintype U] [Fintype B] (W : Matrix U B ℝ) (β R_th : ℝ) :
    maxSubnetworksP5 W β R_th ≤ Fintype.card B := by
  unfold maxSubnetworksP5; refine Finset.sup_le fun M hM ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hM; exact hM.1.2

private lemma exists_mem_of_sup_Icc_pos {n : ℕ} (p : ℕ → Prop) (d : DecidablePred p)
    (hpos : 0 < (@Finset.filter ℕ p d (Finset.Icc 1 n)).sup id) :
    ∃ M ∈ Finset.Icc 1 n, p M ∧ (@Finset.filter ℕ p d (Finset.Icc 1 n)).sup id = M := by
  have hne : (@Finset.filter ℕ p d (Finset.Icc 1 n)).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h] at hpos; simp at hpos
  obtain ⟨M, hM, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  exact ⟨M, (Finset.mem_filter.mp hM).1, (Finset.mem_filter.mp hM).2, hsup⟩

lemma exists_isP5Feasible_of_maxSubnetworksP5_pos [Fintype U] [Fintype B]
    {W : Matrix U B ℝ} {β R_th : ℝ} (hpos : 0 < maxSubnetworksP5 W β R_th) :
    ∃ hMB : maxSubnetworksP5 W β R_th ≤ Fintype.card B,
      IsP5Feasible W β R_th (maxSubnetworksP5 W β R_th) hpos hMB := by
  unfold maxSubnetworksP5 at hpos ⊢; dsimp only at hpos ⊢
  obtain ⟨M, _, ⟨hM, hMB, hfeas⟩, hsup⟩ := exists_mem_of_sup_Icc_pos _ _ hpos
  subst hsup; exact ⟨hMB, hfeas⟩

/-- Exact equivalence between outer-loop problem $\mathcal{P}5$ and cut-constrained problem
$\mathcal{P}2$. -/
theorem maxSubnetworksP5_eq_maxSubnetworksP2 [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (β R_th : ℝ) :
    maxSubnetworksP5 W β R_th = maxSubnetworksP2 W β R_th := by
  refine le_antisymm ?_ ?_
  · by_cases hpos : 0 < maxSubnetworksP5 W β R_th
    · obtain ⟨hMB, hfeas⟩ := exists_isP5Feasible_of_maxSubnetworksP5_pos hpos
      obtain ⟨label, hP2⟩ := (isP5Feasible_iff_exists_isP2Feasible W β R_th hpos hMB).mp hfeas
      exact le_maxSubnetworksP2_of_feasible hMB hP2
    · rw [Nat.eq_zero_of_not_pos hpos]; exact Nat.zero_le _
  · by_cases hpos : 0 < maxSubnetworksP2 W β R_th
    · obtain ⟨label, hP2⟩ := exists_isP2Feasible_of_maxSubnetworksP2_pos hpos
      have hMB := maxSubnetworksP2_le_card W β R_th
      exact le_maxSubnetworksP5_of_feasible hpos hMB
        ((isP5Feasible_iff_exists_isP2Feasible W β R_th hpos hMB).mpr ⟨label, hP2⟩)
    · rw [Nat.eq_zero_of_not_pos hpos]; exact Nat.zero_le _

private lemma reducedCut_segment_expand [Fintype U] [Fintype B] [DecidableEq B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (c : B → Fin M) (m : Fin M) :
    reducedCut W bestBeam (SimpleGraph.segment c m) =
      (∑ i ∈ Finset.univ.filter fun i : B ↦ c i = m,
          ∑ u ∈ Finset.univ.filter fun u : U ↦ bestBeam u = i,
            ∑ j ∈ Finset.univ.filter fun j : B ↦ c j ≠ m, W u j) +
        (∑ i ∈ Finset.univ.filter fun i : B ↦ c i = m,
          ∑ j ∈ Finset.univ.filter fun j : B ↦ c j ≠ m,
            ∑ u ∈ Finset.univ.filter fun u : U ↦ bestBeam u = j, W u i) := by
  let _ := Classical.decRel (⊤ : SimpleGraph B).Adj
  rw [reducedCut_eq_cutBoundary, SimpleGraph.cutBoundary_eq_sum_neighborFinset]
  have hseg : SimpleGraph.segment c m = Finset.univ.filter fun i : B ↦ c i = m := by
    ext i; simp [SimpleGraph.mem_segment_iff]
  have hneigh : ∀ i : B, c i = m →
      ((⊤ : SimpleGraph B).neighborFinset i).filter (· ∉ SimpleGraph.segment c m) =
        Finset.univ.filter fun j : B ↦ c j ≠ m := fun i hci ↦ by
    ext j
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, top_adj, Finset.mem_univ,
      true_and, SimpleGraph.mem_segment_iff]
    exact ⟨fun h ↦ h.2, fun hcj ↦ ⟨fun hij ↦ hcj (hij ▸ hci), hcj⟩⟩
  have hmega : ∀ i : B,
      meganodeUsers bestBeam i = Finset.univ.filter fun u : U ↦ bestBeam u = i :=
    fun i ↦ by ext u; simp [mem_meganodeUsers_iff]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr hseg fun i hi ↦ ?_
  have hci : c i = m := (Finset.mem_filter.mp hi).2
  rw [Finset.sum_congr (hneigh i hci) fun j hj ↦ by
    have hij : i ≠ j := fun h ↦ (Finset.mem_filter.mp hj).2 (h ▸ hci)
    rw [reducedPairWeight_mk, reducedWeightMatrix_of_ne W bestBeam hij]]
  rw [Finset.sum_add_distrib, Finset.sum_comm]; simp_rw [hmega]

private lemma sum_filter_bestBeam {U B : Type*} [Fintype U] [Fintype B] [DecidableEq B]
    (bestBeam : U → B) (P : B → Prop) [DecidablePred P] {R : Type*} [AddCommMonoid R]
    (f : U → R) :
    (∑ i ∈ Finset.univ.filter P, ∑ u ∈ Finset.univ.filter fun u : U ↦ bestBeam u = i, f u) =
      ∑ u ∈ Finset.univ.filter fun u : U ↦ P (bestBeam u), f u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := bestBeam)
    (s := Finset.univ.filter fun u : U ↦ P (bestBeam u)) (t := Finset.univ.filter P)
    (fun u hu ↦ by simpa using hu)]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  have hPi : P i := (Finset.mem_filter.mp hi).2
  ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h ▸ hPi, h⟩, fun h ↦ h.2⟩

private lemma bipartiteCut_segment_liftCutLabel [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (c : B → Fin M) (m : Fin M) :
    bipartiteCut W (SimpleGraph.segment (liftCutLabel bestBeam c) m) =
      reducedCut W bestBeam (SimpleGraph.segment c m) := by
  let _ := Classical.decEq U; let _ := Classical.decEq B
  rw [bipartiteCut_eq_bipartite_sums, reducedCut_segment_expand]
  congr 1
  · rw [sum_filter_bestBeam bestBeam (fun i ↦ c i = m)
      (fun u ↦ ∑ j ∈ Finset.univ.filter fun j : B ↦ c j ≠ m, W u j)]
    exact Finset.sum_congr (by ext u; simp [SimpleGraph.mem_segment_iff]) fun u _ ↦
      Finset.sum_congr (by ext b; simp [SimpleGraph.mem_segment_iff]) fun _ _ ↦ rfl
  · refine Finset.sum_congr (by ext b; simp [SimpleGraph.mem_segment_iff]) fun i _ ↦ ?_
    rw [sum_filter_bestBeam bestBeam (fun j ↦ c j ≠ m) (fun u ↦ W u i)]
    exact Finset.sum_congr (by ext u; simp [SimpleGraph.mem_segment_iff]) fun _ _ ↦ rfl

private lemma optimalP3Cut_le_optimalP4Cut_aux [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) {M : ℕ} (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    optimalP3Cut W hM hMB ≤ optimalP4Cut W bestBeam hM hMB := by
  obtain ⟨c, hprop, heq⟩ := exists_isProperCut_eq_optimalP4Cut W bestBeam hM hMB
  rw [heq]
  have hpart : IsBeamPartition (liftCutLabel bestBeam c) := by
    rw [isBeamPartition_iff]; intro m
    obtain ⟨b, hb⟩ := (SimpleGraph.isProperCut_iff_surjective c).mp hprop m
    exact ⟨b, by simp [hb]⟩
  exact (optimalP3Cut_le_of_isBeamPartition W hM hMB hpart).trans_eq
    (Finset.sum_congr rfl fun m _ ↦ bipartiteCut_segment_liftCutLabel W bestBeam c m)

/-- Feasibility predicate for the reduced-graph outer-loop problem using `optimalP4Cut`. -/
noncomputable def IsP5ReducedFeasible [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (β R_th : ℝ)
    (M : ℕ) (hM : 0 < M) (hMB : M ≤ Fintype.card B) : Prop :=
  optimalP4Cut W bestBeam hM hMB ≤ sumcutThreshold (Fintype.card U) β R_th

@[simp, grind =]
lemma isP5ReducedFeasible_iff [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (β R_th : ℝ)
    (M : ℕ) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    IsP5ReducedFeasible W bestBeam β R_th M hM hMB ↔
      optimalP4Cut W bestBeam hM hMB ≤ sumcutThreshold (Fintype.card U) β R_th := by
  unfold IsP5ReducedFeasible; exact Iff.rfl

/-- Optimal subnetwork count obtained from the reduced-graph mincut objective $\mathcal{P}4$. -/
noncomputable def maxSubnetworksP5Reduced [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (β R_th : ℝ) : ℕ :=
  let _ := Classical.decPred fun M : ℕ ↦
    ∃ (hM : 0 < M) (hMB : M ≤ Fintype.card B),
      IsP5ReducedFeasible W bestBeam β R_th M hM hMB
  ((Finset.Icc 1 (Fintype.card B)).filter fun M : ℕ ↦
    ∃ (hM : 0 < M) (hMB : M ≤ Fintype.card B),
      IsP5ReducedFeasible W bestBeam β R_th M hM hMB).sup id

/-- The reduced-graph outer-loop maximum subnetwork count never exceeds `maxSubnetworksP5`. -/
theorem maxSubnetworksP5Reduced_le_maxSubnetworksP5 [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (bestBeam : U → B) (β R_th : ℝ) :
    maxSubnetworksP5Reduced W bestBeam β R_th ≤ maxSubnetworksP5 W β R_th := by
  unfold maxSubnetworksP5Reduced; refine Finset.sup_le fun M hM ↦ ?_
  simp only [Finset.mem_filter] at hM
  obtain ⟨_, hMpos, hMB, hred⟩ := hM
  exact le_maxSubnetworksP5_of_feasible hMpos hMB
    ((optimalP3Cut_le_optimalP4Cut_aux W bestBeam hMpos hMB).trans
      ((isP5ReducedFeasible_iff W bestBeam β R_th M hMpos hMB).mp hred))

end ProblemP5

/-! ### 3. Algorithm 1 Binary Search and Complexity Analysis -/

section BinarySearchAlgorithm

variable {U B : Type*}

/-- Outer-loop binary search recursion from RC-NetDecomp (`while lo < hi - 1`). -/
def rcNetDecompBinarySearchLoop (feasible : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if _ : lo < hi - 1 then
    let mid := (lo + hi) / 2
    if feasible mid then rcNetDecompBinarySearchLoop feasible mid hi
    else rcNetDecompBinarySearchLoop feasible lo mid
  else lo
termination_by hi - lo
decreasing_by all_goals omega

lemma rcNetDecompBinarySearchLoop_of_not_lt (feasible : ℕ → Bool) {lo hi : ℕ}
    (h : ¬ lo < hi - 1) : rcNetDecompBinarySearchLoop feasible lo hi = lo := by
  (conv_lhs => rw [rcNetDecompBinarySearchLoop]); split_ifs; simp_all

lemma rcNetDecompBinarySearchLoop_step_true (feasible : ℕ → Bool) {lo hi : ℕ}
    (h : lo < hi - 1) (hmid : feasible ((lo + hi) / 2) = true) :
    rcNetDecompBinarySearchLoop feasible lo hi =
      rcNetDecompBinarySearchLoop feasible ((lo + hi) / 2) hi := by
  (conv_lhs => rw [rcNetDecompBinarySearchLoop]); split_ifs; simp_all

lemma rcNetDecompBinarySearchLoop_step_false (feasible : ℕ → Bool) {lo hi : ℕ}
    (h : lo < hi - 1) (hmid : feasible ((lo + hi) / 2) = false) :
    rcNetDecompBinarySearchLoop feasible lo hi =
      rcNetDecompBinarySearchLoop feasible lo ((lo + hi) / 2) := by
  (conv_lhs => rw [rcNetDecompBinarySearchLoop]); split_ifs; simp_all

/-- Outer-loop binary search initialized at `min = 1`, `max = N + 1`. -/
def rcNetDecompBinarySearch (feasible : ℕ → Bool) (N : ℕ) : ℕ :=
  rcNetDecompBinarySearchLoop feasible 1 (N + 1)

lemma rcNetDecompBinarySearch_def (feasible : ℕ → Bool) (N : ℕ) :
    rcNetDecompBinarySearch feasible N = rcNetDecompBinarySearchLoop feasible 1 (N + 1) := by
  unfold rcNetDecompBinarySearch; rfl

private lemma rcNetDecompBinarySearchLoop_invariant (feasible : ℕ → Bool) (N : ℕ)
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → feasible b = true → feasible a = true) :
    ∀ (d lo hi : ℕ), hi - lo = d → 1 ≤ lo → lo < hi → hi ≤ N + 1 →
      feasible lo = true → (∀ m, hi ≤ m → m ≤ N → feasible m = false) →
      let r := rcNetDecompBinarySearchLoop feasible lo hi
      (1 ≤ r ∧ r ≤ N) ∧ feasible r = true ∧
        (∀ m, 1 ≤ m → m ≤ N → feasible m = true → m ≤ r) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hi hd hlo hlt hhi hfloh hup
    by_cases hstep : lo < hi - 1
    · set mid := (lo + hi) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      cases hfm : feasible mid
      · rw [rcNetDecompBinarySearchLoop_step_false feasible hstep hfm]
        refine ih (mid - lo) (by omega) lo mid rfl hlo hmid_lo (by omega) hfloh fun m hm hmN ↦ ?_
        by_contra hmt
        have := hanti mid m (by omega) hm hmN (Bool.eq_true_of_not_eq_false hmt)
        simp [hfm] at this
      · rw [rcNetDecompBinarySearchLoop_step_true feasible hstep hfm]
        exact ih (hi - mid) (by omega) mid hi rfl (by omega) hmid_hi hhi hfm hup
    · rw [rcNetDecompBinarySearchLoop_of_not_lt feasible hstep]
      refine ⟨⟨hlo, by omega⟩, hfloh, fun m _ hmN hmtrue ↦ ?_⟩
      by_contra hltm; have := hup m (by omega) hmN; simp [hmtrue] at this

/-- Correctness of the RC-NetDecomp binary search for any antitone feasibility predicate on
`[1, N]` with `feasible 1 = true`. -/
theorem rcNetDecompBinarySearch_correct (feasible : ℕ → Bool) {N : ℕ} (hN : 0 < N)
    (h1 : feasible 1 = true)
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → feasible b = true → feasible a = true) :
    (1 ≤ rcNetDecompBinarySearch feasible N ∧ rcNetDecompBinarySearch feasible N ≤ N) ∧
      feasible (rcNetDecompBinarySearch feasible N) = true ∧
      (∀ m, 1 ≤ m → m ≤ N → feasible m = true → m ≤ rcNetDecompBinarySearch feasible N) := by
  rw [rcNetDecompBinarySearch_def]
  exact rcNetDecompBinarySearchLoop_invariant feasible N hanti N 1 (N + 1)
    (by omega) le_rfl (by omega) le_rfl h1 (fun m hm hmN ↦ by omega)

/-- Exact iteration count of `rcNetDecompBinarySearchLoop` starting from `(lo, hi)`. -/
def rcNetDecompBinarySearchSteps (feasible : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if _ : lo < hi - 1 then
    let mid := (lo + hi) / 2
    if feasible mid then rcNetDecompBinarySearchSteps feasible mid hi + 1
    else rcNetDecompBinarySearchSteps feasible lo mid + 1
  else 0
termination_by hi - lo
decreasing_by all_goals omega

lemma rcNetDecompBinarySearchSteps_of_not_lt (feasible : ℕ → Bool) {lo hi : ℕ}
    (h : ¬ lo < hi - 1) : rcNetDecompBinarySearchSteps feasible lo hi = 0 := by
  (conv_lhs => rw [rcNetDecompBinarySearchSteps]); split_ifs; simp_all

lemma rcNetDecompBinarySearchSteps_step_true (feasible : ℕ → Bool) {lo hi : ℕ}
    (h : lo < hi - 1) (hmid : feasible ((lo + hi) / 2) = true) :
    rcNetDecompBinarySearchSteps feasible lo hi =
      rcNetDecompBinarySearchSteps feasible ((lo + hi) / 2) hi + 1 := by
  (conv_lhs => rw [rcNetDecompBinarySearchSteps]); split_ifs; simp_all

lemma rcNetDecompBinarySearchSteps_step_false (feasible : ℕ → Bool) {lo hi : ℕ}
    (h : lo < hi - 1) (hmid : feasible ((lo + hi) / 2) = false) :
    rcNetDecompBinarySearchSteps feasible lo hi =
      rcNetDecompBinarySearchSteps feasible lo ((lo + hi) / 2) + 1 := by
  (conv_lhs => rw [rcNetDecompBinarySearchSteps]); split_ifs; simp_all

/-- General iteration bound:
`rcNetDecompBinarySearchSteps feasible lo hi ≤ Nat.clog 2 (hi - lo)`. -/
theorem rcNetDecompBinarySearchLoop_steps_le (feasible : ℕ → Bool) (lo hi : ℕ) :
    rcNetDecompBinarySearchSteps feasible lo hi ≤ Nat.clog 2 (hi - lo) := by
  have hgen : ∀ d lo hi : ℕ, hi - lo = d →
      rcNetDecompBinarySearchSteps feasible lo hi ≤ Nat.clog 2 (hi - lo) := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro lo hi hd
      by_cases hstep : lo < hi - 1
      · set mid := (lo + hi) / 2
        rw [show Nat.clog 2 (hi - lo) = Nat.clog 2 ((hi - lo + 1) / 2) + 1 by
          simpa using Nat.clog_of_two_le (by decide : 1 < 2) (by omega : 2 ≤ hi - lo)]
        cases hfm : feasible mid
        · rw [rcNetDecompBinarySearchSteps_step_false feasible hstep hfm]
          exact Nat.add_le_add_right
            ((ih (mid - lo) (by omega) lo mid rfl).trans (Nat.clog_mono_right 2 (by omega))) 1
        · rw [rcNetDecompBinarySearchSteps_step_true feasible hstep hfm]
          have hih := ih (hi - mid) (by omega) mid hi rfl
          rw [show hi - mid = (hi - lo + 1) / 2 by omega] at hih
          exact Nat.add_le_add_right hih 1
      · rw [rcNetDecompBinarySearchSteps_of_not_lt feasible hstep]; exact Nat.zero_le _
  exact hgen (hi - lo) lo hi rfl

/-- Outer-loop binary search iteration bound from initialization `(1, N + 1)`:
at most `Nat.clog 2 N` steps. -/
theorem rcNetDecompBinarySearch_steps_le (feasible : ℕ → Bool) (N : ℕ) :
    rcNetDecompBinarySearchSteps feasible 1 (N + 1) ≤ Nat.clog 2 N := by
  simpa using rcNetDecompBinarySearchLoop_steps_le feasible 1 (N + 1)

/-- Boolean feasibility oracle testing the $\mathcal{P}5$ sumcut condition at subnetwork count
$M$. -/
noncomputable def p5FeasibleBool [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (β R_th : ℝ) (M : ℕ) : Bool := by
  classical
  exact if h : 0 < M ∧ M ≤ Fintype.card B then
    decide (optimalP3Cut W h.1 h.2 ≤ sumcutThreshold (Fintype.card U) β R_th)
  else false

lemma p5FeasibleBool_eq_true_iff [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (β R_th : ℝ) (M : ℕ) :
    p5FeasibleBool W β R_th M = true ↔
      ∃ h : 0 < M ∧ M ≤ Fintype.card B, IsP5Feasible W β R_th M h.1 h.2 := by
  classical
  unfold p5FeasibleBool; split_ifs with h <;> simp [h, isP5Feasible_iff]

lemma p5FeasibleBool_of_pos_of_le [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (β R_th : ℝ) {M : ℕ} (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    p5FeasibleBool W β R_th M = true ↔ IsP5Feasible W β R_th M hM hMB := by
  rw [p5FeasibleBool_eq_true_iff]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨hM, hMB⟩, h⟩⟩

/-- When `0 < R_th` and `R_th ≤ log₂(1 + K / β)`, the sumcut threshold is nonnegative. -/
theorem sumcutThreshold_nonneg_of_le_logb {K : ℕ} {β R_th : ℝ}
    (hβ : 0 < β) (hRpos : 0 < R_th) (hR : R_th ≤ Real.logb 2 (1 + (K : ℝ) / β)) :
    0 ≤ sumcutThreshold K β R_th := by
  rw [sumcutThreshold_def]
  have hpow1 : (1 : ℝ) < (2 : ℝ) ^ R_th := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hRpos
  have hdenom : 0 < (2 : ℝ) ^ R_th - 1 := sub_pos.mpr hpow1
  have hpowle : (2 : ℝ) ^ R_th ≤ 1 + (K : ℝ) / β := by
    have hmon := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hR
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hmon
  have hmul : β * ((2 : ℝ) ^ R_th - 1) ≤ (K : ℝ) := by
    nlinarith [(le_div_iff₀ hβ).mp (by linarith : (2 : ℝ) ^ R_th - 1 ≤ (K : ℝ) / β)]
  rw [sub_nonneg, le_div_iff₀ hdenom]; linarith

/-- Instantiating Algorithm 1 binary search on the exact $\mathcal{P}5$ feasibility oracle
computes `maxSubnetworksP5` exactly whenever $M = 1$ is feasible. -/
theorem rcNetDecomp_exact_eq_maxSubnetworksP5 [Fintype U] [Fintype B] [Nonempty B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b) {β R_th : ℝ}
    (hth : 0 ≤ sumcutThreshold (Fintype.card U) β R_th) :
    rcNetDecompBinarySearch (p5FeasibleBool W β R_th) (Fintype.card B) =
      maxSubnetworksP5 W β R_th := by
  have hN : 0 < Fintype.card B := Fintype.card_pos
  have h1 : p5FeasibleBool W β R_th 1 = true := by
    rw [p5FeasibleBool_of_pos_of_le W β R_th Nat.one_pos hN, isP5Feasible_iff,
      optimalP3Cut_one_eq_zero]
    exact hth
  have hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ Fintype.card B →
      p5FeasibleBool W β R_th b = true → p5FeasibleBool W β R_th a = true :=
    fun a b ha hab hbB hfb ↦ by
      rw [p5FeasibleBool_of_pos_of_le W β R_th (lt_of_lt_of_le Nat.one_pos (ha.trans hab)) hbB]
        at hfb
      rw [p5FeasibleBool_of_pos_of_le W β R_th ha (hab.trans hbB)]
      exact isP5Feasible_antitone hW β R_th ha hab hbB hfb
  obtain ⟨⟨hres1, hresB⟩, hresT, hmax⟩ :=
    rcNetDecompBinarySearch_correct (p5FeasibleBool W β R_th) hN h1 hanti
  have hresP5 := (p5FeasibleBool_of_pos_of_le W β R_th hres1 hresB).mp hresT
  refine le_antisymm (le_maxSubnetworksP5_of_feasible hres1 hresB hresP5) ?_
  have hpos := lt_of_lt_of_le hres1 (le_maxSubnetworksP5_of_feasible hres1 hresB hresP5)
  obtain ⟨hMB, hP5⟩ := exists_isP5Feasible_of_maxSubnetworksP5_pos hpos
  exact hmax _ hpos hMB ((p5FeasibleBool_of_pos_of_le W β R_th hpos hMB).mpr hP5)

/-- Exact $\mathcal{P}5$ binary search also computes `maxSubnetworksP2`. -/
theorem rcNetDecomp_exact_eq_maxSubnetworksP2 [Fintype U] [Fintype B] [Nonempty B]
    {W : Matrix U B ℝ} (hW : ∀ u b, 0 ≤ W u b) {β R_th : ℝ}
    (hth : 0 ≤ sumcutThreshold (Fintype.card U) β R_th) :
    rcNetDecompBinarySearch (p5FeasibleBool W β R_th) (Fintype.card B) =
      maxSubnetworksP2 W β R_th :=
  (rcNetDecomp_exact_eq_maxSubnetworksP5 hW hth).trans
    (maxSubnetworksP5_eq_maxSubnetworksP2 W β R_th)

/-- Meganode contraction reduces the number of graph vertices from $K + N$ to $N$. -/
theorem reducedGraph_card_le_bipartite (U B : Type*) [Fintype U] [Fintype B] :
    Fintype.card B ≤ Fintype.card (U ⊕ B) := by
  rw [Fintype.card_sum]; exact Nat.le_add_left _ _

/-- When the user set is nonempty, the reduced graph has strictly fewer vertices than the
original bipartite graph ($N < K + N$). -/
theorem reducedGraph_card_lt_bipartite (U B : Type*) [Fintype U] [Fintype B] [Nonempty U] :
    Fintype.card B < Fintype.card (U ⊕ B) := by
  rw [Fintype.card_sum]; exact Nat.lt_add_of_pos_left Fintype.card_pos

end BinarySearchAlgorithm

/-! ### 4. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Concrete multi-AP (`L = 2`, 2 beams per AP), multi-user (`U = Fin 3`, `B = Fin 4`) network
witnessing non-vacuity of channel gains, best-beam assignment, nontrivial decomposition
($M \ge 2$) for both $\mathcal{P}2$ and $\mathcal{P}1$, repaired $\mathcal{P}3$-aligned vs.
$\mathcal{P}4$ equality, Laplacian positive semidefiniteness, $\mathcal{P}5 = \mathcal{P}2$, and
logarithmic-time exact binary search. -/
theorem joint_nonvacuity_witness :
    let beamsPerAP : Fin 2 → ℕ := ![2, 2]
    let g : Fin 3 → Fin 4 → ℂ :=
      ![![1, 1 / 4, 1 / 4, 1 / 4],
        ![Complex.I, 1 / 4, 1 / 4, 1 / 4],
        ![1 / 4, 1 / 4, (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I, 1 / 4]]
    let bestBeam : Fin 3 → Fin 4 := ![0, 0, 2]
    let W := normalizedWeight g bestBeam
    let β := noiseTerm 1 (1 / 10) g bestBeam
    let h2 : 0 < 2 := by decide
    let h2B : 2 ≤ Fintype.card (Fin 4) := by decide
    totalBeams beamsPerAP = Fintype.card (Fin 4) ∧
      (∀ u b, g u b ≠ 0) ∧
      IsBestBeam g bestBeam ∧
      (0 : ℝ) < (1 / 2 : ℝ) ∧
      2 ≤ maxSubnetworksP2 W β (1 / 2) ∧
      2 ≤ maxSubnetworksP1 1 (1 / 10) g bestBeam (1 / 2) ∧
      optimalP3AlignedCut W bestBeam h2 h2B = optimalP4Cut W bestBeam h2 h2B ∧
      (reducedLaplacian W bestBeam).PosSemidef ∧
      maxSubnetworksP5 W β (1 / 2) = maxSubnetworksP2 W β (1 / 2) ∧
      rcNetDecompBinarySearch (p5FeasibleBool W β (1 / 2)) (Fintype.card (Fin 4)) =
        maxSubnetworksP5 W β (1 / 2) ∧
      rcNetDecompBinarySearchSteps (p5FeasibleBool W β (1 / 2)) 1 (Fintype.card (Fin 4) + 1) ≤
        Nat.clog 2 4 ∧
      Nat.clog 2 4 = 2 := by
  intro beamsPerAP g bestBeam W β h2 h2B
  have htot : totalBeams beamsPerAP = Fintype.card (Fin 4) := by
    rw [totalBeams_def]; simp [beamsPerAP]
  have hgnz : ∀ u b, g u b ≠ 0 := fun u b ↦ by
    fin_cases u <;> fin_cases b <;> norm_num [g, Complex.ext_iff]
  have hnorm_sq : ∀ u b, ‖g u b‖ ^ 2 = if b = bestBeam u then 1 else 1 / 16 := fun u b ↦ by
    fin_cases u <;> fin_cases b <;>
      simp [g, bestBeam, Complex.sq_norm, Complex.normSq_apply] <;> norm_num
  have hnorm_best : ∀ u : Fin 3, ‖g u (bestBeam u)‖ ^ 2 = 1 := fun u ↦ by
    simp [hnorm_sq u (bestBeam u)]
  have hbest : IsBestBeam g bestBeam := by
    rw [isBestBeam_iff]; intro u b; rw [hnorm_best u, hnorm_sq u b]; split_ifs <;> norm_num
  have hβ : β = 3 / 10 := by
    dsimp [β]; rw [noiseTerm_def, Fin.sum_univ_three]; simp only [hnorm_best]; norm_num
  have hth_gt : (27 / 5 : ℝ) < sumcutThreshold (Fintype.card (Fin 3)) β (1 / 2) := by
    rw [sumcutThreshold_def, Fintype.card_fin, hβ]
    have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 1 / 2)
    have hpow_lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
    have hdiv_gt : (6 : ℝ) < 2 * (3 : ℝ) / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) :=
      (lt_div_iff₀ (sub_pos.mpr hpow_gt)).mpr (by linarith)
    linarith
  let label : Fin 3 ⊕ Fin 4 → Fin 2 := Sum.elim ![0, 0, 1] ![0, 0, 1, 1]
  have hpart : IsBeamPartition label := by
    rw [isBeamPartition_iff]; intro m; fin_cases m <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]
  have hcut_val : ∑ m : Fin 2, bipartiteCut W (SimpleGraph.segment label m) = 3 / 4 := by
    rw [sum_bipartiteCut_eq_two_mul_sum]
    have hW_val : ∀ (u : Fin 3) (b : Fin 4), W u b = if b = bestBeam u then 1 else 1 / 16 := by
      intro u b; dsimp [W]; rw [normalizedWeight_apply, hnorm_best u, hnorm_sq u b, div_one]
    have hli : ∀ u : Fin 3, label (.inl u) = if u = 2 then 1 else 0 := by decide
    have hlr : ∀ b : Fin 4, label (.inr b) = if b.1 < 2 then 0 else 1 := by decide
    simp only [Finset.sum_filter]; rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_four, hW_val, hli, hlr]; norm_num [bestBeam, Fin.ext_iff]
  have hP2 : IsP2Feasible W β (1 / 2) label := (isP2Feasible_iff _ _ _ _).mpr ⟨hpart, by linarith⟩
  have hP2_ge : 2 ≤ maxSubnetworksP2 W β (1 / 2) :=
    le_maxSubnetworksP2_of_feasible h2B hP2
  have hP1_ge : 2 ≤ maxSubnetworksP1 1 (1 / 10) g bestBeam (1 / 2) :=
    hP2_ge.trans (maxSubnetworksP2_le_maxSubnetworksP1 (by norm_num) (by norm_num)
      (fun u ↦ hgnz u (bestBeam u)) (by norm_num))
  exact ⟨htot, hgnz, hbest, by norm_num, hP2_ge, hP1_ge,
    optimalP3AlignedCut_eq_optimalP4Cut W bestBeam h2 h2B,
    posSemidef_reducedLaplacian (normalizedWeight_nonneg g bestBeam) bestBeam,
    maxSubnetworksP5_eq_maxSubnetworksP2 W β (1 / 2),
    rcNetDecomp_exact_eq_maxSubnetworksP5 (normalizedWeight_nonneg g bestBeam) (by linarith),
    rcNetDecompBinarySearch_steps_le (p5FeasibleBool W β (1 / 2)) (Fintype.card (Fin 4)),
    by decide⟩

end NonVacuity

end Papers.arxiv_2207_11641
