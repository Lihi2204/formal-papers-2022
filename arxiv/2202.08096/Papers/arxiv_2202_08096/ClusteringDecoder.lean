module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Xie, Yongpeng Wu, Jianping An,
   Junyuan Gao, Wenjun Zhang, Chengwen Xing, Kai-Kit Wong, Chengshan Xiao, "Massive Unsourced
   Random Access: Exploiting Angular Domain Sparsity", arXiv:2202.08096 (v1),
   https://arxiv.org/abs/2202.08096. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Probability.RandomAssignment.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Clustering-Based Decoding for Uncoupled Unsourced Random Access

This module formalizes Section V (slot-balanced $K$-means clustering decoder, codeword collision
resolution, and convergence analysis) and Section VI.B (misdetection probability, false-alarm rate,
total error rate, and spectral efficiency) of Xie et al., *"Massive Unsourced Random Access:
Exploiting Angular Domain Sparsity"*, `arXiv:2202.08096v1`, under standard Lean axioms.

## Main declarations

- **Slot-balanced constrained clustering (§V.A)**: `IsSlotBalancedPartition`,
  `slotAssignmentCluster`, `isSlotBalancedPartition_of_perm`,
  `isSlotBalancedPartition_iff_exists_perm`.
- **Per-slot assignment LP and Birkhoff relaxation (§V.A)**: `slotCostMatrix`, `slotSqCostMatrix`,
  `slotAssignment_eq_birkhoff`, `exists_permMatrix_slotAssignment_eq`,
  `slotSqAssignment_minimizes_partitionWCSS`.
- **Sequential centroid recursion and WCSS optimality (§V.A)**: `seqCentroidUpdate`,
  `seqCentroidFold`, `seqCentroidUpdate_fold_eq_average`, `seqCentroidUpdate_fold_eq_centroid`,
  `seqCentroidUpdate_fold_minimizes_clusterWCSS`.
- **Codeword collision resolution and energy-mask update (§V.B)**: `inferredActiveCount`,
  `paddedCostMatrix`, `IsEnergySupportMask`, `applyDiagMask`, `maskCentroidUpdate`,
  `energy_retention_of_isEnergySupportMask`.
- **Ordered-stopping counterexample and repaired batch convergence (§V.C)**: `alg2Round`,
  `alg2Iter`, `alg2_ordered_stopping_period_two_counterexample`,
  `unlabeled_set_stabilizes_counterexample`, `batchSlotBalancedStep`,
  `batchSlotBalancedStep_wcss_descent`, `batchSlotBalancedStep_finite_termination`.
- **Error rates and spectral efficiency (§VI.B)**: `misdetectionProb`, `falseAlarmRate`,
  `falseAlarmProb`, `totalErrorRate`, `spectralEfficiency`, `spectralEfficiency_benchmark`.

## Source correspondence (`text.tex`, v1)

- §V.A (Constraints I and II): `IsSlotBalancedPartition`, `slotAssignmentCluster`,
  `isSlotBalancedPartition_of_perm`.
- §V.A, Eq. `(dis)` (per-slot assignment LP & Birkhoff relaxation): `slotCostMatrix`,
  `slotAssignment_eq_birkhoff`, `exists_permMatrix_slotAssignment_eq`, `slotSqCostMatrix`,
  `slotSqAssignment_minimizes_partitionWCSS`.
- §V.A, Eq. `(c1)` (sequential centroid update): `seqCentroidUpdate`, `seqCentroidFold`,
  `seqCentroidUpdate_fold_eq_average`, `seqCentroidUpdate_fold_eq_centroid`,
  `seqCentroidUpdate_fold_minimizes_clusterWCSS`.
- §V.B, Algorithm 2 lines 6–15 & Eq. `(c2)` (collision padding & energy-mask update):
  `inferredActiveCount`, `paddedCostMatrix`, `IsEnergySupportMask`, `applyDiagMask`,
  `maskCentroidUpdate`, `energy_retention_of_isEnergySupportMask`.
- §V.C, Algorithm 2 line 17 (stopping criterion & convergence): `alg2Round`, `alg2Iter`,
  `alg2_ordered_stopping_period_two_counterexample`, `unlabeled_set_stabilizes_counterexample`,
  `batchSlotBalancedStep`, `batchSlotBalancedStep_wcss_descent`,
  `batchSlotBalancedStep_finite_termination`.
- §VI.B, Eq. `(Pe)` & spectral efficiency: `misdetectionProb`, `falseAlarmRate`, `falseAlarmProb`,
  `totalErrorRate`, `spectralEfficiency`, `spectralEfficiency_benchmark`.

## Formalization Notes

- **Section V.C, Algorithm 2 line 17 (`arXiv:2202.08096v1`)**: Algorithm 2 iterates sequentially
  through slots $s = 1, \dots, S$ updating ordered centroids $\mathbf{c}_{k'}^{t, s}$ via `(c1)`
  and terminates when the ordered tuple satisfies $\mathbf{C}^{t, S} = \mathbf{C}^{t-1, S}$.
  On the explicit 3-slot, 2-user, 2-dimensional dataset `ceSlots` initialized at `ceInit`, the
  optimal matching in `(dis)` is strictly unique at every slot of every round $t \ge 1$, yet the
  ordered centroid tuple enters a strict 2-cycle $\mathbf{C}^{2k-1, 3} \ne \mathbf{C}^{2k, 3}$, so
  the ordered stopping test never triggers (`alg2_ordered_stopping_period_two_counterexample`).
  The unlabeled centroid multiset stabilizes (`unlabeled_set_stabilizes_counterexample`), and a
  repaired batch slot-balanced Lloyd iteration monotonically decreases WCSS and terminates in at
  most $(K_{\mathrm{a}}!)^S$ rounds (`batchSlotBalancedStep_finite_termination`).
-/

@[expose] public section

namespace Papers.arxiv_2202_08096

open ProbabilityTheory

/-! ### 1. Slot-Balanced Constrained Clustering (§V.A, Constraints I & II) -/

section SlotBalancedClustering

/-- A partition `P : Fin K_a → Finset (Fin S × Fin K_a)` is slot-balanced when it is a finite
cluster partition (`IsClusterPartition`), satisfies **Constraint I** (no two channels from the
same slot `s` belong to the same cluster), and satisfies **Constraint II** (every cluster has size
`S`). -/
def IsSlotBalancedPartition {S K_a : ℕ}
    (P : Fin K_a → Finset (Fin S × Fin K_a)) : Prop :=
  IsClusterPartition Finset.univ Finset.univ P ∧
    (∀ k' : Fin K_a, ∀ s : Fin S, ∀ j₁ j₂ : Fin K_a,
      (s, j₁) ∈ P k' → (s, j₂) ∈ P k' → j₁ = j₂) ∧
    (∀ k' : Fin K_a, (P k').card = S)

/-- Function-level unfolding lemma for `IsSlotBalancedPartition`. -/
lemma isSlotBalancedPartition_def {S K_a : ℕ} :
    IsSlotBalancedPartition (S := S) (K_a := K_a) = fun P ↦
      IsClusterPartition Finset.univ Finset.univ P ∧
        (∀ k' : Fin K_a, ∀ s : Fin S, ∀ j₁ j₂ : Fin K_a,
          (s, j₁) ∈ P k' → (s, j₂) ∈ P k' → j₁ = j₂) ∧
        (∀ k' : Fin K_a, (P k').card = S) := rfl

/-- Characterization equivalence for `IsSlotBalancedPartition`. -/
@[simp, grind =]
lemma isSlotBalancedPartition_iff {S K_a : ℕ}
    (P : Fin K_a → Finset (Fin S × Fin K_a)) :
    IsSlotBalancedPartition P ↔
      IsClusterPartition Finset.univ Finset.univ P ∧
        (∀ k' : Fin K_a, ∀ s : Fin S, ∀ j₁ j₂ : Fin K_a,
          (s, j₁) ∈ P k' → (s, j₂) ∈ P k' → j₁ = j₂) ∧
        (∀ k' : Fin K_a, (P k').card = S) := Iff.rfl

/-- Canonical cluster `k'` induced by a family of per-slot permutations
`π : Fin S → Equiv.Perm (Fin K_a)`, assigning channel `(s, π s k')` from each slot `s` to
cluster `k'`. -/
def slotAssignmentCluster {S K_a : ℕ} (π : Fin S → Equiv.Perm (Fin K_a))
    (k' : Fin K_a) : Finset (Fin S × Fin K_a) :=
  Finset.univ.image fun s : Fin S ↦ (s, π s k')

/-- Function-level definition of `slotAssignmentCluster`. -/
lemma slotAssignmentCluster_def {S K_a : ℕ} (π : Fin S → Equiv.Perm (Fin K_a)) :
    slotAssignmentCluster π = fun k' ↦ Finset.univ.image fun s : Fin S ↦ (s, π s k') := rfl

/-- Pointwise evaluation of `slotAssignmentCluster`. -/
@[grind =]
lemma slotAssignmentCluster_apply {S K_a : ℕ} (π : Fin S → Equiv.Perm (Fin K_a))
    (k' : Fin K_a) :
    slotAssignmentCluster π k' = Finset.univ.image fun s : Fin S ↦ (s, π s k') := rfl

/-- Membership characterization for `slotAssignmentCluster`. -/
@[simp, grind =]
lemma mem_slotAssignmentCluster_iff {S K_a : ℕ} (π : Fin S → Equiv.Perm (Fin K_a))
    (k' : Fin K_a) (p : Fin S × Fin K_a) :
    p ∈ slotAssignmentCluster π k' ↔ p.2 = π p.1 k' := by
  simp only [slotAssignmentCluster_apply, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩; rfl
  · intro hp; exact ⟨p.1, Prod.ext rfl hp.symm⟩

/-- Every cluster of `slotAssignmentCluster π` has cardinality `S`. -/
lemma slotAssignmentCluster_card {S K_a : ℕ} (π : Fin S → Equiv.Perm (Fin K_a))
    (k' : Fin K_a) : (slotAssignmentCluster π k').card = S := by
  rw [slotAssignmentCluster_apply, Finset.card_image_of_injective _ fun s₁ s₂ h ↦
    congrArg Prod.fst h, Finset.card_fin]

/-- When `0 < S`, every cluster of `slotAssignmentCluster π` is nonempty. -/
lemma slotAssignmentCluster_nonempty {S K_a : ℕ} (hS : 0 < S)
    (π : Fin S → Equiv.Perm (Fin K_a)) (k' : Fin K_a) :
    (slotAssignmentCluster π k').Nonempty := by
  rw [← Finset.card_pos, slotAssignmentCluster_card]
  exact hS

/-- Recovering slot-wise permutations from `slotAssignmentCluster` is injective. -/
theorem slotAssignmentCluster_injective {S K_a : ℕ} :
    Function.Injective (slotAssignmentCluster (S := S) (K_a := K_a)) := by
  intro π₁ π₂ h
  funext s
  ext k'
  have hmem : (s, π₁ s k') ∈ slotAssignmentCluster π₂ k' := by
    rw [← h, mem_slotAssignmentCluster_iff]
  exact congrArg Fin.val ((mem_slotAssignmentCluster_iff π₂ k' (s, π₁ s k')).mp hmem)

/-- Every family of per-slot permutations `π : Fin S → Equiv.Perm (Fin K_a)` produces a valid
slot-balanced cluster partition satisfying `IsClusterPartition`, Constraint I, and Constraint II.
-/
theorem isSlotBalancedPartition_of_perm {S K_a : ℕ}
    (π : Fin S → Equiv.Perm (Fin K_a)) :
    IsSlotBalancedPartition (slotAssignmentCluster π) := by
  refine ⟨⟨?_, ?_⟩, ?_, fun k' ↦ slotAssignmentCluster_card π k'⟩
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_slotAssignmentCluster_iff]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(π p.1).symm p.2, by simp⟩⟩
  · intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_slotAssignmentCluster_iff] at hp₁ hp₂
    exact hne ((π p.1).injective (hp₁.symm.trans hp₂))
  · intro k' s j₁ j₂ hj₁ hj₂
    rw [mem_slotAssignmentCluster_iff] at hj₁ hj₂
    exact hj₁.trans hj₂.symm

/-- Every slot-balanced partition `P` is induced by a unique family of per-slot permutations
`π : Fin S → Equiv.Perm (Fin K_a)`. -/
theorem existsUnique_perm_of_isSlotBalancedPartition {S K_a : ℕ}
    {P : Fin K_a → Finset (Fin S × Fin K_a)} (hP : IsSlotBalancedPartition P) :
    ∃! π : Fin S → Equiv.Perm (Fin K_a), P = slotAssignmentCluster π := by
  rcases hP with ⟨hpart, hc1, hc2⟩
  have hproj : ∀ k' : Fin K_a, ∀ s : Fin S, ∃! j : Fin K_a, (s, j) ∈ P k' := by
    intro k' s
    let f : Fin S × Fin K_a → Fin S := Prod.fst
    have hinj : Set.InjOn f (P k') := by
      intro p₁ hp₁ p₂ hp₂ hf
      have hp₂' : (p₁.1, p₂.2) ∈ P k' := by
        simpa [f, hf] using hp₂
      exact Prod.ext hf (hc1 k' p₁.1 p₁.2 p₂.2 hp₁ hp₂')
    have himg : (P k').image f = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn hinj, hc2 k', Fintype.card_fin])
    obtain ⟨p, hp, hpf⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ s)
    have hmem : (s, p.2) ∈ P k' := by
      have hp_eq : (s, p.2) = p := Prod.ext hpf.symm rfl
      exact hp_eq ▸ hp
    exact ⟨p.2, hmem, fun j hj ↦ hc1 k' s j p.2 hj hmem⟩
  choose f hf using hproj
  have hfinj : ∀ s : Fin S, Function.Injective (fun k' ↦ f k' s) := by
    intro s k₁ k₂ heq
    by_contra hne
    have hdisj := hpart.disjoint (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne
    have h1 : (s, f k₂ s) ∈ P k₁ := by
      simpa only [heq] using (hf k₁ s).1
    exact Finset.disjoint_left.mp hdisj h1 (hf k₂ s).1
  let π : Fin S → Equiv.Perm (Fin K_a) := fun s ↦
    Equiv.ofBijective (fun k' ↦ f k' s) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hfinj s, rfl⟩)
  have hPeq : P = slotAssignmentCluster π := by
    ext k' p
    rw [mem_slotAssignmentCluster_iff]
    constructor
    · intro hp; exact (hf k' p.1).2 p.2 hp
    · intro hp
      have hp' : p.2 = f k' p.1 := by simpa [π] using hp
      have hpair : p = (p.1, f k' p.1) := Prod.ext rfl hp'
      exact hpair ▸ (hf k' p.1).1
  exact ⟨π, hPeq, fun π' hπ' ↦ slotAssignmentCluster_injective (hπ'.symm.trans hPeq)⟩

/-- Characterization equivalence: `P` is slot-balanced if and only if `P = slotAssignmentCluster π`
for some per-slot permutation family `π`. -/
theorem isSlotBalancedPartition_iff_exists_perm {S K_a : ℕ}
    (P : Fin K_a → Finset (Fin S × Fin K_a)) :
    IsSlotBalancedPartition P ↔
      ∃ π : Fin S → Equiv.Perm (Fin K_a), P = slotAssignmentCluster π :=
  ⟨fun hP ↦ (existsUnique_perm_of_isSlotBalancedPartition hP).exists,
    fun ⟨π, hπ⟩ ↦ hπ ▸ isSlotBalancedPartition_of_perm π⟩

end SlotBalancedClustering

/-! ### 2. Per-Slot Assignment LP `\eqref{dis}` & Birkhoff Relaxation (§V.A) -/

section SlotAssignmentLP

/-- Euclidean distance cost matrix $d(k, k') = \|\mathbf{r}_k - \mathbf{c}_{k'}\|$ for the
per-slot assignment problem in `\eqref{dis}`. -/
noncomputable def slotCostMatrix {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (k k' : Fin K_a) : ℝ :=
  ‖r_s k - c k'‖

/-- Function-level unfolding lemma for `slotCostMatrix`. -/
lemma slotCostMatrix_def {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    slotCostMatrix r_s c = fun k k' ↦ ‖r_s k - c k'‖ := rfl

/-- Pointwise evaluation of `slotCostMatrix`. -/
@[simp, grind =]
lemma slotCostMatrix_apply {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (k k' : Fin K_a) :
    slotCostMatrix r_s c k k' = ‖r_s k - c k'‖ := rfl

/-- Squared-Euclidean distance cost matrix $\|\mathbf{r}_k - \mathbf{c}_{k'}\|^2$, whose
per-slot matching sum equals the slot-level WCSS contribution. -/
noncomputable def slotSqCostMatrix {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (k k' : Fin K_a) : ℝ :=
  ‖r_s k - c k'‖ ^ 2

/-- Function-level unfolding lemma for `slotSqCostMatrix`. -/
lemma slotSqCostMatrix_def {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    slotSqCostMatrix r_s c = fun k k' ↦ ‖r_s k - c k'‖ ^ 2 := rfl

/-- Pointwise evaluation of `slotSqCostMatrix`. -/
@[simp, grind =]
lemma slotSqCostMatrix_apply {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (k k' : Fin K_a) :
    slotSqCostMatrix r_s c k k' = ‖r_s k - c k'‖ ^ 2 := rfl

/-- Matching cost of `π.symm` on `slotCostMatrix r_s c` expressed by cluster index `k'`, where
cluster `k'` receives channel `π k'`. -/
lemma matchingCost_slotCostMatrix_symm {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (π : Equiv.Perm (Fin K_a)) :
    matchingCost (slotCostMatrix r_s c) π.symm = ∑ k' : Fin K_a, ‖r_s (π k') - c k'‖ := by
  rw [matchingCost_apply]
  refine Equiv.sum_comp π (fun k ↦ ‖r_s k - c (π.symm k)‖) |>.symm.trans ?_
  exact Finset.sum_congr rfl fun k' _ ↦ by simp

/-- Matching cost of `π.symm` on `slotSqCostMatrix r_s c` expressed by cluster index `k'`. -/
lemma matchingCost_slotSqCostMatrix_symm {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (π : Equiv.Perm (Fin K_a)) :
    matchingCost (slotSqCostMatrix r_s c) π.symm =
      ∑ k' : Fin K_a, ‖r_s (π k') - c k'‖ ^ 2 := by
  rw [matchingCost_apply]
  refine Equiv.sum_comp π (fun k ↦ ‖r_s k - c (π.symm k)‖ ^ 2) |>.symm.trans ?_
  exact Finset.sum_congr rfl fun k' _ ↦ by simp

/-- **Birkhoff relaxation of `\eqref{dis}`**: the minimum binary per-slot assignment cost
`minAssignmentCost (slotCostMatrix r_s c)` equals the linear-programming infimum over the Birkhoff
polytope `doublyStochastic ℝ (Fin K_a)`. -/
theorem slotAssignment_eq_birkhoff {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    minAssignmentCost (slotCostMatrix r_s c) =
      sInf ((fun Γ : Matrix (Fin K_a) (Fin K_a) ℝ ↦
        ∑ k : Fin K_a, ∑ k' : Fin K_a, slotCostMatrix r_s c k k' * Γ k k') ''
          doublyStochastic ℝ (Fin K_a)) :=
  minAssignmentCost_eq_sInf_doublyStochastic (slotCostMatrix r_s c)

/-- The Birkhoff LP relaxation of `\eqref{dis}` is always attained by an integral permutation
matrix `σ.permMatrix ℝ ∈ doublyStochastic ℝ (Fin K_a)`. -/
theorem exists_permMatrix_slotAssignment_eq {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    ∃ σ : Equiv.Perm (Fin K_a),
      σ.permMatrix ℝ ∈ doublyStochastic ℝ (Fin K_a) ∧
      (∑ k : Fin K_a, ∑ k' : Fin K_a, slotCostMatrix r_s c k k' * σ.permMatrix ℝ k k') =
        minAssignmentCost (slotCostMatrix r_s c) := by
  obtain ⟨σ, hσ⟩ := exists_matchingCost_eq_minAssignmentCost (slotCostMatrix r_s c)
  refine ⟨σ, permMatrix_mem_doublyStochastic, ?_⟩
  simpa [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, matchingCost_apply] using hσ

/-- Total partition WCSS of a slot-balanced partition `slotAssignmentCluster π` decomposes across
slots as the sum of squared-Euclidean permutation matching costs. -/
theorem partitionWCSS_slotAssignmentCluster_eq_sum {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (π : Fin S → Equiv.Perm (Fin K_a)) (c : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    partitionWCSS Finset.univ (slotAssignmentCluster π) (Function.uncurry r) c =
      ∑ s : Fin S, matchingCost (slotSqCostMatrix (r s) c) (π s).symm := by
  rw [partitionWCSS_apply]
  have hterm : ∀ k' : Fin K_a,
      clusterWCSS (slotAssignmentCluster π k') (Function.uncurry r) (c k') =
        ∑ s : Fin S, ‖r s (π s k') - c k'‖ ^ 2 := fun k' ↦ by
    rw [clusterWCSS_apply, slotAssignmentCluster_apply, Finset.sum_image]
    · rfl
    · intro s₁ _ s₂ _ hs
      exact congrArg Prod.fst hs
  simp_rw [hterm, matchingCost_slotSqCostMatrix_symm]
  exact Finset.sum_comm

/-- Per-slot minimization of `slotSqCostMatrix (r s) c` minimizes total `partitionWCSS` over all
slot-balanced partitions `P` satisfying `IsSlotBalancedPartition P`. -/
theorem slotSqAssignment_minimizes_partitionWCSS {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c : Fin K_a → EuclideanSpace ℝ (Fin M))
    (π : Fin S → Equiv.Perm (Fin K_a))
    (hopt : ∀ s : Fin S,
      matchingCost (slotSqCostMatrix (r s) c) (π s).symm =
        minAssignmentCost (slotSqCostMatrix (r s) c))
    {P : Fin K_a → Finset (Fin S × Fin K_a)} (hP : IsSlotBalancedPartition P) :
    partitionWCSS Finset.univ (slotAssignmentCluster π) (Function.uncurry r) c ≤
      partitionWCSS Finset.univ P (Function.uncurry r) c := by
  obtain ⟨τ, hτ⟩ := (isSlotBalancedPartition_iff_exists_perm P).mp hP
  rw [hτ, partitionWCSS_slotAssignmentCluster_eq_sum,
    partitionWCSS_slotAssignmentCluster_eq_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [hopt s]
  exact minAssignmentCost_le_matchingCost (slotSqCostMatrix (r s) c) (τ s).symm

end SlotAssignmentLP

/-! ### 3. Sequential Centroid Recursion `\eqref{c1}` & Batch WCSS Optimality (§V.A) -/

section CentroidRecursion

/-- One sequential centroid update step `\eqref{c1}` at 0-indexed slot `s : ℕ` (representing
1-indexed step `s + 1`), updating each group center `c_prev k'` using assigned channel
`r_s (π k')`. -/
noncomputable def seqCentroidUpdate {K_a : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : ℕ) (c_prev r_s : Fin K_a → E) (π : Equiv.Perm (Fin K_a)) : Fin K_a → E :=
  fun k' ↦ (1 / ((s : ℝ) + 1)) • ((s : ℝ) • c_prev k' + r_s (π k'))

/-- Function-level definition of `seqCentroidUpdate`. -/
lemma seqCentroidUpdate_def {K_a : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : ℕ) (c_prev r_s : Fin K_a → E) (π : Equiv.Perm (Fin K_a)) :
    seqCentroidUpdate s c_prev r_s π =
      fun k' ↦ (1 / ((s : ℝ) + 1)) • ((s : ℝ) • c_prev k' + r_s (π k')) := rfl

/-- Pointwise evaluation of `seqCentroidUpdate`. -/
@[simp, grind =]
lemma seqCentroidUpdate_apply {K_a : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : ℕ) (c_prev r_s : Fin K_a → E) (π : Equiv.Perm (Fin K_a)) (k' : Fin K_a) :
    seqCentroidUpdate s c_prev r_s π k' =
      (1 / ((s : ℝ) + 1)) • ((s : ℝ) • c_prev k' + r_s (π k')) := rfl

/-- Full round fold of `seqCentroidUpdate` over slots `s = 0, ..., S - 1`. -/
noncomputable def seqCentroidFold {S K_a : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c₀ : Fin K_a → E) (r : Fin S → Fin K_a → E) (π : Fin S → Equiv.Perm (Fin K_a)) :
    Fin K_a → E :=
  (List.finRange S).foldl (fun c s ↦ seqCentroidUpdate s.val c (r s) (π s)) c₀

/-- Function-level definition of `seqCentroidFold`. -/
lemma seqCentroidFold_def {S K_a : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c₀ : Fin K_a → E) (r : Fin S → Fin K_a → E) (π : Fin S → Equiv.Perm (Fin K_a)) :
    seqCentroidFold c₀ r π =
      (List.finRange S).foldl (fun c s ↦ seqCentroidUpdate s.val c (r s) (π s)) c₀ := rfl

private lemma list_finRange_succ_last (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.length_finRange] at hi₁
    by_cases h : i < n
    · rw [List.getElem_append_left (by simp [h])]
      simp
    · have hi : i = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hi₁) (Nat.le_of_not_lt h)
      subst hi
      rw [List.getElem_append_right (by simp)]
      ext
      simp

/-- For `0 < S`, folding the sequential centroid recursion `\eqref{c1}` over `s = 0, ..., S - 1`
yields the exact unweighted empirical mean `(1 / S) • ∑ s, r s (π s k')`, independent of `c₀`. -/
theorem seqCentroidUpdate_fold_eq_average {S K_a : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hS : 0 < S) (c₀ : Fin K_a → E) (r : Fin S → Fin K_a → E)
    (π : Fin S → Equiv.Perm (Fin K_a)) (k' : Fin K_a) :
    seqCentroidFold c₀ r π k' = (1 / (S : ℝ)) • ∑ s : Fin S, r s (π s k') := by
  induction S generalizing c₀ with
  | zero => exact (Nat.not_lt_zero 0 hS).elim
  | succ n ih =>
    rw [seqCentroidFold_def, list_finRange_succ_last, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.foldl_map]
    rcases n with _ | m
    · simp [seqCentroidUpdate_apply]
    · have hih := ih (Nat.succ_pos m) c₀ (fun i ↦ r i.castSucc) (fun i ↦ π i.castSucc)
      change seqCentroidUpdate (m + 1)
          (seqCentroidFold c₀ (fun i ↦ r i.castSucc) (fun i ↦ π i.castSucc))
          (r (Fin.last (m + 1))) (π (Fin.last (m + 1))) k' = _
      rw [seqCentroidUpdate_apply, hih]
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [smul_smul, mul_one_div_cancel hm, one_smul]
      rw [Fin.sum_univ_castSucc (f := fun s : Fin (m + 2) ↦ r s (π s k'))]
      simp [Nat.cast_add]

/-- The empirical centroid of `slotAssignmentCluster π k'` equals the unweighted average across
slots for `0 < S`. -/
theorem centroid_slotAssignmentCluster_eq_average {S K_a : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (hS : 0 < S)
    (r : Fin S → Fin K_a → E) (π : Fin S → Equiv.Perm (Fin K_a)) (k' : Fin K_a) :
    (slotAssignmentCluster π k').centroid ℝ (Function.uncurry r) =
      (1 / (S : ℝ)) • ∑ s : Fin S, r s (π s k') := by
  have hne := slotAssignmentCluster_nonempty hS π k'
  have h := (slotAssignmentCluster π k').centroid_vsub_eq_smul_sum_vsub ℝ hne
    (p := Function.uncurry r) (0 : E)
  simp only [vsub_eq_sub, sub_zero, slotAssignmentCluster_card] at h
  rw [h, one_div, slotAssignmentCluster_apply, Finset.sum_image]
  · rfl
  · intro s₁ _ s₂ _ hs
    exact congrArg Prod.fst hs

/-- For `0 < S`, folding `seqCentroidUpdate` over all `S` slots produces the exact empirical
centroid `(slotAssignmentCluster π k').centroid ℝ (Function.uncurry r)`. -/
theorem seqCentroidUpdate_fold_eq_centroid {S K_a : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (hS : 0 < S)
    (c₀ : Fin K_a → E) (r : Fin S → Fin K_a → E)
    (π : Fin S → Equiv.Perm (Fin K_a)) (k' : Fin K_a) :
    seqCentroidFold c₀ r π k' =
      (slotAssignmentCluster π k').centroid ℝ (Function.uncurry r) :=
  (seqCentroidUpdate_fold_eq_average hS c₀ r π k').trans
    (centroid_slotAssignmentCluster_eq_average hS r π k').symm

/-- For `0 < S`, `seqCentroidFold c₀ r π k'` uniquely minimizes `clusterWCSS` over cluster
`slotAssignmentCluster π k'`. -/
theorem seqCentroidUpdate_fold_minimizes_clusterWCSS {S K_a M : ℕ} (hS : 0 < S)
    (c₀ : Fin K_a → EuclideanSpace ℝ (Fin M))
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (π : Fin S → Equiv.Perm (Fin K_a)) (k' : Fin K_a)
    (μ : EuclideanSpace ℝ (Fin M)) :
    clusterWCSS (slotAssignmentCluster π k') (Function.uncurry r) (seqCentroidFold c₀ r π k') ≤
        clusterWCSS (slotAssignmentCluster π k') (Function.uncurry r) μ ∧
      (clusterWCSS (slotAssignmentCluster π k') (Function.uncurry r) μ =
        clusterWCSS (slotAssignmentCluster π k') (Function.uncurry r) (seqCentroidFold c₀ r π k') ↔
          μ = seqCentroidFold c₀ r π k') := by
  rw [seqCentroidUpdate_fold_eq_centroid hS c₀ r π k']
  exact ⟨clusterWCSS_centroid_le _ _ _,
    clusterWCSS_eq_centroid_iff (slotAssignmentCluster_nonempty hS π k') _ _⟩

/-- For `0 < S`, the vector of folded centroids `seqCentroidFold c₀ r π` minimizes total
`partitionWCSS` over `slotAssignmentCluster π`. -/
theorem seqCentroidUpdate_fold_minimizes_partitionWCSS {S K_a M : ℕ} (hS : 0 < S)
    (c₀ : Fin K_a → EuclideanSpace ℝ (Fin M))
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (π : Fin S → Equiv.Perm (Fin K_a)) (μ : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    partitionWCSS Finset.univ (slotAssignmentCluster π) (Function.uncurry r)
        (seqCentroidFold c₀ r π) ≤
      partitionWCSS Finset.univ (slotAssignmentCluster π) (Function.uncurry r) μ := by
  simp_rw [funext fun k' ↦ seqCentroidUpdate_fold_eq_centroid hS c₀ r π k']
  exact partitionWCSS_centroid_le Finset.univ (slotAssignmentCluster π) (Function.uncurry r) μ

end CentroidRecursion

/-! ### 4. Codeword Collision Resolution & Energy-Mask Update `\eqref{c2}` (§V.B) -/

section CollisionResolution

/-- Inferred active user count $K_{\mathrm{a}} = \max_{s} K_s$ from per-slot detected codeword
counts `K_s : Fin S → ℕ`. -/
def inferredActiveCount {S : ℕ} (K_s : Fin S → ℕ) : ℕ :=
  Finset.univ.sup K_s

/-- Unfolding lemma for `inferredActiveCount`. -/
@[simp, grind =]
lemma inferredActiveCount_def {S : ℕ} (K_s : Fin S → ℕ) :
    inferredActiveCount K_s = Finset.univ.sup K_s := rfl

/-- Every per-slot count `K_s s` is bounded above by `inferredActiveCount K_s`. -/
lemma le_inferredActiveCount {S : ℕ} (K_s : Fin S → ℕ) (s : Fin S) :
    K_s s ≤ inferredActiveCount K_s :=
  Finset.le_sup (f := K_s) (Finset.mem_univ s)

/-- Row-sum-padded square cost matrix of dimension `K_a × K_a` constructed from a rectangular
`K_s × K_a` cost matrix `d` (`K_s ≤ K_a`): the first `K_s` rows agree with `d`, and the remaining
`K_a - K_s` rows duplicate a row maximizing the row sum $\sum_{k'} d(k, k')$. When `K_s = 0`, it
defaults to the zero matrix. -/
noncomputable def paddedCostMatrix {K_s K_a : ℕ} (d : Fin K_s → Fin K_a → ℝ)
    (k k' : Fin K_a) : ℝ :=
  if hk : k.val < K_s then d ⟨k.val, hk⟩ k'
  else if hs : 0 < K_s then
    let hne : (Finset.univ : Finset (Fin K_s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    let kMax := (Finset.exists_max_image Finset.univ
      (fun j : Fin K_s ↦ ∑ j' : Fin K_a, d j j') hne).choose
    d kMax k'
  else 0

/-- Evaluation of `paddedCostMatrix` on the original first `K_s` rows. -/
lemma paddedCostMatrix_eq_of_lt {K_s K_a : ℕ} (d : Fin K_s → Fin K_a → ℝ)
    {k k' : Fin K_a} (hk : k.val < K_s) :
    paddedCostMatrix d k k' = d ⟨k.val, hk⟩ k' := by
  simp [paddedCostMatrix, hk]

/-- When `K_s = K_a`, `paddedCostMatrix` coincides identically with `d`. -/
lemma paddedCostMatrix_eq_self {K_a : ℕ} (d : Fin K_a → Fin K_a → ℝ) :
    paddedCostMatrix d = d := by
  ext k k'
  simp [paddedCostMatrix, k.isLt]

/-- Every appended row (`K_s ≤ k.val`) in `paddedCostMatrix d` (for `0 < K_s`) achieves the
maximum row sum among all rows of `d`. -/
theorem paddedCostMatrix_dup_row_sum_max {K_s K_a : ℕ} (hs : 0 < K_s)
    (d : Fin K_s → Fin K_a → ℝ) {k : Fin K_a} (hk : K_s ≤ k.val) (j : Fin K_s) :
    ∑ k' : Fin K_a, d j k' ≤ ∑ k' : Fin K_a, paddedCostMatrix d k k' := by
  have hnot : ¬ k.val < K_s := Nat.not_lt.mpr hk
  have hne : (Finset.univ : Finset (Fin K_s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have heq : ∀ k' : Fin K_a, paddedCostMatrix d k k' =
      d (Finset.exists_max_image Finset.univ
        (fun i : Fin K_s ↦ ∑ j' : Fin K_a, d i j') hne).choose k' := fun k' ↦ by
    unfold paddedCostMatrix
    split_ifs
    rfl
  simp_rw [heq]
  exact (Finset.exists_max_image Finset.univ
    (fun i : Fin K_s ↦ ∑ j' : Fin K_a, d i j') hne).choose_spec.2 j (Finset.mem_univ j)

/-- Energy concentration mask predicate: coordinate subset `A : Finset (Fin M)` captures strictly
more than a `ζ` fraction of the squared Euclidean norm of `c`, i.e.,
$\sum_{m \in A} |c_m|^2 > \zeta \|c\|^2$. -/
def IsEnergySupportMask {M : ℕ} (c : EuclideanSpace ℝ (Fin M)) (ζ : ℝ)
    (A : Finset (Fin M)) : Prop :=
  ζ * ‖c‖ ^ 2 < ∑ m ∈ A, |c m| ^ 2

/-- Function-level unfolding lemma for `IsEnergySupportMask`. -/
lemma isEnergySupportMask_def {M : ℕ} (c : EuclideanSpace ℝ (Fin M)) (ζ : ℝ) :
    IsEnergySupportMask c ζ = fun A ↦ ζ * ‖c‖ ^ 2 < ∑ m ∈ A, |c m| ^ 2 := rfl

/-- Characterization equivalence for `IsEnergySupportMask`. -/
@[simp, grind =]
lemma isEnergySupportMask_iff {M : ℕ} (c : EuclideanSpace ℝ (Fin M)) (ζ : ℝ)
    (A : Finset (Fin M)) :
    IsEnergySupportMask c ζ A ↔ ζ * ‖c‖ ^ 2 < ∑ m ∈ A, |c m| ^ 2 := Iff.rfl

/-- Diagonal projection matrix $\mathbf{\Lambda}_A \in \{0, 1\}^{M \times M}$ retaining coordinates
$m \in A$ and zeroing out $m \notin A$. -/
noncomputable def applyDiagMask {M : ℕ} (A : Finset (Fin M))
    (v : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun m ↦ if m ∈ A then v m else 0)

/-- Coordinate evaluation of `applyDiagMask`. -/
@[simp, grind =]
lemma applyDiagMask_apply {M : ℕ} (A : Finset (Fin M))
    (v : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    applyDiagMask A v m = if m ∈ A then v m else 0 := rfl

/-- Squared Euclidean norm of `applyDiagMask A v` equals the energy summed over `A`. -/
lemma norm_sq_applyDiagMask {M : ℕ} (A : Finset (Fin M))
    (v : EuclideanSpace ℝ (Fin M)) :
    ‖applyDiagMask A v‖ ^ 2 = ∑ m ∈ A, |v m| ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [applyDiagMask_apply, sq_abs]
  have hsq : ∀ m : Fin M, (if m ∈ A then v m else 0) ^ 2 = if m ∈ A then (v m) ^ 2 else 0 :=
    fun m ↦ by split_ifs <;> ring
  simp_rw [hsq, Finset.sum_ite_mem, Finset.univ_inter]

/-- Diagonal masking never increases squared Euclidean energy. -/
lemma norm_sq_applyDiagMask_le {M : ℕ} (A : Finset (Fin M))
    (v : EuclideanSpace ℝ (Fin M)) :
    ‖applyDiagMask A v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_applyDiagMask, EuclideanSpace.real_norm_sq_eq]
  simp_rw [sq_abs]
  exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ sq_nonneg (v m)

/-- Under `IsEnergySupportMask c ζ A`, applying the diagonal mask retains strictly more than a
`ζ` fraction of `‖c‖^2`. -/
theorem energy_retention_of_isEnergySupportMask {M : ℕ}
    {c : EuclideanSpace ℝ (Fin M)} {ζ : ℝ} {A : Finset (Fin M)}
    (hA : IsEnergySupportMask c ζ A) :
    ζ * ‖c‖ ^ 2 < ‖applyDiagMask A c‖ ^ 2 ∧ ‖applyDiagMask A c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
  rw [norm_sq_applyDiagMask]
  exact ⟨hA, (norm_sq_applyDiagMask A c).symm ▸ norm_sq_applyDiagMask_le A c⟩

/-- Whenever `c ≠ 0` and `ζ < 1`, the full coordinate set `Finset.univ` is a valid energy
support mask (`IsEnergySupportMask c ζ Finset.univ`). -/
theorem isEnergySupportMask_univ_of_ne_zero {M : ℕ}
    {c : EuclideanSpace ℝ (Fin M)} (hc : c ≠ 0) {ζ : ℝ} (hζ : ζ < 1) :
    IsEnergySupportMask c ζ Finset.univ := by
  rw [isEnergySupportMask_iff]
  have hnorm : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  have hsum : ∑ m : Fin M, |c m| ^ 2 = ‖c‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [sq_abs]
  rw [hsum]
  nlinarith

/-- Energy-masked sequential centroid update `\eqref{c2}` used at collision slots $K_s < K_a$,
applying the cluster-specific diagonal mask $\mathbf{\Lambda}_{k'}^{t, s - 1}$ to the assigned
channel vectors before averaging. -/
noncomputable def maskCentroidUpdate {K_a M : ℕ} (s : ℕ)
    (c_prev r_s : Fin K_a → EuclideanSpace ℝ (Fin M))
    (A : Fin K_a → Finset (Fin M)) (γ : Fin K_a → Fin K_a → ℝ) :
    Fin K_a → EuclideanSpace ℝ (Fin M) :=
  fun k' ↦ (1 / ((s : ℝ) + 1)) •
    ((s : ℝ) • c_prev k' + ∑ k : Fin K_a, γ k k' • applyDiagMask (A k') (r_s k))

/-- Function-level unfolding lemma for `maskCentroidUpdate`. -/
lemma maskCentroidUpdate_def {K_a M : ℕ} (s : ℕ)
    (c_prev r_s : Fin K_a → EuclideanSpace ℝ (Fin M))
    (A : Fin K_a → Finset (Fin M)) (γ : Fin K_a → Fin K_a → ℝ) :
    maskCentroidUpdate s c_prev r_s A γ = fun k' ↦ (1 / ((s : ℝ) + 1)) •
      ((s : ℝ) • c_prev k' + ∑ k : Fin K_a, γ k k' • applyDiagMask (A k') (r_s k)) := rfl

/-- Pointwise evaluation of `maskCentroidUpdate`. -/
@[simp, grind =]
lemma maskCentroidUpdate_apply {K_a M : ℕ} (s : ℕ)
    (c_prev r_s : Fin K_a → EuclideanSpace ℝ (Fin M))
    (A : Fin K_a → Finset (Fin M)) (γ : Fin K_a → Fin K_a → ℝ) (k' : Fin K_a) :
    maskCentroidUpdate s c_prev r_s A γ k' = (1 / ((s : ℝ) + 1)) •
      ((s : ℝ) • c_prev k' + ∑ k : Fin K_a, γ k k' • applyDiagMask (A k') (r_s k)) := rfl

end CollisionResolution

/-! ### 5. Algorithm 2 Ordered-Stopping Counterexample & Repaired Convergence (§V.C) -/

section ConvergenceAndCounterexample

/-- Predicate asserting that permutation `π : Equiv.Perm (Fin K_a)` achieves the minimum per-slot
assignment cost `\eqref{dis}` for channels `r_s` and centers `c`. -/
def IsOptimalSlotMatching {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (π : Equiv.Perm (Fin K_a)) : Prop :=
  matchingCost (slotCostMatrix r_s c) π.symm = minAssignmentCost (slotCostMatrix r_s c)

/-- Function-level unfolding lemma for `IsOptimalSlotMatching`. -/
lemma isOptimalSlotMatching_def {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    IsOptimalSlotMatching r_s c = fun π ↦
      matchingCost (slotCostMatrix r_s c) π.symm = minAssignmentCost (slotCostMatrix r_s c) := rfl

/-- Characterization equivalence for `IsOptimalSlotMatching`. -/
@[simp, grind =]
lemma isOptimalSlotMatching_iff {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (π : Equiv.Perm (Fin K_a)) :
    IsOptimalSlotMatching r_s c π ↔
      matchingCost (slotCostMatrix r_s c) π.symm = minAssignmentCost (slotCostMatrix r_s c) :=
  Iff.rfl

/-- Canonical optimal matching for `\eqref{dis}` selected via `Classical.choose`. -/
noncomputable def optSlotMatching {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) : Equiv.Perm (Fin K_a) :=
  (exists_matchingCost_eq_minAssignmentCost (slotCostMatrix r_s c)).choose.symm

/-- `optSlotMatching r_s c` always satisfies `IsOptimalSlotMatching`. -/
lemma isOptimalSlotMatching_optSlotMatching {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    IsOptimalSlotMatching r_s c (optSlotMatching r_s c) := by
  rw [isOptimalSlotMatching_iff, optSlotMatching, Equiv.symm_symm]
  exact (exists_matchingCost_eq_minAssignmentCost (slotCostMatrix r_s c)).choose_spec

/-- Single slot step of Algorithm 2 (lines 6–15, `K_s = K_a`): compute an optimal matching for
`\eqref{dis}` and update centroids via `\eqref{c1}`. -/
noncomputable def alg2Step {K_a M : ℕ} (s : ℕ)
    (c r_s : Fin K_a → EuclideanSpace ℝ (Fin M)) : Fin K_a → EuclideanSpace ℝ (Fin M) :=
  seqCentroidUpdate s c r_s (optSlotMatching r_s c)

/-- Unfolding lemma for `alg2Step`. -/
lemma alg2Step_def {K_a M : ℕ} (s : ℕ) (c r_s : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    alg2Step s c r_s = seqCentroidUpdate s c r_s (optSlotMatching r_s c) := rfl

/-- One full round (lines 4–16) of Algorithm 2 across slots `s = 0, ..., S - 1` (`K_s = K_a`). -/
noncomputable def alg2Round {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c₀ : Fin K_a → EuclideanSpace ℝ (Fin M)) : Fin K_a → EuclideanSpace ℝ (Fin M) :=
  (List.finRange S).foldl (fun c s ↦ alg2Step s.val c (r s)) c₀

/-- Unfolding lemma for `alg2Round`. -/
lemma alg2Round_def {S K_a M : ℕ} (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c₀ : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    alg2Round r c₀ = (List.finRange S).foldl (fun c s ↦ alg2Step s.val c (r s)) c₀ := rfl

/-- Ordered centroid tuple $\mathbf{C}^{t, S}$ after `t` rounds of Algorithm 2 from `c₀`. -/
noncomputable def alg2Iter {S K_a M : ℕ} (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c₀ : Fin K_a → EuclideanSpace ℝ (Fin M)) (t : ℕ) : Fin K_a → EuclideanSpace ℝ (Fin M) :=
  (alg2Round r)^[t] c₀

/-- Unfolding lemma for `alg2Iter`. -/
lemma alg2Iter_def {S K_a M : ℕ} (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c₀ : Fin K_a → EuclideanSpace ℝ (Fin M)) (t : ℕ) :
    alg2Iter r c₀ t = (alg2Round r)^[t] c₀ := rfl

/-- Relational specification of Algorithm 2 slot updates allowing arbitrary optimal tie-breaking
satisfying `IsOptimalSlotMatching` at each slot. -/
inductive IsAlg2Steps {K_a M : ℕ} :
    List (ℕ × (Fin K_a → EuclideanSpace ℝ (Fin M))) →
      (Fin K_a → EuclideanSpace ℝ (Fin M)) →
      (Fin K_a → EuclideanSpace ℝ (Fin M)) → Prop
  | nil (c : Fin K_a → EuclideanSpace ℝ (Fin M)) : IsAlg2Steps [] c c
  | cons {s : ℕ} {r_s : Fin K_a → EuclideanSpace ℝ (Fin M)}
      {rest : List (ℕ × (Fin K_a → EuclideanSpace ℝ (Fin M)))}
      {c c₁ c₂ : Fin K_a → EuclideanSpace ℝ (Fin M)}
      (π : Equiv.Perm (Fin K_a))
      (hopt : IsOptimalSlotMatching r_s c π)
      (hc1 : c₁ = seqCentroidUpdate s c r_s π)
      (hrest : IsAlg2Steps rest c₁ c₂) :
      IsAlg2Steps ((s, r_s) :: rest) c c₂

/-- Relational specification of one full round of Algorithm 2 allowing arbitrary optimal
tie-breaking at each slot. -/
def IsAlg2Round {S K_a M : ℕ} (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c_in c_out : Fin K_a → EuclideanSpace ℝ (Fin M)) : Prop :=
  IsAlg2Steps ((List.finRange S).map fun s ↦ (s.val, r s)) c_in c_out

private lemma isAlg2Steps_nil_iff {K_a M : ℕ}
    {c₁ c₂ : Fin K_a → EuclideanSpace ℝ (Fin M)} :
    IsAlg2Steps [] c₁ c₂ ↔ c₁ = c₂ :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ IsAlg2Steps.nil c₁⟩

private lemma isAlg2Steps_cons_iff {K_a M : ℕ}
    {s : ℕ} {r_s : Fin K_a → EuclideanSpace ℝ (Fin M)}
    {rest : List (ℕ × (Fin K_a → EuclideanSpace ℝ (Fin M)))}
    {c c₂ : Fin K_a → EuclideanSpace ℝ (Fin M)} :
    IsAlg2Steps ((s, r_s) :: rest) c c₂ ↔
      ∃ π : Equiv.Perm (Fin K_a), IsOptimalSlotMatching r_s c π ∧
        IsAlg2Steps rest (seqCentroidUpdate s c r_s π) c₂ :=
  ⟨fun h ↦ by cases h with | cons π hopt hc1 hrest => exact ⟨π, hopt, hc1 ▸ hrest⟩,
    fun ⟨π, hopt, hrest⟩ ↦ IsAlg2Steps.cons π hopt rfl hrest⟩

private lemma isAlg2Steps_foldl {S K_a M : ℕ} (L : List (Fin S))
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    IsAlg2Steps (L.map fun s ↦ (s.val, r s)) c
      (L.foldl (fun acc s ↦ alg2Step s.val acc (r s)) c) := by
  induction L generalizing c with
  | nil => exact IsAlg2Steps.nil c
  | cons hd tl ih =>
    exact IsAlg2Steps.cons (optSlotMatching (r hd) c)
      (isOptimalSlotMatching_optSlotMatching (r hd) c) rfl (ih (alg2Step hd.val c (r hd)))

/-- Canonical `alg2Round r c` satisfies the relational specification `IsAlg2Round r c`. -/
lemma isAlg2Round_alg2Round {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    IsAlg2Round r c (alg2Round r c) :=
  isAlg2Steps_foldl (List.finRange S) r c

private lemma matchingCost_slotCostMatrix_comp_perm {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (π τ : Equiv.Perm (Fin K_a)) :
    matchingCost (slotCostMatrix r_s (c ∘ τ)) (π * τ).symm =
      matchingCost (slotCostMatrix r_s c) π.symm := by
  rw [matchingCost_slotCostMatrix_symm, matchingCost_slotCostMatrix_symm]
  exact Equiv.sum_comp τ (fun j ↦ ‖r_s (π j) - c j‖)

private lemma matchingCost_slotCostMatrix_comp_perm_left {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (σ τ : Equiv.Perm (Fin K_a)) :
    matchingCost (slotCostMatrix r_s (c ∘ τ)) (τ.symm * σ) =
      matchingCost (slotCostMatrix r_s c) σ := by
  have h1 : (τ.symm * σ) = (σ.symm * τ).symm := Equiv.ext fun x ↦ by
    rw [Equiv.Perm.mul_apply, eq_comm, Equiv.symm_apply_eq, Equiv.Perm.mul_apply,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [h1]
  simpa using matchingCost_slotCostMatrix_comp_perm r_s c σ.symm τ

private lemma minAssignmentCost_slotCostMatrix_comp_perm {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (τ : Equiv.Perm (Fin K_a)) :
    minAssignmentCost (slotCostMatrix r_s (c ∘ τ)) =
      minAssignmentCost (slotCostMatrix r_s c) := by
  apply le_antisymm
  · rw [le_minAssignmentCost_iff]
    intro σ
    rw [← matchingCost_slotCostMatrix_comp_perm_left r_s c σ τ]
    exact minAssignmentCost_le_matchingCost (slotCostMatrix r_s (c ∘ τ)) (τ.symm * σ)
  · rw [le_minAssignmentCost_iff]
    intro σ
    have h1 := matchingCost_slotCostMatrix_comp_perm_left r_s c (τ * σ) τ
    have h2 : τ.symm * (τ * σ) = σ := Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply]
    rw [h2] at h1
    exact h1 ▸ minAssignmentCost_le_matchingCost (slotCostMatrix r_s c) (τ * σ)

private lemma isOptimalSlotMatching_comp_perm {K_a M : ℕ}
    (r_s c : Fin K_a → EuclideanSpace ℝ (Fin M)) (π τ : Equiv.Perm (Fin K_a)) :
    IsOptimalSlotMatching r_s (c ∘ τ) (π * τ) ↔ IsOptimalSlotMatching r_s c π := by
  simp only [isOptimalSlotMatching_iff, matchingCost_slotCostMatrix_comp_perm,
    minAssignmentCost_slotCostMatrix_comp_perm]

private lemma isAlg2Steps_comp_perm {K_a M : ℕ}
    {L : List (ℕ × (Fin K_a → EuclideanSpace ℝ (Fin M)))}
    {c_in c_out : Fin K_a → EuclideanSpace ℝ (Fin M)}
    (τ : Equiv.Perm (Fin K_a)) (h : IsAlg2Steps L c_in c_out) :
    IsAlg2Steps L (c_in ∘ τ) (c_out ∘ τ) := by
  induction h with
  | nil c => exact IsAlg2Steps.nil (c ∘ τ)
  | cons π hopt hc1 _ ih =>
    refine IsAlg2Steps.cons (π * τ)
      ((isOptimalSlotMatching_comp_perm _ _ π τ).mpr hopt) ?_ ih
    funext k'
    simp [hc1, seqCentroidUpdate_apply, Equiv.Perm.mul_apply]

/-- Explicit 3-slot, 2-cluster, 2-dimensional counterexample dataset:
`slot 0 = [(1, 5), (1, 3)]`, `slot 1 = [(2, 5), (4, 6)]`, `slot 2 = [(3, 0), (5, 0)]`. -/
noncomputable def ceSlots : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![ ![ !₂[1, 5], !₂[1, 3] ],
     ![ !₂[2, 5], !₂[4, 6] ],
     ![ !₂[3, 0], !₂[5, 0] ] ]

/-- Initial ordered centroid tuple `C⁰ = [(1, 5), (1, 3)]` for the counterexample. -/
noncomputable def ceInit : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![ !₂[1, 5], !₂[1, 3] ]

/-- End-of-round-1 ordered centroid tuple `C^{1, 3} = [(2, 10/3), (10/3, 3)]`. -/
noncomputable def ceFinal₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![ !₂[2, 10 / 3], !₂[10 / 3, 3] ]

/-- End-of-round-2 ordered centroid tuple `C^{2, 3} = [(10/3, 3), (2, 10/3)]`. -/
noncomputable def ceFinal₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![ !₂[10 / 3, 3], !₂[2, 10 / 3] ]

private lemma ceFinal₂_eq_comp_swap :
    ceFinal₂ = ceFinal₁ ∘ Equiv.swap (0 : Fin 2) 1 := by
  funext k'; ext i; fin_cases k' <;> fin_cases i <;> rfl

private lemma ceFinal₁_ne_ceFinal₂ : ceFinal₁ ≠ ceFinal₂ := by
  intro h
  have h0 : ceFinal₁ 0 0 = ceFinal₂ 0 0 := congrArg (fun v ↦ v 0) (congrFun h 0)
  have hval : (2 : ℝ) = 10 / 3 := by simpa [ceFinal₁, ceFinal₂] using h0
  norm_num at hval

private lemma perm_fin_two_cases (π : Equiv.Perm (Fin 2)) :
    π = 1 ∨ π = Equiv.swap 0 1 := by
  rcases Fin.exists_fin_two.mp ⟨π 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with h1 | h1
  · exact absurd (h0.trans h1.symm) (π.injective.ne (by decide))
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd (h0.trans h1.symm) (π.injective.ne (by decide))

private lemma norm_sq_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma unique_opt_id_of_lt {M : ℕ}
    {r_s c : Fin 2 → EuclideanSpace ℝ (Fin M)}
    (hlt : ‖r_s 0 - c 0‖ + ‖r_s 1 - c 1‖ < ‖r_s 1 - c 0‖ + ‖r_s 0 - c 1‖)
    {π : Equiv.Perm (Fin 2)} (hopt : IsOptimalSlotMatching r_s c π) :
    π = 1 := by
  rw [isOptimalSlotMatching_iff, matchingCost_slotCostMatrix_symm,
    minAssignmentCost_fin_two] at hopt
  rcases perm_fin_two_cases π with rfl | rfl
  · rfl
  · exfalso
    have heq : ‖r_s 1 - c 0‖ + ‖r_s 0 - c 1‖ =
        min (‖r_s 0 - c 0‖ + ‖r_s 1 - c 1‖) (‖r_s 0 - c 1‖ + ‖r_s 1 - c 0‖) := by
      simpa [Fin.sum_univ_two] using hopt
    rw [min_eq_left (by linarith)] at heq; linarith

private lemma unique_opt_swap_of_lt {M : ℕ}
    {r_s c : Fin 2 → EuclideanSpace ℝ (Fin M)}
    (hlt : ‖r_s 1 - c 0‖ + ‖r_s 0 - c 1‖ < ‖r_s 0 - c 0‖ + ‖r_s 1 - c 1‖)
    {π : Equiv.Perm (Fin 2)} (hopt : IsOptimalSlotMatching r_s c π) :
    π = Equiv.swap 0 1 := by
  rw [isOptimalSlotMatching_iff, matchingCost_slotCostMatrix_symm,
    minAssignmentCost_fin_two] at hopt
  rcases perm_fin_two_cases π with rfl | rfl
  · exfalso
    have heq : ‖r_s 0 - c 0‖ + ‖r_s 1 - c 1‖ =
        min (‖r_s 0 - c 0‖ + ‖r_s 1 - c 1‖) (‖r_s 0 - c 1‖ + ‖r_s 1 - c 0‖) := by
      simpa [Fin.sum_univ_two] using hopt
    rw [min_eq_right (by linarith)] at heq; linarith
  · rfl

private lemma ceMid1_eq : seqCentroidUpdate 0 ceInit (ceSlots 0) 1 = ceInit := by
  funext k'; ext i; fin_cases k' <;> fin_cases i <;>
    simp [seqCentroidUpdate_apply, ceInit, ceSlots]

private lemma ceMid2_eq :
    seqCentroidUpdate 1 ceInit (ceSlots 1) 1 = ![ !₂[3 / 2, 5], !₂[5 / 2, 9 / 2] ] := by
  funext k'; ext i; fin_cases k' <;> fin_cases i <;>
    · simp [seqCentroidUpdate_apply, ceInit, ceSlots]; norm_num

private lemma ceFinal₁_eq :
    seqCentroidUpdate 2 ![ !₂[3 / 2, 5], !₂[5 / 2, 9 / 2] ] (ceSlots 2) 1 = ceFinal₁ := by
  funext k'; ext i; fin_cases k' <;> fin_cases i <;>
    · simp [seqCentroidUpdate_apply, ceFinal₁, ceSlots]; norm_num

private lemma ce_slot0_round1_lt :
    ‖ceSlots 0 0 - ceInit 0‖ + ‖ceSlots 0 1 - ceInit 1‖ <
      ‖ceSlots 0 1 - ceInit 0‖ + ‖ceSlots 0 0 - ceInit 1‖ := by
  have h1 : ‖ceSlots 0 0 - ceInit 0‖ = 0 := by simp [ceSlots, ceInit]
  have h2 : ‖ceSlots 0 1 - ceInit 1‖ = 0 := by simp [ceSlots, ceInit]
  have h3 : ‖ceSlots 0 1 - ceInit 0‖ ^ 2 = 4 := by
    rw [norm_sq_fin_two]; simp [ceSlots, ceInit]; norm_num
  have h3p : 0 < ‖ceSlots 0 1 - ceInit 0‖ :=
    lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by simp [← h] at h3)
  have h4 := norm_nonneg (ceSlots 0 0 - ceInit 1)
  linarith

private lemma ce_slot1_round1_lt :
    ‖ceSlots 1 0 - ceInit 0‖ + ‖ceSlots 1 1 - ceInit 1‖ <
      ‖ceSlots 1 1 - ceInit 0‖ + ‖ceSlots 1 0 - ceInit 1‖ := by
  set a := ‖ceSlots 1 0 - ceInit 0‖
  set b := ‖ceSlots 1 1 - ceInit 1‖
  set c := ‖ceSlots 1 1 - ceInit 0‖
  set d := ‖ceSlots 1 0 - ceInit 1‖
  have ha2 : a ^ 2 = 1 := by rw [norm_sq_fin_two]; simp [ceSlots, ceInit]; norm_num
  have hb2 : b ^ 2 = 18 := by rw [norm_sq_fin_two]; simp [ceSlots, ceInit]; norm_num
  have hc2 : c ^ 2 = 10 := by rw [norm_sq_fin_two]; simp [ceSlots, ceInit]; norm_num
  have hd2 : d ^ 2 = 5 := by rw [norm_sq_fin_two]; simp [ceSlots, ceInit]; norm_num
  have hnn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d :=
    ⟨norm_nonneg _, norm_nonneg _, norm_nonneg _, norm_nonneg _⟩
  have h1 : (a * b) ^ 2 < 7 ^ 2 := by nlinarith
  have h2 : a * b < 7 := (sq_lt_sq₀ (by positivity) (by norm_num)).mp h1
  have h3 : (2 + a * b) ^ 2 < (c * d) ^ 2 := by nlinarith
  have h4 : 2 + a * b < c * d := (sq_lt_sq₀ (by positivity) (by positivity)).mp h3
  have h5 : (a + b) ^ 2 < (c + d) ^ 2 := by nlinarith
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp h5

private lemma ce_slot2_round1_lt :
    ‖ceSlots 2 0 - ![ !₂[3 / 2, 5], !₂[5 / 2, 9 / 2] ] 0‖ +
        ‖ceSlots 2 1 - ![ !₂[3 / 2, 5], !₂[5 / 2, 9 / 2] ] 1‖ <
      ‖ceSlots 2 1 - ![ !₂[3 / 2, 5], !₂[5 / 2, 9 / 2] ] 0‖ +
        ‖ceSlots 2 0 - ![ !₂[3 / 2, 5], !₂[5 / 2, 9 / 2] ] 1‖ := by
  set a := ‖ceSlots 2 0 - ![ !₂[3 / 2, 5], !₂[5 / 2, 9 / 2] ] 0‖
  set b := ‖ceSlots 2 1 - ![ !₂[3 / 2, 5], !₂[5 / 2, 9 / 2] ] 1‖
  set c := ‖ceSlots 2 1 - ![ !₂[3 / 2, 5], !₂[5 / 2, 9 / 2] ] 0‖
  set d := ‖ceSlots 2 0 - ![ !₂[3 / 2, 5], !₂[5 / 2, 9 / 2] ] 1‖
  have ha2 : a ^ 2 = 109 / 4 := by rw [norm_sq_fin_two]; simp [ceSlots]; norm_num
  have hb2 : b ^ 2 = 106 / 4 := by rw [norm_sq_fin_two]; simp [ceSlots]; norm_num
  have hc2 : c ^ 2 = 149 / 4 := by rw [norm_sq_fin_two]; simp [ceSlots]; norm_num
  have hd2 : d ^ 2 = 82 / 4 := by rw [norm_sq_fin_two]; simp [ceSlots]; norm_num
  have hnn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d :=
    ⟨norm_nonneg _, norm_nonneg _, norm_nonneg _, norm_nonneg _⟩
  have h1 : (a * b) ^ 2 < (c * d) ^ 2 := by nlinarith
  have h2 : a * b < c * d := (sq_lt_sq₀ (by positivity) (by positivity)).mp h1
  have h3 : (a + b) ^ 2 < (c + d) ^ 2 := by nlinarith
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp h3

private lemma ce_slot0_round2_lt :
    ‖ceSlots 0 1 - ceFinal₁ 0‖ + ‖ceSlots 0 0 - ceFinal₁ 1‖ <
      ‖ceSlots 0 0 - ceFinal₁ 0‖ + ‖ceSlots 0 1 - ceFinal₁ 1‖ := by
  set a := ‖ceSlots 0 1 - ceFinal₁ 0‖
  set b := ‖ceSlots 0 0 - ceFinal₁ 1‖
  set c := ‖ceSlots 0 0 - ceFinal₁ 0‖
  set d := ‖ceSlots 0 1 - ceFinal₁ 1‖
  have ha2 : a ^ 2 = 10 / 9 := by rw [norm_sq_fin_two]; simp [ceSlots, ceFinal₁]; norm_num
  have hb2 : b ^ 2 = 85 / 9 := by rw [norm_sq_fin_two]; simp [ceSlots, ceFinal₁]; norm_num
  have hc2 : c ^ 2 = 34 / 9 := by rw [norm_sq_fin_two]; simp [ceSlots, ceFinal₁]; norm_num
  have hd2 : d ^ 2 = 49 / 9 := by rw [norm_sq_fin_two]; simp [ceSlots, ceFinal₁]; norm_num
  have hnn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d :=
    ⟨norm_nonneg _, norm_nonneg _, norm_nonneg _, norm_nonneg _⟩
  have h1 : (a * b) ^ 2 < (65 / 9 : ℝ) ^ 2 := by nlinarith
  have h2 : a * b < 65 / 9 := (sq_lt_sq₀ (by positivity) (by norm_num)).mp h1
  have h3 : (2 / 3 + a * b) ^ 2 < (c * d) ^ 2 := by nlinarith
  have h4 : 2 / 3 + a * b < c * d := (sq_lt_sq₀ (by positivity) (by positivity)).mp h3
  have h5 : (a + b) ^ 2 < (c + d) ^ 2 := by nlinarith
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp h5

private lemma ce_list_finRange_three :
    ((List.finRange 3).map fun s : Fin 3 ↦ (s.val, ceSlots s)) =
      [(0, ceSlots 0), (1, ceSlots 1), (2, ceSlots 2)] := by
  simp [List.finRange]

private lemma ceRound1_unique {c_out : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (h : IsAlg2Round ceSlots ceInit c_out) : c_out = ceFinal₁ := by
  rw [IsAlg2Round, ce_list_finRange_three, isAlg2Steps_cons_iff] at h
  rcases h with ⟨π₀, hopt₀, h₁⟩
  rw [unique_opt_id_of_lt ce_slot0_round1_lt hopt₀, ceMid1_eq, isAlg2Steps_cons_iff] at h₁
  rcases h₁ with ⟨π₁, hopt₁, h₂⟩
  rw [unique_opt_id_of_lt ce_slot1_round1_lt hopt₁, ceMid2_eq, isAlg2Steps_cons_iff] at h₂
  rcases h₂ with ⟨π₂, hopt₂, h₃⟩
  rw [unique_opt_id_of_lt ce_slot2_round1_lt hopt₂, ceFinal₁_eq, isAlg2Steps_nil_iff] at h₃
  exact h₃.symm

private lemma ceRound2_unique {c_out : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (h : IsAlg2Round ceSlots ceFinal₁ c_out) : c_out = ceFinal₂ := by
  rw [IsAlg2Round, ce_list_finRange_three, isAlg2Steps_cons_iff] at h
  rcases h with ⟨π₀, hopt₀, h₁⟩
  rw [unique_opt_swap_of_lt ce_slot0_round2_lt hopt₀] at h₁
  have hswap0 : seqCentroidUpdate 0 ceFinal₁ (ceSlots 0) (Equiv.swap 0 1) =
      ceInit ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext k'; ext i; fin_cases k' <;> fin_cases i <;>
      simp [seqCentroidUpdate_apply, ceInit, ceSlots, ceFinal₁]
  rw [hswap0] at h₁
  have hback := isAlg2Steps_comp_perm (Equiv.swap (0 : Fin 2) 1) h₁
  have hcomp_id : (ceInit ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap (0 : Fin 2) 1 = ceInit := by
    funext k'; simp
  rw [hcomp_id, isAlg2Steps_cons_iff] at hback
  rcases hback with ⟨π₁, hopt₁, h₂⟩
  rw [unique_opt_id_of_lt ce_slot1_round1_lt hopt₁, ceMid2_eq, isAlg2Steps_cons_iff] at h₂
  rcases h₂ with ⟨π₂, hopt₂, h₃⟩
  rw [unique_opt_id_of_lt ce_slot2_round1_lt hopt₂, ceFinal₁_eq, isAlg2Steps_nil_iff] at h₃
  rw [ceFinal₂_eq_comp_swap, h₃]
  funext k'; simp

private lemma ceRound3_unique {c_out : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (h : IsAlg2Round ceSlots ceFinal₂ c_out) : c_out = ceFinal₁ := by
  have hback := isAlg2Steps_comp_perm (Equiv.swap (0 : Fin 2) 1) h
  have h1 : ceFinal₂ ∘ Equiv.swap (0 : Fin 2) 1 = ceFinal₁ := by
    rw [ceFinal₂_eq_comp_swap]; funext k'; simp
  rw [h1] at hback
  have h2 := ceRound2_unique hback
  rw [ceFinal₂_eq_comp_swap] at h2
  funext k'
  simpa using congrFun h2 (Equiv.swap (0 : Fin 2) 1 k')

/-- **Counterexample to Algorithm 2's ordered stopping criterion (line 17 of
`arXiv:2202.08096v1`)**: on `ceSlots` initialized at `ceInit`, any trajectory obeying `IsAlg2Round`
at every round (including `alg2Iter ceSlots ceInit`) has strictly unique optimal matchings at
every slot and enters a strict period-2 oscillation `C^{1, 3} = ceFinal₁`, `C^{2, 3} = ceFinal₂`,
`C^{3, 3} = ceFinal₁`, so `C^{t, 3} ≠ C^{t - 1, 3}` for all `t ≥ 2` and the ordered stopping
test never triggers. -/
theorem alg2_ordered_stopping_period_two_counterexample :
    alg2Iter ceSlots ceInit 1 = ceFinal₁ ∧
      alg2Iter ceSlots ceInit 2 = ceFinal₂ ∧
      alg2Iter ceSlots ceInit 3 = ceFinal₁ ∧
      ceFinal₁ ≠ ceFinal₂ ∧
      (∀ t : ℕ, 2 ≤ t → alg2Iter ceSlots ceInit t ≠ alg2Iter ceSlots ceInit (t - 1)) ∧
      (∀ traj : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2),
        traj 0 = ceInit →
        (∀ t : ℕ, IsAlg2Round ceSlots (traj t) (traj (t + 1))) →
        ∀ t : ℕ, 2 ≤ t → traj t ≠ traj (t - 1)) := by
  have htraj : ∀ traj : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2),
      traj 0 = ceInit →
      (∀ t : ℕ, IsAlg2Round ceSlots (traj t) (traj (t + 1))) →
      ∀ k : ℕ, traj (2 * k + 1) = ceFinal₁ ∧ traj (2 * k + 2) = ceFinal₂ := by
    intro traj h0 hstep k
    induction k with
    | zero =>
      have h1 : traj 1 = ceFinal₁ := ceRound1_unique (h0 ▸ hstep 0)
      exact ⟨h1, ceRound2_unique (h1 ▸ hstep 1)⟩
    | succ k ih =>
      have h1 : traj (2 * (k + 1) + 1) = ceFinal₁ := ceRound3_unique (ih.2 ▸ hstep (2 * k + 2))
      exact ⟨h1, ceRound2_unique (h1 ▸ hstep (2 * k + 3))⟩
  have hne_traj : ∀ traj : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2),
      traj 0 = ceInit →
      (∀ t : ℕ, IsAlg2Round ceSlots (traj t) (traj (t + 1))) →
      ∀ t : ℕ, 2 ≤ t → traj t ≠ traj (t - 1) := by
    intro traj h0 hstep t ht
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' ht
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hp := htraj traj h0 hstep k
      have ht1 : t = 2 * k + 2 := by omega
      have ht0 : t - 1 = 2 * k + 1 := by omega
      rw [ht0, ht1, hp.2, hp.1]; exact ceFinal₁_ne_ceFinal₂.symm
    · have hp1 := htraj traj h0 hstep (k + 1)
      have hp0 := htraj traj h0 hstep k
      have ht1 : t = 2 * (k + 1) + 1 := by omega
      have ht0 : t - 1 = 2 * k + 2 := by omega
      rw [ht0, ht1, hp1.1, hp0.2]; exact ceFinal₁_ne_ceFinal₂
  have hcan : ∀ t : ℕ, IsAlg2Round ceSlots (alg2Iter ceSlots ceInit t)
      (alg2Iter ceSlots ceInit (t + 1)) := fun t ↦ by
    rw [alg2Iter_def, alg2Iter_def, Function.iterate_succ_apply']
    exact isAlg2Round_alg2Round ceSlots _
  have h01 := htraj (alg2Iter ceSlots ceInit) rfl hcan 0
  have h12 := htraj (alg2Iter ceSlots ceInit) rfl hcan 1
  exact ⟨h01.1, h01.2, h12.1, ceFinal₁_ne_ceFinal₂,
    hne_traj (alg2Iter ceSlots ceInit) rfl hcan, hne_traj⟩

/-- **Repaired unlabeled stopping on the counterexample**: modulo cluster label permutations
`Equiv.Perm (Fin 2)`, the centroid configuration stabilizes after round 1 (`C^{2, 3}` is the
swap-relabeling of `C^{1, 3}`, with identical centroid image set and multiset). -/
theorem unlabeled_set_stabilizes_counterexample :
    (∃ τ : Equiv.Perm (Fin 2),
      alg2Iter ceSlots ceInit 2 = alg2Iter ceSlots ceInit 1 ∘ τ) ∧
      Finset.univ.image (alg2Iter ceSlots ceInit 2) =
        Finset.univ.image (alg2Iter ceSlots ceInit 1) ∧
      Multiset.map (alg2Iter ceSlots ceInit 2) Finset.univ.val =
        Multiset.map (alg2Iter ceSlots ceInit 1) Finset.univ.val := by
  have hce := alg2_ordered_stopping_period_two_counterexample
  rw [hce.1, hce.2.1]
  refine ⟨⟨Equiv.swap 0 1, ceFinal₂_eq_comp_swap⟩, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨Equiv.swap 0 1 k, by rw [ceFinal₂_eq_comp_swap]; rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨Equiv.swap 0 1 k, by rw [ceFinal₂_eq_comp_swap]; simp⟩
  · rw [ceFinal₂_eq_comp_swap]
    have hmap : Multiset.map (ceFinal₁ ∘ Equiv.swap (0 : Fin 2) 1) Finset.univ.val =
        Multiset.map ceFinal₁ (Multiset.map (Equiv.swap (0 : Fin 2) 1) Finset.univ.val) :=
      (Multiset.map_map ceFinal₁ (Equiv.swap (0 : Fin 2) 1) Finset.univ.val).symm
    rw [hmap]
    congr 1
    simp

/-- Per-slot optimal squared-Euclidean assignment against fixed centroids `c`. -/
noncomputable def optSlotSqMatching {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c : Fin K_a → EuclideanSpace ℝ (Fin M)) : Fin S → Equiv.Perm (Fin K_a) :=
  fun s ↦ (exists_matchingCost_eq_minAssignmentCost (slotSqCostMatrix (r s) c)).choose.symm

private lemma optSlotSqMatching_spec {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c : Fin K_a → EuclideanSpace ℝ (Fin M)) (s : Fin S) :
    matchingCost (slotSqCostMatrix (r s) c) (optSlotSqMatching r c s).symm =
      minAssignmentCost (slotSqCostMatrix (r s) c) := by
  rw [optSlotSqMatching, Equiv.symm_symm]
  exact (exists_matchingCost_eq_minAssignmentCost (slotSqCostMatrix (r s) c)).choose_spec

/-- Batch centroid vector of the slot-balanced partition `slotAssignmentCluster π`. -/
noncomputable def batchCentroid {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (π : Fin S → Equiv.Perm (Fin K_a)) : Fin K_a → EuclideanSpace ℝ (Fin M) :=
  fun k' ↦ (slotAssignmentCluster π k').centroid ℝ (Function.uncurry r)

/-- **Repaired batch slot-balanced Lloyd step**: assign every slot `s` simultaneously against fixed
centroids `c` by minimizing squared-Euclidean assignment cost `slotSqCostMatrix`, then update each
centroid to the empirical mean across all `S` slots. -/
noncomputable def batchSlotBalancedStep {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c : Fin K_a → EuclideanSpace ℝ (Fin M)) : Fin K_a → EuclideanSpace ℝ (Fin M) :=
  batchCentroid r (optSlotSqMatching r c)

/-- Iterated batch slot-balanced Lloyd updates starting from `c₀`. -/
noncomputable def batchSlotBalancedIter {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c₀ : Fin K_a → EuclideanSpace ℝ (Fin M)) (t : ℕ) :
    Fin K_a → EuclideanSpace ℝ (Fin M) :=
  (batchSlotBalancedStep r)^[t] c₀

/-- **Monotone WCSS descent of the batch slot-balanced Lloyd step**: updating `c` via
`batchSlotBalancedStep r c` with `optSlotSqMatching r c` never increases total `partitionWCSS`. -/
theorem batchSlotBalancedStep_wcss_descent {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (π : Fin S → Equiv.Perm (Fin K_a))
    (c : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    partitionWCSS Finset.univ (slotAssignmentCluster (optSlotSqMatching r c))
        (Function.uncurry r) (batchSlotBalancedStep r c) ≤
      partitionWCSS Finset.univ (slotAssignmentCluster π) (Function.uncurry r) c :=
  (partitionWCSS_centroid_le Finset.univ (slotAssignmentCluster (optSlotSqMatching r c))
    (Function.uncurry r) c).trans (slotSqAssignment_minimizes_partitionWCSS r c
      (optSlotSqMatching r c) (optSlotSqMatching_spec r c) (isSlotBalancedPartition_of_perm π))

private theorem batchSlotBalancedStep_wcss_strict_descent_of_ne {S K_a M : ℕ} (hS : 0 < S)
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (π : Fin S → Equiv.Perm (Fin K_a))
    (c : Fin K_a → EuclideanSpace ℝ (Fin M))
    (hne : batchSlotBalancedStep r c ≠ c) :
    partitionWCSS Finset.univ (slotAssignmentCluster (optSlotSqMatching r c))
        (Function.uncurry r) (batchSlotBalancedStep r c) <
      partitionWCSS Finset.univ (slotAssignmentCluster π) (Function.uncurry r) c := by
  have hk' : ∃ k' : Fin K_a, batchSlotBalancedStep r c k' ≠ c k' := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k₀, hk₀⟩ := hk'
  have hstrict_k₀ :
      clusterWCSS (slotAssignmentCluster (optSlotSqMatching r c) k₀)
          (Function.uncurry r) (batchSlotBalancedStep r c k₀) <
        clusterWCSS (slotAssignmentCluster (optSlotSqMatching r c) k₀)
          (Function.uncurry r) (c k₀) := by
    have hle := clusterWCSS_centroid_le (slotAssignmentCluster (optSlotSqMatching r c) k₀)
      (Function.uncurry r) (c k₀)
    have hne_wcss : clusterWCSS (slotAssignmentCluster (optSlotSqMatching r c) k₀)
          (Function.uncurry r) (c k₀) ≠
        clusterWCSS (slotAssignmentCluster (optSlotSqMatching r c) k₀)
          (Function.uncurry r) (batchSlotBalancedStep r c k₀) := by
      rw [batchSlotBalancedStep, batchCentroid]
      exact mt (clusterWCSS_eq_centroid_iff (slotAssignmentCluster_nonempty hS _ k₀) _ _).mp
        hk₀.symm
    exact lt_of_le_of_ne hle hne_wcss.symm
  have hpart_lt :
      partitionWCSS Finset.univ (slotAssignmentCluster (optSlotSqMatching r c))
          (Function.uncurry r) (batchSlotBalancedStep r c) <
        partitionWCSS Finset.univ (slotAssignmentCluster (optSlotSqMatching r c))
          (Function.uncurry r) c := by
    simp only [partitionWCSS_apply]
    exact Finset.sum_lt_sum (fun k' _ ↦
      clusterWCSS_centroid_le (slotAssignmentCluster (optSlotSqMatching r c) k')
        (Function.uncurry r) (c k')) ⟨k₀, Finset.mem_univ k₀, hstrict_k₀⟩
  exact lt_of_lt_of_le hpart_lt (slotSqAssignment_minimizes_partitionWCSS r c
    (optSlotSqMatching r c) (optSlotSqMatching_spec r c) (isSlotBalancedPartition_of_perm π))

/-- **Finite termination of the repaired batch slot-balanced Lloyd algorithm**: from any initial
centroids `c₀`, `batchSlotBalancedIter r c₀` stabilizes at a fixed point (and hence WCSS and the
cluster partition stabilize) within at most `(K_a !)^S` rounds. -/
theorem batchSlotBalancedStep_finite_termination {S K_a M : ℕ}
    (r : Fin S → Fin K_a → EuclideanSpace ℝ (Fin M))
    (c₀ : Fin K_a → EuclideanSpace ℝ (Fin M)) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ (Nat.factorial K_a) ^ S ∧
      ∀ t' : ℕ, t ≤ t' →
        batchSlotBalancedIter r c₀ t' = batchSlotBalancedIter r c₀ t := by
  by_cases hS : S = 0
  · subst hS
    have hconst : ∀ π₁ π₂ : Fin 0 → Equiv.Perm (Fin K_a),
        batchCentroid r π₁ = batchCentroid r π₂ := fun π₁ π₂ ↦ by
      funext k'
      have h1 : slotAssignmentCluster π₁ k' = ∅ := by ext p; exact Fin.elim0 p.1
      have h2 : slotAssignmentCluster π₂ k' = ∅ := by ext p; exact Fin.elim0 p.1
      simp only [batchCentroid, h1, h2]
    refine ⟨1, le_rfl, by simp, fun t' ht' ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht'
    rw [batchSlotBalancedIter, batchSlotBalancedIter, Function.iterate_succ_apply',
      Function.iterate_one, batchSlotBalancedStep, batchSlotBalancedStep]
    exact hconst _ _
  · have hSpos : 0 < S := Nat.pos_of_ne_zero hS
    let c : ℕ → Fin K_a → EuclideanSpace ℝ (Fin M) := batchSlotBalancedIter r c₀
    let π : ℕ → Fin S → Equiv.Perm (Fin K_a) := fun n ↦ optSlotSqMatching r (c n)
    let W : ℕ → ℝ := fun n ↦ partitionWCSS Finset.univ
      (slotAssignmentCluster (π n)) (Function.uncurry r) (c (n + 1))
    have hc_succ : ∀ n : ℕ, c (n + 1) = batchSlotBalancedStep r (c n) := fun n ↦ by
      simp [c, batchSlotBalancedIter, Function.iterate_succ_apply']
    have hW_antitone : Antitone W := antitone_nat_of_succ_le fun n ↦ by
      change partitionWCSS Finset.univ (slotAssignmentCluster (π (n + 1)))
          (Function.uncurry r) (c (n + 2)) ≤
        partitionWCSS Finset.univ (slotAssignmentCluster (π n))
          (Function.uncurry r) (c (n + 1))
      rw [hc_succ (n + 1)]
      exact batchSlotBalancedStep_wcss_descent r (π n) (c (n + 1))
    let N : ℕ := (Nat.factorial K_a) ^ S
    have hcard : Fintype.card (Fin S → Equiv.Perm (Fin K_a)) < Fintype.card (Fin (N + 1)) := by
      simp [N, Fintype.card_perm, Fintype.card_fin]
    obtain ⟨a, b, hab, hπeq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N + 1) ↦ π i.val) hcard
    have hij : ∃ i j : ℕ, i < j ∧ j ≤ N ∧ π i = π j := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact ⟨a.val, b.val, hlt, Nat.lt_succ_iff.mp b.isLt, hπeq⟩
      · exact ⟨b.val, a.val, hgt, Nat.lt_succ_iff.mp a.isLt, hπeq.symm⟩
    obtain ⟨i, j, hij_lt, hjN, hπij⟩ := hij
    have hc_eq : c (i + 1) = c (j + 1) := by
      rw [hc_succ i, hc_succ j]
      change batchCentroid r (π i) = batchCentroid r (π j)
      rw [hπij]
    have hWiWj : W i = W j := by simp only [W, hπij, hc_eq]
    have hWstep : W (i + 1) = W i := by
      refine le_antisymm (hW_antitone (Nat.le_succ i)) ?_
      rw [hWiWj]
      exact hW_antitone hij_lt
    have hfix : c (i + 2) = c (i + 1) := by
      by_contra hne
      have hlt : W (i + 1) < W i := by
        change partitionWCSS Finset.univ (slotAssignmentCluster (π (i + 1)))
            (Function.uncurry r) (c (i + 2)) <
          partitionWCSS Finset.univ (slotAssignmentCluster (π i))
            (Function.uncurry r) (c (i + 1))
        rw [hc_succ (i + 1)]
        exact batchSlotBalancedStep_wcss_strict_descent_of_ne hSpos r (π i) (c (i + 1))
          (hc_succ (i + 1) ▸ hne)
      linarith
    have hstep_fix : batchSlotBalancedStep r (c (i + 1)) = c (i + 1) := by
      rw [← hc_succ (i + 1), hfix]
    refine ⟨i + 1, Nat.succ_pos i, Nat.lt_of_lt_of_le hij_lt hjN, fun t' ht' ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
    clear ht'
    induction d with
    | zero => rfl
    | succ d ih =>
      change c (i + 1 + d + 1) = c (i + 1)
      have ih' : c (i + 1 + d) = c (i + 1) := ih
      rw [hc_succ (i + 1 + d), ih', hstep_fix]

end ConvergenceAndCounterexample

/-! ### 6. Error Rates & Spectral Efficiency (§VI.B, `\eqref{Pe}`) -/

section ErrorRatesAndSpectralEfficiency

open MeasureTheory

/-- Per-active-user misdetection probability `\eqref{Pe}`: average of $P(m_k \notin \mathcal{L})$
over $k \in K_{\mathrm{a}}$, returning $0$ by totalized division when $K_{\mathrm{a}} = \emptyset$.
-/
noncomputable def misdetectionProb {Ω ι Msg : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K_a : Finset ι) (m : ι → Ω → Msg) (L : Ω → Finset Msg) : ℝ :=
  (∑ k ∈ K_a, P.real {ω | m k ω ∉ L ω}) / (K_a.card : ℝ)

/-- Unfolding lemma for `misdetectionProb`. -/
lemma misdetectionProb_def {Ω ι Msg : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K_a : Finset ι) (m : ι → Ω → Msg) (L : Ω → Finset Msg) :
    misdetectionProb P K_a m L =
      (∑ k ∈ K_a, P.real {ω | m k ω ∉ L ω}) / (K_a.card : ℝ) := rfl

/-- Sample-wise false-alarm rate $|\mathcal{L} \setminus \{m_k : k \in K_{\mathrm{a}}\}| /
|\mathcal{L}|$, returning $0$ by totalized division when $\mathcal{L} = \emptyset$. -/
noncomputable def falseAlarmRate {ι Msg : Type*} [DecidableEq Msg]
    (K_a : Finset ι) (m : ι → Msg) (L : Finset Msg) : ℝ :=
  ((L \ K_a.image m).card : ℝ) / (L.card : ℝ)

/-- Unfolding lemma for `falseAlarmRate`. -/
lemma falseAlarmRate_def {ι Msg : Type*} [DecidableEq Msg]
    (K_a : Finset ι) (m : ι → Msg) (L : Finset Msg) :
    falseAlarmRate K_a m L = ((L \ K_a.image m).card : ℝ) / (L.card : ℝ) := rfl

/-- Expected false-alarm probability `\eqref{Pe}` over $(\Omega, P)$. -/
noncomputable def falseAlarmProb {Ω ι Msg : Type*} [MeasurableSpace Ω] [DecidableEq Msg]
    (P : Measure Ω) (K_a : Finset ι) (m : ι → Ω → Msg) (L : Ω → Finset Msg) : ℝ :=
  ∫ ω, falseAlarmRate K_a (fun k ↦ m k ω) (L ω) ∂P

/-- Unfolding lemma for `falseAlarmProb`. -/
lemma falseAlarmProb_def {Ω ι Msg : Type*} [MeasurableSpace Ω] [DecidableEq Msg]
    (P : Measure Ω) (K_a : Finset ι) (m : ι → Ω → Msg) (L : Ω → Finset Msg) :
    falseAlarmProb P K_a m L = ∫ ω, falseAlarmRate K_a (fun k ↦ m k ω) (L ω) ∂P := rfl

/-- Total URA error rate $P_{\mathrm{e}} = P_{\mathrm{md}} + P_{\mathrm{fa}}$. -/
noncomputable def totalErrorRate {Ω ι Msg : Type*} [MeasurableSpace Ω] [DecidableEq Msg]
    (P : Measure Ω) (K_a : Finset ι) (m : ι → Ω → Msg) (L : Ω → Finset Msg) : ℝ :=
  misdetectionProb P K_a m L + falseAlarmProb P K_a m L

/-- Unfolding lemma for `totalErrorRate`. -/
lemma totalErrorRate_def {Ω ι Msg : Type*} [MeasurableSpace Ω] [DecidableEq Msg]
    (P : Measure Ω) (K_a : Finset ι) (m : ι → Ω → Msg) (L : Ω → Finset Msg) :
    totalErrorRate P K_a m L = misdetectionProb P K_a m L + falseAlarmProb P K_a m L := rfl

/-- System spectral efficiency $\Psi = B K_{\mathrm{a}} / (S N)$ (bits per channel use). -/
noncomputable def spectralEfficiency (B K_a S N : ℕ) : ℝ :=
  (B * K_a : ℝ) / (S * N : ℝ)

/-- Unfolding lemma for `spectralEfficiency`. -/
lemma spectralEfficiency_def (B K_a S N : ℕ) :
    spectralEfficiency B K_a S N = (B * K_a : ℝ) / (S * N : ℝ) := rfl

/-- Nonnegativity of `misdetectionProb`. -/
lemma misdetectionProb_nonneg {Ω ι Msg : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K_a : Finset ι) (m : ι → Ω → Msg) (L : Ω → Finset Msg) :
    0 ≤ misdetectionProb P K_a m L :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Nat.cast_nonneg _)

/-- Upper bound `misdetectionProb P K_a m L ≤ 1` for every probability measure `P`. -/
theorem misdetectionProb_le_one {Ω ι Msg : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (K_a : Finset ι)
    (m : ι → Ω → Msg) (L : Ω → Finset Msg) :
    misdetectionProb P K_a m L ≤ 1 := by
  rw [misdetectionProb_def]
  by_cases hK : K_a.card = 0
  · simp [hK]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))]
    calc ∑ k ∈ K_a, P.real {ω | m k ω ∉ L ω}
        ≤ ∑ _k ∈ K_a, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          have h1 : (P {ω | m k ω ∉ L ω}).toReal ≤ (P Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (Set.subset_univ _))
          simpa [Measure.real, measure_univ] using h1
      _ = (K_a.card : ℝ) := by simp

/-- Nonnegativity of `falseAlarmRate`. -/
lemma falseAlarmRate_nonneg {ι Msg : Type*} [DecidableEq Msg]
    (K_a : Finset ι) (m : ι → Msg) (L : Finset Msg) : 0 ≤ falseAlarmRate K_a m L := by
  rw [falseAlarmRate_def]; positivity

/-- Upper bound `falseAlarmRate K_a m L ≤ 1`. -/
theorem falseAlarmRate_le_one {ι Msg : Type*} [DecidableEq Msg]
    (K_a : Finset ι) (m : ι → Msg) (L : Finset Msg) : falseAlarmRate K_a m L ≤ 1 := by
  rw [falseAlarmRate_def]
  by_cases hL : L.card = 0
  · simp [hL]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL))]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)

/-- Nonnegativity of `falseAlarmProb`. -/
lemma falseAlarmProb_nonneg {Ω ι Msg : Type*} [MeasurableSpace Ω] [DecidableEq Msg]
    (P : Measure Ω) (K_a : Finset ι) (m : ι → Ω → Msg) (L : Ω → Finset Msg) :
    0 ≤ falseAlarmProb P K_a m L :=
  integral_nonneg fun ω ↦ falseAlarmRate_nonneg K_a (fun k ↦ m k ω) (L ω)

/-- Upper bound `falseAlarmProb P K_a m L ≤ 1` for every probability measure `P`. -/
theorem falseAlarmProb_le_one {Ω ι Msg : Type*} [MeasurableSpace Ω] [DecidableEq Msg]
    (P : Measure Ω) [IsProbabilityMeasure P] (K_a : Finset ι)
    (m : ι → Ω → Msg) (L : Ω → Finset Msg) :
    falseAlarmProb P K_a m L ≤ 1 := by
  rw [falseAlarmProb_def]
  by_cases hint : Integrable (fun ω ↦ falseAlarmRate K_a (fun k ↦ m k ω) (L ω)) P
  · calc ∫ ω, falseAlarmRate K_a (fun k ↦ m k ω) (L ω) ∂P
        ≤ ∫ _ω : Ω, (1 : ℝ) ∂P :=
          integral_mono hint (integrable_const (1 : ℝ))
            fun ω ↦ falseAlarmRate_le_one K_a (fun k ↦ m k ω) (L ω)
      _ = 1 := by simp [measureReal_def]
  · rw [integral_undef hint]; exact zero_le_one

/-- Nonnegativity of `totalErrorRate`. -/
lemma totalErrorRate_nonneg {Ω ι Msg : Type*} [MeasurableSpace Ω] [DecidableEq Msg]
    (P : Measure Ω) (K_a : Finset ι) (m : ι → Ω → Msg) (L : Ω → Finset Msg) :
    0 ≤ totalErrorRate P K_a m L :=
  add_nonneg (misdetectionProb_nonneg P K_a m L) (falseAlarmProb_nonneg P K_a m L)

/-- Upper bound `totalErrorRate P K_a m L ≤ 2` for every probability measure `P`. -/
theorem totalErrorRate_le_two {Ω ι Msg : Type*} [MeasurableSpace Ω] [DecidableEq Msg]
    (P : Measure Ω) [IsProbabilityMeasure P] (K_a : Finset ι)
    (m : ι → Ω → Msg) (L : Ω → Finset Msg) :
    totalErrorRate P K_a m L ≤ 2 :=
  (add_le_add (misdetectionProb_le_one P K_a m L)
    (falseAlarmProb_le_one P K_a m L)).trans_eq (by norm_num)

/-- Paper benchmark spectral efficiency (§VI.B, line 596): with $B = 96$ bits per user,
$K_{\mathrm{a}} = 100$ active users, $S = 8$ slots, and $N = 100$ channel uses per slot,
$\Psi = 12$ bits per channel use. -/
theorem spectralEfficiency_benchmark : spectralEfficiency 96 100 8 100 = 12 := by
  rw [spectralEfficiency_def]; norm_num

end ErrorRatesAndSpectralEfficiency

end Papers.arxiv_2202_08096

