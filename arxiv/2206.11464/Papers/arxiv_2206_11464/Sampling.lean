module

/- Source paper attribution (adapted work):
   Adapted from: Sen Xue and Chuanhou Gao,
   "Use statistical analysis to approximate integrated order batching problem",
   arXiv:2206.11464 (2022-06-22), https://arxiv.org/abs/2206.11464.
   Copyright (c) 2022 Sen Xue and Chuanhou Gao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2206_11464.Formulations
public import Papers.arxiv_2206_11464.Warehouse

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Partitioned-Permutation Sample Space, Monte Carlo Sampling, and Non-Gaussianity

Formalization of Section 3.1 (*Analysis of Probability distribution*) of Sen Xue and Chuanhou Gao,
*"Use statistical analysis to approximate integrated order batching problem"*, `arXiv:2206.11464`
(`main.tex`, lines 280–337).

## Main declarations

- **Feasible `|J|`-partitioned permutations and Observation 1**:
  `Papers.arxiv_2206_11464.PartitionedPerm`,
  `Papers.arxiv_2206_11464.PartitionedPerm.instDecidableEq`,
  `Papers.arxiv_2206_11464.instMeasurableSpacePartitionedPerm`,
  `Papers.arxiv_2206_11464.PartitionedPerm.existsUnique_mem_batches`,
  `Papers.arxiv_2206_11464.PartitionedPerm.biUnion_batches_eq_univ`,
  `Papers.arxiv_2206_11464.PartitionedPerm.card_eq_mul`,
  `Papers.arxiv_2206_11464.partitionedPermToAssign`,
  `Papers.arxiv_2206_11464.partitionedPermToAssign_mem`,
  `Papers.arxiv_2206_11464.partitionedPermEquivPartitionSet`,
  `Papers.arxiv_2206_11464.instFintypePartitionedPerm`,
  `Papers.arxiv_2206_11464.partitionedPermEquivOrderedTuplePartition`,
  `Papers.arxiv_2206_11464.card_partitionedPerm_eq_multinomial`,
  `Papers.arxiv_2206_11464.card_partitionedPerm_mul_factorial_pow`,
  `Papers.arxiv_2206_11464.card_partitionedPerm_eq_zero_of_ne`.
- **Uniform probability space and Monte Carlo Step 1**:
  `Papers.arxiv_2206_11464.uniformBatchMeasure`,
  `Papers.arxiv_2206_11464.uniformBatchMeasure_def`,
  `Papers.arxiv_2206_11464.isProbabilityMeasure_uniformBatchMeasure`,
  `Papers.arxiv_2206_11464.uniformBatchMeasure_singleton_real`,
  `Papers.arxiv_2206_11464.permToPartitionedPerm`,
  `Papers.arxiv_2206_11464.card_fiber_permToPartitionedPerm`,
  `Papers.arxiv_2206_11464.map_uniformPerm_permToPartitionedPerm`.
- **Induced objective random variables**: `Papers.arxiv_2206_11464.inducedObj`,
  `Papers.arxiv_2206_11464.inducedObj_def`, `Papers.arxiv_2206_11464.rvReturn`,
  `Papers.arxiv_2206_11464.rvSshape`, `Papers.arxiv_2206_11464.rvSshapeFix`,
  `Papers.arxiv_2206_11464.rvReturn_eq_returnFixMinVal`,
  `Papers.arxiv_2206_11464.rvReturn_attained`, `Papers.arxiv_2206_11464.rvSshape_attained`,
  `Papers.arxiv_2206_11464.rvSshapeFix_attained`.
- **Finite-space non-Gaussianity**:
  `Papers.arxiv_2206_11464.not_hasLaw_gaussianReal_of_finite`,
  `Papers.arxiv_2206_11464.uniformBatchMeasure_not_hasLaw_gaussianReal`,
  `Papers.arxiv_2206_11464.uniformBatchMeasure_not_hasLaw_gaussianReal_of_exists_ne`.
- **Concrete checks on `sampleWarehouse`**: `Papers.arxiv_2206_11464.samplePartitionedPerm`,
  `Papers.arxiv_2206_11464.card_partitionedPerm_sampleWarehouse`,
  `Papers.arxiv_2206_11464.sampleWarehouse_rvReturn_attained`,
  `Papers.arxiv_2206_11464.sampleWarehouse_rvSshape_attained`,
  `Papers.arxiv_2206_11464.sampleWarehouse_not_hasLaw_gaussianReal`.

## Source correspondence

Anchored to `main.tex` (Section 3.1, lines 280–337):

- Lines 282–289: sample space `Ω` of feasible `|J|`-partitioned permutations
  (`Papers.arxiv_2206_11464.PartitionedPerm`) and Observation 1 bijection with `M_{IJ}`
  (`Papers.arxiv_2206_11464.partitionedPermEquivPartitionSet`), plus exact multinomial/factorial
  counts via `OrderedTuplePartition`
  (`Papers.arxiv_2206_11464.card_partitionedPerm_eq_multinomial`).
- Lines 284, 310, 317: uniform probability measure `P(p) = 1 / |Ω|`
  (`Papers.arxiv_2206_11464.uniformBatchMeasure`) and Monte Carlo Step 1 uniform pushforward from
  `Equiv.Perm I` (`Papers.arxiv_2206_11464.permToPartitionedPerm`,
  `Papers.arxiv_2206_11464.card_fiber_permToPartitionedPerm`,
  `Papers.arxiv_2206_11464.map_uniformPerm_permToPartitionedPerm`).
- Lines 291–306: induced random variables `X^π`,
  `X^R`, and `X^S` (`Papers.arxiv_2206_11464.inducedObj`, `Papers.arxiv_2206_11464.rvReturn`,
  `Papers.arxiv_2206_11464.rvSshape`, `Papers.arxiv_2206_11464.rvSshapeFix`) and fiber
  attainment (`Papers.arxiv_2206_11464.rvReturn_eq_returnFixMinVal`,
  `Papers.arxiv_2206_11464.rvSshape_attained`).
- Lines 319–337: exact finite-support obstruction showing no positive-variance random variable on
  `Ω` has an exact Gaussian law (`Papers.arxiv_2206_11464.not_hasLaw_gaussianReal_of_finite`,
  `Papers.arxiv_2206_11464.uniformBatchMeasure_not_hasLaw_gaussianReal`).

## Formalization notes

- As noted in `Papers/arxiv_2206_11464/Formulations.lean`, the paper's fixed-`y` S-shape equation
  (`\label{Sshape_fix}`, line 298) uses `l_b δ_{jb}` in place of the `2 l_b o_{jb}` term of
  (`\label{objs}`, line 247). Both induced random variables are formalized separately as
  `Papers.arxiv_2206_11464.rvSshape` and `Papers.arxiv_2206_11464.rvSshapeFix`.
- Section 3.1 (lines 319–337) tests finite-sample normality empirically via Kolmogorov–Smirnov
  p-values (`0.8453` and `0.8236`); as a discrete random variable on a finite sample space `Ω`,
  an objective variable can only approximate normality asymptotically, and any `HasLaw X
  (gaussianReal m v) P` on a finite space forces `v = 0`
  (`Papers.arxiv_2206_11464.not_hasLaw_gaussianReal_of_finite`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2206_11464

/-! ### 1. Partitioned permutations and Observation 1 -/

section PartitionedPermSection

/-- A feasible `|J|`-partitioned permutation on order set `I`, batch set `J`, and batch capacity
`C`: a family of pairwise disjoint `C`-element subsets `batches j ⊆ I` covering `I`. -/
@[ext]
structure PartitionedPerm (I J : Type*) [Fintype I] [Fintype J] (C : ℕ) where
  /-- The finite set of orders assigned to each batch `j`. -/
  batches : J → Finset I
  /-- Distinct batches receive disjoint sets of orders. -/
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint batches)
  /-- Every order belongs to at least one batch. -/
  covers : ∀ i : I, ∃ j : J, i ∈ batches j
  /-- Every batch contains exactly `C` orders. -/
  card_batches : ∀ j : J, (batches j).card = C

namespace PartitionedPerm

section Basic

variable {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}

/-- Decidable equality on `PartitionedPerm I J C` inherited from `batches`. -/
instance instDecidableEq [DecidableEq I] : DecidableEq (PartitionedPerm I J C) :=
  fun p q ↦ decidable_of_iff (p.batches = q.batches) PartitionedPerm.ext_iff.symm

/-- Distinct batches of a partitioned permutation are disjoint. -/
lemma batches_disjoint (p : PartitionedPerm I J C) {j₁ j₂ : J} (h : j₁ ≠ j₂) :
    Disjoint (p.batches j₁) (p.batches j₂) :=
  p.pairwiseDisjoint h

/-- Every order `i` belongs to a unique batch `j` of a partitioned permutation `p`. -/
theorem existsUnique_mem_batches (p : PartitionedPerm I J C) (i : I) :
    ∃! j : J, i ∈ p.batches j := by
  obtain ⟨j, hj⟩ := p.covers i
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (p.batches_disjoint hne) hj' hj

/-- The batch sets `p.batches j` cover all of `Finset.univ : Finset I`. -/
theorem biUnion_batches_eq_univ [DecidableEq I] (p : PartitionedPerm I J C) :
    (Finset.univ : Finset J).biUnion p.batches = Finset.univ := by
  ext i
  simp [p.covers i]

/-- Any partitioned permutation forces the balance identity `|I| = C * |J|`. -/
theorem card_eq_mul (p : PartitionedPerm I J C) :
    Fintype.card I = C * Fintype.card J := by
  classical
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset J) : Set J) p.batches :=
    fun _ _ _ _ h ↦ p.pairwiseDisjoint h
  have hcard := congrArg Finset.card p.biUnion_batches_eq_univ
  rw [Finset.card_biUnion hdisj, Finset.card_univ] at hcard
  simpa [p.card_batches, mul_comm] using hcard.symm

/-- If `|I| ≠ C * |J|`, there are no feasible `|J|`-partitioned permutations. -/
theorem isEmpty_of_card_ne (h : Fintype.card I ≠ C * Fintype.card J) :
    IsEmpty (PartitionedPerm I J C) :=
  ⟨fun p ↦ h p.card_eq_mul⟩

end Basic

end PartitionedPerm

/-- Canonical discrete measurable space on `PartitionedPerm I J C`. -/
instance instMeasurableSpacePartitionedPerm (I J : Type*) [Fintype I] [Fintype J] (C : ℕ) :
    MeasurableSpace (PartitionedPerm I J C) :=
  ⊤

section AssignAndBijection

variable {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}

/-- The `0`/`1` order-to-batch assignment matrix `y(p) : I → J → ℝ` associated with a partitioned
permutation `p`. -/
noncomputable def partitionedPermToAssign (p : PartitionedPerm I J C) : I → J → ℝ := by
  classical exact fun i j ↦ if i ∈ p.batches j then 1 else 0

/-- Definitional formula for `partitionedPermToAssign`. -/
lemma partitionedPermToAssign_def (p : PartitionedPerm I J C) :
    partitionedPermToAssign p =
      by classical exact fun i j ↦ if i ∈ p.batches j then 1 else 0 :=
  rfl

@[simp]
lemma partitionedPermToAssign_apply_of_mem {p : PartitionedPerm I J C} {i : I} {j : J}
    (hi : i ∈ p.batches j) :
    partitionedPermToAssign p i j = 1 := by
  classical simp [partitionedPermToAssign_def, hi]

@[simp]
lemma partitionedPermToAssign_apply_of_notMem {p : PartitionedPerm I J C} {i : I} {j : J}
    (hi : i ∉ p.batches j) :
    partitionedPermToAssign p i j = 0 := by
  classical simp [partitionedPermToAssign_def, hi]

@[simp]
lemma partitionedPermToAssign_eq_one_iff (p : PartitionedPerm I J C) (i : I) (j : J) :
    partitionedPermToAssign p i j = 1 ↔ i ∈ p.batches j := by
  by_cases hi : i ∈ p.batches j
  · simp [hi]
  · simp [hi]

@[simp]
lemma partitionedPermToAssign_eq_zero_iff (p : PartitionedPerm I J C) (i : I) (j : J) :
    partitionedPermToAssign p i j = 0 ↔ i ∉ p.batches j := by
  by_cases hi : i ∈ p.batches j
  · simp [hi]
  · simp [hi]

/-- Every assignment matrix `partitionedPermToAssign p` satisfies `IsBatchAssign C`. -/
theorem partitionedPermToAssign_isBatchAssign (p : PartitionedPerm I J C) :
    IsBatchAssign C (partitionedPermToAssign p) := by
  classical
  rw [isBatchAssign_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hi : i ∈ p.batches j
    · right; exact partitionedPermToAssign_apply_of_mem hi
    · left; exact partitionedPermToAssign_apply_of_notMem hi
  · obtain ⟨j₀, hj₀, huniq⟩ := p.existsUnique_mem_batches i
    rw [Finset.sum_eq_single j₀]
    · exact partitionedPermToAssign_apply_of_mem hj₀
    · intro j _ hne
      exact partitionedPermToAssign_apply_of_notMem fun hj ↦ hne (huniq j hj)
    · intro hnotMem
      exact False.elim (hnotMem (Finset.mem_univ j₀))
  · calc
      ∑ i : I, partitionedPermToAssign p i j =
          ∑ i : I, (if i ∈ p.batches j then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ p.batches j
        · simp [hi]
        · simp [hi]
      _ = ((p.batches j).card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        simp
      _ = (C : ℝ) := by rw [p.card_batches j]

/-- Every assignment matrix `partitionedPermToAssign p` belongs to the partition polytope
integer point set `partitionSet I J C`. -/
theorem partitionedPermToAssign_mem (p : PartitionedPerm I J C) :
    partitionedPermToAssign p ∈ partitionSet I J C :=
  (mem_partitionSet_iff).mpr (partitionedPermToAssign_isBatchAssign p)

/-- The assignment map `partitionedPermToAssign` is injective on `PartitionedPerm I J C`. -/
theorem partitionedPermToAssign_injective :
    Function.Injective (partitionedPermToAssign (I := I) (J := J) (C := C)) := by
  intro p q hpq
  ext j i
  rw [← partitionedPermToAssign_eq_one_iff p i j, ← partitionedPermToAssign_eq_one_iff q i j, hpq]

end AssignAndBijection

/-- Canonical bijection between feasible `|J|`-partitioned permutations and integer points of
the order-partition polytope `M_{IJ}`. -/
noncomputable def partitionedPermEquivPartitionSet (I J : Type*) [Fintype I] [Fintype J]
    (C : ℕ) :
    PartitionedPerm I J C ≃ { y : I → J → ℝ // y ∈ partitionSet I J C } :=
  show PartitionedPerm I J C ≃ { y : I → J → ℝ // y ∈ partitionSet I J C } from
    { toFun := fun p ↦ ⟨partitionedPermToAssign p, partitionedPermToAssign_mem p⟩
      invFun := fun y ↦
        let hy : IsBatchAssign C y.1 := (mem_partitionSet_iff).mp y.2
        { batches := hy.batchOrders
          pairwiseDisjoint := fun _ _ h ↦ hy.batchOrders_disjoint h
          covers := fun i ↦ ⟨hy.batchOf i, hy.mem_batchOrders_iff.mpr rfl⟩
          card_batches := hy.card_batchOrders }
      left_inv := fun p ↦ by
        ext j i
        have hy : IsBatchAssign C (partitionedPermToAssign p) :=
          partitionedPermToAssign_isBatchAssign p
        rw [hy.mem_batchOrders_iff, hy.batchOf_eq_iff, partitionedPermToAssign_eq_one_iff]
      right_inv := fun y ↦ by
        ext i j
        have hy : IsBatchAssign C y.1 := (mem_partitionSet_iff).mp y.2
        by_cases hij : y.1 i j = 1
        · have hmem : i ∈ hy.batchOrders j := by
            rw [hy.mem_batchOrders_iff, hy.batchOf_eq_iff]
            exact hij
          change partitionedPermToAssign _ i j = y.1 i j
          rw [partitionedPermToAssign_apply_of_mem hmem, hij]
        · have hnotMem : i ∉ hy.batchOrders j := by
            rw [hy.mem_batchOrders_iff, hy.batchOf_eq_iff]
            exact hij
          have hzero : y.1 i j = 0 :=
            ((isBatchAssign_iff C y.1).mp hy).1 i j |>.resolve_right hij
          change partitionedPermToAssign _ i j = y.1 i j
          rw [partitionedPermToAssign_apply_of_notMem hnotMem, hzero] }

/-- Definitional formula for `partitionedPermEquivPartitionSet`. -/
lemma partitionedPermEquivPartitionSet_def (I J : Type*) [Fintype I] [Fintype J] (C : ℕ)
    (p : PartitionedPerm I J C) :
    (partitionedPermEquivPartitionSet I J C p : I → J → ℝ) = partitionedPermToAssign p :=
  rfl

@[simp]
lemma coe_partitionedPermEquivPartitionSet (I J : Type*) [Fintype I] [Fintype J] (C : ℕ)
    (p : PartitionedPerm I J C) :
    (partitionedPermEquivPartitionSet I J C p : I → J → ℝ) = partitionedPermToAssign p :=
  rfl

@[simp]
lemma mem_batches_partitionedPermEquivPartitionSet_symm (I J : Type*) [Fintype I] [Fintype J]
    (C : ℕ) (y : { y : I → J → ℝ // y ∈ partitionSet I J C }) (j : J) (i : I) :
    i ∈ ((partitionedPermEquivPartitionSet I J C).symm y).batches j ↔ y.1 i j = 1 := by
  have hy : IsBatchAssign C y.1 := (mem_partitionSet_iff).mp y.2
  change i ∈ hy.batchOrders j ↔ y.1 i j = 1
  rw [hy.mem_batchOrders_iff, hy.batchOf_eq_iff]

/-- Fintype instance on `PartitionedPerm I J C` induced from `finite_partitionSet` via
`partitionedPermEquivPartitionSet`. -/
noncomputable instance instFintypePartitionedPerm (I J : Type*) [Fintype I] [Fintype J]
    (C : ℕ) : Fintype (PartitionedPerm I J C) :=
  @Fintype.ofEquiv _ _ (Set.Finite.fintype (finite_partitionSet I J C))
    (partitionedPermEquivPartitionSet I J C).symm

section Cardinality

open PaperLib (OrderedTuplePartition)

/-- Canonical equivalence between `PartitionedPerm I J C` and `OrderedTuplePartition` with
uniform part sizes `C`. -/
noncomputable def partitionedPermEquivOrderedTuplePartition (I J : Type*) [Fintype I] [Fintype J]
    (C : ℕ) :
    PartitionedPerm I J C ≃
      OrderedTuplePartition (Fintype.card I) (Fintype.card J) (fun _ ↦ C) :=
  show PartitionedPerm I J C ≃
      OrderedTuplePartition (Fintype.card I) (Fintype.card J) (fun _ ↦ C) from
    let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
    { toFun := fun p ↦
        { parts := fun l ↦ (p.batches (eJ.symm l)).map eI.toEmbedding
          pairwiseDisjoint := fun _ _ hkl ↦
            (Finset.disjoint_map _).mpr (p.batches_disjoint (eJ.symm.injective.ne hkl))
          biUnion_eq_univ := by
            ext a
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
              Equiv.coe_toEmbedding, iff_true]
            obtain ⟨j, hj⟩ := p.covers (eI.symm a)
            exact ⟨eJ j, eI.symm a, by simpa using hj, by simp⟩
          card_parts := fun l ↦ by rw [Finset.card_map, p.card_batches] }
      invFun := fun q ↦
        { batches := fun j ↦ (q.parts (eJ j)).map eI.symm.toEmbedding
          pairwiseDisjoint := fun _ _ hij ↦
            (Finset.disjoint_map _).mpr (q.parts_disjoint (eJ.injective.ne hij))
          covers := fun i ↦ by
            obtain ⟨l, hl, _⟩ := q.existsUnique_mem_parts (eI i)
            exact ⟨eJ.symm l, Finset.mem_map.mpr ⟨eI i, by simpa using hl, by simp⟩⟩
          card_batches := fun j ↦ by rw [Finset.card_map, q.card_parts] }
      left_inv := fun p ↦ by
        ext j i
        simp
      right_inv := fun q ↦ by
        cases q
        dsimp only
        congr 1
        funext l
        ext a
        simp }

/-- Exact multinomial cardinality of `PartitionedPerm I J C` when `|I| = C * |J|`. -/
theorem card_partitionedPerm_eq_multinomial {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    (hcard : Fintype.card I = C * Fintype.card J) :
    Fintype.card (PartitionedPerm I J C) =
      Nat.multinomial Finset.univ (fun _ : J ↦ C) := by
  have hsum : ∑ _l : Fin (Fintype.card J), C = Fintype.card I := by
    simp [hcard, mul_comm]
  rw [Fintype.card_congr (partitionedPermEquivOrderedTuplePartition I J C),
    OrderedTuplePartition.card_orderedTuplePartition hsum]
  simp only [Nat.multinomial, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.prod_const]

/-- Factorial form of the cardinality of `PartitionedPerm I J C`:
`|Ω| * (C!) ^ |J| = |I|!`. -/
theorem card_partitionedPerm_mul_factorial_pow {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    (hcard : Fintype.card I = C * Fintype.card J) :
    Fintype.card (PartitionedPerm I J C) * (C !) ^ Fintype.card J = (Fintype.card I)! := by
  have hsum : ∑ _l : Fin (Fintype.card J), C = Fintype.card I := by
    simp [hcard, mul_comm]
  have h := OrderedTuplePartition.card_orderedTuplePartition_mul_prod_factorial hsum
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rwa [Fintype.card_congr (partitionedPermEquivOrderedTuplePartition I J C)]

/-- When `|I| ≠ C * |J|`, there are zero feasible `|J|`-partitioned permutations. -/
theorem card_partitionedPerm_eq_zero_of_ne {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    (hne : Fintype.card I ≠ C * Fintype.card J) :
    Fintype.card (PartitionedPerm I J C) = 0 := by
  have : IsEmpty (PartitionedPerm I J C) := PartitionedPerm.isEmpty_of_card_ne hne
  exact Fintype.card_eq_zero

end Cardinality

end PartitionedPermSection

/-! ### 2. Uniform sample space `(Ω, F, P)` and Monte Carlo Step 1 -/

section UniformSampleSpace

/-- The uniform probability measure `P(p) = 1 / |Ω|` on `PartitionedPerm I J C`. -/
noncomputable def uniformBatchMeasure (I J : Type*) [Fintype I] [Fintype J] (C : ℕ)
    [MeasurableSpace (PartitionedPerm I J C)] : Measure (PartitionedPerm I J C) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (PartitionedPerm I J C))

/-- Definitional formula for `uniformBatchMeasure`. -/
lemma uniformBatchMeasure_def (I J : Type*) [Fintype I] [Fintype J] (C : ℕ)
    [MeasurableSpace (PartitionedPerm I J C)] :
    uniformBatchMeasure I J C =
      ProbabilityTheory.uniformOn (Set.univ : Set (PartitionedPerm I J C)) :=
  rfl

/-- Under balanced cardinalities `IsBalanced I J C`, `uniformBatchMeasure I J C` is a probability
measure. -/
theorem isProbabilityMeasure_uniformBatchMeasure {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    [MeasurableSpace (PartitionedPerm I J C)] (hbal : IsBalanced I J C) :
    IsProbabilityMeasure (uniformBatchMeasure I J C) := by
  rw [isBalanced_iff] at hbal
  obtain ⟨y, hy⟩ := exists_isBatchAssign_of_card_eq hbal
  have : Nonempty (PartitionedPerm I J C) :=
    ⟨(partitionedPermEquivPartitionSet I J C).symm ⟨y, hy⟩⟩
  rw [uniformBatchMeasure_def]
  exact ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- Every singleton `{p}` has real probability `(Fintype.card (PartitionedPerm I J C))⁻¹` under
`uniformBatchMeasure I J C`. -/
theorem uniformBatchMeasure_singleton_real {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    [MeasurableSpace (PartitionedPerm I J C)] [MeasurableSingletonClass (PartitionedPerm I J C)]
    (p : PartitionedPerm I J C) :
    (uniformBatchMeasure I J C).real {p} = (Fintype.card (PartitionedPerm I J C) : ℝ)⁻¹ := by
  rw [uniformBatchMeasure_def, measureReal_def, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
    one_div]

/-- Partitioning map: given a grid bijection `eI : I ≃ Fin C × J`, partition a permutation
`σ : Equiv.Perm I` into `|J|` batches of size `C`. -/
def permToPartitionedPerm {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    (eI : I ≃ Fin C × J) (σ : Equiv.Perm I) : PartitionedPerm I J C where
  batches j := Finset.univ.map
    ⟨fun c : Fin C ↦ σ (eI.symm (c, j)), by
      intro c₁ c₂ h
      exact congrArg Prod.fst (eI.symm.injective (σ.injective h))⟩
  pairwiseDisjoint j₁ j₂ hne := by
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hi₁ hi₂
    obtain ⟨c₁, hc₁⟩ := hi₁
    obtain ⟨c₂, hc₂⟩ := hi₂
    have hc₁' : σ (eI.symm (c₁, j₁)) = i := hc₁
    have hc₂' : σ (eI.symm (c₂, j₂)) = i := hc₂
    have heq : (c₁, j₁) = (c₂, j₂) := eI.symm.injective (σ.injective (hc₁'.trans hc₂'.symm))
    exact hne (congrArg Prod.snd heq)
  covers i := by
    refine ⟨(eI (σ.symm i)).2, ?_⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨(eI (σ.symm i)).1, ?_⟩
    change σ (eI.symm ((eI (σ.symm i)).1, (eI (σ.symm i)).2)) = i
    rw [Prod.mk.eta, eI.symm_apply_apply, σ.apply_symm_apply]
  card_batches j := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

@[simp]
lemma mem_batches_permToPartitionedPerm {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    (eI : I ≃ Fin C × J) (σ : Equiv.Perm I) (j : J) (i : I) :
    i ∈ (permToPartitionedPerm eI σ).batches j ↔ (eI (σ.symm i)).2 = j := by
  change i ∈ Finset.univ.map ⟨fun c : Fin C ↦ σ (eI.symm (c, j)), _⟩ ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨c, _, hc⟩
    change σ (eI.symm (c, j)) = i at hc
    rw [← hc, σ.symm_apply_apply, eI.apply_symm_apply]
  · intro hj
    refine ⟨(eI (σ.symm i)).1, Finset.mem_univ _, ?_⟩
    change σ (eI.symm ((eI (σ.symm i)).1, j)) = i
    have hp : ((eI (σ.symm i)).1, j) = eI (σ.symm i) := by ext <;> simp [hj]
    rw [hp, eI.symm_apply_apply, σ.apply_symm_apply]

/-- In the presence of `[DecidableEq I]`, the `j`-th batch of `permToPartitionedPerm eI σ`
coincides with `Finset.univ.image fun c : Fin C ↦ σ (eI.symm (c, j))`. -/
lemma permToPartitionedPerm_batches {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {C : ℕ} (eI : I ≃ Fin C × J) (σ : Equiv.Perm I) (j : J) :
    (permToPartitionedPerm eI σ).batches j =
      Finset.univ.image fun c : Fin C ↦ σ (eI.symm (c, j)) := by
  ext i
  rw [mem_batches_permToPartitionedPerm, Finset.mem_image]
  constructor
  · intro hj
    refine ⟨(eI (σ.symm i)).1, Finset.mem_univ _, ?_⟩
    have hp : ((eI (σ.symm i)).1, j) = eI (σ.symm i) := by ext <;> simp [hj]
    rw [hp, eI.symm_apply_apply, σ.apply_symm_apply]
  · rintro ⟨c, _, rfl⟩
    simp

private noncomputable def permFiberEquiv {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    (eI : I ≃ Fin C × J) (p : PartitionedPerm I J C) :
    { σ : Equiv.Perm I // permToPartitionedPerm eI σ = p } ≃ (∀ j : J, Fin C ≃ p.batches j) where
  toFun σ j :=
    let f : Fin C → p.batches j := fun c ↦
      ⟨σ.1 (eI.symm (c, j)), by
        have hmem : σ.1 (eI.symm (c, j)) ∈ (permToPartitionedPerm eI σ.1).batches j := by
          rw [mem_batches_permToPartitionedPerm]
          simp
        rwa [σ.2] at hmem⟩
    have hfinj : Function.Injective f := fun c₁ c₂ h ↦
      congrArg Prod.fst (eI.symm.injective (σ.1.injective (congrArg Subtype.val h)))
    have hcard : Fintype.card (Fin C) = Fintype.card (p.batches j) := by
      rw [Fintype.card_fin, Fintype.card_coe, p.card_batches j]
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)
  invFun g :=
    let fPerm : I → I := fun i ↦ (g (eI i).2 (eI i).1).1
    have hfPerm_inj : Function.Injective fPerm := fun i₁ i₂ h ↦ by
      have hm₁ : fPerm i₁ ∈ p.batches (eI i₁).2 := (g (eI i₁).2 (eI i₁).1).2
      have hm₂ : fPerm i₂ ∈ p.batches (eI i₂).2 := (g (eI i₂).2 (eI i₂).1).2
      have hj : (eI i₁).2 = (eI i₂).2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (p.batches_disjoint hne) hm₁ (h ▸ hm₂)
      have hc : (eI i₁).1 = (eI i₂).1 := by
        have h_eq_c : ∀ {j : J} {c₁ c₂ : Fin C},
            (g j c₁ : I) = (g j c₂ : I) → c₁ = c₂ := fun {j} {_ _} heq ↦
          (g j).injective (Subtype.ext heq)
        have h' : (g (eI i₂).2 (eI i₁).1 : I) = (g (eI i₂).2 (eI i₂).1 : I) := by
          have hg_eq : ∀ {j₁ j₂ : J} (hj' : j₁ = j₂) (c : Fin C),
              (g j₁ c : I) = (g j₂ c : I) := by
            rintro j₁ _ rfl c
            rfl
          exact (hg_eq hj (eI i₁).1).symm.trans h
        exact h_eq_c h'
      exact eI.injective (Prod.ext hc hj)
    let σ : Equiv.Perm I := Equiv.ofBijective fPerm
      ((Fintype.bijective_iff_injective_and_card fPerm).mpr ⟨hfPerm_inj, rfl⟩)
    ⟨σ, by
      have hg_eq : ∀ {j₁ j₂ : J} (hj' : j₁ = j₂) {c₁ c₂ : Fin C} (hc' : c₁ = c₂),
          (g j₁ c₁ : I) = (g j₂ c₂ : I) := by
        rintro j₁ _ rfl c₁ _ rfl
        rfl
      ext j i
      rw [mem_batches_permToPartitionedPerm]
      constructor
      · intro hj
        have hval : σ (σ.symm i) = (g (eI (σ.symm i)).2 (eI (σ.symm i)).1).1 := rfl
        rw [σ.apply_symm_apply] at hval
        have hmem := (g (eI (σ.symm i)).2 (eI (σ.symm i)).1).2
        rw [← hval] at hmem
        rwa [hj] at hmem
      · intro hi
        let i₀ : I := eI.symm ((g j).symm ⟨i, hi⟩, j)
        have hσi₀ : σ i₀ = i := by
          change (g (eI i₀).2 (eI i₀).1 : I) = i
          have h1 : (g (eI i₀).2 (eI i₀).1 : I) = (g j ((g j).symm ⟨i, hi⟩) : I) :=
            hg_eq (by simp [i₀]) (by simp [i₀])
          rw [h1]
          simp
        have hsymm : σ.symm i = i₀ := σ.symm_apply_eq.mpr hσi₀.symm
        rw [hsymm]
        simp [i₀]⟩
  left_inv σ := by
    ext i
    change (σ.1 (eI.symm ((eI i).1, (eI i).2))) = σ.1 i
    simp
  right_inv g := by
    have hg_eq : ∀ {j₁ j₂ : J} (hj' : j₁ = j₂) {c₁ c₂ : Fin C} (hc' : c₁ = c₂),
        (g j₁ c₁ : I) = (g j₂ c₂ : I) := by
      rintro j₁ _ rfl c₁ _ rfl
      rfl
    funext j
    ext c
    change (g (eI (eI.symm (c, j))).2 (eI (eI.symm (c, j))).1 : I) = (g j c : I)
    exact hg_eq (by simp) (by simp)

/-- Every partitioned permutation `p` has constant fiber size `(C!) ^ |J|` under
`permToPartitionedPerm eI`. -/
theorem card_fiber_permToPartitionedPerm {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {C : ℕ} (eI : I ≃ Fin C × J) (p : PartitionedPerm I J C) :
    Fintype.card { σ : Equiv.Perm I // permToPartitionedPerm eI σ = p } =
      (C !) ^ Fintype.card J := by
  classical
  rw [Fintype.card_congr (permFiberEquiv eI p), Fintype.card_pi]
  have hterm : ∀ j : J, Fintype.card (Fin C ≃ p.batches j) = C ! := fun j ↦ by
    have hcard : Fintype.card (Fin C) = Fintype.card (p.batches j) := by
      rw [Fintype.card_fin, Fintype.card_coe, p.card_batches j]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard), Fintype.card_fin]
  simp [hterm]

/-- Pushing the uniform measure on `Equiv.Perm I` forward along `permToPartitionedPerm eI` yields
`uniformBatchMeasure I J C`. -/
theorem map_uniformPerm_permToPartitionedPerm {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    (eI : I ≃ Fin C × J)
    [MeasurableSpace (Equiv.Perm I)] [MeasurableSingletonClass (Equiv.Perm I)]
    [MeasurableSpace (PartitionedPerm I J C)] [MeasurableSingletonClass (PartitionedPerm I J C)] :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm I))).map
        (permToPartitionedPerm eI) =
      uniformBatchMeasure I J C := by
  classical
  refine Measure.ext_of_singleton fun p ↦ ?_
  have hmeas : Measurable (permToPartitionedPerm eI) := measurable_of_finite _
  rw [Measure.map_apply hmeas (measurableSet_singleton p), uniformBatchMeasure_def,
    ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  have hpre : permToPartitionedPerm eI ⁻¹' {p} =
      ({ σ : Equiv.Perm I | permToPartitionedPerm eI σ = p } : Set (Equiv.Perm I)) := rfl
  have hfin : ({ σ : Equiv.Perm I | permToPartitionedPerm eI σ = p } : Set (Equiv.Perm I)).Finite :=
    Set.toFinite _
  rw [hpre, Measure.count_apply_finite _ hfin]
  have hfib : hfin.toFinset.card =
      Fintype.card { σ : Equiv.Perm I // permToPartitionedPerm eI σ = p } := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun σ ↦ ⟨σ.1, (Set.Finite.mem_toFinset hfin).mp σ.2⟩
        invFun := fun σ ↦ ⟨σ.1, (Set.Finite.mem_toFinset hfin).mpr σ.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcardIJ : Fintype.card I = C * Fintype.card J := by
    rw [Fintype.card_congr eI, Fintype.card_prod, Fintype.card_fin]
  have hmul := card_partitionedPerm_mul_factorial_pow hcardIJ
  rw [hfib, card_fiber_permToPartitionedPerm eI p, Fintype.card_perm, ← hmul, Nat.cast_mul]
  have hpos : (C !) ^ Fintype.card J ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero C)
  have hne0 : (((C !) ^ Fintype.card J : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos
  have hnetop : (((C !) ^ Fintype.card J : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simpa [mul_comm] using
    ENNReal.mul_div_mul_right (1 : ℝ≥0∞) (Fintype.card (PartitionedPerm I J C) : ℝ≥0∞)
      hne0 hnetop

end UniformSampleSpace

/-! ### 3. Induced random variables `X^π`, `X^R`, and `X^S` -/

section InducedRandomVariables

variable {I K J : Type*} [Fintype I] [Fintype J]

/-- The induced objective random variable `X^π(p) = inf { f (y(p), w) | (y(p), w) ∈ P }` on
`PartitionedPerm I J C`. -/
noncomputable def inducedObj {WSpace : Type*} {C : ℕ} (f : (I → J → ℝ) × WSpace → ℝ)
    (P : Set ((I → J → ℝ) × WSpace)) (p : PartitionedPerm I J C) : ℝ :=
  sInf ((fun w ↦ f (partitionedPermToAssign p, w)) ''
    { w | (partitionedPermToAssign p, w) ∈ P })

/-- Definitional formula for `inducedObj`. -/
lemma inducedObj_def {WSpace : Type*} {C : ℕ} (f : (I → J → ℝ) × WSpace → ℝ)
    (P : Set ((I → J → ℝ) × WSpace)) (p : PartitionedPerm I J C) :
    inducedObj f P p =
      sInf ((fun w ↦ f (partitionedPermToAssign p, w)) ''
        { w | (partitionedPermToAssign p, w) ∈ P }) :=
  rfl

/-- Fiber formulation of `inducedObj` in terms of `{ q ∈ P | q.1 = partitionedPermToAssign p }`. -/
lemma inducedObj_eq_sInf_fiber {WSpace : Type*} {C : ℕ} (f : (I → J → ℝ) × WSpace → ℝ)
    (P : Set ((I → J → ℝ) × WSpace)) (p : PartitionedPerm I J C) :
    inducedObj f P p = sInf (f '' { q ∈ P | q.1 = partitionedPermToAssign p }) := by
  rw [inducedObj_def]
  congr 1
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(partitionedPermToAssign p, w), ⟨hw, rfl⟩, rfl⟩
  · rintro ⟨⟨y, w⟩, ⟨hqP, hy⟩, rfl⟩
    dsimp only at hy
    subst hy
    exact ⟨w, hqP, rfl⟩

/-- Whenever `P` is finite and `partitionedPermToAssign p` lies in `Prod.fst '' P`, `inducedObj`
is attained at some point of `P` lying over `partitionedPermToAssign p`. -/
theorem inducedObj_attained_of_finite {WSpace : Type*} {C : ℕ}
    (f : (I → J → ℝ) × WSpace → ℝ) {P : Set ((I → J → ℝ) × WSpace)} (hP : P.Finite)
    (p : PartitionedPerm I J C) (hmem : partitionedPermToAssign p ∈ Prod.fst '' P) :
    ∃ q ∈ P, q.1 = partitionedPermToAssign p ∧ f q = inducedObj f P p := by
  obtain ⟨q₀, hq₀P, hq₀y⟩ := hmem
  let fiber : Set ((I → J → ℝ) × WSpace) := { q ∈ P | q.1 = partitionedPermToAssign p }
  have hfin : fiber.Finite := hP.subset fun _ h ↦ h.1
  have hne : fiber.Nonempty := ⟨q₀, hq₀P, hq₀y⟩
  obtain ⟨qStar, hqStar, hmin⟩ := Set.exists_min_image fiber f hfin hne
  refine ⟨qStar, hqStar.1, hqStar.2, ?_⟩
  rw [inducedObj_eq_sInf_fiber]
  refine le_antisymm ?_ ?_
  · refine le_csInf (hne.image f) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hmin q hq
  · exact csInf_le ⟨f qStar, fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hmin q hq⟩ ⟨qStar, hqStar, rfl⟩

variable [Fintype K]

/-- Return-strategy random variable `X^R` on `PartitionedPerm I J W.capacity`. -/
noncomputable def rvReturn (W : Warehouse I K J) (p : PartitionedPerm I J W.capacity) : ℝ :=
  inducedObj (returnObj W) (returnFeasible W) p

/-- Definitional formula for `rvReturn`. -/
lemma rvReturn_def (W : Warehouse I K J) (p : PartitionedPerm I J W.capacity) :
    rvReturn W p = inducedObj (returnObj W) (returnFeasible W) p :=
  rfl

/-- S-shape random variable `X^S` on `PartitionedPerm I J W.capacity` using `sshapeObj W`. -/
noncomputable def rvSshape (W : Warehouse I K J) (p : PartitionedPerm I J W.capacity) : ℝ :=
  inducedObj (sshapeObj W) (sshapeFeasible W) p

/-- Definitional formula for `rvSshape`. -/
lemma rvSshape_def (W : Warehouse I K J) (p : PartitionedPerm I J W.capacity) :
    rvSshape W p = inducedObj (sshapeObj W) (sshapeFeasible W) p :=
  rfl

/-- Fixed-`y` S-shape random variable on `PartitionedPerm I J W.capacity` using `sshapeFixObj W`. -/
noncomputable def rvSshapeFix (W : Warehouse I K J) (p : PartitionedPerm I J W.capacity) : ℝ :=
  inducedObj (sshapeFixObj W) (sshapeFeasible W) p

/-- Definitional formula for `rvSshapeFix`. -/
lemma rvSshapeFix_def (W : Warehouse I K J) (p : PartitionedPerm I J W.capacity) :
    rvSshapeFix W p = inducedObj (sshapeFixObj W) (sshapeFeasible W) p :=
  rfl

/-- Under valid objective weight and sufficient big-`M` bounds, `rvReturn W p` agrees with the
closed-form return value `returnFixMinVal W (partitionedPermToAssign p)`. -/
theorem rvReturn_eq_returnFixMinVal {W : Warehouse I K J}
    (hw : HasValidWeight W) (hM : HasSufficientBigM W)
    (p : PartitionedPerm I J W.capacity) :
    rvReturn W p = returnFixMinVal W (partitionedPermToAssign p) := by
  rw [rvReturn_def, inducedObj_eq_sInf_fiber]
  exact sInf_returnObj_fixedY W hw hM (partitionedPermToAssign_isBatchAssign p)

/-- Under valid objective weight and sufficient big-`M` bounds, `rvReturn W p` is attained at a
feasible return point `(partitionedPermToAssign p, z*, d*) ∈ returnFeasible W`. -/
theorem rvReturn_attained {W : Warehouse I K J}
    (hw : HasValidWeight W) (hM : HasSufficientBigM W)
    (p : PartitionedPerm I J W.capacity) :
    ∃ pR ∈ returnFeasible W,
      pR.1 = partitionedPermToAssign p ∧ returnObj W pR = rvReturn W p := by
  obtain ⟨hmem, hval, _⟩ :=
    isMinOn_returnObj_fixedY W hw hM (partitionedPermToAssign_isBatchAssign p)
  exact ⟨_, hmem, rfl, hval.trans (rvReturn_eq_returnFixMinVal hw hM p).symm⟩

/-- Under sufficient big-`M` bounds, `rvSshape W p` is attained at some feasible S-shape point
`pS ∈ sshapeFeasible W` with `pS.1 = partitionedPermToAssign p`. -/
theorem rvSshape_attained {W : Warehouse I K J} (hM : HasSufficientBigM W)
    (p : PartitionedPerm I J W.capacity) :
    ∃ pS ∈ sshapeFeasible W,
      pS.1 = partitionedPermToAssign p ∧ sshapeObj W pS = rvSshape W p := by
  rw [rvSshape_def]
  refine inducedObj_attained_of_finite (sshapeObj W) (finite_sshapeFeasible W) p ?_
  rw [projY_sshapeFeasible W hM]
  exact partitionedPermToAssign_mem p

/-- Under sufficient big-`M` bounds, `rvSshapeFix W p` is attained at some feasible S-shape point
`pS ∈ sshapeFeasible W` with `pS.1 = partitionedPermToAssign p`. -/
theorem rvSshapeFix_attained {W : Warehouse I K J} (hM : HasSufficientBigM W)
    (p : PartitionedPerm I J W.capacity) :
    ∃ pS ∈ sshapeFeasible W,
      pS.1 = partitionedPermToAssign p ∧ sshapeFixObj W pS = rvSshapeFix W p := by
  rw [rvSshapeFix_def]
  refine inducedObj_attained_of_finite (sshapeFixObj W) (finite_sshapeFeasible W) p ?_
  rw [projY_sshapeFeasible W hM]
  exact partitionedPermToAssign_mem p

end InducedRandomVariables

/-! ### 4. Finite-space non-Gaussianity theorem -/

section NonGaussianity

/-- Any real random variable `X` on a finite probability space `(Ω, P)` that has a Gaussian law
`gaussianReal m v` must be degenerate (`v = 0`). -/
theorem not_hasLaw_gaussianReal_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) P) :
    v = 0 := by
  by_contra hv
  have hnull : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  have hfin : (Set.range X).Finite := Set.finite_range X
  have h0 : gaussianReal m v (Set.range X) = 0 := hfin.measure_zero (gaussianReal m v)
  have h1 : gaussianReal m v (Set.range X) = 1 := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable hfin.measurableSet,
      Set.preimage_range, measure_univ]
  exact one_ne_zero (h1.symm.trans h0)

/-- No real random variable on the finite partitioned-permutation space `PartitionedPerm I J C`
follows a positive-variance `gaussianReal m v` law under `uniformBatchMeasure I J C`. -/
theorem uniformBatchMeasure_not_hasLaw_gaussianReal {I J : Type*} [Fintype I] [Fintype J] {C : ℕ}
    [MeasurableSpace (PartitionedPerm I J C)] {X : PartitionedPerm I J C → ℝ}
    {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) (uniformBatchMeasure I J C)) :
    v = 0 := by
  have : IsProbabilityMeasure (uniformBatchMeasure I J C) := hX.isProbabilityMeasure
  exact not_hasLaw_gaussianReal_of_finite hX

/-- No non-constant real random variable on `PartitionedPerm I J C` follows `gaussianReal m v`
under `uniformBatchMeasure I J C` for any mean `m` and variance `v`. -/
theorem uniformBatchMeasure_not_hasLaw_gaussianReal_of_exists_ne {I J : Type*} [Fintype I]
    [Fintype J] {C : ℕ} [MeasurableSpace (PartitionedPerm I J C)]
    [MeasurableSingletonClass (PartitionedPerm I J C)] {X : PartitionedPerm I J C → ℝ}
    {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) (uniformBatchMeasure I J C))
    (hne : ∃ p₁ p₂, X p₁ ≠ X p₂) :
    False := by
  have hv0 : v = 0 := uniformBatchMeasure_not_hasLaw_gaussianReal hX
  rw [hv0, gaussianReal_zero_var] at hX
  have hae : X =ᵐ[uniformBatchMeasure I J C] fun _ ↦ m := hX.ae_eq_of_dirac
  have hall : ∀ p : PartitionedPerm I J C, X p = m := fun p ↦ by
    by_contra hne_m
    have hsub : {p} ⊆ { q : PartitionedPerm I J C | ¬ X q = m } := by
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      simpa [hq] using hne_m
    have hzero : uniformBatchMeasure I J C {p} = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    have hpos : uniformBatchMeasure I J C {p} ≠ 0 := by
      rw [uniformBatchMeasure_def, uniformOn_univ, Measure.count_singleton]
      exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩
    exact hpos hzero
  obtain ⟨p₁, p₂, hp⟩ := hne
  exact hp ((hall p₁).trans (hall p₂).symm)

end NonGaussianity

/-! ### 5. Concrete checks on `sampleWarehouse` -/

section SampleWarehouseChecks

private lemma sampleWarehouse_capacity_eq_two : sampleWarehouse.capacity = 2 := by
  have hbal : Fintype.card (Fin 4) = sampleWarehouse.capacity * Fintype.card (Fin 2) :=
    (isBalanced_iff _ _ _).mp sampleWarehouse_balanced
  simp only [Fintype.card_fin] at hbal
  omega

/-- Concrete partitioned permutation `{0, 1}` / `{2, 3}` on `sampleWarehouse`. -/
def samplePartitionedPerm : PartitionedPerm (Fin 4) (Fin 2) sampleWarehouse.capacity where
  batches j := if j = 0 then {0, 1} else {2, 3}
  pairwiseDisjoint j₁ j₂ h := by
    dsimp [Function.onFun]
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  covers i := by fin_cases i <;> [exact ⟨0, by simp⟩; exact ⟨0, by simp⟩;
    exact ⟨1, by simp⟩; exact ⟨1, by simp⟩]
  card_batches j := by fin_cases j <;> simp [sampleWarehouse_capacity_eq_two]

/-- Alternative concrete partitioned permutation `{2, 3}` / `{0, 1}` on `sampleWarehouse`. -/
def samplePartitionedPermAlt : PartitionedPerm (Fin 4) (Fin 2) sampleWarehouse.capacity where
  batches j := if j = 0 then {2, 3} else {0, 1}
  pairwiseDisjoint j₁ j₂ h := by
    dsimp [Function.onFun]
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  covers i := by fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨1, by simp⟩;
    exact ⟨0, by simp⟩; exact ⟨0, by simp⟩]
  card_batches j := by fin_cases j <;> simp [sampleWarehouse_capacity_eq_two]

/-- Exact sample space size `|Ω| = 4! / (2!)^2 = 6` on `sampleWarehouse`. -/
theorem card_partitionedPerm_sampleWarehouse :
    Fintype.card (PartitionedPerm (Fin 4) (Fin 2) sampleWarehouse.capacity) = 6 := by
  have hbal : Fintype.card (Fin 4) = sampleWarehouse.capacity * Fintype.card (Fin 2) :=
    (isBalanced_iff _ _ _).mp sampleWarehouse_balanced
  rw [card_partitionedPerm_eq_multinomial hbal, sampleWarehouse_capacity_eq_two]
  rw [Nat.multinomial, Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  decide

/-- Concrete return attainment witness on `sampleWarehouse`. -/
theorem sampleWarehouse_rvReturn_attained :
    ∃ pR ∈ returnFeasible sampleWarehouse,
      pR.1 = partitionedPermToAssign samplePartitionedPerm ∧
        returnObj sampleWarehouse pR = rvReturn sampleWarehouse samplePartitionedPerm :=
  rvReturn_attained sampleWarehouse_hasValidWeight sampleWarehouse_hasSufficientBigM
    samplePartitionedPerm

/-- Concrete S-shape attainment witness on `sampleWarehouse`. -/
theorem sampleWarehouse_rvSshape_attained :
    ∃ pS ∈ sshapeFeasible sampleWarehouse,
      pS.1 = partitionedPermToAssign samplePartitionedPerm ∧
        sshapeObj sampleWarehouse pS = rvSshape sampleWarehouse samplePartitionedPerm :=
  rvSshape_attained sampleWarehouse_hasSufficientBigM samplePartitionedPerm

/-- Non-vacuity witness for finite non-Gaussianity on `sampleWarehouse`: the non-constant
assignment indicator `fun p ↦ partitionedPermToAssign p 0 0` does not follow any `gaussianReal`
law under `uniformBatchMeasure` (with the discrete measurable space `⊤`). -/
theorem sampleWarehouse_not_hasLaw_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ¬ @HasLaw _ ℝ ⊤ _
      (fun p : PartitionedPerm (Fin 4) (Fin 2) sampleWarehouse.capacity ↦
        partitionedPermToAssign p 0 0)
      (gaussianReal m v)
      (@uniformBatchMeasure (Fin 4) (Fin 2) _ _ sampleWarehouse.capacity ⊤) := by
  intro hX
  refine @uniformBatchMeasure_not_hasLaw_gaussianReal_of_exists_ne
    (Fin 4) (Fin 2) _ _ sampleWarehouse.capacity ⊤ _ _ m v hX
    ⟨samplePartitionedPerm, samplePartitionedPermAlt, ?_⟩
  have h1 : partitionedPermToAssign samplePartitionedPerm 0 0 = 1 :=
    partitionedPermToAssign_apply_of_mem (by simp [samplePartitionedPerm])
  have h0 : partitionedPermToAssign samplePartitionedPermAlt 0 0 = 0 :=
    partitionedPermToAssign_apply_of_notMem (by simp [samplePartitionedPermAlt])
  rw [h1, h0]
  exact one_ne_zero

end SampleWarehouseChecks

end Papers.arxiv_2206_11464
