module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Probability.Distributions.Uniform.IntegerInterval

/-!
# Perfect Partitions of Random Integers: Core Definitions and Canonical Probability Setup

This module introduces the combinatorial and probabilistic foundations for the multiway perfect
partition problem on `n` independent integers uniformly distributed on `{1, …, M}`
(`arXiv:2210.00656`) under standard Lean axioms.

An ordered partition of `Fin n` into `ν` nonempty parts is modeled as a genuine structure
`OrderedSetPartition n ν` equipped with canonical bridges to surjections `Fin n → Fin ν`
(`OrderedSetPartition.equivSurjection`) and to Mathlib's `Finpartition`
(`OrderedSetPartition.toFinpartition`). The random weights are modeled directly on Mathlib's
product measure `Measure.pi` of `ProbabilityTheory.uniformOn (Set.Icc (1 : ℤ) M)`.

## Main declarations

* `OrderedSetPartition`: ordered partitions of `Fin n` into `ν` nonempty pairwise disjoint subsets,
  with `OrderedSetPartition.partOf`, `OrderedSetPartition.equivSurjection`,
  `OrderedSetPartition.toFinpartition`, `DecidableEq`, and `Fintype`.
* `IsPerfectPartition` and `perfectPartitionCount`: the perfect-partition predicate (equal part
  sums) and counting random variable `Z_n`, together with the divisibility necessary condition
  `dvd_sum_of_isPerfectPartition`.
* `uniformIccMeasure` and `uniformIccPiMeasure`: the discrete uniform distribution on
  `{1, …, M} ⊆ ℤ` and its `n`-fold independent product measure, with
  `iIndepFun_eval_uniformIccPiMeasure`.
* `integral_intCast_uniformIccMeasure`, `integral_sq_uniformIccMeasure`,
  `integral_cube_uniformIccMeasure`, and `secondMomentCoeff`: exact first, second, and third
  moments and the normalized second-moment coefficient `c_M`.
* `partDiffCoord`, `perfectCharKernel`, and `uniformIccCharFun`: the centered Fourier coordinates
  `y_a(x)`, the character kernel `f(x, η)`, and the characteristic function `φ(y)` with its exact
  norm formula `norm_uniformIccCharFun_eq`.

## Source correspondence

Corresponds to the problem setup, definitions, and elementary characteristic-function and moment
identities in `main.tex` (`arXiv:2210.00656`), Sections 1–3.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2210_00656

/-! ### Ordered set partitions -/

/-- An ordered partition of `Fin n` into `ν` nonempty pairwise disjoint subsets. -/
@[ext]
structure OrderedSetPartition (n ν : ℕ) where
  /-- The `a`-th part of the ordered partition. -/
  parts : Fin ν → Finset (Fin n)
  /-- Distinct parts are disjoint. -/
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint parts)
  /-- The union of all parts covers `Fin n`. -/
  biUnion_eq_univ : Finset.univ.biUnion parts = Finset.univ
  /-- Every part is nonempty. -/
  nonempty_parts : ∀ a : Fin ν, (parts a).Nonempty

/-- `OrderedSetPartition n ν` has decidable equality via extensionality of `parts`. -/
instance instDecidableEqOrderedSetPartition (n ν : ℕ) :
    DecidableEq (OrderedSetPartition n ν) :=
  fun S₁ S₂ ↦ decidable_of_iff (S₁.parts = S₂.parts) OrderedSetPartition.ext_iff.symm

namespace OrderedSetPartition

/-- Every element of `Fin n` belongs to a unique part of an ordered set partition. -/
theorem exists_unique_mem {n ν : ℕ} (S : OrderedSetPartition n ν) (j : Fin n) :
    ∃! a : Fin ν, j ∈ S.parts a := by
  have hj : j ∈ Finset.univ.biUnion S.parts := by
    rw [S.biUnion_eq_univ]
    exact Finset.mem_univ j
  obtain ⟨a, _, hja⟩ := Finset.mem_biUnion.mp hj
  refine ⟨a, hja, fun b hjb ↦ ?_⟩
  by_contra hba
  exact Finset.disjoint_left.mp (S.pairwiseDisjoint hba) hjb hja

/-- The unique part index containing `j` in an ordered set partition. -/
def partOf {n ν : ℕ} (S : OrderedSetPartition n ν) (j : Fin n) : Fin ν :=
  (Finset.univ.filter fun a : Fin ν ↦ j ∈ S.parts a).min' <| by
    obtain ⟨a, ha, _⟩ := S.exists_unique_mem j
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩

/-- Unfolding lemma for `OrderedSetPartition.partOf`. -/
lemma partOf_def {n ν : ℕ} (S : OrderedSetPartition n ν) (j : Fin n) :
    S.partOf j = (Finset.univ.filter fun a : Fin ν ↦ j ∈ S.parts a).min' (by
      obtain ⟨a, ha, _⟩ := S.exists_unique_mem j
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩) :=
  rfl

/-- Every element belongs to the part assigned to it by `partOf`. -/
theorem mem_parts_partOf {n ν : ℕ} (S : OrderedSetPartition n ν) (j : Fin n) :
    j ∈ S.parts (S.partOf j) := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun a : Fin ν ↦ j ∈ S.parts a) <| by
    obtain ⟨a, ha, _⟩ := S.exists_unique_mem j
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  exact (Finset.mem_filter.mp hmem).2

@[simp]
theorem partOf_eq_iff {n ν : ℕ} (S : OrderedSetPartition n ν) (j : Fin n) (a : Fin ν) :
    S.partOf j = a ↔ j ∈ S.parts a := by
  constructor
  · rintro rfl
    exact S.mem_parts_partOf j
  · intro hja
    obtain ⟨b, _, huniq⟩ := S.exists_unique_mem j
    exact (huniq (S.partOf j) (S.mem_parts_partOf j)).trans (huniq a hja).symm

/-- The part-index assignment of an ordered set partition is surjective. -/
theorem partOf_surjective {n ν : ℕ} (S : OrderedSetPartition n ν) :
    Function.Surjective S.partOf := by
  intro a
  obtain ⟨j, hj⟩ := S.nonempty_parts a
  exact ⟨j, (S.partOf_eq_iff j a).mpr hj⟩

/-- Summing a function over the parts of an ordered partition recovers the total sum over `Fin n`.
-/
theorem sum_parts {n ν : ℕ} {M : Type*} [AddCommMonoid M]
    (S : OrderedSetPartition n ν) (f : Fin n → M) :
    ∑ a : Fin ν, ∑ j ∈ S.parts a, f j = ∑ j : Fin n, f j := by
  rw [← Finset.sum_biUnion fun a _ b _ hab ↦ S.pairwiseDisjoint hab, S.biUnion_eq_univ]

/-- The cardinalities of the parts of an ordered partition of `Fin n` sum to `n`. -/
theorem sum_card_parts {n ν : ℕ} (S : OrderedSetPartition n ν) :
    ∑ a : Fin ν, (S.parts a).card = n := by
  simpa using S.sum_parts (fun _ ↦ (1 : ℕ))

/-- An ordered partition of `Fin n` into `ν` nonempty parts exists only when `ν ≤ n`. -/
theorem le_of_nonempty {n ν : ℕ} (S : OrderedSetPartition n ν) : ν ≤ n := by
  calc
    ν = ∑ _a : Fin ν, 1 := by simp
    _ ≤ ∑ a : Fin ν, (S.parts a).card :=
      Finset.sum_le_sum fun a _ ↦ Finset.card_pos.mpr (S.nonempty_parts a)
    _ = n := S.sum_card_parts

/-- The canonical bijection between ordered partitions of `Fin n` into `ν` nonempty parts and
surjections `Fin n → Fin ν`, sending a partition to its part-index assignment and a surjection to
its family of fibers. -/
def equivSurjection (n ν : ℕ) :
    OrderedSetPartition n ν ≃ {f : Fin n → Fin ν // Function.Surjective f} where
  toFun S := ⟨S.partOf, S.partOf_surjective⟩
  invFun f :=
    { parts := fun a ↦ Finset.univ.filter fun j ↦ f.1 j = a
      pairwiseDisjoint := fun a b hab ↦ Finset.disjoint_filter.mpr fun j _ hja hjb ↦
        hab (hja.symm.trans hjb)
      biUnion_eq_univ := by
        ext j
        simp
      nonempty_parts := fun a ↦ by
        obtain ⟨j, hj⟩ := f.2 a
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ }
  left_inv S := by
    ext a j
    simp
  right_inv f := Subtype.ext <| funext fun j ↦ by
    simp [partOf_eq_iff]

@[simp, grind =]
theorem equivSurjection_apply_val {n ν : ℕ} (S : OrderedSetPartition n ν) :
    (equivSurjection n ν S).1 = S.partOf :=
  rfl

@[simp, grind =]
theorem equivSurjection_symm_apply_parts {n ν : ℕ}
    (f : {f : Fin n → Fin ν // Function.Surjective f}) (a : Fin ν) :
    ((equivSurjection n ν).symm f).parts a = Finset.univ.filter fun j ↦ f.1 j = a :=
  rfl

/-- `OrderedSetPartition n ν` is finite, equipped with the `Fintype` structure induced by
`equivSurjection`. -/
instance instFintype (n ν : ℕ) : Fintype (OrderedSetPartition n ν) :=
  Fintype.ofEquiv _ (equivSurjection n ν).symm

/-- The cardinality of `OrderedSetPartition n ν` equals the number of surjections `Fin n → Fin ν`.
-/
theorem card_eq_card_surjection (n ν : ℕ) :
    Fintype.card (OrderedSetPartition n ν) =
      Fintype.card {f : Fin n → Fin ν // Function.Surjective f} :=
  Fintype.card_congr (equivSurjection n ν)

/-- Forgetting the part ordering sends `S : OrderedSetPartition n ν` to a canonical Mathlib
`Finpartition` of `Finset.univ : Finset (Fin n)`. -/
def toFinpartition {n ν : ℕ} (S : OrderedSetPartition n ν) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := Finset.univ.image S.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_image] at hp hq
    obtain ⟨a, _, rfl⟩ := hp
    obtain ⟨b, _, rfl⟩ := hq
    exact S.pairwiseDisjoint fun hab ↦ hpq (congrArg S.parts hab)
  sup_parts := by
    rw [Finset.sup_image, Function.id_comp]
    ext j
    simp [← S.biUnion_eq_univ]
  bot_notMem := by
    rw [Finset.mem_image]
    rintro ⟨a, _, ha⟩
    exact (S.nonempty_parts a).ne_empty ha

@[simp]
theorem parts_toFinpartition {n ν : ℕ} (S : OrderedSetPartition n ν) :
    S.toFinpartition.parts = Finset.univ.image S.parts :=
  rfl

end OrderedSetPartition

/-! ### Perfect partitions and counting random variable -/

/-- An ordered partition `S` of `Fin n` into `ν` parts is perfect for integer weights `X` if all
parts have the same sum of weights. -/
def IsPerfectPartition {n ν : ℕ} (X : Fin n → ℤ) (S : OrderedSetPartition n ν) : Prop :=
  ∀ a b : Fin ν, ∑ j ∈ S.parts a, X j = ∑ j ∈ S.parts b, X j

/-- Unfolding lemma for `IsPerfectPartition`. -/
lemma isPerfectPartition_def {n ν : ℕ} (X : Fin n → ℤ) (S : OrderedSetPartition n ν) :
    IsPerfectPartition X S = ∀ a b : Fin ν, ∑ j ∈ S.parts a, X j = ∑ j ∈ S.parts b, X j :=
  rfl

@[simp, grind =]
theorem isPerfectPartition_iff {n ν : ℕ} (X : Fin n → ℤ) (S : OrderedSetPartition n ν) :
    IsPerfectPartition X S ↔ ∀ a b : Fin ν, ∑ j ∈ S.parts a, X j = ∑ j ∈ S.parts b, X j :=
  Iff.rfl

/-- `IsPerfectPartition X S` is decidable for finite ordered set partitions. -/
instance instDecidableIsPerfectPartition {n ν : ℕ} (X : Fin n → ℤ)
    (S : OrderedSetPartition n ν) : Decidable (IsPerfectPartition X S) :=
  inferInstanceAs (Decidable (∀ a b : Fin ν, ∑ j ∈ S.parts a, X j = ∑ j ∈ S.parts b, X j))

/-- A partition is perfect if and only if `ν` times each part sum equals the total weight sum. -/
theorem isPerfectPartition_iff_mul_sum_eq {n ν : ℕ} (X : Fin n → ℤ)
    (S : OrderedSetPartition n ν) :
    IsPerfectPartition X S ↔ ∀ a : Fin ν, (ν : ℤ) * ∑ j ∈ S.parts a, X j = ∑ j : Fin n, X j := by
  constructor
  · intro hS a
    calc
      (ν : ℤ) * ∑ j ∈ S.parts a, X j = ∑ _b : Fin ν, ∑ j ∈ S.parts a, X j := by simp
      _ = ∑ b : Fin ν, ∑ j ∈ S.parts b, X j := Finset.sum_congr rfl fun b _ ↦ hS a b
      _ = ∑ j : Fin n, X j := S.sum_parts X
  · intro h a b
    have hν : (ν : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt a.pos)
    exact mul_left_cancel₀ hν ((h a).trans (h b).symm)

/-- In a perfect partition into `ν` parts, each part sum equals the total sum divided by `ν`. -/
theorem IsPerfectPartition.eq_div {n ν : ℕ} {X : Fin n → ℤ} {S : OrderedSetPartition n ν}
    (hS : IsPerfectPartition X S) (a : Fin ν) :
    ∑ j ∈ S.parts a, X j = (∑ j : Fin n, X j) / (ν : ℤ) := by
  have hν : (ν : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt a.pos)
  rw [← (isPerfectPartition_iff_mul_sum_eq X S).mp hS a, Int.mul_ediv_cancel_left _ hν]

/-- If an ordered partition into `ν` parts is perfect for `X`, then `ν` divides `∑ j, X j`. -/
theorem dvd_sum_of_isPerfectPartition {n ν : ℕ} {X : Fin n → ℤ} {S : OrderedSetPartition n ν}
    (hS : IsPerfectPartition X S) : (ν : ℤ) ∣ ∑ j : Fin n, X j := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have hn : (Finset.univ : Finset (Fin n)) = ∅ := by
      simpa using S.biUnion_eq_univ.symm
    simp [hn]
  · exact ⟨∑ j ∈ S.parts ⟨0, hν⟩, X j,
      ((isPerfectPartition_iff_mul_sum_eq X S).mp hS ⟨0, hν⟩).symm⟩

/-- The number of perfect ordered partitions of `Fin n` into `ν` nonempty parts for integer
weights `X`. -/
def perfectPartitionCount (ν n : ℕ) (X : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun S : OrderedSetPartition n ν ↦ IsPerfectPartition X S).card

/-- Unfolding lemma for `perfectPartitionCount`. -/
lemma perfectPartitionCount_def (ν n : ℕ) (X : Fin n → ℤ) :
    perfectPartitionCount ν n X =
      (Finset.univ.filter fun S : OrderedSetPartition n ν ↦ IsPerfectPartition X S).card :=
  rfl

/-- `perfectPartitionCount ν n X` is positive if and only if some perfect partition exists. -/
theorem perfectPartitionCount_pos_iff (ν n : ℕ) (X : Fin n → ℤ) :
    0 < perfectPartitionCount ν n X ↔ ∃ S : OrderedSetPartition n ν, IsPerfectPartition X S := by
  simp [perfectPartitionCount, Finset.card_pos, Finset.Nonempty]

/-- `perfectPartitionCount ν n X` is zero if and only if no perfect partition exists. -/
theorem perfectPartitionCount_eq_zero_iff (ν n : ℕ) (X : Fin n → ℤ) :
    perfectPartitionCount ν n X = 0 ↔ ∀ S : OrderedSetPartition n ν, ¬ IsPerfectPartition X S := by
  simp [perfectPartitionCount, Finset.filter_eq_empty_iff]

/-- If `ν` does not divide `∑ j, X j`, then there are no perfect ordered partitions into `ν` parts.
-/
theorem perfectPartitionCount_eq_zero_of_not_dvd {ν n : ℕ} {X : Fin n → ℤ}
    (hdvd : ¬ ((ν : ℤ) ∣ ∑ j : Fin n, X j)) : perfectPartitionCount ν n X = 0 :=
  (perfectPartitionCount_eq_zero_iff ν n X).mpr fun _ hS ↦
    hdvd (dvd_sum_of_isPerfectPartition hS)

/-- The number of perfect partitions is bounded above by the total number of ordered partitions. -/
theorem perfectPartitionCount_le_card (ν n : ℕ) (X : Fin n → ℤ) :
    perfectPartitionCount ν n X ≤ Fintype.card (OrderedSetPartition n ν) := by
  simpa [perfectPartitionCount] using
    Finset.card_filter_le (Finset.univ : Finset (OrderedSetPartition n ν))
      (fun S ↦ IsPerfectPartition X S)

/-- There are no perfect partitions into more parts than elements. -/
theorem perfectPartitionCount_eq_zero_of_lt {ν n : ℕ} (h : n < ν) (X : Fin n → ℤ) :
    perfectPartitionCount ν n X = 0 :=
  (perfectPartitionCount_eq_zero_iff ν n X).mpr fun S _ ↦ (not_le_of_gt h) S.le_of_nonempty

/-- `perfectPartitionCount ν n` is measurable on `Fin n → ℤ`. -/
theorem measurable_perfectPartitionCount (ν n : ℕ) :
    Measurable (perfectPartitionCount ν n) :=
  .of_discrete

/-! ### Canonical uniform integer measures -/

/-- The discrete uniform measure on `{1, …, M} ⊆ ℤ` (the zero measure when `M = 0`). -/
noncomputable def uniformIccMeasure (M : ℕ) : Measure ℤ :=
  uniformOn (Set.Icc (1 : ℤ) M)

/-- Unfolding lemma for `uniformIccMeasure`. -/
lemma uniformIccMeasure_def (M : ℕ) : uniformIccMeasure M = uniformOn (Set.Icc (1 : ℤ) M) :=
  rfl

/-- The `n`-fold product of `uniformIccMeasure M`, giving the joint law of `n` independent
integers each uniformly distributed on `{1, …, M}`. -/
noncomputable def uniformIccPiMeasure (n M : ℕ) : Measure (Fin n → ℤ) :=
  Measure.pi fun _ : Fin n ↦ uniformIccMeasure M

/-- Unfolding lemma for `uniformIccPiMeasure`. -/
lemma uniformIccPiMeasure_def (n M : ℕ) :
    uniformIccPiMeasure n M = Measure.pi fun _ : Fin n ↦ uniformIccMeasure M :=
  rfl

@[simp, grind =]
theorem uniformIccMeasure_zero : uniformIccMeasure 0 = 0 :=
  TauCeti.Probability.uniformOn_Icc_int_of_lt (by omega)

@[simp]
theorem uniformIccMeasure_apply_singleton (M : ℕ) (k : ℤ) :
    uniformIccMeasure M {k} = if k ∈ Set.Icc (1 : ℤ) M then (M : ℝ≥0∞)⁻¹ else 0 := by
  simp [uniformIccMeasure]

/-- For `1 ≤ M`, `uniformIccMeasure M` is a probability measure. -/
theorem isProbabilityMeasure_uniformIccMeasure {M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (uniformIccMeasure M) :=
  TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by omega)

/-- `[NeZero M]` instance showing `uniformIccMeasure M` is a probability measure. -/
instance instIsProbabilityMeasureUniformIccMeasure (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformIccMeasure M) :=
  isProbabilityMeasure_uniformIccMeasure (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))

/-- For `1 ≤ M`, `uniformIccPiMeasure n M` is a probability measure. -/
theorem isProbabilityMeasure_uniformIccPiMeasure (n : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (uniformIccPiMeasure n M) := by
  have := isProbabilityMeasure_uniformIccMeasure hM
  exact Measure.pi.instIsProbabilityMeasure _

/-- `[NeZero M]` instance showing `uniformIccPiMeasure n M` is a probability measure. -/
instance instIsProbabilityMeasureUniformIccPiMeasure (n M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformIccPiMeasure n M) :=
  isProbabilityMeasure_uniformIccPiMeasure n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))

/-- Every function on `ℤ` is integrable against `uniformIccMeasure M`. -/
@[simp]
theorem integrable_uniformIccMeasure {E : Type*} [SeminormedAddGroup E] (M : ℕ) (f : ℤ → E) :
    Integrable f (uniformIccMeasure M) :=
  TauCeti.Probability.integrable_uniformOn_Icc_int 1 M f

/-- Integration against `uniformIccMeasure M` is the average over `Finset.Icc (1 : ℤ) M`. -/
theorem integral_uniformIccMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (M : ℕ) (f : ℤ → E) :
    ∫ η, f η ∂uniformIccMeasure M = (M : ℝ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) M, f k := by
  simpa [uniformIccMeasure] using TauCeti.Probability.integral_uniformOn_Icc_int 1 M f

/-- Integration against `uniformIccMeasure M`, indexed by `j ∈ Finset.range M` via `j + 1`. -/
theorem integral_uniformIccMeasure_eq_sum_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M : ℕ) (f : ℤ → E) :
    ∫ η, f η ∂uniformIccMeasure M = (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, f (j + 1 : ℤ) := by
  rw [integral_uniformIccMeasure]
  congr 1
  refine (Finset.sum_nbij (fun j : ℕ ↦ (j + 1 : ℤ)) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    simp only at h
    omega
  · intro k hk
    simp only [Set.mem_Icc, Finset.coe_Icc] at hk
    exact ⟨(k - 1).toNat, by simp only [Finset.coe_range, Set.mem_Iio]; omega,
      by simp only; omega⟩

/-- Under `uniformIccPiMeasure n M` with `1 ≤ M`, the coordinate random variables are mutually
independent. -/
theorem iIndepFun_eval_uniformIccPiMeasure (n : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    iIndepFun (fun (j : Fin n) (X : Fin n → ℤ) ↦ X j) (uniformIccPiMeasure n M) := by
  have := isProbabilityMeasure_uniformIccMeasure hM
  exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Under `uniformIccPiMeasure n M` with `1 ≤ M`, each coordinate has marginal law
`uniformIccMeasure M`. -/
theorem map_eval_uniformIccPiMeasure (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (j : Fin n) :
    (uniformIccPiMeasure n M).map (fun X : Fin n → ℤ ↦ X j) = uniformIccMeasure M := by
  have := isProbabilityMeasure_uniformIccMeasure hM
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ uniformIccMeasure M) j).map_eq

/-! ### Exact moments of `uniformIccMeasure M` -/

private lemma sum_range_succ_sq (M : ℕ) :
    ∑ j ∈ Finset.range M, ((j : ℝ) + 1) ^ 2 = (M : ℝ) * (M + 1) * (2 * M + 1) / 6 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_succ_cube (M : ℕ) :
    ∑ j ∈ Finset.range M, ((j : ℝ) + 1) ^ 3 = (M : ℝ) ^ 2 * (M + 1) ^ 2 / 4 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The mean of `uniformIccMeasure M` (`1 ≤ M`) is `(M + 1) / 2`. -/
theorem integral_intCast_uniformIccMeasure {M : ℕ} (hM : 1 ≤ M) :
    ∫ η : ℤ, (η : ℝ) ∂uniformIccMeasure M = ((M : ℝ) + 1) / 2 := by
  rw [uniformIccMeasure, TauCeti.Probability.integral_intCast_uniformOn_Icc (by omega)]
  push_cast
  ring

/-- The second moment of `uniformIccMeasure M` (`1 ≤ M`) is `(M + 1)(2M + 1) / 6`. -/
theorem integral_sq_uniformIccMeasure {M : ℕ} (hM : 1 ≤ M) :
    ∫ η : ℤ, (η : ℝ) ^ 2 ∂uniformIccMeasure M = ((M : ℝ) + 1) * (2 * M + 1) / 6 := by
  rw [integral_uniformIccMeasure_eq_sum_range, smul_eq_mul]
  have hsum : ∑ j ∈ Finset.range M, (((j + 1 : ℤ) : ℝ)) ^ 2 =
      (M : ℝ) * (M + 1) * (2 * M + 1) / 6 := by
    simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using sum_range_succ_sq M
  rw [hsum]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- The third moment of `uniformIccMeasure M` (`1 ≤ M`) is `M (M + 1)² / 4`. -/
theorem integral_cube_uniformIccMeasure {M : ℕ} (hM : 1 ≤ M) :
    ∫ η : ℤ, (η : ℝ) ^ 3 ∂uniformIccMeasure M = (M : ℝ) * ((M : ℝ) + 1) ^ 2 / 4 := by
  rw [integral_uniformIccMeasure_eq_sum_range, smul_eq_mul]
  have hsum : ∑ j ∈ Finset.range M, (((j + 1 : ℤ) : ℝ)) ^ 3 =
      (M : ℝ) ^ 2 * (M + 1) ^ 2 / 4 := by
    simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using sum_range_succ_cube M
  rw [hsum]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- The normalized second moment `c_M = M⁻² 𝔼[X²]` of the discrete uniform distribution on
`{1, …, M}`. -/
noncomputable def secondMomentCoeff (M : ℕ) : ℝ :=
  (M : ℝ)⁻¹ ^ 2 * ∫ η : ℤ, (η : ℝ) ^ 2 ∂uniformIccMeasure M

/-- Unfolding lemma for `secondMomentCoeff`. -/
lemma secondMomentCoeff_def (M : ℕ) :
    secondMomentCoeff M = (M : ℝ)⁻¹ ^ 2 * ∫ η : ℤ, (η : ℝ) ^ 2 ∂uniformIccMeasure M :=
  rfl

@[simp, grind =]
theorem secondMomentCoeff_zero : secondMomentCoeff 0 = 0 := by
  simp [secondMomentCoeff]

/-- Exact formula for `secondMomentCoeff M` when `1 ≤ M`. -/
theorem secondMomentCoeff_eq {M : ℕ} (hM : 1 ≤ M) :
    secondMomentCoeff M = ((M : ℝ) + 1) * (2 * M + 1) / (6 * (M : ℝ) ^ 2) := by
  rw [secondMomentCoeff, integral_sq_uniformIccMeasure hM]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Exact remainder of `secondMomentCoeff M` above `1 / 3` for `1 ≤ M`. -/
theorem secondMomentCoeff_sub_one_third {M : ℕ} (hM : 1 ≤ M) :
    secondMomentCoeff M - 1 / 3 = (3 * (M : ℝ) + 1) / (6 * (M : ℝ) ^ 2) := by
  rw [secondMomentCoeff_eq hM]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- The normalized second moment `c_M` is at least `1 / 3` for every `1 ≤ M`. -/
theorem one_third_le_secondMomentCoeff {M : ℕ} (hM : 1 ≤ M) :
    (1 : ℝ) / 3 ≤ secondMomentCoeff M := by
  have hdiff : 0 ≤ secondMomentCoeff M - 1 / 3 := by
    rw [secondMomentCoeff_sub_one_third hM]
    positivity
  linarith

/-- The normalized second moment `c_M` is strictly positive for every `1 ≤ M`. -/
theorem secondMomentCoeff_pos {M : ℕ} (hM : 1 ≤ M) : 0 < secondMomentCoeff M :=
  lt_of_lt_of_le (by norm_num) (one_third_le_secondMomentCoeff hM)

/-! ### Fourier coordinates, character kernel, and characteristic function -/

/-- The centered Fourier coordinate `y_a(x) = ν x_a - ∑_b x_b` associated with part `a`. -/
def partDiffCoord (ν : ℕ) (x : Fin ν → ℝ) (a : Fin ν) : ℝ :=
  (ν : ℝ) * x a - ∑ b : Fin ν, x b

/-- Unfolding lemma for `partDiffCoord`. -/
lemma partDiffCoord_def (ν : ℕ) (x : Fin ν → ℝ) (a : Fin ν) :
    partDiffCoord ν x a = (ν : ℝ) * x a - ∑ b : Fin ν, x b :=
  rfl

@[simp, grind =]
theorem partDiffCoord_zero (ν : ℕ) (a : Fin ν) : partDiffCoord ν 0 a = 0 := by
  simp [partDiffCoord]

@[simp]
theorem partDiffCoord_const (ν : ℕ) (c : ℝ) (a : Fin ν) :
    partDiffCoord ν (fun _ ↦ c) a = 0 := by
  simp [partDiffCoord]

/-- Linearity of `partDiffCoord` with respect to addition. -/
theorem partDiffCoord_add (ν : ℕ) (x y : Fin ν → ℝ) (a : Fin ν) :
    partDiffCoord ν (x + y) a = partDiffCoord ν x a + partDiffCoord ν y a := by
  simp only [partDiffCoord, Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- Linearity of `partDiffCoord` with respect to negation. -/
theorem partDiffCoord_neg (ν : ℕ) (x : Fin ν → ℝ) (a : Fin ν) :
    partDiffCoord ν (-x) a = -partDiffCoord ν x a := by
  simp only [partDiffCoord, Pi.neg_apply, Finset.sum_neg_distrib]
  ring

/-- Linearity of `partDiffCoord` with respect to scalar multiplication. -/
theorem partDiffCoord_smul (ν : ℕ) (c : ℝ) (x : Fin ν → ℝ) (a : Fin ν) :
    partDiffCoord ν (c • x) a = c * partDiffCoord ν x a := by
  simp only [partDiffCoord, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Shifting all coordinates of `x` by the same constant leaves `partDiffCoord` unchanged. -/
theorem partDiffCoord_add_const (ν : ℕ) (x : Fin ν → ℝ) (c : ℝ) (a : Fin ν) :
    partDiffCoord ν (fun b ↦ x b + c) a = partDiffCoord ν x a := by
  simp only [partDiffCoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The centered Fourier coordinates sum to zero across all parts. -/
theorem sum_partDiffCoord (ν : ℕ) (x : Fin ν → ℝ) :
    ∑ a : Fin ν, partDiffCoord ν x a = 0 := by
  simp [partDiffCoord, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Continuity of `partDiffCoord ν · a`. -/
theorem continuous_partDiffCoord (ν : ℕ) (a : Fin ν) :
    Continuous (fun x : Fin ν → ℝ ↦ partDiffCoord ν x a) := by
  unfold partDiffCoord
  fun_prop

/-- The Fourier character kernel `f(x, η) = ∑_a exp(i y_a(x) η)` appearing in the integral
representation of `perfectPartitionCount`. -/
noncomputable def perfectCharKernel (ν : ℕ) (x : Fin ν → ℝ) (η : ℤ) : ℂ :=
  ∑ a : Fin ν, Complex.exp (Complex.I * (partDiffCoord ν x a : ℂ) * (η : ℂ))

/-- Unfolding lemma for `perfectCharKernel`. -/
lemma perfectCharKernel_def (ν : ℕ) (x : Fin ν → ℝ) (η : ℤ) :
    perfectCharKernel ν x η =
      ∑ a : Fin ν, Complex.exp (Complex.I * (partDiffCoord ν x a : ℂ) * (η : ℂ)) :=
  rfl

@[simp, grind =]
theorem perfectCharKernel_zero_left (ν : ℕ) (η : ℤ) :
    perfectCharKernel ν 0 η = (ν : ℂ) := by
  simp [perfectCharKernel]

@[simp, grind =]
theorem perfectCharKernel_zero_right (ν : ℕ) (x : Fin ν → ℝ) :
    perfectCharKernel ν x 0 = (ν : ℂ) := by
  simp [perfectCharKernel]

/-- The complex conjugate of `perfectCharKernel ν x η` evaluates the kernel at `-x`. -/
theorem star_perfectCharKernel (ν : ℕ) (x : Fin ν → ℝ) (η : ℤ) :
    starRingEnd ℂ (perfectCharKernel ν x η) = perfectCharKernel ν (-x) η := by
  simp only [perfectCharKernel, map_sum, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, map_intCast, partDiffCoord_neg, Complex.ofReal_neg]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg Complex.exp ?_
  ring

/-- The character kernel `f(x, η)` has modulus at most `ν`. -/
theorem norm_perfectCharKernel_le (ν : ℕ) (x : Fin ν → ℝ) (η : ℤ) :
    ‖perfectCharKernel ν x η‖ ≤ (ν : ℝ) := by
  calc
    ‖perfectCharKernel ν x η‖ ≤
        ∑ a : Fin ν, ‖Complex.exp (Complex.I * (partDiffCoord ν x a : ℂ) * (η : ℂ))‖ :=
      norm_sum_le _ _
    _ = ∑ _a : Fin ν, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have harg : Complex.I * (partDiffCoord ν x a : ℂ) * (η : ℂ) =
          (((partDiffCoord ν x a * (η : ℝ) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    _ = (ν : ℝ) := by simp

/-- Continuity of `perfectCharKernel ν · η`. -/
theorem continuous_perfectCharKernel (ν : ℕ) (η : ℤ) :
    Continuous (fun x : Fin ν → ℝ ↦ perfectCharKernel ν x η) := by
  unfold perfectCharKernel partDiffCoord
  fun_prop

/-- The characteristic function `φ(y) = 𝔼[exp(i y X)]` of the discrete uniform distribution on
`{1, …, M}`. -/
noncomputable def uniformIccCharFun (M : ℕ) (y : ℝ) : ℂ :=
  ∫ η : ℤ, Complex.exp (Complex.I * (y : ℂ) * (η : ℂ)) ∂uniformIccMeasure M

/-- Unfolding lemma for `uniformIccCharFun`. -/
lemma uniformIccCharFun_def (M : ℕ) (y : ℝ) :
    uniformIccCharFun M y =
      ∫ η : ℤ, Complex.exp (Complex.I * (y : ℂ) * (η : ℂ)) ∂uniformIccMeasure M :=
  rfl

@[simp, grind =]
theorem uniformIccCharFun_zero_left (y : ℝ) : uniformIccCharFun 0 y = 0 := by
  simp [uniformIccCharFun]

/-- Explicit finite-sum formula for `uniformIccCharFun M y`. -/
theorem uniformIccCharFun_eq_sum (M : ℕ) (y : ℝ) :
    uniformIccCharFun M y =
      (M : ℂ)⁻¹ * ∑ k ∈ Finset.Icc (1 : ℤ) M, Complex.exp (Complex.I * (y : ℂ) * (k : ℂ)) := by
  rw [uniformIccCharFun, integral_uniformIccMeasure, Complex.real_smul]
  push_cast
  rfl

/-- `uniformIccCharFun M` agrees with Mathlib's `charFun` of the real-cast uniform measure. -/
theorem uniformIccCharFun_eq_charFun (M : ℕ) (y : ℝ) :
    uniformIccCharFun M y = charFun ((uniformIccMeasure M).map (Int.cast : ℤ → ℝ)) y := by
  rw [uniformIccCharFun_eq_sum, uniformIccMeasure,
    TauCeti.Probability.charFun_map_intCast_uniformOn_Icc]
  have hM : (((M : ℤ) + 1 - 1).toNat : ℂ) = (M : ℂ) := by simp
  rw [hM]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ congrArg Complex.exp ?_
  ring

@[simp, grind =]
theorem uniformIccCharFun_zero {M : ℕ} (hM : 1 ≤ M) : uniformIccCharFun M 0 = 1 := by
  rw [uniformIccCharFun_eq_sum]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : (Finset.Icc (1 : ℤ) M).card = M := by
    rw [Int.card_Icc]
    simp
  simp [hcard, inv_mul_cancel₀ hM0]

/-- The characteristic function `uniformIccCharFun M` is bounded in modulus by `1`. -/
theorem norm_uniformIccCharFun_le_one (M : ℕ) (y : ℝ) : ‖uniformIccCharFun M y‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [uniformIccCharFun_eq_sum, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum :
        ‖∑ k ∈ Finset.Icc (1 : ℤ) M, Complex.exp (Complex.I * (y : ℂ) * (k : ℂ))‖ ≤ (M : ℝ) := by
      calc
        ‖∑ k ∈ Finset.Icc (1 : ℤ) M, Complex.exp (Complex.I * (y : ℂ) * (k : ℂ))‖
            ≤ ∑ k ∈ Finset.Icc (1 : ℤ) M, ‖Complex.exp (Complex.I * (y : ℂ) * (k : ℂ))‖ :=
          norm_sum_le _ _
        _ = ∑ _k ∈ Finset.Icc (1 : ℤ) M, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have harg : Complex.I * (y : ℂ) * (k : ℂ) = (((y * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
            push_cast
            ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        _ = (M : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
          simp
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    calc
      (M : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc (1 : ℤ) M, Complex.exp (Complex.I * (y : ℂ) * (k : ℂ))‖
          ≤ (M : ℝ)⁻¹ * M := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM0.le)
      _ = 1 := inv_mul_cancel₀ hM0.ne'

/-- `uniformIccCharFun M` is `2π`-periodic. -/
theorem uniformIccCharFun_add_two_pi (M : ℕ) (y : ℝ) :
    uniformIccCharFun M (y + 2 * Real.pi) = uniformIccCharFun M y := by
  simp only [uniformIccCharFun_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : Complex.I * ((y + 2 * Real.pi : ℝ) : ℂ) * (k : ℂ) =
      Complex.I * (y : ℂ) * (k : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Negating the argument conjugates `uniformIccCharFun M`. -/
theorem uniformIccCharFun_neg (M : ℕ) (y : ℝ) :
    uniformIccCharFun M (-y) = starRingEnd ℂ (uniformIccCharFun M y) := by
  simp only [uniformIccCharFun_eq_sum, map_mul, map_inv₀, map_natCast, map_sum,
    ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, map_intCast, Complex.ofReal_neg]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ congrArg Complex.exp ?_
  ring

/-- The modulus of `uniformIccCharFun M` is an even function. -/
theorem norm_uniformIccCharFun_neg (M : ℕ) (y : ℝ) :
    ‖uniformIccCharFun M (-y)‖ = ‖uniformIccCharFun M y‖ := by
  rw [uniformIccCharFun_neg, Complex.norm_conj]

/-- Continuity of `uniformIccCharFun M`. -/
theorem continuous_uniformIccCharFun (M : ℕ) : Continuous (uniformIccCharFun M) := by
  have hfn : uniformIccCharFun M = fun y : ℝ ↦
      (M : ℂ)⁻¹ * ∑ k ∈ Finset.Icc (1 : ℤ) M, Complex.exp (Complex.I * (y : ℂ) * (k : ℂ)) :=
    funext (uniformIccCharFun_eq_sum M)
  rw [hfn]
  fun_prop

private lemma exp_I_mul_sub_one_eq (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
  have hsin : (2 : ℂ) * Complex.I * (Real.sin (θ / 2) : ℂ) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) := mul_comm _ _
    rw [h1]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp
    simp only [Complex.I_sq]
    ring
  rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  have hadd : Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) := by
    push_cast
    ring
  rw [hadd, add_neg_cancel, Complex.exp_zero]

private lemma norm_exp_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  rw [exp_I_mul_sub_one_eq θ, norm_mul, norm_mul, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- When `sin (y / 2) = 0` and `1 ≤ M`, `uniformIccCharFun M y = 1`. -/
theorem uniformIccCharFun_of_sin_half_eq_zero {M : ℕ} (hM : 1 ≤ M) {y : ℝ}
    (hy : Real.sin (y / 2) = 0) : uniformIccCharFun M y = 1 := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hy
  have hy' : y = 2 * (k : ℝ) * Real.pi := by linarith
  rw [uniformIccCharFun_eq_sum]
  have hterm : ∀ j ∈ Finset.Icc (1 : ℤ) M,
      Complex.exp (Complex.I * (y : ℂ) * (j : ℂ)) = 1 := by
    intro j _
    have harg : Complex.I * (y : ℂ) * (j : ℂ) = ((k * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hy']
      push_cast
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : (((M : ℤ) + 1 - 1).toNat : ℂ) = (M : ℂ) := by simp
  rw [hcard, inv_mul_cancel₀ hM0]

/-- When `sin (y / 2) ≠ 0` and `1 ≤ M`, `uniformIccCharFun M y` admits the closed geometric-sum
expression `e^(i y) (e^(i M y) - 1) / (M (e^(i y) - 1))`. -/
theorem uniformIccCharFun_of_sin_half_ne_zero {M : ℕ} (hM : 1 ≤ M) {y : ℝ}
    (hy : Real.sin (y / 2) ≠ 0) :
    uniformIccCharFun M y =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * (M : ℂ) * (y : ℂ)) - 1) /
          ((M : ℂ) * (Complex.exp (Complex.I * (y : ℂ)) - 1)) := by
  have hexp_ne : Complex.exp ((y : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have h0 : ‖Complex.exp (Complex.I * (y : ℂ)) - 1‖ = 0 := by
      rw [mul_comm, h, sub_self, norm_zero]
    rw [norm_exp_I_mul_sub_one] at h0
    have : |Real.sin (y / 2)| = 0 := by linarith
    exact hy (abs_eq_zero.mp this)
  rw [uniformIccCharFun_eq_charFun, uniformIccMeasure,
    TauCeti.Probability.charFun_map_intCast_uniformOn_Icc_of_exp_ne_one (by omega) hexp_ne]
  push_cast
  have h1 : (y : ℂ) * 1 * Complex.I = Complex.I * (y : ℂ) := by ring
  have h2 : (y : ℂ) * ((M : ℂ) - 1 + 1) * Complex.I = Complex.I * (M : ℂ) * (y : ℂ) := by ring
  have h3 : (y : ℂ) * Complex.I = Complex.I * (y : ℂ) := mul_comm _ _
  have h4 : ((M : ℂ) - 1 + 1) = (M : ℂ) := by ring
  rw [h1, h2, h3, h4]

/-- Exact closed form for `‖uniformIccCharFun M y‖` when `sin (y / 2) ≠ 0` and `1 ≤ M`. -/
theorem norm_uniformIccCharFun_of_sin_half_ne_zero {M : ℕ} (hM : 1 ≤ M) {y : ℝ}
    (hy : Real.sin (y / 2) ≠ 0) :
    ‖uniformIccCharFun M y‖ =
      |Real.sin ((M : ℝ) * y / 2) / ((M : ℝ) * Real.sin (y / 2))| := by
  rw [uniformIccCharFun_of_sin_half_ne_zero hM hy, norm_div, norm_mul, norm_mul]
  have hexp1 : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hargM : Complex.I * (M : ℂ) * (y : ℂ) = Complex.I * (((M : ℝ) * y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp1, one_mul, hargM, norm_exp_I_mul_sub_one ((M : ℝ) * y), norm_exp_I_mul_sub_one y,
    Complex.norm_natCast, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin0 : |Real.sin (y / 2)| ≠ 0 := abs_ne_zero.mpr hy
  field_simp

/-- Exact closed-form formula for the modulus `‖uniformIccCharFun M y‖` for `1 ≤ M`, valid for
all `y : ℝ`. -/
theorem norm_uniformIccCharFun_eq {M : ℕ} (hM : 1 ≤ M) (y : ℝ) :
    ‖uniformIccCharFun M y‖ =
      if Real.sin (y / 2) = 0 then 1
      else |Real.sin ((M : ℝ) * y / 2) / ((M : ℝ) * Real.sin (y / 2))| := by
  split_ifs with hy
  · rw [uniformIccCharFun_of_sin_half_eq_zero hM hy, norm_one]
  · exact norm_uniformIccCharFun_of_sin_half_ne_zero hM hy

/-- The expectation of `perfectCharKernel ν x` under `uniformIccMeasure M` splits as the sum of
`uniformIccCharFun M` over the centered coordinates `partDiffCoord ν x a`. -/
theorem integral_perfectCharKernel_uniformIccMeasure (ν M : ℕ) (x : Fin ν → ℝ) :
    ∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M =
      ∑ a : Fin ν, uniformIccCharFun M (partDiffCoord ν x a) := by
  simp only [perfectCharKernel, uniformIccCharFun_eq_sum, integral_uniformIccMeasure,
    Complex.real_smul, Finset.mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [Finset.sum_comm]

/-- Triangle-inequality bound for the expectation of `perfectCharKernel ν x`. -/
theorem norm_integral_perfectCharKernel_le (ν M : ℕ) (x : Fin ν → ℝ) :
    ‖∫ η : ℤ, perfectCharKernel ν x η ∂uniformIccMeasure M‖ ≤
      ∑ a : Fin ν, ‖uniformIccCharFun M (partDiffCoord ν x a)‖ := by
  rw [integral_perfectCharKernel_uniformIccMeasure]
  exact norm_sum_le _ _

/-! ### Nontrivial concrete witnesses -/

/-- A concrete ordered partition of `Fin 4` into `3` nonempty parts: `({0, 2}, {1}, {3})`. -/
private def witnessPartitionPos : OrderedSetPartition 4 3 where
  parts := ![{0, 2}, {1}, {3}]
  pairwiseDisjoint := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | contradiction | decide
  biUnion_eq_univ := by decide
  nonempty_parts := by decide

/-- A second concrete ordered partition of `Fin 4` into `3` nonempty parts: `({0, 1}, {2}, {3})`. -/
private def witnessPartitionNeg : OrderedSetPartition 4 3 where
  parts := ![{0, 1}, {2}, {3}]
  pairwiseDisjoint := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | contradiction | decide
  biUnion_eq_univ := by decide
  nonempty_parts := by decide

/-- Non-vacuity witness: `OrderedSetPartition 4 3` is nontrivial. -/
theorem nontrivial_orderedSetPartition_four_three : Nontrivial (OrderedSetPartition 4 3) :=
  ⟨⟨witnessPartitionPos, witnessPartitionNeg, by
    intro h
    have h0 : witnessPartitionPos.parts 0 = witnessPartitionNeg.parts 0 :=
      congrArg (fun S : OrderedSetPartition 4 3 ↦ S.parts 0) h
    have h1 : (1 : Fin 4) ∈ witnessPartitionNeg.parts 0 := by simp [witnessPartitionNeg]
    rw [← h0] at h1
    simp [witnessPartitionPos] at h1⟩⟩

/-- Positive witness: `![1, 2, 1, 2]` admits a perfect ordered partition into `3` nonempty parts.
-/
theorem exists_isPerfectPartition_witness :
    ∃ S : OrderedSetPartition 4 3, IsPerfectPartition ![1, 2, 1, 2] S := by
  refine ⟨witnessPartitionPos, fun a b ↦ ?_⟩
  fin_cases a <;> fin_cases b <;> decide

/-- Positive count witness: `perfectPartitionCount 3 4 ![1, 2, 1, 2]` is strictly positive. -/
theorem perfectPartitionCount_witness_pos : 0 < perfectPartitionCount 3 4 ![1, 2, 1, 2] :=
  (perfectPartitionCount_pos_iff 3 4 ![1, 2, 1, 2]).mpr exists_isPerfectPartition_witness

/-- Non-tautology witness on the same weights: `![1, 2, 1, 2]` also admits a non-perfect ordered
partition into `3` nonempty parts. -/
theorem exists_not_isPerfectPartition_witness :
    ∃ S : OrderedSetPartition 4 3, ¬ IsPerfectPartition ![1, 2, 1, 2] S := by
  refine ⟨witnessPartitionNeg, fun h ↦ ?_⟩
  have h01 := h 0 1
  simp [witnessPartitionNeg] at h01

/-- Negative count witness: `![1, 1, 1, 2]` has total sum `5`, not divisible by `3`, so it has
zero perfect ordered partitions into `3` nonempty parts. -/
theorem perfectPartitionCount_witness_zero : perfectPartitionCount 3 4 ![1, 1, 1, 2] = 0 := by
  apply perfectPartitionCount_eq_zero_of_not_dvd
  decide

end Papers.arxiv_2210_00656
