module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Follow the Math!: The
   mathematics of quantum mechanics as the mathematics of set partitions linearized to (Hilbert)
   vector spaces", arXiv:2208.00384 (v1), https://arxiv.org/abs/2208.00384v1, DOI:
   https://doi.org/10.1007/s10701-022-00608-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_00384.Partitions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logical Entropy of Set Partitions

Formalization of logical entropy as the product probability measure of distinction sets on
`U × U`, block-probability sum-of-squares identities, equiprobable formulas, extremal boundary
values, refinement monotonicity and strict monotonicity, and the Venn-diagram inclusion-exclusion
and chain-rule identities for joint logical entropy, conditional logical entropy, and mutual
logical information.

Recall Mathlib's order convention for `Finpartition (Finset.univ : Finset U)`: `π ≤ σ` means `π`
refines `σ` (`σ ≾ π` in the source paper), `⊥` is the discrete partition (`1_U`), `⊤` is the
indiscrete partition (`0_U` for nonempty `U`), and `π ⊓ σ` is the common refinement / partition
join (`π ∨ σ` in the source paper).

## Main declarations

- `Papers.arxiv_2208_00384.blockProb`, `Papers.arxiv_2208_00384.prodProb`,
  `Papers.arxiv_2208_00384.uniformProb`:
  block probability `Pr(B) = ∑ u ∈ B, p u`, product probability `(p × p)(S)` on `U × U`, and the
  uniform distribution `u ↦ 1 / Fintype.card U`.
- `Papers.arxiv_2208_00384.logicalEntropy`,
  `Papers.arxiv_2208_00384.prodProb_inditSet_eq_sum_sq`,
  `Papers.arxiv_2208_00384.logicalEntropy_eq_one_sub_sum_sq`:
  logical entropy `h(π) = (p × p)(ditSet π)` and its block-probability complement identity
  `h(π) = 1 - ∑ B ∈ π.parts, Pr(B)^2`.
- `Papers.arxiv_2208_00384.logicalEntropy_uniformProb_eq_card_div`,
  `Papers.arxiv_2208_00384.logicalEntropy_uniformProb_eq_one_sub_sum_sq`:
  equiprobable formulas `h(π) = #ditSet π / #(U × U) = 1 - ∑ B ∈ π.parts, (#B / #U)^2`.
- `Papers.arxiv_2208_00384.logicalEntropy_top`, `Papers.arxiv_2208_00384.logicalEntropy_bot`,
  `Papers.arxiv_2208_00384.logicalEntropy_mono`,
  `Papers.arxiv_2208_00384.logicalEntropy_strictMono`:
  extremal values at `⊤` (`0`) and `⊥` (`1 - ∑ u, (p u)^2`), bounds in `[0, 1]`, and antitone
  (strictly antitone for strictly positive weights) behavior with respect to `Finpartition` order.
- `Papers.arxiv_2208_00384.jointLogicalEntropy`,
  `Papers.arxiv_2208_00384.condLogicalEntropy`,
  `Papers.arxiv_2208_00384.mutualLogicalInfo`,
  `Papers.arxiv_2208_00384.jointLogicalEntropy_eq_add_sub_mutual`,
  `Papers.arxiv_2208_00384.jointLogicalEntropy_eq_cond_add_cond_add_mutual`:
  compound logical entropies and the Venn-diagram identities of Figure 5.

## Source correspondence

- `FollowTheMathPaper2.tex` (`arXiv:2208.00384v1`):
  - Section 4 (`\section{Logical entropy: the measure of distinctions}`, lines 454–582),
    Table 3, and Figure 5: `blockProb`, `prodProb`,
    `uniformProb`, `logicalEntropy`, block sum-of-squares identities, equiprobable formulas,
    boundary values at `⊤` and `⊥`, monotonicity/strict monotonicity, `jointLogicalEntropy`,
    `condLogicalEntropy`, `mutualLogicalInfo`, and the inclusion-exclusion / chain-rule identities.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2208_00384

/-! ### 1. Block probability, product probability, and uniform distribution -/

section ProbabilityMeasures

variable {U : Type*}

/-- The probability `Pr(B) = ∑ u ∈ B, p u` of a finite subset `B : Finset U` under point weights
`p : U → ℝ`. -/
def blockProb (p : U → ℝ) (B : Finset U) : ℝ :=
  ∑ u ∈ B, p u

/-- Definitional unfolding of `blockProb`. -/
theorem blockProb_def (p : U → ℝ) (B : Finset U) :
    blockProb p B = ∑ u ∈ B, p u := by
  unfold blockProb; rfl

/-- The block probability of the empty set is `0`. -/
@[simp]
theorem blockProb_empty (p : U → ℝ) :
    blockProb p ∅ = 0 :=
  Finset.sum_empty

/-- The block probability of a singleton `{u}` is `p u`. -/
@[simp]
theorem blockProb_singleton (p : U → ℝ) (u : U) :
    blockProb p {u} = p u :=
  Finset.sum_singleton p u

/-- The block probability of `Finset.univ` is the total weight `∑ u, p u`. -/
theorem blockProb_univ [Fintype U] (p : U → ℝ) :
    blockProb p univ = ∑ u, p u := by
  unfold blockProb; rfl

/-- Nonnegativity of `blockProb` under pointwise nonnegative weights. -/
theorem blockProb_nonneg {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (B : Finset U) :
    0 ≤ blockProb p B :=
  Finset.sum_nonneg fun u _ ↦ hp u

/-- Additivity of `blockProb` on disjoint sets. -/
theorem blockProb_union_of_disjoint [DecidableEq U] (p : U → ℝ) {A B : Finset U}
    (h : Disjoint A B) :
    blockProb p (A ∪ B) = blockProb p A + blockProb p B :=
  Finset.sum_union h

/-- The product measure `(p × p)(S) = ∑ q ∈ S, p q.1 * p q.2` of a finite subset
`S : Finset (U × U)` induced by point weights `p : U → ℝ`. -/
def prodProb (p : U → ℝ) (S : Finset (U × U)) : ℝ :=
  ∑ q ∈ S, p q.1 * p q.2

/-- Definitional unfolding of `prodProb`. -/
theorem prodProb_def (p : U → ℝ) (S : Finset (U × U)) :
    prodProb p S = ∑ q ∈ S, p q.1 * p q.2 := by
  unfold prodProb; rfl

/-- The product probability of the empty set is `0`. -/
@[simp]
theorem prodProb_empty (p : U → ℝ) :
    prodProb p ∅ = 0 :=
  Finset.sum_empty

/-- The product probability of a singleton `{q}` is `p q.1 * p q.2`. -/
@[simp]
theorem prodProb_singleton (p : U → ℝ) (q : U × U) :
    prodProb p {q} = p q.1 * p q.2 :=
  Finset.sum_singleton (fun r : U × U ↦ p r.1 * p r.2) q

/-- The product probability of a Cartesian product `A ×ˢ B` factors as
`blockProb p A * blockProb p B`. -/
theorem prodProb_product (p : U → ℝ) (A B : Finset U) :
    prodProb p (A ×ˢ B) = blockProb p A * blockProb p B := by
  simp only [prodProb_def, blockProb_def, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The product probability of `Finset.univ : Finset (U × U)` is `(∑ u, p u) ^ 2`. -/
@[simp]
theorem prodProb_univ [Fintype U] (p : U → ℝ) :
    prodProb p univ = (∑ u, p u) ^ 2 := by
  rw [← univ_product_univ, prodProb_product, blockProb_univ, sq]

/-- Inclusion-exclusion for `prodProb` on unions `S ∪ T`. -/
@[simp]
theorem prodProb_union [DecidableEq U] (p : U → ℝ) (S T : Finset (U × U)) :
    prodProb p (S ∪ T) = prodProb p S + prodProb p T - prodProb p (S ∩ T) := by
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun q : U × U ↦ p q.1 * p q.2)
  dsimp only [prodProb]
  linarith

/-- Symmetric inclusion-exclusion identity `prodProb p (S ∪ T) + prodProb p (S ∩ T)`. -/
theorem prodProb_union_inter [DecidableEq U] (p : U → ℝ) (S T : Finset (U × U)) :
    prodProb p (S ∪ T) + prodProb p (S ∩ T) = prodProb p S + prodProb p T :=
  Finset.sum_union_inter

/-- Additivity of `prodProb` on disjoint subsets of `U × U`. -/
theorem prodProb_union_of_disjoint [DecidableEq U] (p : U → ℝ) {S T : Finset (U × U)}
    (h : Disjoint S T) :
    prodProb p (S ∪ T) = prodProb p S + prodProb p T :=
  Finset.sum_union h

/-- Decomposition of `prodProb p S` into `S ∩ T` and `S \ T`. -/
theorem prodProb_inter_add_sdiff [DecidableEq U] (p : U → ℝ) (S T : Finset (U × U)) :
    prodProb p (S ∩ T) + prodProb p (S \ T) = prodProb p S := by
  have hdisj : Disjoint (S ∩ T) (S \ T) :=
    Finset.disjoint_left.2 fun q hq₁ hq₂ ↦ (Finset.mem_sdiff.1 hq₂).2 (Finset.mem_inter.1 hq₁).2
  have hunion : S ∩ T ∪ S \ T = S := by
    ext q
    by_cases hq : q ∈ T <;> simp
  rw [← prodProb_union_of_disjoint p hdisj, hunion]

/-- Product probability of a set difference `S \ T`. -/
@[simp]
theorem prodProb_sdiff [DecidableEq U] (p : U → ℝ) (S T : Finset (U × U)) :
    prodProb p (S \ T) = prodProb p S - prodProb p (S ∩ T) := by
  have h := prodProb_inter_add_sdiff p S T
  linarith

/-- Product probability of `S \ T` when `T ⊆ S`. -/
theorem prodProb_sdiff_of_subset [DecidableEq U] (p : U → ℝ) {S T : Finset (U × U)}
    (h : T ⊆ S) :
    prodProb p (S \ T) = prodProb p S - prodProb p T := by
  rw [prodProb_sdiff, Finset.inter_eq_right.2 h]

/-- Product probability of the complement `Sᶜ` in `U × U`. -/
@[simp]
theorem prodProb_compl [Fintype U] [DecidableEq U] (p : U → ℝ) (S : Finset (U × U)) :
    prodProb p Sᶜ = (∑ u, p u) ^ 2 - prodProb p S := by
  rw [Finset.compl_eq_univ_sdiff, prodProb_sdiff_of_subset p (Finset.subset_univ S), prodProb_univ]

/-- Nonnegativity of `prodProb` under pointwise nonnegative weights. -/
theorem prodProb_nonneg {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (S : Finset (U × U)) :
    0 ≤ prodProb p S :=
  Finset.sum_nonneg fun q _ ↦ mul_nonneg (hp q.1) (hp q.2)

/-- Monotonicity of `prodProb` with respect to set inclusion under nonnegative weights. -/
theorem prodProb_mono {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) {S T : Finset (U × U)} (h : S ⊆ T) :
    prodProb p S ≤ prodProb p T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun q _ _ ↦ mul_nonneg (hp q.1) (hp q.2)

/-- Strict monotonicity of `prodProb` with respect to strict inclusion under strictly positive
weights. -/
theorem prodProb_strictMono {p : U → ℝ} (hp : ∀ u, 0 < p u) {S T : Finset (U × U)} (h : S ⊂ T) :
    prodProb p S < prodProb p T := by
  obtain ⟨q, hqT, hqS⟩ := Finset.exists_of_ssubset h
  exact Finset.sum_lt_sum_of_subset h.1 hqT hqS (mul_pos (hp q.1) (hp q.2))
    fun r _ _ ↦ mul_nonneg (hp r.1).le (hp r.2).le

/-- The equiprobable (uniform) probability distribution `u ↦ 1 / Fintype.card U` on a finite
type `U`. -/
noncomputable def uniformProb (U : Type*) [Fintype U] : U → ℝ :=
  fun _ ↦ 1 / (Fintype.card U : ℝ)

/-- Definitional unfolding of `uniformProb`. -/
theorem uniformProb_def (U : Type*) [Fintype U] :
    uniformProb U = fun _ ↦ 1 / (Fintype.card U : ℝ) := by
  unfold uniformProb; rfl

/-- Evaluation of `uniformProb U` at an element `u : U`. -/
@[simp]
theorem uniformProb_apply (U : Type*) [Fintype U] (u : U) :
    uniformProb U u = 1 / (Fintype.card U : ℝ) := by
  unfold uniformProb; rfl

/-- `uniformProb U` is everywhere nonnegative. -/
theorem uniformProb_nonneg (U : Type*) [Fintype U] (u : U) :
    0 ≤ uniformProb U u := by
  simp only [uniformProb_apply]
  positivity

/-- `uniformProb U` is strictly positive when `U` is nonempty. -/
theorem uniformProb_pos (U : Type*) [Fintype U] [Nonempty U] (u : U) :
    0 < uniformProb U u := by
  simp only [uniformProb_apply]
  positivity

/-- The uniform probabilities on a nonempty finite type `U` sum to `1`. -/
theorem sum_uniformProb (U : Type*) [Fintype U] [Nonempty U] :
    ∑ u : U, uniformProb U u = 1 := by
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [uniformProb_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel hcard

/-- Under `uniformProb U`, the probability of a subset `B : Finset U` is `#B / Fintype.card U`. -/
theorem blockProb_uniformProb [Fintype U] (B : Finset U) :
    blockProb (uniformProb U) B = (#B : ℝ) / (Fintype.card U : ℝ) := by
  simp only [blockProb_def, uniformProb_apply, Finset.sum_const, nsmul_eq_mul, mul_one_div]

end ProbabilityMeasures

/-! ### 2. Logical entropy, block-probability identities, and equiprobable formulas -/

section LogicalEntropy

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The logical entropy `h(π) = (p × p)(ditSet π)` of a partition `π` of `Finset.univ : Finset U`
with respect to point weights `p : U → ℝ`, measuring the two-draw probability of obtaining a
distinction of `π`. -/
def logicalEntropy (p : U → ℝ) (π : Finpartition (univ : Finset U)) : ℝ :=
  prodProb p (ditSet π)

/-- Definitional unfolding of `logicalEntropy`. -/
theorem logicalEntropy_def (p : U → ℝ) (π : Finpartition (univ : Finset U)) :
    logicalEntropy p π = prodProb p (ditSet π) := by
  unfold logicalEntropy; rfl

/-- The sum of block probabilities across all blocks of a partition equals the total weight
`∑ u, p u`. -/
theorem sum_blockProb_eq_sum (p : U → ℝ) (π : Finpartition (univ : Finset U)) :
    ∑ B ∈ π.parts, blockProb p B = ∑ u, p u := by
  calc
    ∑ B ∈ π.parts, blockProb p B = ∑ u ∈ π.parts.biUnion id, p u := by
      rw [Finset.sum_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦ π.disjoint hB₁ hB₂ hne]
      rfl
    _ = ∑ u, p u := by
      rw [Finpartition.biUnion_parts]

/-- `inditSet π` decomposes into the disjoint union of block squares `B ×ˢ B` for
`B ∈ π.parts`. -/
theorem inditSet_eq_biUnion_product (π : Finpartition (univ : Finset U)) :
    inditSet π = π.parts.biUnion fun B ↦ B ×ˢ B := by
  ext q
  simp only [mem_inditSet_iff_exists, Finset.mem_biUnion, Finset.mem_product]

/-- The product probability of `inditSet π` equals the sum of squared block probabilities
`∑ B ∈ π.parts, (blockProb p B) ^ 2`. -/
theorem prodProb_inditSet_eq_sum_sq (p : U → ℝ) (π : Finpartition (univ : Finset U)) :
    prodProb p (inditSet π) = ∑ B ∈ π.parts, (blockProb p B) ^ 2 := by
  rw [inditSet_eq_biUnion_product, prodProb_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← prodProb_def, prodProb_product, sq]
  · intro B₁ hB₁ B₂ hB₂ hne
    refine Finset.disjoint_left.2 fun q hq₁ hq₂ ↦ ?_
    exact Finset.disjoint_left.1 (π.disjoint hB₁ hB₂ hne) (Finset.mem_product.1 hq₁).1
      (Finset.mem_product.1 hq₂).1

/-- For a probability distribution `p` (`∑ u, p u = 1`), the logical entropy of `π` equals
`1 - ∑ B ∈ π.parts, (blockProb p B) ^ 2`. -/
theorem logicalEntropy_eq_one_sub_sum_sq {p : U → ℝ} (hp : ∑ u, p u = 1)
    (π : Finpartition (univ : Finset U)) :
    logicalEntropy p π = 1 - ∑ B ∈ π.parts, (blockProb p B) ^ 2 := by
  have htot : logicalEntropy p π + prodProb p (inditSet π) = 1 := by
    rw [logicalEntropy_def, ← prodProb_union_of_disjoint p (disjoint_ditSet_inditSet π),
      ditSet_union_inditSet, prodProb_univ, hp, one_pow]
  rw [prodProb_inditSet_eq_sum_sq] at htot
  linarith

/-- In the equiprobable case (`uniformProb U`), the logical entropy of `π` is the normalized
cardinality `#(ditSet π) / Fintype.card (U × U)`. -/
theorem logicalEntropy_uniformProb_eq_card_div (π : Finpartition (univ : Finset U)) :
    logicalEntropy (uniformProb U) π = (#(ditSet π) : ℝ) / (Fintype.card (U × U) : ℝ) := by
  simp only [logicalEntropy_def, prodProb_def, uniformProb_apply, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul]
  ring

/-- In the equiprobable case on a nonempty finite universe `U`, the logical entropy of `π` equals
`1 - ∑ B ∈ π.parts, (#B / Fintype.card U) ^ 2`. -/
theorem logicalEntropy_uniformProb_eq_one_sub_sum_sq [Nonempty U]
    (π : Finpartition (univ : Finset U)) :
    logicalEntropy (uniformProb U) π =
      1 - ∑ B ∈ π.parts, ((#B : ℝ) / (Fintype.card U : ℝ)) ^ 2 := by
  rw [logicalEntropy_eq_one_sub_sum_sq (sum_uniformProb U)]
  simp only [blockProb_uniformProb]

end LogicalEntropy

/-! ### 3. Extremal values, bounds, and refinement monotonicity -/

section BoundsAndMonotonicity

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The indiscrete partition `⊤` (`0_U`) makes no distinctions and has logical entropy `0`. -/
@[simp]
theorem logicalEntropy_top (p : U → ℝ) :
    logicalEntropy p ⊤ = 0 := by
  rw [logicalEntropy_def, ditSet_top, prodProb_empty]

/-- For a probability distribution `p` (`∑ u, p u = 1`), the discrete partition `⊥` (`1_U`) has
logical entropy `1 - ∑ u, (p u) ^ 2`. -/
theorem logicalEntropy_bot {p : U → ℝ} (hp : ∑ u, p u = 1) :
    logicalEntropy p ⊥ = 1 - ∑ u, (p u) ^ 2 := by
  rw [logicalEntropy_eq_one_sub_sum_sq hp, Finpartition.parts_bot, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, blockProb_singleton]

/-- In the equiprobable case on a nonempty finite universe `U`, the discrete partition `⊥` has
logical entropy `1 - 1 / Fintype.card U`. -/
theorem logicalEntropy_uniformProb_bot [Nonempty U] :
    logicalEntropy (uniformProb U) ⊥ = 1 - 1 / (Fintype.card U : ℝ) := by
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [logicalEntropy_bot (sum_uniformProb U)]
  simp only [uniformProb_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  field_simp [hcard]

/-- Logical entropy is nonnegative whenever point weights are nonnegative. -/
theorem logicalEntropy_nonneg {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (π : Finpartition (univ : Finset U)) :
    0 ≤ logicalEntropy p π :=
  prodProb_nonneg hp (ditSet π)

/-- Logical entropy is at most `1` for any probability distribution `p`. -/
theorem logicalEntropy_le_one {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (hsum : ∑ u, p u = 1)
    (π : Finpartition (univ : Finset U)) :
    logicalEntropy p π ≤ 1 := by
  calc
    logicalEntropy p π = prodProb p (ditSet π) := rfl
    _ ≤ prodProb p univ := prodProb_mono hp (Finset.subset_univ _)
    _ = 1 := by rw [prodProb_univ, hsum, one_pow]

/-- Refinement monotonicity (antitone property in Mathlib's `Finpartition` order): if `π` refines
`σ` (`π ≤ σ`) and weights are nonnegative, then `logicalEntropy p σ ≤ logicalEntropy p π`. -/
theorem logicalEntropy_mono {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    {π σ : Finpartition (univ : Finset U)} (h : π ≤ σ) :
    logicalEntropy p σ ≤ logicalEntropy p π :=
  prodProb_mono hp (le_iff_ditSet_subset.1 h)

/-- Strict refinement monotonicity: if `π` strictly refines `σ` (`π < σ`) and all point weights
are strictly positive, then `logicalEntropy p σ < logicalEntropy p π`. -/
theorem logicalEntropy_strictMono {p : U → ℝ} (hp : ∀ u, 0 < p u)
    {π σ : Finpartition (univ : Finset U)} (h : π < σ) :
    logicalEntropy p σ < logicalEntropy p π := by
  refine prodProb_strictMono hp (Finset.ssubset_iff_subset_ne.2 ⟨le_iff_ditSet_subset.1 h.le, ?_⟩)
  intro heq
  exact h.ne (ditSet_inj.1 heq).symm

end BoundsAndMonotonicity

/-! ### 4. Compound logical entropies and Venn-diagram identities (Figure 5) -/

section CompoundEntropies

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The joint logical entropy `h(π ∨ σ)` of two partitions `π` and `σ`, defined as the logical
entropy `logicalEntropy p (π ⊓ σ)` of their common refinement `π ⊓ σ` (the partition join in
refinement order). -/
def jointLogicalEntropy (p : U → ℝ) (π σ : Finpartition (univ : Finset U)) : ℝ :=
  logicalEntropy p (π ⊓ σ)

/-- Definitional unfolding of `jointLogicalEntropy`. -/
theorem jointLogicalEntropy_def (p : U → ℝ) (π σ : Finpartition (univ : Finset U)) :
    jointLogicalEntropy p π σ = logicalEntropy p (π ⊓ σ) := by
  unfold jointLogicalEntropy; rfl

/-- The conditional logical entropy `h(σ | π) = (p × p)(ditSet σ \ ditSet π)`, measuring the
distinctions of `σ` not already made by `π`. -/
def condLogicalEntropy (p : U → ℝ) (σ π : Finpartition (univ : Finset U)) : ℝ :=
  prodProb p (ditSet σ \ ditSet π)

/-- Definitional unfolding of `condLogicalEntropy`. -/
theorem condLogicalEntropy_def (p : U → ℝ) (σ π : Finpartition (univ : Finset U)) :
    condLogicalEntropy p σ π = prodProb p (ditSet σ \ ditSet π) := by
  unfold condLogicalEntropy; rfl

/-- The mutual logical information `m(π, σ) = (p × p)(ditSet π ∩ ditSet σ)`, measuring the
distinctions common to both `π` and `σ`. -/
def mutualLogicalInfo (p : U → ℝ) (π σ : Finpartition (univ : Finset U)) : ℝ :=
  prodProb p (ditSet π ∩ ditSet σ)

/-- Definitional unfolding of `mutualLogicalInfo`. -/
theorem mutualLogicalInfo_def (p : U → ℝ) (π σ : Finpartition (univ : Finset U)) :
    mutualLogicalInfo p π σ = prodProb p (ditSet π ∩ ditSet σ) := by
  unfold mutualLogicalInfo; rfl

/-- Symmetry of mutual logical information: `m(π, σ) = m(σ, π)`. -/
theorem mutualLogicalInfo_comm (p : U → ℝ) (π σ : Finpartition (univ : Finset U)) :
    mutualLogicalInfo p π σ = mutualLogicalInfo p σ π := by
  rw [mutualLogicalInfo_def, mutualLogicalInfo_def, Finset.inter_comm]

/-- Nonnegativity of conditional logical entropy under nonnegative point weights. -/
theorem condLogicalEntropy_nonneg {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (σ π : Finpartition (univ : Finset U)) :
    0 ≤ condLogicalEntropy p σ π :=
  prodProb_nonneg hp (ditSet σ \ ditSet π)

/-- Nonnegativity of mutual logical information under nonnegative point weights. -/
theorem mutualLogicalInfo_nonneg {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (π σ : Finpartition (univ : Finset U)) :
    0 ≤ mutualLogicalInfo p π σ :=
  prodProb_nonneg hp (ditSet π ∩ ditSet σ)

/-- Inclusion-exclusion identity for joint logical entropy (Figure 5):
`h(π ∨ σ) = h(π) + h(σ) - m(π, σ)`. -/
theorem jointLogicalEntropy_eq_add_sub_mutual (p : U → ℝ)
    (π σ : Finpartition (univ : Finset U)) :
    logicalEntropy p (π ⊓ σ) =
      logicalEntropy p π + logicalEntropy p σ - mutualLogicalInfo p π σ := by
  simp only [logicalEntropy_def, mutualLogicalInfo_def, ditSet_inf, prodProb_union]

/-- Chain-rule decomposition of logical entropy (Figure 5):
`h(π) = h(π | σ) + m(π, σ)`. -/
theorem logicalEntropy_eq_cond_add_mutual (p : U → ℝ) (π σ : Finpartition (univ : Finset U)) :
    logicalEntropy p π = condLogicalEntropy p π σ + mutualLogicalInfo p π σ := by
  simp only [logicalEntropy_def, condLogicalEntropy_def, mutualLogicalInfo_def, prodProb_sdiff]
  ring

/-- Conditional logical entropy as the difference of joint and marginal logical entropies
(Figure 5): `h(σ | π) = h(π ∨ σ) - h(π)`. -/
theorem condLogicalEntropy_eq_sub (p : U → ℝ) (σ π : Finpartition (univ : Finset U)) :
    condLogicalEntropy p σ π = logicalEntropy p (π ⊓ σ) - logicalEntropy p π := by
  rw [jointLogicalEntropy_eq_add_sub_mutual, mutualLogicalInfo_comm,
    logicalEntropy_eq_cond_add_mutual p σ π]
  ring

/-- Disjoint Venn-region decomposition of joint logical entropy (Figure 5):
`h(π ∨ σ) = h(π | σ) + h(σ | π) + m(π, σ)`. -/
theorem jointLogicalEntropy_eq_cond_add_cond_add_mutual (p : U → ℝ)
    (π σ : Finpartition (univ : Finset U)) :
    logicalEntropy p (π ⊓ σ) =
      condLogicalEntropy p π σ + condLogicalEntropy p σ π + mutualLogicalInfo p π σ := by
  rw [jointLogicalEntropy_eq_add_sub_mutual, logicalEntropy_eq_cond_add_mutual p π σ,
    logicalEntropy_eq_cond_add_mutual p σ π, mutualLogicalInfo_comm p σ π]
  ring

/-- Self-conditional logical entropy vanishes: `h(π | π) = 0`. -/
@[simp]
theorem condLogicalEntropy_self (p : U → ℝ) (π : Finpartition (univ : Finset U)) :
    condLogicalEntropy p π π = 0 := by
  simp only [condLogicalEntropy_def, Finset.sdiff_self, prodProb_empty]

/-- Self-mutual logical information equals logical entropy: `m(π, π) = h(π)`. -/
@[simp]
theorem mutualLogicalInfo_self (p : U → ℝ) (π : Finpartition (univ : Finset U)) :
    mutualLogicalInfo p π π = logicalEntropy p π := by
  simp only [mutualLogicalInfo_def, Finset.inter_self, logicalEntropy_def]

/-- If `π` refines `σ` (`π ≤ σ`), then `h(σ | π) = 0` (`σ` makes no distinctions absent from
`π`). -/
theorem condLogicalEntropy_eq_zero_of_le (p : U → ℝ) {π σ : Finpartition (univ : Finset U)}
    (h : π ≤ σ) :
    condLogicalEntropy p σ π = 0 := by
  rw [condLogicalEntropy_def, Finset.sdiff_eq_empty_iff_subset.2 (le_iff_ditSet_subset.1 h),
    prodProb_empty]

/-- Mutual logical information is bounded above by the first marginal logical entropy. -/
theorem mutualLogicalInfo_le_left {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (π σ : Finpartition (univ : Finset U)) :
    mutualLogicalInfo p π σ ≤ logicalEntropy p π :=
  prodProb_mono hp Finset.inter_subset_left

/-- Mutual logical information is bounded above by the second marginal logical entropy. -/
theorem mutualLogicalInfo_le_right {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (π σ : Finpartition (univ : Finset U)) :
    mutualLogicalInfo p π σ ≤ logicalEntropy p σ :=
  prodProb_mono hp Finset.inter_subset_right

/-- Subadditivity of logical entropy under common refinement:
`h(π ∨ σ) ≤ h(π) + h(σ)`. -/
theorem logicalEntropy_inf_le_add {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (π σ : Finpartition (univ : Finset U)) :
    logicalEntropy p (π ⊓ σ) ≤ logicalEntropy p π + logicalEntropy p σ := by
  have hm := mutualLogicalInfo_nonneg hp π σ
  rw [jointLogicalEntropy_eq_add_sub_mutual]
  linarith

end CompoundEntropies

end Papers.arxiv_2208_00384
