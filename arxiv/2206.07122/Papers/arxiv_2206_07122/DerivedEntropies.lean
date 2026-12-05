module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Lucena, "Loss Functions for
   Classification using Structured Entropy", arXiv:2206.07122 (v1),
   https://arxiv.org/abs/2206.07122. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07122.StructuredEntropy

import PaperLib.Order.Partition.Coarsening
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Structured Entropy, Structured Mutual Information, and Joint Chain Rule

Formalization of conditional structured entropy `H(Y_Z | X_W)`, monotonicity under conditioning
`H(Y_Z | X_W) ≤ H(Y_Z)`, structured mutual information `I(Y_Z; X_W)` and its symmetry, product
partitions and structures `ℛ × 𝕊`, joint random partitions `W × Z`, joint structured entropy
`H(X_W, Y_Z)`, and the chain rule `H(X_W, Y_Z) = H(X_W) + H(Y_Z | X_W)` from Section 3.2 and
Appendix A.1 of Brian Lucena, *"Loss Functions for Classification using Structured Entropy"*
(`arXiv:2206.07122v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- Product partitions and product structures: `supIndep_prodPartition_parts`,
  `sup_prodPartition_parts`, `bot_notMem_prodPartition_parts`, `prodPartition`,
  `prodPartition_def`, `parts_prodPartition`, `mem_parts_prodPartition`, `part_prodPartition`,
  `card_parts_prodPartition`, `prodPartition_bot_bot`, `prodPartition_top_top`,
  `prodPartition_mono`, `prodPartition_injective`, `jointStructure`, `jointStructure_def`,
  `mem_jointStructure`.
- Conditional structured entropy and monotonicity: `condStructuredEntropy`,
  `condStructuredEntropy_def`, `condStructuredEntropy_eq_sum_of_support_subset`,
  `condStructuredEntropy_nonneg`, `condStructuredEntropy_pure`, `condStructuredEntropy_le`.
- Structured mutual information and symmetry: `structuredMutualInfo`, `structuredMutualInfo_def`,
  `structuredMutualInfo_nonneg`, `structuredMutualInfo_comm`.
- Joint random partitions, joint structured entropy, and chain rule: `jointRandomPartition`,
  `jointRandomPartition_def`, `jointRandomPartition_apply_prod`,
  `jointRandomPartition_support_subset`, `jointStructuredEntropy`, `jointStructuredEntropy_def`,
  `jointStructuredEntropy_eq_add`.
- Non-vacuity and strict separation witness: `exists_bool_condStructuredEntropy_lt`.

## Source correspondence

Corresponds to Section 3.2 and Appendix A.1 of `arXiv:2206.07122v1`:
- Conditional structured entropy and monotonicity $H(Y_Z \mid X_W) \le H(Y_Z)$:
  `condStructuredEntropy`, `condStructuredEntropy_eq_sum_of_support_subset`,
  `condStructuredEntropy_le`.
- Structured mutual information and symmetry $I(Y_Z; X_W) = I(X_W; Y_Z)$:
  `structuredMutualInfo`, `structuredMutualInfo_comm`.
- Product partitions $(\mathcal{R}, \mathcal{S})$, product structures $\mathbb{R} \times
  \mathbb{S}$, joint random partition $W \times Z$, joint structured entropy $H(X_W, Y_Z)$, and
  chain rule $H(X_W, Y_Z) = H(X_W) + H(Y_Z \mid X_W)$: `prodPartition`, `jointStructure`,
  `jointRandomPartition`, `jointRandomPartition_apply_prod`, `jointStructuredEntropy`,
  `jointStructuredEntropy_eq_add`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2206_07122

section ProductPartition

private lemma product_eq_product_of_nonempty {X Y : Type*} {A₁ A₂ : Finset X}
    {B₁ B₂ : Finset Y} (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty) (h : A₁ ×ˢ B₁ = A₂ ×ˢ B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  obtain ⟨x₁, hx₁⟩ := hA₁
  obtain ⟨y₁, hy₁⟩ := hB₁
  have hmem : (x₁, y₁) ∈ A₂ ×ˢ B₂ := h ▸ Finset.mem_product.2 ⟨hx₁, hy₁⟩
  obtain ⟨hx₁₂, hy₁₂⟩ := Finset.mem_product.1 hmem
  constructor
  · ext x
    have hxy := Finset.ext_iff.1 h (x, y₁)
    simpa [hy₁, hy₁₂] using hxy
  · ext y
    have hxy := Finset.ext_iff.1 h (x₁, y)
    simpa [hx₁, hx₁₂] using hxy

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The Cartesian product rectangles of blocks from two finite partitions are supremum
independent. -/
theorem supIndep_prodPartition_parts (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    ((R.parts ×ˢ S.parts).image fun p ↦ p.1 ×ˢ p.2).SupIndep id := by
  rw [Finset.supIndep_iff_pairwiseDisjoint]
  rintro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨⟨A₁, B₁⟩, hAB₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₁)
  obtain ⟨⟨A₂, B₂⟩, hAB₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₂)
  obtain ⟨hA₁, hB₁⟩ := Finset.mem_product.1 hAB₁
  obtain ⟨hA₂, hB₂⟩ := Finset.mem_product.1 hAB₂
  refine Finset.disjoint_left.2 fun ⟨x, y⟩ hxy₁ hxy₂ ↦ hne ?_
  obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.1 hxy₁
  obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.1 hxy₂
  rw [R.eq_of_mem_parts hA₁ hA₂ hx₁ hx₂, S.eq_of_mem_parts hB₁ hB₂ hy₁ hy₂]

/-- The supremum of the Cartesian product rectangles of blocks from two finite partitions of
`univ` equals `univ : Finset (X × Y)`. -/
theorem sup_prodPartition_parts (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    ((R.parts ×ˢ S.parts).image fun p ↦ p.1 ×ˢ p.2).sup id = (Finset.univ : Finset (X × Y)) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_product, Prod.exists, id_eq,
    Finset.mem_univ, iff_true]
  exact ⟨R.part x ×ˢ S.part y, ⟨R.part x, S.part y,
    ⟨R.part_mem.2 (Finset.mem_univ x), S.part_mem.2 (Finset.mem_univ y)⟩, rfl⟩,
    Finset.mem_product.2 ⟨R.mem_part (Finset.mem_univ x), S.mem_part (Finset.mem_univ y)⟩⟩

/-- No Cartesian product rectangle of blocks from two finite partitions is empty. -/
theorem bot_notMem_prodPartition_parts (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    (⊥ : Finset (X × Y)) ∉ (R.parts ×ˢ S.parts).image fun p ↦ p.1 ×ˢ p.2 := by
  rw [Finset.mem_image]
  rintro ⟨⟨A, B⟩, hAB, hbot⟩
  obtain ⟨hA, hB⟩ := Finset.mem_product.1 hAB
  obtain ⟨x, hx⟩ := R.nonempty_of_mem_parts hA
  obtain ⟨y, hy⟩ := S.nonempty_of_mem_parts hB
  have hxy : (x, y) ∈ (⊥ : Finset (X × Y)) := hbot ▸ Finset.mem_product.2 ⟨hx, hy⟩
  exact Finset.notMem_empty (x, y) hxy

/-- The product finite partition `(R, S)` on `univ : Finset (X × Y)` whose parts are the
Cartesian products `A ×ˢ B` for `A ∈ R.parts` and `B ∈ S.parts`. -/
def prodPartition (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    Finpartition (Finset.univ : Finset (X × Y)) where
  parts := (R.parts ×ˢ S.parts).image fun p ↦ p.1 ×ˢ p.2
  supIndep := by exact supIndep_prodPartition_parts R S
  sup_parts := by exact sup_prodPartition_parts R S
  bot_notMem := by exact bot_notMem_prodPartition_parts R S

/-- Definitional unfolding of the product partition `prodPartition`. -/
theorem prodPartition_def (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    prodPartition R S =
      Finpartition.mk ((R.parts ×ˢ S.parts).image fun p ↦ p.1 ×ˢ p.2)
        (by exact supIndep_prodPartition_parts R S)
        (by exact sup_prodPartition_parts R S)
        (by exact bot_notMem_prodPartition_parts R S) := by
  ext C
  rfl

/-- The parts finset of `prodPartition R S` is the image of `R.parts ×ˢ S.parts` under Cartesian
product. -/
@[simp, grind =]
theorem parts_prodPartition (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    (prodPartition R S).parts = (R.parts ×ˢ S.parts).image fun p ↦ p.1 ×ˢ p.2 := rfl

/-- Membership characterization for the blocks of `prodPartition R S`. -/
@[grind =]
theorem mem_parts_prodPartition (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) (C : Finset (X × Y)) :
    C ∈ (prodPartition R S).parts ↔ ∃ A ∈ R.parts, ∃ B ∈ S.parts, A ×ˢ B = C := by
  simp only [parts_prodPartition, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨A, B, ⟨hA, hB⟩, hC⟩ ↦ ⟨A, hA, B, hB, hC⟩,
    fun ⟨A, hA, B, hB, hC⟩ ↦ ⟨A, B, ⟨hA, hB⟩, hC⟩⟩

/-- The block of `prodPartition R S` containing `(x, y)` is `R.part x ×ˢ S.part y`. -/
@[simp, grind =]
theorem part_prodPartition (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) (x : X) (y : Y) :
    (prodPartition R S).part (x, y) = R.part x ×ˢ S.part y :=
  Finpartition.part_eq_of_mem _ ((mem_parts_prodPartition R S _).2
    ⟨R.part x, R.part_mem.2 (Finset.mem_univ x),
      S.part y, S.part_mem.2 (Finset.mem_univ y), rfl⟩)
    (Finset.mem_product.2 ⟨R.mem_part (Finset.mem_univ x), S.mem_part (Finset.mem_univ y)⟩)

/-- The number of blocks of `prodPartition R S` equals `R.parts.card * S.parts.card`. -/
theorem card_parts_prodPartition (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    (prodPartition R S).parts.card = R.parts.card * S.parts.card := by
  rw [parts_prodPartition, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
  obtain ⟨hA₁, hB₁⟩ := Finset.mem_product.1 (Finset.mem_coe.1 h₁)
  have hres := product_eq_product_of_nonempty
    (R.nonempty_of_mem_parts hA₁) (S.nonempty_of_mem_parts hB₁) heq
  exact Prod.ext hres.1 hres.2

/-- The product of the discrete singleton partitions is the discrete singleton partition on the
product type. -/
@[simp]
theorem prodPartition_bot_bot :
    prodPartition (⊥ : Finpartition (Finset.univ : Finset X))
      (⊥ : Finpartition (Finset.univ : Finset Y)) = ⊥ := by
  refine Finpartition.ext_of_part fun ⟨x, y⟩ _ ↦ ?_
  rw [part_prodPartition, Finpartition.part_bot (Finset.mem_univ x),
    Finpartition.part_bot (Finset.mem_univ y), Finpartition.part_bot (Finset.mem_univ (x, y)),
    Finset.singleton_product_singleton]

/-- On nonempty finite types, the product of the indiscrete partitions is the indiscrete
partition on the product type. -/
theorem prodPartition_top_top [Nonempty X] [Nonempty Y] :
    prodPartition (⊤ : Finpartition (Finset.univ : Finset X))
      (⊤ : Finpartition (Finset.univ : Finset Y)) = ⊤ := by
  refine Finpartition.eq_top_of_mem_parts ((mem_parts_prodPartition _ _ _).2 ?_)
  refine ⟨Finset.univ, ?_, Finset.univ, ?_, Finset.univ_product_univ⟩
  · rw [Finpartition.parts_top Finset.univ_nonempty.ne_empty]
    exact Finset.mem_singleton_self _
  · rw [Finpartition.parts_top Finset.univ_nonempty.ne_empty]
    exact Finset.mem_singleton_self _

/-- Product partitioning is monotone in both coordinates with respect to refinement order. -/
theorem prodPartition_mono {R₁ R₂ : Finpartition (Finset.univ : Finset X)}
    {S₁ S₂ : Finpartition (Finset.univ : Finset Y)} (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) :
    prodPartition R₁ S₁ ≤ prodPartition R₂ S₂ := by
  rw [Finpartition.le_iff_forall_part_subset]
  intro ⟨x, y⟩
  rw [part_prodPartition, part_prodPartition]
  exact Finset.product_subset_product (Finpartition.part_mono hR x) (Finpartition.part_mono hS y)

/-- On nonempty finite types, the product partition map `(R, S) ↦ prodPartition R S` is injective.
-/
theorem prodPartition_injective [Nonempty X] [Nonempty Y]
    {R₁ R₂ : Finpartition (Finset.univ : Finset X)}
    {S₁ S₂ : Finpartition (Finset.univ : Finset Y)}
    (h : prodPartition R₁ S₁ = prodPartition R₂ S₂) :
    R₁ = R₂ ∧ S₁ = S₂ := by
  have hx₀ : X := Classical.arbitrary X
  have hy₀ : Y := Classical.arbitrary Y
  constructor
  · refine Finpartition.ext_of_part fun x _ ↦ ?_
    have hp := congrArg (fun P ↦ P.part (x, hy₀)) h
    rw [part_prodPartition, part_prodPartition] at hp
    exact (product_eq_product_of_nonempty
      (R₁.part_nonempty.2 (Finset.mem_univ x))
      (S₁.part_nonempty.2 (Finset.mem_univ hy₀)) hp).1
  · refine Finpartition.ext_of_part fun y _ ↦ ?_
    have hp := congrArg (fun P ↦ P.part (hx₀, y)) h
    rw [part_prodPartition, part_prodPartition] at hp
    exact (product_eq_product_of_nonempty
      (R₁.part_nonempty.2 (Finset.mem_univ hx₀))
      (S₁.part_nonempty.2 (Finset.mem_univ y)) hp).2

/-- The product structure `ℛ × 𝕊` on `X × Y` formed by all product partitions `prodPartition R S`
with `R ∈ ℛ` and `S ∈ 𝕊`. -/
def jointStructure (ℛ : Finset (Finpartition (Finset.univ : Finset X)))
    (𝕊 : Finset (Finpartition (Finset.univ : Finset Y))) :
    Finset (Finpartition (Finset.univ : Finset (X × Y))) :=
  (ℛ ×ˢ 𝕊).image fun p ↦ prodPartition p.1 p.2

/-- Definitional unfolding of `jointStructure`. -/
lemma jointStructure_def (ℛ : Finset (Finpartition (Finset.univ : Finset X)))
    (𝕊 : Finset (Finpartition (Finset.univ : Finset Y))) :
    jointStructure ℛ 𝕊 = (ℛ ×ˢ 𝕊).image fun p ↦ prodPartition p.1 p.2 := rfl

/-- Membership characterization for `jointStructure`. -/
@[simp]
theorem mem_jointStructure {ℛ : Finset (Finpartition (Finset.univ : Finset X))}
    {𝕊 : Finset (Finpartition (Finset.univ : Finset Y))}
    {T : Finpartition (Finset.univ : Finset (X × Y))} :
    T ∈ jointStructure ℛ 𝕊 ↔ ∃ R ∈ ℛ, ∃ S ∈ 𝕊, prodPartition R S = T := by
  simp only [jointStructure_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨R, S, ⟨hR, hS⟩, hT⟩ ↦ ⟨R, hR, S, hS, hT⟩,
    fun ⟨R, hR, S, hS, hT⟩ ↦ ⟨R, S, ⟨hR, hS⟩, hT⟩⟩

end ProductPartition

section ConditionalMutualJoint

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Conditional structured Shannon entropy `H(Y_Q | X_R)` of `pXY : PMF (X × Y)` under random
partitions `r` on `X` and `q` on `Y`, defined as the `(q, r)`-expected conditional Shannon entropy
`condEntropyReal (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure`. -/
def condStructuredEntropy (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ :=
  ∑ S : Finpartition (Finset.univ : Finset Y),
    ∑ R : Finpartition (Finset.univ : Finset X),
      (q S).toReal * (r R).toReal *
        condEntropyReal (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure

/-- Definitional unfolding of `condStructuredEntropy`. -/
lemma condStructuredEntropy_def (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredEntropy pXY r q =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        ∑ R : Finpartition (Finset.univ : Finset X),
          (q S).toReal * (r R).toReal *
            condEntropyReal (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure := rfl

/-- Support-restricted double-sum formula for `condStructuredEntropy` over structures `ℛ`, `𝕊`
containing `r.support` and `q.support`. -/
theorem condStructuredEntropy_eq_sum_of_support_subset (pXY : PMF (X × Y))
    {r : PMF (Finpartition (Finset.univ : Finset X))}
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    {ℛ : Finset (Finpartition (Finset.univ : Finset X))}
    {𝕊 : Finset (Finpartition (Finset.univ : Finset Y))}
    (hr : r.support ⊆ (ℛ : Set (Finpartition (Finset.univ : Finset X))))
    (hq : q.support ⊆ (𝕊 : Set (Finpartition (Finset.univ : Finset Y)))) :
    condStructuredEntropy pXY r q =
      ∑ S ∈ 𝕊, ∑ R ∈ ℛ,
        (q S).toReal * (r R).toReal *
          condEntropyReal (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure := by
  rw [condStructuredEntropy_def]
  have hS : ∀ S ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset Y))), S ∉ 𝕊 →
      ∑ R : Finpartition (Finset.univ : Finset X),
        (q S).toReal * (r R).toReal *
          condEntropyReal (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure = 0 := by
    intro S _ hS
    have hq0 : q S = 0 := (q.apply_eq_zero_iff S).2 fun h ↦ hS (hq h)
    simp [hq0]
  rw [← Finset.sum_subset (Finset.subset_univ 𝕊) hS]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  refine (Finset.sum_subset (Finset.subset_univ ℛ) fun R _ hR ↦ ?_).symm
  have hr0 : r R = 0 := (r.apply_eq_zero_iff R).2 fun h ↦ hR (hr h)
  simp [hr0]

/-- Conditional structured Shannon entropy is nonnegative. -/
theorem condStructuredEntropy_nonneg (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    0 ≤ condStructuredEntropy pXY r q := by
  rw [condStructuredEntropy_def]
  exact Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun R _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (condEntropyReal_nonneg _)

private lemma fst_toMeasure_map_part_pair (pXY : PMF (X × Y))
    (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure.fst =
      ((pXY.map Prod.snd).map S.part).toMeasure := by
  rw [Measure.fst, PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.map_comp, PMF.map_comp]
  rfl

private lemma snd_toMeasure_map_part_pair (pXY : PMF (X × Y))
    (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure.snd =
      ((pXY.map Prod.fst).map R.part).toMeasure := by
  rw [Measure.snd, PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.map_comp, PMF.map_comp]
  rfl

/-- **Conditioning reduces structured entropy**: `H(Y_Q | X_R) ≤ H(Y_Q)`. -/
theorem condStructuredEntropy_le (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredEntropy pXY r q ≤ pmfStructuredEntropy (pXY.map Prod.snd) q := by
  rw [condStructuredEntropy_def, pmfStructuredEntropy_def]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hle : ∀ R : Finpartition (Finset.univ : Finset X),
      condEntropyReal (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure ≤
        pmfShannonEntropyReal ((pXY.map Prod.snd).map S.part) := fun R ↦ by
    let ρ := (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure
    have hcond : condEntropyReal ρ = condEntropyRVReal Prod.fst Prod.snd ρ := by
      rw [condEntropyRVReal_def, show ρ.map (fun z : Finset Y × Finset X ↦ (z.1, z.2)) = ρ from
        Measure.map_id]
    have hshan : pmfShannonEntropyReal ((pXY.map Prod.snd).map S.part) =
        shannonEntropyRVReal Prod.fst ρ := by
      rw [shannonEntropyRVReal_def, ← Measure.fst, fst_toMeasure_map_part_pair pXY R S,
        shannonEntropyReal_toMeasure]
    rw [hcond, hshan]
    exact condEntropyRVReal_le_shannonEntropyRVReal measurable_fst.aemeasurable
      measurable_snd.aemeasurable
  calc ∑ R : Finpartition (Finset.univ : Finset X),
        (q S).toReal * (r R).toReal *
          condEntropyReal (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure
      ≤ ∑ R : Finpartition (Finset.univ : Finset X),
          (q S).toReal * (r R).toReal * pmfShannonEntropyReal ((pXY.map Prod.snd).map S.part) :=
        Finset.sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left (hle R)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = (q S).toReal * pmfShannonEntropyReal ((pXY.map Prod.snd).map S.part) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Conditional structured entropy under deterministic partitions `PMF.pure R` and `PMF.pure S`
reduces to the block-pair conditional Shannon entropy. -/
@[simp]
theorem condStructuredEntropy_pure (pXY : PMF (X × Y))
    (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    condStructuredEntropy pXY (PMF.pure R) (PMF.pure S) =
      condEntropyReal (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure := by
  classical
  rw [condStructuredEntropy_def, Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single R]
    · simp
    · intro R' _ hR'
      simp [PMF.pure_apply, hR']
    · intro h
      exact absurd (Finset.mem_univ R) h
  · intro S' _ hS'
    exact Finset.sum_eq_zero fun R' _ ↦ by simp [PMF.pure_apply, hS']
  · intro h
    exact absurd (Finset.mem_univ S) h

/-- Structured mutual information `I(Y_Q; X_R) = H(Y_Q) - H(Y_Q | X_R)`. -/
def structuredMutualInfo (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ :=
  pmfStructuredEntropy (pXY.map Prod.snd) q - condStructuredEntropy pXY r q

/-- Definitional unfolding of `structuredMutualInfo`. -/
lemma structuredMutualInfo_def (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    structuredMutualInfo pXY r q =
      pmfStructuredEntropy (pXY.map Prod.snd) q - condStructuredEntropy pXY r q := rfl

/-- Structured mutual information is nonnegative. -/
theorem structuredMutualInfo_nonneg (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    0 ≤ structuredMutualInfo pXY r q :=
  sub_nonneg.2 (condStructuredEntropy_le pXY r q)

/-- **Symmetry of structured mutual information**: `I(Y_Q; X_R) = I(X_R; Y_Q)`. -/
theorem structuredMutualInfo_comm (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    structuredMutualInfo pXY r q = structuredMutualInfo (pXY.map Prod.swap) q r := by
  have hLHS : structuredMutualInfo pXY r q =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        ∑ R : Finpartition (Finset.univ : Finset X),
          (q S).toReal * (r R).toReal *
            (pmfShannonEntropyReal ((pXY.map Prod.snd).map S.part) -
              condEntropyReal (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure) := by
    rw [structuredMutualInfo_def, pmfStructuredEntropy_def, condStructuredEntropy_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hmul : (q S).toReal * pmfShannonEntropyReal ((pXY.map Prod.snd).map S.part) =
        ∑ R : Finpartition (Finset.univ : Finset X),
          (q S).toReal * (r R).toReal * pmfShannonEntropyReal ((pXY.map Prod.snd).map S.part) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hmul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun R _ ↦ by ring
  have hRHS : structuredMutualInfo (pXY.map Prod.swap) q r =
      ∑ R : Finpartition (Finset.univ : Finset X),
        ∑ S : Finpartition (Finset.univ : Finset Y),
          (r R).toReal * (q S).toReal *
            (pmfShannonEntropyReal (((pXY.map Prod.swap).map Prod.snd).map R.part) -
              condEntropyReal ((pXY.map Prod.swap).map fun yx ↦
                (R.part yx.2, S.part yx.1)).toMeasure) := by
    rw [structuredMutualInfo_def, pmfStructuredEntropy_def, condStructuredEntropy_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    have hmul : (r R).toReal *
          pmfShannonEntropyReal (((pXY.map Prod.swap).map Prod.snd).map R.part) =
        ∑ S : Finpartition (Finset.univ : Finset Y),
          (r R).toReal * (q S).toReal *
            pmfShannonEntropyReal (((pXY.map Prod.swap).map Prod.snd).map R.part) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hmul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hLHS, hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  let ρ := (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure
  have h1 : shannonEntropyReal ρ = shannonEntropyReal ρ.snd + condEntropyReal ρ :=
    shannonEntropyReal_eq_snd_add_condEntropyReal ρ
  have h2 : shannonEntropyReal ρ = shannonEntropyReal ρ.fst + condEntropyReal (ρ.map Prod.swap) :=
    shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ
  have hfst : shannonEntropyReal ρ.fst = pmfShannonEntropyReal ((pXY.map Prod.snd).map S.part) := by
    rw [fst_toMeasure_map_part_pair pXY R S, shannonEntropyReal_toMeasure]
  have hsnd : shannonEntropyReal ρ.snd =
      pmfShannonEntropyReal (((pXY.map Prod.swap).map Prod.snd).map R.part) := by
    rw [snd_toMeasure_map_part_pair pXY R S, shannonEntropyReal_toMeasure,
      PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  have hswap : ρ.map Prod.swap =
      ((pXY.map Prod.swap).map fun yx ↦ (R.part yx.2, S.part yx.1)).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.map_comp, PMF.map_comp]
    rfl
  rw [mul_comm (q S).toReal (r R).toReal, ← hfst, ← hsnd, ← hswap]
  congr 1
  linarith

/-- Independent product distribution `jointRandomPartition r q` on product partitions
`Finpartition (Finset.univ : Finset (X × Y))` obtained by sampling `R ~ r` and `S ~ q`
independently and forming `prodPartition R S`. -/
def jointRandomPartition (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    PMF (Finpartition (Finset.univ : Finset (X × Y))) :=
  r.bind fun R ↦ q.map fun S ↦ prodPartition R S

/-- Definitional unfolding of `jointRandomPartition`. -/
lemma jointRandomPartition_def (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    jointRandomPartition r q = r.bind fun R ↦ q.map fun S ↦ prodPartition R S := rfl

/-- On nonempty finite types, the joint random partition assigns probability `r R * q S` to the
product partition `prodPartition R S`. -/
theorem jointRandomPartition_apply_prod [Nonempty X] [Nonempty Y]
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y)))
    (R : Finpartition (Finset.univ : Finset X))
    (S : Finpartition (Finset.univ : Finset Y)) :
    jointRandomPartition r q (prodPartition R S) = r R * q S := by
  classical
  rw [jointRandomPartition_def, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single R]
  · congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single S]
    · simp
    · intro S' _ hS'
      have hne : prodPartition R S ≠ prodPartition R S' :=
        fun h ↦ hS' (prodPartition_injective h).2.symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ S) h
  · intro R' _ hR'
    have h0 : (q.map fun S' ↦ prodPartition R' S') (prodPartition R S) = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun S' _ ↦ by
        have hne : prodPartition R S ≠ prodPartition R' S' :=
          fun h ↦ hR' (prodPartition_injective h).1.symm
        simp [hne]
    rw [h0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ R) h

/-- If `r.support ⊆ ℛ` and `q.support ⊆ 𝕊`, then `(jointRandomPartition r q).support` is contained
in `jointStructure ℛ 𝕊`. -/
theorem jointRandomPartition_support_subset
    {r : PMF (Finpartition (Finset.univ : Finset X))}
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    {ℛ : Finset (Finpartition (Finset.univ : Finset X))}
    {𝕊 : Finset (Finpartition (Finset.univ : Finset Y))}
    (hr : r.support ⊆ (ℛ : Set (Finpartition (Finset.univ : Finset X))))
    (hq : q.support ⊆ (𝕊 : Set (Finpartition (Finset.univ : Finset Y)))) :
    (jointRandomPartition r q).support ⊆
      (jointStructure ℛ 𝕊 : Set (Finpartition (Finset.univ : Finset (X × Y)))) := by
  intro T hT
  rw [jointRandomPartition_def, PMF.mem_support_bind_iff] at hT
  obtain ⟨R, hR, hT⟩ := hT
  rw [PMF.mem_support_map_iff] at hT
  obtain ⟨S, hS, rfl⟩ := hT
  exact Finset.mem_coe.2 (mem_jointStructure.2 ⟨R, hr hR, S, hq hS, rfl⟩)

/-- Joint structured Shannon entropy `H(X_R, Y_Q)` of `pXY : PMF (X × Y)` under independent
random partitions `r` on `X` and `q` on `Y`. -/
def jointStructuredEntropy (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ :=
  pmfStructuredEntropy pXY (jointRandomPartition r q)

/-- Definitional unfolding of `jointStructuredEntropy`. -/
lemma jointStructuredEntropy_def (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    jointStructuredEntropy pXY r q = pmfStructuredEntropy pXY (jointRandomPartition r q) := rfl

/-- **Chain rule for joint structured entropy**:
`H(X_R, Y_Q) = H(X_R) + H(Y_Q | X_R)`. -/
theorem jointStructuredEntropy_eq_add (pXY : PMF (X × Y))
    (r : PMF (Finpartition (Finset.univ : Finset X)))
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    jointStructuredEntropy pXY r q =
      pmfStructuredEntropy (pXY.map Prod.fst) r + condStructuredEntropy pXY r q := by
  classical
  have hsum_joint : ∀ f : Finpartition (Finset.univ : Finset (X × Y)) → ℝ,
      ∑ T : Finpartition (Finset.univ : Finset (X × Y)),
        (jointRandomPartition r q T).toReal * f T =
      ∑ R : Finpartition (Finset.univ : Finset X),
        ∑ S : Finpartition (Finset.univ : Finset Y),
          (r R).toReal * (q S).toReal * f (prodPartition R S) := by
    intro f
    have hcoeff : ∀ T : Finpartition (Finset.univ : Finset (X × Y)),
        (jointRandomPartition r q T).toReal =
          ∑ R : Finpartition (Finset.univ : Finset X),
            ∑ S : Finpartition (Finset.univ : Finset Y),
              if T = prodPartition R S then (r R).toReal * (q S).toReal else 0 := fun T ↦ by
      rw [jointRandomPartition_def, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun R _ ↦ ENNReal.mul_ne_top (r.apply_ne_top R)
          ((q.map _).apply_ne_top T)]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun S _ ↦ by split_ifs <;> simp [q.apply_ne_top S],
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
    simp_rw [hcoeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp
  have hblock : ∀ (R : Finpartition (Finset.univ : Finset X))
      (S : Finpartition (Finset.univ : Finset Y)),
      pmfShannonEntropyReal (pXY.map (prodPartition R S).part) =
        pmfShannonEntropyReal ((pXY.map Prod.fst).map R.part) +
          condEntropyReal (pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)).toMeasure := by
    intro R S
    let g : Finset Y × Finset X → Finset (X × Y) := fun p ↦ p.2 ×ˢ p.1
    let m : PMF (Finset Y × Finset X) := pXY.map fun xy ↦ (S.part xy.2, R.part xy.1)
    have hmap : pXY.map (prodPartition R S).part = m.map g := by
      rw [PMF.map_comp]
      congr 1
      ext ⟨x, y⟩
      simp [g, part_prodPartition]
    have hinj : Set.InjOn g m.support := by
      rintro ⟨B₁, A₁⟩ h₁ ⟨B₂, A₂⟩ h₂ heq
      obtain ⟨⟨x₁, y₁⟩, -, hxy₁⟩ := (PMF.mem_support_map_iff _ pXY _).1 h₁
      have hB₁_eq : S.part y₁ = B₁ := congrArg Prod.fst hxy₁
      have hA₁_eq : R.part x₁ = A₁ := congrArg Prod.snd hxy₁
      have hA₁ : A₁.Nonempty := by
        rw [← hA₁_eq]
        exact R.part_nonempty.2 (Finset.mem_univ x₁)
      have hB₁ : B₁.Nonempty := by
        rw [← hB₁_eq]
        exact S.part_nonempty.2 (Finset.mem_univ y₁)
      obtain ⟨hA, hB⟩ := product_eq_product_of_nonempty hA₁ hB₁ heq
      exact Prod.ext hB hA
    rw [hmap, (pmfShannonEntropyReal_map_eq_iff m g).2 hinj, ← shannonEntropyReal_toMeasure,
      shannonEntropyReal_eq_snd_add_condEntropyReal m.toMeasure,
      snd_toMeasure_map_part_pair pXY R S, shannonEntropyReal_toMeasure]
  rw [jointStructuredEntropy_def, pmfStructuredEntropy_def, hsum_joint]
  simp_rw [hblock, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [pmfStructuredEntropy_def]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  · rw [condStructuredEntropy_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun R _ ↦ ?_
    ring

end ConditionalMutualJoint

section Witness

/-- Witness on `Bool × Bool` showing strict reduction of structured entropy by conditioning:
`condStructuredEntropy pXY r q < pmfStructuredEntropy (pXY.map Prod.snd) q`. -/
theorem exists_bool_condStructuredEntropy_lt :
    ∃ (pXY : PMF (Bool × Bool))
      (r q : PMF (Finpartition (Finset.univ : Finset Bool))),
      condStructuredEntropy pXY r q < pmfStructuredEntropy (pXY.map Prod.snd) q := by
  let pXY : PMF (Bool × Bool) := (PMF.uniformFintype Bool).map fun b ↦ (b, b)
  let B : Finpartition (Finset.univ : Finset Bool) := ⊥
  let r : PMF (Finpartition (Finset.univ : Finset Bool)) := PMF.pure B
  let q : PMF (Finpartition (Finset.univ : Finset Bool)) := PMF.pure B
  refine ⟨pXY, r, q, ?_⟩
  have hmap_pair : (pXY.map fun xy ↦ (B.part xy.2, B.part xy.1)) =
      (PMF.uniformFintype Bool).map fun b ↦ (B.part b, B.part b) := by
    simp only [pXY, PMF.map_comp]
    rfl
  have hmap_snd : pXY.map Prod.snd = PMF.uniformFintype Bool := by
    simp only [pXY, PMF.map_comp]
    exact PMF.map_id _
  have hcond0 : condStructuredEntropy pXY r q = 0 := by
    rw [condStructuredEntropy_pure, hmap_pair, condEntropyReal_eq_zero_iff]
    intro b hb
    have hb_supp : b ∈ ((PMF.uniformFintype Bool).map B.part).support := by
      rw [PMF.mem_support_iff]
      intro h0
      apply hb
      rw [Measure.snd, PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.map_comp]
      change ((PMF.uniformFintype Bool).map B.part).toMeasure {b} = 0
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), h0]
    obtain ⟨c, -, hc⟩ := (PMF.mem_support_map_iff _ _ _).1 hb_supp
    subst hc
    refine ⟨B.part c, ?_⟩
    rw [Measure.snd, PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.map_comp]
    change ((PMF.uniformFintype Bool).map fun x ↦ (B.part x, B.part x)).toMeasure
        {(B.part c, B.part c)} =
      ((PMF.uniformFintype Bool).map B.part).toMeasure {B.part c}
    have h1 : ((PMF.uniformFintype Bool).map fun x ↦ (B.part x, B.part x))
        (B.part c, B.part c) = PMF.uniformFintype Bool c := by
      rw [PMF.map_apply, tsum_eq_single c]
      · simp
      · intro x hx
        split_ifs with heq
        · exact absurd (part_bot_injective (congrArg Prod.fst heq)) hx.symm
        · rfl
    have h2 : ((PMF.uniformFintype Bool).map B.part) (B.part c) = PMF.uniformFintype Bool c := by
      rw [PMF.map_apply, tsum_eq_single c]
      · simp
      · intro x hx
        split_ifs with heq
        · exact absurd (part_bot_injective heq) hx.symm
        · rfl
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), h1, h2]
  have hpos : 0 < pmfStructuredEntropy (pXY.map Prod.snd) q := by
    rw [hmap_snd]
    change 0 < pmfStructuredEntropy (PMF.uniformFintype Bool) (PMF.pure B)
    rw [pmfStructuredEntropy_pure_bot,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl, Fintype.card_bool]
    exact Real.log_pos one_lt_two
  linarith

end Witness

end Papers.arxiv_2206_07122

end
