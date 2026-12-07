module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Watanabe, "On Sub-optimality of Random
   Binning for Distributed Hypothesis Testing", arXiv:2201.13005 (v2),
   https://arxiv.org/abs/2201.13005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.DistributedTesting.SteinRegime
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Topology.Order.IntermediateValue

/-!
# Sequential Product Testing Scheme and Operational Error-Event Regions

This module formalizes the general sequential product testing scheme and operational error-event
region comparison from Section VI ("Sequential Scheme for Product of BSDS") of Shun Watanabe,
*"On Sub-optimality of Random Binning for Distributed Hypothesis Testing"* (`arXiv:2201.13005v2`),
under standard Lean axioms:

1. **Product source and sequential product scheme**:
   - `prodSource`: independent product `PMF` on `(X₁ × X₂) × (Y₁ × Y₂)` with pointwise product
     formula (`prodSource_apply`) and i.i.d. block factorization (`iidBlockPMF_prodSource_apply`,
     `iidBlockPMF_prodSource`).
   - `seqProductScheme`: componentwise encoding `(S₁.encode x.1, S₂.encode x.2)` and conjunctive
     acceptance `S₁.decode m.1 y.1 && S₂.decode m.2 y.2`, with exact Type II error product formula
     (`typeIIErrorProb_seqProductScheme`), exact Type I error inclusion-exclusion identity
     (`typeIErrorProb_seqProductScheme_eq`), and union bound (`typeIErrorProb_seqProductScheme_le`).
   - `seqProductTestSeq`: blocklength-indexed sequential product sequence achieving rate
     `R₁ + R₂` and Type II exponent `E₁ + E₂` (`isAchievableSteinPair_prodSource`,
     `add_maxExponent_le_maxExponent_prodSource`).
2. **Operational Type II error-event regions**:
   - `jointShaErrorRegion` and `seqShaErrorRegion`, proving inclusion
     (`seqShaErrorRegion_subset_jointShaErrorRegion`) and strict inclusion for non-degenerate
     entropies `0 < h₁, h₂ < Real.log 2` (`seqShaErrorRegion_ssubset_jointShaErrorRegion`).

## Main declarations

- `Papers.arxiv_2201_13005.prodSource`
- `Papers.arxiv_2201_13005.seqProductScheme`,
  `Papers.arxiv_2201_13005.typeIIErrorProb_seqProductScheme`,
  `Papers.arxiv_2201_13005.typeIErrorProb_seqProductScheme_le`
- `Papers.arxiv_2201_13005.seqProductTestSeq`,
  `Papers.arxiv_2201_13005.isAchievableSteinPair_prodSource`,
  `Papers.arxiv_2201_13005.add_maxExponent_le_maxExponent_prodSource`
- `Papers.arxiv_2201_13005.jointShaErrorRegion`,
  `Papers.arxiv_2201_13005.seqShaErrorRegion`,
  `Papers.arxiv_2201_13005.seqShaErrorRegion_ssubset_jointShaErrorRegion`

## Source correspondence

Formalizes `isit2022hypo.tex` (`arXiv:2201.13005v2`), Section VI
(sequential product scheme error analysis and Figure 1(a)–(b) operational error-event regions).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Set

namespace Papers.arxiv_2201_13005

/-! ### Product source distribution and i.i.d. block factorization -/

section ProductSource

/-- Independent product of two joint probability mass functions `P₁ : PMF (X₁ × Y₁)` and
`P₂ : PMF (X₂ × Y₂)` on `(X₁ × X₂) × (Y₁ × Y₂)`. -/
def prodSource {X₁ Y₁ X₂ Y₂ : Type*} (P₁ : PMF (X₁ × Y₁)) (P₂ : PMF (X₂ × Y₂)) :
    PMF ((X₁ × X₂) × (Y₁ × Y₂)) :=
  P₁.bind fun z₁ ↦ P₂.map fun z₂ ↦ ((z₁.1, z₂.1), (z₁.2, z₂.2))

/-- Definitional unfolding of `prodSource`. -/
lemma prodSource_def {X₁ Y₁ X₂ Y₂ : Type*} (P₁ : PMF (X₁ × Y₁)) (P₂ : PMF (X₂ × Y₂)) :
    prodSource P₁ P₂ = P₁.bind fun z₁ ↦ P₂.map fun z₂ ↦ ((z₁.1, z₂.1), (z₁.2, z₂.2)) := by
  rfl

/-- Pointwise mass of `prodSource P₁ P₂` at `((x₁, x₂), (y₁, y₂))`. -/
@[simp, grind =]
theorem prodSource_apply {X₁ Y₁ X₂ Y₂ : Type*} (P₁ : PMF (X₁ × Y₁)) (P₂ : PMF (X₂ × Y₂))
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    prodSource P₁ P₂ ((x₁, x₂), (y₁, y₂)) = P₁ (x₁, y₁) * P₂ (x₂, y₂) := by
  classical
  rw [prodSource_def, PMF.bind_apply, tsum_eq_single (x₁, y₁)]
  · rw [PMF.map_apply, tsum_eq_single (x₂, y₂)]
    · simp
    · intro z₂ hz₂
      have hne : ((x₁, x₂), (y₁, y₂)) ≠ ((x₁, z₂.1), (y₁, z₂.2)) := by
        intro h
        apply hz₂
        exact Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2.symm
          (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2.symm
      rw [ite_eq_right hne]
  · intro z₁ hz₁
    rw [PMF.map_apply]
    convert mul_zero (P₁ z₁)
    refine tsum_eq_zero_iff.mpr fun z₂ ↦ ?_
    have hne : ((x₁, x₂), (y₁, y₂)) ≠ ((z₁.1, z₂.1), (z₁.2, z₂.2)) := by
      intro h
      apply hz₁
      exact Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1.symm
        (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1.symm
    rw [ite_eq_right hne]

/-- Pointwise factorization of `iidBlockPMF (prodSource P₁ P₂) n`. -/
theorem iidBlockPMF_prodSource_apply {X₁ Y₁ X₂ Y₂ : Type*}
    (P₁ : PMF (X₁ × Y₁)) (P₂ : PMF (X₂ × Y₂)) (n : ℕ)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y₁ : Fin n → Y₁) (y₂ : Fin n → Y₂) :
    iidBlockPMF (prodSource P₁ P₂) n (fun i ↦ (x₁ i, x₂ i), fun i ↦ (y₁ i, y₂ i)) =
      iidBlockPMF P₁ n (x₁, y₁) * iidBlockPMF P₂ n (x₂, y₂) := by
  simp only [iidBlockPMF_apply, prodSource_apply, Finset.prod_mul_distrib]

/-- Pushing `iidBlockPMF (prodSource P₁ P₂) n` along coordinate splitting yields
`prodSource (iidBlockPMF P₁ n) (iidBlockPMF P₂ n)`. -/
theorem iidBlockPMF_prodSource {X₁ Y₁ X₂ Y₂ : Type*}
    (P₁ : PMF (X₁ × Y₁)) (P₂ : PMF (X₂ × Y₂)) (n : ℕ) :
    (iidBlockPMF (prodSource P₁ P₂) n).map
        (fun z ↦ ((fun i ↦ (z.1 i).1, fun i ↦ (z.1 i).2),
          (fun i ↦ (z.2 i).1, fun i ↦ (z.2 i).2))) =
      prodSource (iidBlockPMF P₁ n) (iidBlockPMF P₂ n) := by
  classical
  ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  rw [PMF.map_apply,
    tsum_eq_single (fun i ↦ (x₁ i, x₂ i), fun i ↦ (y₁ i, y₂ i))]
  · simp [Finset.prod_mul_distrib]
  · intro z hz
    have hne : ((x₁, x₂), (y₁, y₂)) ≠
        ((fun i ↦ (z.1 i).1, fun i ↦ (z.1 i).2),
          (fun i ↦ (z.2 i).1, fun i ↦ (z.2 i).2)) := by
      intro h
      apply hz
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · exact Prod.ext
          (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1 i).symm
          (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2 i).symm
      · exact Prod.ext
          (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1 i).symm
          (congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2 i).symm
    rw [ite_eq_right hne]

end ProductSource

/-! ### Sequential product testing scheme and single-shot error probabilities -/

section SequentialProductScheme

/-- Sequential product distributed testing scheme $\tilde{T}_{\mathtt{b}} = (\varphi, \psi)$:
the encoder sends `(S₁.encode x.1, S₂.encode x.2)` and the decoder accepts $H_0$ if and only if
both component schemes accept $H_0$. -/
def seqProductScheme {X₁ Y₁ M₁ X₂ Y₂ M₂ : Type*}
    (S₁ : DistributedTestScheme X₁ Y₁ M₁) (S₂ : DistributedTestScheme X₂ Y₂ M₂) :
    DistributedTestScheme (X₁ × X₂) (Y₁ × Y₂) (M₁ × M₂) where
  encode x := (S₁.encode x.1, S₂.encode x.2)
  decode m y := S₁.decode m.1 y.1 && S₂.decode m.2 y.2

/-- Definitional unfolding of `seqProductScheme`. -/
lemma seqProductScheme_def {X₁ Y₁ M₁ X₂ Y₂ M₂ : Type*}
    (S₁ : DistributedTestScheme X₁ Y₁ M₁) (S₂ : DistributedTestScheme X₂ Y₂ M₂) :
    seqProductScheme S₁ S₂ =
      { encode := fun x ↦ (S₁.encode x.1, S₂.encode x.2)
        decode := fun m y ↦ S₁.decode m.1 y.1 && S₂.decode m.2 y.2 } := by
  rfl

@[simp, grind =]
theorem seqProductScheme_encode {X₁ Y₁ M₁ X₂ Y₂ M₂ : Type*}
    (S₁ : DistributedTestScheme X₁ Y₁ M₁) (S₂ : DistributedTestScheme X₂ Y₂ M₂)
    (x : X₁ × X₂) :
    (seqProductScheme S₁ S₂).encode x = (S₁.encode x.1, S₂.encode x.2) := by
  rfl

@[simp, grind =]
theorem seqProductScheme_decode {X₁ Y₁ M₁ X₂ Y₂ M₂ : Type*}
    (S₁ : DistributedTestScheme X₁ Y₁ M₁) (S₂ : DistributedTestScheme X₂ Y₂ M₂)
    (m : M₁ × M₂) (y : Y₁ × Y₂) :
    (seqProductScheme S₁ S₂).decode m y = (S₁.decode m.1 y.1 && S₂.decode m.2 y.2) := by
  rfl

/-- Acceptance region characterization for `seqProductScheme S₁ S₂`. -/
@[grind =]
theorem mem_acceptSet_seqProductScheme_iff {X₁ Y₁ M₁ X₂ Y₂ M₂ : Type*}
    (S₁ : DistributedTestScheme X₁ Y₁ M₁) (S₂ : DistributedTestScheme X₂ Y₂ M₂)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    ((x₁, x₂), (y₁, y₂)) ∈ acceptSet (seqProductScheme S₁ S₂) ↔
      (x₁, y₁) ∈ acceptSet S₁ ∧ (x₂, y₂) ∈ acceptSet S₂ := by
  simp [mem_acceptSet_iff]

/-- Rejection region characterization for `seqProductScheme S₁ S₂`. -/
@[grind =]
theorem mem_rejectSet_seqProductScheme_iff {X₁ Y₁ M₁ X₂ Y₂ M₂ : Type*}
    (S₁ : DistributedTestScheme X₁ Y₁ M₁) (S₂ : DistributedTestScheme X₂ Y₂ M₂)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    ((x₁, x₂), (y₁, y₂)) ∈ rejectSet (seqProductScheme S₁ S₂) ↔
      (x₁, y₁) ∈ rejectSet S₁ ∨ (x₂, y₂) ∈ rejectSet S₂ := by
  rw [mem_rejectSet_iff, seqProductScheme_decode, Bool.and_eq_false_iff]
  rfl

/-- Type II error probability of `seqProductScheme S₁ S₂` under `prodSource Q₁ Q₂` factorizes as
the product of the component Type II error probabilities. -/
theorem typeIIErrorProb_seqProductScheme {X₁ Y₁ M₁ X₂ Y₂ M₂ : Type*}
    (Q₁ : PMF (X₁ × Y₁)) (Q₂ : PMF (X₂ × Y₂))
    (S₁ : DistributedTestScheme X₁ Y₁ M₁) (S₂ : DistributedTestScheme X₂ Y₂ M₂) :
    typeIIErrorProb (prodSource Q₁ Q₂) (seqProductScheme S₁ S₂) =
      typeIIErrorProb Q₁ S₁ * typeIIErrorProb Q₂ S₂ := by
  classical
  let _ : MeasurableSpace ((X₁ × X₂) × (Y₁ × Y₂)) := ⊤
  let _ : MeasurableSpace (X₁ × Y₁) := ⊤
  let _ : MeasurableSpace (X₂ × Y₂) := ⊤
  let e : (X₁ × Y₁) × (X₂ × Y₂) ≃ (X₁ × X₂) × (Y₁ × Y₂) :=
    { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
      invFun := fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hmeas :
      (@PMF.toMeasure ((X₁ × X₂) × (Y₁ × Y₂)) ⊤ (prodSource Q₁ Q₂))
        (acceptSet (seqProductScheme S₁ S₂)) =
      (@PMF.toMeasure (X₁ × Y₁) ⊤ Q₁) (acceptSet S₁) *
        (@PMF.toMeasure (X₂ × Y₂) ⊤ Q₂) (acceptSet S₂) := by
    rw [PMF.toMeasure_apply, PMF.toMeasure_apply, PMF.toMeasure_apply,
      ← e.tsum_eq, _root_.tsum_prod']
    · have hterm : ∀ (z₁ : X₁ × Y₁) (z₂ : X₂ × Y₂),
          (acceptSet (seqProductScheme S₁ S₂)).indicator (prodSource Q₁ Q₂) (e (z₁, z₂)) =
            (acceptSet S₁).indicator Q₁ z₁ * (acceptSet S₂).indicator Q₂ z₂ := by
        intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
        by_cases h1 : (x₁, y₁) ∈ acceptSet S₁ <;> by_cases h2 : (x₂, y₂) ∈ acceptSet S₂
        · have h12 : e ((x₁, y₁), (x₂, y₂)) ∈ acceptSet (seqProductScheme S₁ S₂) :=
            (mem_acceptSet_seqProductScheme_iff S₁ S₂ x₁ x₂ y₁ y₂).mpr ⟨h1, h2⟩
          rw [Set.indicator_of_mem h12, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          exact prodSource_apply Q₁ Q₂ x₁ x₂ y₁ y₂
        · have h12 : e ((x₁, y₁), (x₂, y₂)) ∉ acceptSet (seqProductScheme S₁ S₂) := fun h ↦
            h2 ((mem_acceptSet_seqProductScheme_iff S₁ S₂ x₁ x₂ y₁ y₂).mp h).2
          rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h2, mul_zero]
        · have h12 : e ((x₁, y₁), (x₂, y₂)) ∉ acceptSet (seqProductScheme S₁ S₂) := fun h ↦
            h1 ((mem_acceptSet_seqProductScheme_iff S₁ S₂ x₁ x₂ y₁ y₂).mp h).1
          rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h1, zero_mul]
        · have h12 : e ((x₁, y₁), (x₂, y₂)) ∉ acceptSet (seqProductScheme S₁ S₂) := fun h ↦
            h1 ((mem_acceptSet_seqProductScheme_iff S₁ S₂ x₁ x₂ y₁ y₂).mp h).1
          rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem h1, zero_mul]
      simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    · exact MeasurableSet.of_discrete
    · exact MeasurableSet.of_discrete
    · exact MeasurableSet.of_discrete
  rw [typeIIErrorProb_def, typeIIErrorProb_def, typeIIErrorProb_def,
    Measure.real, Measure.real, Measure.real, hmeas, ENNReal.toReal_mul]

/-- Exact inclusion-exclusion identity for the Type I error probability of `seqProductScheme S₁ S₂`
under `prodSource P₁ P₂`. -/
theorem typeIErrorProb_seqProductScheme_eq {X₁ Y₁ M₁ X₂ Y₂ M₂ : Type*}
    (P₁ : PMF (X₁ × Y₁)) (P₂ : PMF (X₂ × Y₂))
    (S₁ : DistributedTestScheme X₁ Y₁ M₁) (S₂ : DistributedTestScheme X₂ Y₂ M₂) :
    typeIErrorProb (prodSource P₁ P₂) (seqProductScheme S₁ S₂) =
      typeIErrorProb P₁ S₁ + typeIErrorProb P₂ S₂ -
        typeIErrorProb P₁ S₁ * typeIErrorProb P₂ S₂ := by
  have h1 := one_sub_typeIErrorProb (prodSource P₁ P₂) (seqProductScheme S₁ S₂)
  have h2 := one_sub_typeIErrorProb P₁ S₁
  have h3 := one_sub_typeIErrorProb P₂ S₂
  have hprod := typeIIErrorProb_seqProductScheme P₁ P₂ S₁ S₂
  have h4 : 1 - typeIErrorProb (prodSource P₁ P₂) (seqProductScheme S₁ S₂) =
      (1 - typeIErrorProb P₁ S₁) * (1 - typeIErrorProb P₂ S₂) := by
    rw [h1, hprod, h2, h3]
  linarith [show (1 - typeIErrorProb P₁ S₁) * (1 - typeIErrorProb P₂ S₂) =
    1 - (typeIErrorProb P₁ S₁ + typeIErrorProb P₂ S₂ -
      typeIErrorProb P₁ S₁ * typeIErrorProb P₂ S₂) by ring]

/-- Union bound on the Type I error probability of `seqProductScheme S₁ S₂` under
`prodSource P₁ P₂`. -/
theorem typeIErrorProb_seqProductScheme_le {X₁ Y₁ M₁ X₂ Y₂ M₂ : Type*}
    (P₁ : PMF (X₁ × Y₁)) (P₂ : PMF (X₂ × Y₂))
    (S₁ : DistributedTestScheme X₁ Y₁ M₁) (S₂ : DistributedTestScheme X₂ Y₂ M₂) :
    typeIErrorProb (prodSource P₁ P₂) (seqProductScheme S₁ S₂) ≤
      typeIErrorProb P₁ S₁ + typeIErrorProb P₂ S₂ := by
  rw [typeIErrorProb_seqProductScheme_eq]
  have hnonneg : 0 ≤ typeIErrorProb P₁ S₁ * typeIErrorProb P₂ S₂ :=
    mul_nonneg (typeIErrorProb_nonneg P₁ S₁) (typeIErrorProb_nonneg P₂ S₂)
  linarith

end SequentialProductScheme

/-! ### Blocklength-indexed sequential product sequences and Stein-regime achievability -/

section SequentialProductTestSeq

private def splitBlockPairs {X₁ Y₁ X₂ Y₂ : Type*} {n : ℕ}
    (z : (Fin n → X₁ × X₂) × (Fin n → Y₁ × Y₂)) :
    ((Fin n → X₁) × (Fin n → X₂)) × ((Fin n → Y₁) × (Fin n → Y₂)) :=
  ((fun i ↦ (z.1 i).1, fun i ↦ (z.1 i).2), (fun i ↦ (z.2 i).1, fun i ↦ (z.2 i).2))

/-- Blocklength-indexed sequential product test sequence on `(X₁ × X₂) × (Y₁ × Y₂)` built from
`S₁ : DistributedTestSeq X₁ Y₁` and `S₂ : DistributedTestSeq X₂ Y₂`. -/
def seqProductTestSeq {X₁ Y₁ X₂ Y₂ : Type*}
    (S₁ : DistributedTestSeq X₁ Y₁) (S₂ : DistributedTestSeq X₂ Y₂) :
    DistributedTestSeq (X₁ × X₂) (Y₁ × Y₂) where
  Msg n := S₁.Msg n × S₂.Msg n
  instFintype _ := inferInstance
  instNonempty _ := inferInstance
  scheme n :=
    { encode := fun x ↦
        (seqProductScheme (S₁.scheme n) (S₂.scheme n)).encode
          (fun i ↦ (x i).1, fun i ↦ (x i).2)
      decode := fun m y ↦
        (seqProductScheme (S₁.scheme n) (S₂.scheme n)).decode m
          (fun i ↦ (y i).1, fun i ↦ (y i).2) }

private lemma typeIErrorProb_seqProductTestSeq_eq {X₁ Y₁ X₂ Y₂ : Type*}
    (P₁ : PMF (X₁ × Y₁)) (P₂ : PMF (X₂ × Y₂))
    (S₁ : DistributedTestSeq X₁ Y₁) (S₂ : DistributedTestSeq X₂ Y₂) (n : ℕ) :
    typeIErrorProb (iidBlockPMF (prodSource P₁ P₂) n) ((seqProductTestSeq S₁ S₂).scheme n) =
      typeIErrorProb (prodSource (iidBlockPMF P₁ n) (iidBlockPMF P₂ n))
        (seqProductScheme (S₁.scheme n) (S₂.scheme n)) := by
  let _ : MeasurableSpace ((Fin n → X₁ × X₂) × (Fin n → Y₁ × Y₂)) := ⊤
  let _ : MeasurableSpace (((Fin n → X₁) × (Fin n → X₂)) × ((Fin n → Y₁) × (Fin n → Y₂))) := ⊤
  have hpre : splitBlockPairs ⁻¹' rejectSet (seqProductScheme (S₁.scheme n) (S₂.scheme n)) =
      rejectSet ((seqProductTestSeq S₁ S₂).scheme n) := by
    ext ⟨x, y⟩
    rfl
  have hmap : (@PMF.toMeasure _ ⊤ ((iidBlockPMF (prodSource P₁ P₂) n).map splitBlockPairs)) =
      (@PMF.toMeasure _ ⊤ (iidBlockPMF (prodSource P₁ P₂) n)).map splitBlockPairs :=
    (PMF.toMeasure_map _ _ Measurable.of_discrete).symm
  rw [typeIErrorProb_def, typeIErrorProb_def, ← iidBlockPMF_prodSource]
  change ((iidBlockPMF (prodSource P₁ P₂) n).toMeasure
      (rejectSet ((seqProductTestSeq S₁ S₂).scheme n))).toReal =
    (((iidBlockPMF (prodSource P₁ P₂) n).map splitBlockPairs).toMeasure
      (rejectSet (seqProductScheme (S₁.scheme n) (S₂.scheme n)))).toReal
  rw [hmap, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre]

private lemma typeIIErrorProb_seqProductTestSeq_eq {X₁ Y₁ X₂ Y₂ : Type*}
    (Q₁ : PMF (X₁ × Y₁)) (Q₂ : PMF (X₂ × Y₂))
    (S₁ : DistributedTestSeq X₁ Y₁) (S₂ : DistributedTestSeq X₂ Y₂) (n : ℕ) :
    typeIIErrorProb (iidBlockPMF (prodSource Q₁ Q₂) n) ((seqProductTestSeq S₁ S₂).scheme n) =
      typeIIErrorProb (prodSource (iidBlockPMF Q₁ n) (iidBlockPMF Q₂ n))
        (seqProductScheme (S₁.scheme n) (S₂.scheme n)) := by
  let _ : MeasurableSpace ((Fin n → X₁ × X₂) × (Fin n → Y₁ × Y₂)) := ⊤
  let _ : MeasurableSpace (((Fin n → X₁) × (Fin n → X₂)) × ((Fin n → Y₁) × (Fin n → Y₂))) := ⊤
  have hpre : splitBlockPairs ⁻¹' acceptSet (seqProductScheme (S₁.scheme n) (S₂.scheme n)) =
      acceptSet ((seqProductTestSeq S₁ S₂).scheme n) := by
    ext ⟨x, y⟩
    rfl
  have hmap : (@PMF.toMeasure _ ⊤ ((iidBlockPMF (prodSource Q₁ Q₂) n).map splitBlockPairs)) =
      (@PMF.toMeasure _ ⊤ (iidBlockPMF (prodSource Q₁ Q₂) n)).map splitBlockPairs :=
    (PMF.toMeasure_map _ _ Measurable.of_discrete).symm
  rw [typeIIErrorProb_def, typeIIErrorProb_def, ← iidBlockPMF_prodSource]
  change ((iidBlockPMF (prodSource Q₁ Q₂) n).toMeasure
      (acceptSet ((seqProductTestSeq S₁ S₂).scheme n))).toReal =
    (((iidBlockPMF (prodSource Q₁ Q₂) n).map splitBlockPairs).toMeasure
      (acceptSet (seqProductScheme (S₁.scheme n) (S₂.scheme n)))).toReal
  rw [hmap, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre]

private lemma negDivLog_mul_of_mem_Icc (n : ℕ) {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    negDivLog n (p₁ * p₂) = negDivLog n p₁ + negDivLog n p₂ := by
  rcases hp₁0.eq_or_lt with rfl | hp₁_pos
  · simp
  rcases hp₂0.eq_or_lt with rfl | hp₂_pos
  · simp
  have hprod_pos : 0 < p₁ * p₂ := mul_pos hp₁_pos hp₂_pos
  have hn1 : 0 ≤ -Real.log p₁ / (n : ℝ) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp₁_pos.le hp₁1)) (Nat.cast_nonneg n)
  have hn2 : 0 ≤ -Real.log p₂ / (n : ℝ) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp₂_pos.le hp₂1)) (Nat.cast_nonneg n)
  rw [negDivLog_of_pos n hprod_pos, negDivLog_of_pos n hp₁_pos, negDivLog_of_pos n hp₂_pos,
    Real.log_mul hp₁_pos.ne' hp₂_pos.ne',
    show -(Real.log p₁ + Real.log p₂) / (n : ℝ) =
      -Real.log p₁ / (n : ℝ) + -Real.log p₂ / (n : ℝ) by ring,
    ENNReal.ofReal_add hn1 hn2]

private lemma ennreal_limsup_add_le (u v : ℕ → ℝ≥0∞) :
    Filter.limsup (fun n ↦ u n + v n) Filter.atTop ≤
      Filter.limsup u Filter.atTop + Filter.limsup v Filter.atTop := by
  set U := Filter.limsup u Filter.atTop
  set V := Filter.limsup v Filter.atTop
  rcases eq_or_ne U ∞ with hU | hU_ne
  · simp [hU]
  rcases eq_or_ne V ∞ with hV | hV_ne
  · simp [hV]
  by_contra! hlt
  obtain ⟨c, hc, hc_lim⟩ := exists_between hlt
  have hc_ne : c ≠ ∞ := ne_top_of_lt hc_lim
  have hUV_ne : U + V ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hU_ne, hV_ne⟩
  have hlt_real : U.toReal + V.toReal < c.toReal := by
    rw [← ENNReal.toReal_add hU_ne hV_ne]
    exact (ENNReal.toReal_lt_toReal hUV_ne hc_ne).mpr hc
  set ε : ℝ := (c.toReal - (U.toReal + V.toReal)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt_real)
  have hU_lt : U < ENNReal.ofReal (U.toReal + ε) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hU_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := U)])).mpr
      (by linarith)
  have hV_lt : V < ENNReal.ofReal (V.toReal + ε) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hV_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := V)])).mpr
      (by linarith)
  have hle_c : Filter.limsup (fun n ↦ u n + v n) Filter.atTop ≤ c := by
    refine Filter.limsup_le_of_le (u := fun n ↦ u n + v n) (f := Filter.atTop)
      (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_lt_of_limsup_lt hU_lt,
      Filter.eventually_lt_of_limsup_lt hV_lt] with n hun hvn
    have hsum_le : ENNReal.ofReal (U.toReal + ε) + ENNReal.ofReal (V.toReal + ε) ≤ c := by
      rw [← ENNReal.ofReal_add (by linarith [ENNReal.toReal_nonneg (a := U)])
        (by linarith [ENNReal.toReal_nonneg (a := V)]), ← ENNReal.ofReal_toReal hc_ne]
      exact ENNReal.ofReal_le_ofReal (by dsimp [ε]; linarith)
    exact (add_le_add hun.le hvn.le).trans hsum_le
  exact hc_lim.not_ge hle_c

private lemma ennreal_le_liminf_add (u v : ℕ → ℝ≥0∞) :
    Filter.liminf u Filter.atTop + Filter.liminf v Filter.atTop ≤
      Filter.liminf (fun n ↦ u n + v n) Filter.atTop := by
  set U := Filter.liminf u Filter.atTop
  set V := Filter.liminf v Filter.atTop
  rcases eq_or_ne U 0 with hU0 | hU_ne
  · rw [hU0, zero_add]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ le_add_self)
  rcases eq_or_ne V 0 with hV0 | hV_ne
  · rw [hV0, add_zero]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ le_self_add)
  by_contra! hlt
  obtain ⟨c, hc_lim, hc⟩ := exists_between hlt
  have hc_le : c ≤ Filter.liminf (fun n ↦ u n + v n) Filter.atTop := by
    refine Filter.le_liminf_of_le (u := fun n ↦ u n + v n) (f := Filter.atTop)
      (by isBoundedDefault) ?_
    rcases eq_or_ne U ∞ with hU_top | hU_fin
    · have hc_fin : c < ∞ := hc.trans_le le_top
      have ha : c < U := hU_top ▸ hc_fin
      filter_upwards [Filter.eventually_lt_of_lt_liminf ha] with n hun
      exact hun.le.trans le_self_add
    rcases eq_or_ne V ∞ with hV_top | hV_fin
    · have hc_fin : c < ∞ := hc.trans_le le_top
      have hb : c < V := hV_top ▸ hc_fin
      filter_upwards [Filter.eventually_lt_of_lt_liminf hb] with n hvn
      exact hvn.le.trans le_add_self
    have hUV_fin : U + V ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hU_fin, hV_fin⟩
    have hc_fin : c ≠ ∞ := ne_top_of_lt hc
    have hlt_real : c.toReal < U.toReal + V.toReal := by
      rw [← ENNReal.toReal_add hU_fin hV_fin]
      exact (ENNReal.toReal_lt_toReal hc_fin hUV_fin).mpr hc
    have hU_pos : 0 < U.toReal := ENNReal.toReal_pos hU_ne hU_fin
    have hV_pos : 0 < V.toReal := ENNReal.toReal_pos hV_ne hV_fin
    set ε : ℝ := (U.toReal + V.toReal - c.toReal) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hlt_real)
    set a := ENNReal.ofReal (max 0 (U.toReal - ε))
    set b := ENNReal.ofReal (max 0 (V.toReal - ε))
    have ha : a < U := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hU_fin]
      exact (ENNReal.ofReal_lt_ofReal_iff hU_pos).mpr (max_lt hU_pos (by linarith))
    have hb : b < V := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hV_fin]
      exact (ENNReal.ofReal_lt_ofReal_iff hV_pos).mpr (max_lt hV_pos (by linarith))
    have hcab : c ≤ a + b := by
      rw [← ENNReal.ofReal_toReal hc_fin,
        ← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := le_max_right (0 : ℝ) (U.toReal - ε)
      have h2 := le_max_right (0 : ℝ) (V.toReal - ε)
      dsimp [ε] at h1 h2
      linarith
    filter_upwards [Filter.eventually_lt_of_lt_liminf ha,
      Filter.eventually_lt_of_lt_liminf hb] with n hun hvn
    exact hcab.trans (add_le_add hun.le hvn.le)
  exact hc_lim.not_ge hc_le

/-- Achievability for the product source: if `(R₁, E₁)` is achievable for `(P₁, Q₁)` and
`(R₂, E₂)` is achievable for `(P₂, Q₂)`, then `(R₁ + R₂, E₁ + E₂)` is achievable for
`(prodSource P₁ P₂, prodSource Q₁ Q₂)` via the sequential product scheme. -/
theorem isAchievableSteinPair_prodSource {X₁ Y₁ X₂ Y₂ : Type*}
    {P₁ Q₁ : PMF (X₁ × Y₁)} {P₂ Q₂ : PMF (X₂ × Y₂)}
    {R₁ R₂ : ℝ} {E₁ E₂ : ℝ≥0∞}
    (h₁ : IsAchievableSteinPair P₁ Q₁ R₁ E₁) (h₂ : IsAchievableSteinPair P₂ Q₂ R₂ E₂) :
    IsAchievableSteinPair (prodSource P₁ P₂) (prodSource Q₁ Q₂) (R₁ + R₂) (E₁ + E₂) := by
  obtain ⟨hR₁, S₁, hrate₁, htypeI₁, htypeII₁⟩ := h₁
  obtain ⟨hR₂, S₂, hrate₂, htypeI₂, htypeII₂⟩ := h₂
  refine ⟨add_nonneg hR₁ hR₂, seqProductTestSeq S₁ S₂, ?_, ?_, ?_⟩
  · have hrate_eq :
        (fun n ↦ ENNReal.ofReal
          (Real.log (Fintype.card ((seqProductTestSeq S₁ S₂).Msg n)) / (n : ℝ))) =
        (fun n ↦ ENNReal.ofReal (Real.log (Fintype.card (S₁.Msg n)) / (n : ℝ)) +
          ENNReal.ofReal (Real.log (Fintype.card (S₂.Msg n)) / (n : ℝ))) := by
      funext n
      have hc1 : (0 : ℝ) < Fintype.card (S₁.Msg n) := Nat.cast_pos.mpr Fintype.card_pos
      have hc2 : (0 : ℝ) < Fintype.card (S₂.Msg n) := Nat.cast_pos.mpr Fintype.card_pos
      have hl1 : 0 ≤ Real.log (Fintype.card (S₁.Msg n)) / (n : ℝ) :=
        div_nonneg
          (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (S₁.Msg n))))
          (Nat.cast_nonneg n)
      have hl2 : 0 ≤ Real.log (Fintype.card (S₂.Msg n)) / (n : ℝ) :=
        div_nonneg
          (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (S₂.Msg n))))
          (Nat.cast_nonneg n)
      have hcard : Fintype.card ((seqProductTestSeq S₁ S₂).Msg n) =
          Fintype.card (S₁.Msg n) * Fintype.card (S₂.Msg n) :=
        Fintype.card_prod (S₁.Msg n) (S₂.Msg n)
      rw [hcard, Nat.cast_mul, Real.log_mul hc1.ne' hc2.ne',
        show (Real.log (Fintype.card (S₁.Msg n)) + Real.log (Fintype.card (S₂.Msg n))) / (n : ℝ) =
          Real.log (Fintype.card (S₁.Msg n)) / (n : ℝ) +
            Real.log (Fintype.card (S₂.Msg n)) / (n : ℝ) by ring,
        ENNReal.ofReal_add hl1 hl2]
    rw [testSeqRate_def] at hrate₁ hrate₂
    rw [testSeqRate_def, hrate_eq, ENNReal.ofReal_add hR₁ hR₂]
    exact (ennreal_limsup_add_le _ _).trans (add_le_add hrate₁ hrate₂)
  · have hsum_lim : Filter.Tendsto
        (fun n ↦ typeIErrorProb (iidBlockPMF P₁ n) (S₁.scheme n) +
          typeIErrorProb (iidBlockPMF P₂ n) (S₂.scheme n))
        Filter.atTop (nhds 0) := by
      simpa using htypeI₁.add htypeI₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ typeIErrorProb_nonneg _ _) (fun n ↦ ?_)
    rw [typeIErrorProb_seqProductTestSeq_eq]
    exact typeIErrorProb_seqProductScheme_le _ _ _ _
  · have hexp_eq :
        (fun n ↦ negDivLog n (typeIIErrorProb (iidBlockPMF (prodSource Q₁ Q₂) n)
          ((seqProductTestSeq S₁ S₂).scheme n))) =
        (fun n ↦ negDivLog n (typeIIErrorProb (iidBlockPMF Q₁ n) (S₁.scheme n)) +
          negDivLog n (typeIIErrorProb (iidBlockPMF Q₂ n) (S₂.scheme n))) := by
      funext n
      rw [typeIIErrorProb_seqProductTestSeq_eq, typeIIErrorProb_seqProductScheme]
      exact negDivLog_mul_of_mem_Icc n (typeIIErrorProb_nonneg _ _) (typeIIErrorProb_le_one _ _)
        (typeIIErrorProb_nonneg _ _) (typeIIErrorProb_le_one _ _)
    rw [hexp_eq]
    exact (add_le_add htypeII₁ htypeII₂).trans (ennreal_le_liminf_add _ _)

/-- Superadditivity of the maximum Stein exponent under product sources:
`maxExponent P₁ Q₁ R₁ + maxExponent P₂ Q₂ R₂` is bounded above by
`maxExponent (prodSource P₁ P₂) (prodSource Q₁ Q₂) (R₁ + R₂)`. -/
theorem add_maxExponent_le_maxExponent_prodSource {X₁ Y₁ X₂ Y₂ : Type*}
    (P₁ Q₁ : PMF (X₁ × Y₁)) (P₂ Q₂ : PMF (X₂ × Y₂)) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    maxExponent P₁ Q₁ R₁ + maxExponent P₂ Q₂ R₂ ≤
      maxExponent (prodSource P₁ P₂) (prodSource Q₁ Q₂) (R₁ + R₂) :=
  (isAchievableSteinPair_prodSource
    (isAchievableSteinPair_maxExponent P₁ Q₁ hR₁)
    (isAchievableSteinPair_maxExponent P₂ Q₂ hR₂)).le_maxExponent

end SequentialProductTestSeq

/-! ### Operational Type II error-event regions (joint vs. sequential SHA) -/

section OperationalErrorEventRegions

/-- Operational Type II error-event parameter region for the joint SHA scheme without
quantization on a product of BSDSs: pairs `(τ₁, τ₂) ∈ [0, 1]²` satisfying
`h₁ + h₂ ≤ h(τ₁) + h(τ₂)`. -/
def jointShaErrorRegion (h₁ h₂ : ℝ) : Set (ℝ × ℝ) :=
  {τ : ℝ × ℝ | 0 ≤ τ.1 ∧ τ.1 ≤ 1 ∧ 0 ≤ τ.2 ∧ τ.2 ≤ 1 ∧
    h₁ + h₂ ≤ Real.binEntropy τ.1 + Real.binEntropy τ.2}

/-- Definitional unfolding of `jointShaErrorRegion`. -/
lemma jointShaErrorRegion_def (h₁ h₂ : ℝ) :
    jointShaErrorRegion h₁ h₂ =
      {τ : ℝ × ℝ | 0 ≤ τ.1 ∧ τ.1 ≤ 1 ∧ 0 ≤ τ.2 ∧ τ.2 ≤ 1 ∧
        h₁ + h₂ ≤ Real.binEntropy τ.1 + Real.binEntropy τ.2} := by
  rfl

/-- Membership characterization for `jointShaErrorRegion`. -/
@[simp, grind =]
theorem mem_jointShaErrorRegion_iff (h₁ h₂ : ℝ) (τ : ℝ × ℝ) :
    τ ∈ jointShaErrorRegion h₁ h₂ ↔
      0 ≤ τ.1 ∧ τ.1 ≤ 1 ∧ 0 ≤ τ.2 ∧ τ.2 ≤ 1 ∧
        h₁ + h₂ ≤ Real.binEntropy τ.1 + Real.binEntropy τ.2 := Iff.rfl

/-- Operational Type II error-event parameter region for the sequential (modified) SHA scheme on
a product of BSDSs: pairs `(τ₁, τ₂) ∈ [0, 1]²` satisfying `h₁ ≤ h(τ₁)` and `h₂ ≤ h(τ₂)`. -/
def seqShaErrorRegion (h₁ h₂ : ℝ) : Set (ℝ × ℝ) :=
  {τ : ℝ × ℝ | 0 ≤ τ.1 ∧ τ.1 ≤ 1 ∧ 0 ≤ τ.2 ∧ τ.2 ≤ 1 ∧
    h₁ ≤ Real.binEntropy τ.1 ∧ h₂ ≤ Real.binEntropy τ.2}

/-- Definitional unfolding of `seqShaErrorRegion`. -/
lemma seqShaErrorRegion_def (h₁ h₂ : ℝ) :
    seqShaErrorRegion h₁ h₂ =
      {τ : ℝ × ℝ | 0 ≤ τ.1 ∧ τ.1 ≤ 1 ∧ 0 ≤ τ.2 ∧ τ.2 ≤ 1 ∧
        h₁ ≤ Real.binEntropy τ.1 ∧ h₂ ≤ Real.binEntropy τ.2} := by
  rfl

/-- Membership characterization for `seqShaErrorRegion`. -/
@[simp, grind =]
theorem mem_seqShaErrorRegion_iff (h₁ h₂ : ℝ) (τ : ℝ × ℝ) :
    τ ∈ seqShaErrorRegion h₁ h₂ ↔
      0 ≤ τ.1 ∧ τ.1 ≤ 1 ∧ 0 ≤ τ.2 ∧ τ.2 ≤ 1 ∧
        h₁ ≤ Real.binEntropy τ.1 ∧ h₂ ≤ Real.binEntropy τ.2 := Iff.rfl

/-- The sequential SHA error-event region is always contained in the joint SHA error-event
region. -/
theorem seqShaErrorRegion_subset_jointShaErrorRegion (h₁ h₂ : ℝ) :
    seqShaErrorRegion h₁ h₂ ⊆ jointShaErrorRegion h₁ h₂ := by
  rintro ⟨τ₁, τ₂⟩ ⟨h01, h11, h02, h12, he1, he2⟩
  exact ⟨h01, h11, h02, h12, add_le_add he1 he2⟩

/-- For non-degenerate component entropies `0 < h₁ < Real.log 2` and `0 < h₂ < Real.log 2`, the
sequential SHA error-event region is a strict subset of the joint SHA error-event region. -/
theorem seqShaErrorRegion_ssubset_jointShaErrorRegion {h₁ h₂ : ℝ}
    (hh₁0 : 0 < h₁) (hh₁ : h₁ < Real.log 2) (hh₂0 : 0 < h₂) (hh₂ : h₂ < Real.log 2) :
    seqShaErrorRegion h₁ h₂ ⊂ jointShaErrorRegion h₁ h₂ := by
  refine ⟨seqShaErrorRegion_subset_jointShaErrorRegion h₁ h₂, fun hsub ↦ ?_⟩
  by_cases hsum : h₁ + h₂ ≤ Real.log 2
  · have hmem : h₁ + h₂ ∈ Set.Icc (Real.binEntropy 0) (Real.binEntropy (1 / 2)) := by
      rw [Real.binEntropy_zero, one_div, Real.binEntropy_two_inv]
      exact ⟨by linarith, hsum⟩
    obtain ⟨τ₂, hτ₂_mem, hτ₂_ent⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
        Real.binEntropy_continuous.continuousOn hmem
    have hjoint : ((0 : ℝ), τ₂) ∈ jointShaErrorRegion h₁ h₂ := by
      refine ⟨le_rfl, zero_le_one, hτ₂_mem.1, hτ₂_mem.2.trans (by norm_num), ?_⟩
      rw [Real.binEntropy_zero, zero_add, hτ₂_ent]
    have hseq := hsub hjoint
    have hle1 : h₁ ≤ Real.binEntropy 0 := hseq.2.2.2.2.1
    rw [Real.binEntropy_zero] at hle1
    linarith
  · have hmem : h₁ + h₂ - Real.log 2 ∈ Set.Icc (Real.binEntropy 0) (Real.binEntropy (1 / 2)) := by
      rw [Real.binEntropy_zero, one_div, Real.binEntropy_two_inv]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨τ₁, hτ₁_mem, hτ₁_ent⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
        Real.binEntropy_continuous.continuousOn hmem
    have hjoint : (τ₁, (1 : ℝ) / 2) ∈ jointShaErrorRegion h₁ h₂ := by
      refine ⟨hτ₁_mem.1, hτ₁_mem.2.trans (by norm_num), by norm_num, by norm_num, ?_⟩
      rw [hτ₁_ent, one_div, Real.binEntropy_two_inv]
      linarith
    have hseq := hsub hjoint
    have hle1 : h₁ ≤ Real.binEntropy τ₁ := hseq.2.2.2.2.1
    linarith

end OperationalErrorEventRegions

end Papers.arxiv_2201_13005

end
