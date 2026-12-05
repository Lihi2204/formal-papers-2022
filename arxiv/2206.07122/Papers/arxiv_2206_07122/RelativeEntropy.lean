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
public import Papers.arxiv_2206_07122.ConditionalLoss

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Relative Structured Entropy and Structured Cross-Entropy

Formalization of extended and real-valued structured Kullback–Leibler divergence (relative
structured entropy) `D_𝕊(Y_Z ‖ Y'_Z)`, structured cross-entropy, structured Gibbs' inequality,
positive-definiteness when the singleton partition lies in the support, and a concrete separation
witness from Section 3.2 of Brian Lucena, *"Loss Functions for Classification using Structured
Entropy"* (`arXiv:2206.07122v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- Extended and real-valued relative structured entropy: `pmfStructuredKLDiv`,
  `pmfStructuredKLDiv_def`, `pmfStructuredKLDiv_self`, `pmfStructuredKLDiv_eq_zero_iff`,
  `pmfStructuredKLDiv_eq_zero_iff_eq_of_bot_mem`, `pmfStructuredKLDivReal`,
  `pmfStructuredKLDivReal_def`, `pmfStructuredKLDivReal_self`,
  `pmfStructuredKLDivReal_eq_sum_parts`, `pmfStructuredKLDivReal_eq_doubleSum`,
  `pmfStructuredKLDivReal_eq_sum_discreteKLDiv`, `pmfStructuredKLDiv_eq_ofReal`,
  `pmfStructuredKLDiv_eq_ofReal_of_support_subset`, `pmfStructuredKLDivReal_nonneg`,
  `pmfStructuredKLDivReal_nonneg_of_support_subset`.
- Extended and real-valued structured cross-entropy and Gibbs duality:
  `pmfStructuredCrossEntropy`, `pmfStructuredCrossEntropy_def`, `pmfStructuredCrossEntropy_self`,
  `pmfStructuredCrossEntropy_eq_add_klDiv`,
  `pmfStructuredEntropy_le_pmfStructuredCrossEntropy`, `pmfStructuredCrossEntropyReal`,
  `pmfStructuredCrossEntropyReal_def`, `pmfStructuredCrossEntropyReal_self`,
  `pmfStructuredCrossEntropyReal_eq_add_klDivReal`,
  `pmfStructuredCrossEntropyReal_eq_add_klDivReal_of_support_subset`,
  `pmfStructuredCrossEntropy_eq_ofReal`,
  `pmfStructuredCrossEntropy_eq_ofReal_of_support_subset`,
  `pmfStructuredEntropy_le_pmfStructuredCrossEntropyReal`,
  `pmfStructuredEntropy_le_pmfStructuredCrossEntropyReal_of_support_subset`.
- Sharpness witness: `exists_bool_pmfStructuredKLDiv_zero_and_pos`.

## Source correspondence

Corresponds to Section 3.2 (Relative Structured Entropy) of `arXiv:2206.07122v1`:
- Relative structured entropy $D_{\mathbb{S}}(Y_Z \Vert Y'_Z)$ and its double-sum and
  expected-KL representations: `pmfStructuredKLDiv`, `pmfStructuredKLDivReal`,
  `pmfStructuredKLDivReal_eq_doubleSum`, `pmfStructuredKLDivReal_eq_sum_discreteKLDiv`.
- Structured cross-entropy and Gibbs inequality: `pmfStructuredCrossEntropy`,
  `pmfStructuredCrossEntropy_eq_add_klDiv`, `pmfStructuredCrossEntropyReal`,
  `pmfStructuredCrossEntropyReal_eq_add_klDivReal`,
  `pmfStructuredEntropy_le_pmfStructuredCrossEntropyReal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2206_07122

section StructuredKLCrossEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

private lemma support_map_subset_of_support_subset {p p' : PMF Y}
    (hsupp : p.support ⊆ p'.support) (S : Finpartition (Finset.univ : Finset Y)) :
    (p.map S.part).support ⊆ (p'.map S.part).support := by
  rw [PMF.support_map, PMF.support_map]
  exact Set.image_mono hsupp

/-- Extended structured Kullback–Leibler divergence `D_q(p ‖ p')` in `[0, ∞]`, defined as the
`q`-expectation of the partition-pushed KL divergences `klDiv (p.map S.part) (p'.map S.part)`. -/
def pmfStructuredKLDiv (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ≥0∞ :=
  ∑ S : Finpartition (Finset.univ : Finset Y),
    q S * klDiv (p.map S.part).toMeasure (p'.map S.part).toMeasure

/-- Definitional unfolding of `pmfStructuredKLDiv`. -/
lemma pmfStructuredKLDiv_def (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredKLDiv p p' q =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        q S * klDiv (p.map S.part).toMeasure (p'.map S.part).toMeasure := rfl

/-- Structured KL divergence of a PMF against itself vanishes. -/
@[simp, grind =]
theorem pmfStructuredKLDiv_self (p : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredKLDiv p p q = 0 := by
  rw [pmfStructuredKLDiv_def]
  simp

/-- Structured KL divergence `pmfStructuredKLDiv p p' q` vanishes if and only if `p.map S.part =
p'.map S.part` for every partition `S ∈ q.support`. -/
theorem pmfStructuredKLDiv_eq_zero_iff (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredKLDiv p p' q = 0 ↔ ∀ S ∈ q.support, p.map S.part = p'.map S.part := by
  rw [pmfStructuredKLDiv_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h S hS ↦ ?_, fun h S _ ↦ ?_⟩
  · have h0 := h S (Finset.mem_univ S)
    rw [mul_eq_zero] at h0
    have hkl : klDiv (p.map S.part).toMeasure (p'.map S.part).toMeasure = 0 :=
      h0.resolve_left ((q.mem_support_iff S).1 hS)
    exact PMF.toMeasure_inj.1 (klDiv_eq_zero_iff.1 hkl)
  · by_cases hS : S ∈ q.support
    · rw [h S hS, klDiv_self, mul_zero]
    · rw [(q.apply_eq_zero_iff S).2 hS, zero_mul]

/-- Whenever the discrete singleton partition `⊥` lies in `q.support`, structured KL divergence
is positive-definite: `pmfStructuredKLDiv p p' q = 0 ↔ p = p'`. -/
theorem pmfStructuredKLDiv_eq_zero_iff_eq_of_bot_mem {p p' : PMF Y}
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    (hbot : (⊥ : Finpartition (Finset.univ : Finset Y)) ∈ q.support) :
    pmfStructuredKLDiv p p' q = 0 ↔ p = p' := by
  rw [pmfStructuredKLDiv_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h S _ ↦ by rw [h]⟩
  have hmap := h ⊥ hbot
  ext y
  have h1 : (p.map (⊥ : Finpartition (Finset.univ : Finset Y)).part)
      ((⊥ : Finpartition (Finset.univ : Finset Y)).part y) = p y := by
    classical
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      simp [hy'.symm]
  have h2 : (p'.map (⊥ : Finpartition (Finset.univ : Finset Y)).part)
      ((⊥ : Finpartition (Finset.univ : Finset Y)).part y) = p' y := by
    classical
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      simp [hy'.symm]
  rw [← h1, ← h2, hmap]

/-- Real-valued structured KL divergence `D_q(p ‖ p')`, defined as the `q`-expectation of the
real discrete KL divergences `discreteKLDiv (p.map S.part).toProbDist (p'.map S.part).toProbDist`.
-/
def pmfStructuredKLDivReal (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ :=
  ∑ S : Finpartition (Finset.univ : Finset Y),
    (q S).toReal * discreteKLDiv (p.map S.part).toProbDist (p'.map S.part).toProbDist

/-- Definitional unfolding of `pmfStructuredKLDivReal`. -/
lemma pmfStructuredKLDivReal_def (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredKLDivReal p p' q =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        (q S).toReal * discreteKLDiv (p.map S.part).toProbDist (p'.map S.part).toProbDist := rfl

/-- Real-valued structured KL divergence of a PMF against itself vanishes. -/
@[simp, grind =]
theorem pmfStructuredKLDivReal_self (p : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredKLDivReal p p q = 0 := by
  rw [pmfStructuredKLDivReal_def]
  simp

/-- Block-sum expansion of `pmfStructuredKLDivReal` over the parts of each partition `S`. -/
theorem pmfStructuredKLDivReal_eq_sum_parts (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredKLDivReal p p' q =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        (q S).toReal * ∑ B ∈ S.parts,
          (∑ y ∈ B, (p y).toReal) *
            Real.log ((∑ y ∈ B, (p y).toReal) / (∑ y ∈ B, (p' y).toReal)) := by
  rw [pmfStructuredKLDivReal_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  rw [discreteKLDiv_eq_sum, ← Finset.sum_subset (Finset.subset_univ S.parts) fun B _ hB ↦ by
    simp [PMF.toProbDist_apply, map_part_apply_of_notMem p S hB]]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [PMF.toProbDist_apply, PMF.toProbDist_apply,
    toReal_map_part_apply_of_mem p S hB, toReal_map_part_apply_of_mem p' S hB]

/-- Double-sum formula for real-valued structured Kullback–Leibler divergence over a finite
structure `𝕊` containing `q.support`. -/
theorem pmfStructuredKLDivReal_eq_doubleSum (p p' : PMF Y)
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    {𝕊 : Finset (Finpartition (Finset.univ : Finset Y))}
    (hsupp : q.support ⊆ (𝕊 : Set (Finpartition (Finset.univ : Finset Y)))) :
    pmfStructuredKLDivReal p p' q =
      ∑ S ∈ 𝕊, (q S).toReal * ∑ B ∈ S.parts,
        (∑ y ∈ B, (p y).toReal) *
          Real.log ((∑ y ∈ B, (p y).toReal) / (∑ y ∈ B, (p' y).toReal)) := by
  rw [pmfStructuredKLDivReal_eq_sum_parts]
  refine (Finset.sum_subset (Finset.subset_univ 𝕊) fun S _ hS ↦ ?_).symm
  have hq0 : q S = 0 := (q.apply_eq_zero_iff S).2 fun h ↦ hS (hsupp h)
  simp [hq0]

/-- Representation of real-valued structured KL divergence as the `q`-expectation of coarsened
discrete KL divergences over a finite structure `𝕊` containing `q.support`. -/
theorem pmfStructuredKLDivReal_eq_sum_discreteKLDiv (p p' : PMF Y)
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    {𝕊 : Finset (Finpartition (Finset.univ : Finset Y))}
    (hsupp : q.support ⊆ (𝕊 : Set (Finpartition (Finset.univ : Finset Y)))) :
    pmfStructuredKLDivReal p p' q =
      ∑ S ∈ 𝕊, (q S).toReal *
        discreteKLDiv (p.map S.part).toProbDist (p'.map S.part).toProbDist := by
  rw [pmfStructuredKLDivReal_def]
  refine (Finset.sum_subset (Finset.subset_univ 𝕊) fun S _ hS ↦ ?_).symm
  have hq0 : q S = 0 := (q.apply_eq_zero_iff S).2 fun h ↦ hS (hsupp h)
  simp [hq0]

/-- Under block-support inclusion along `q.support`, extended structured KL divergence equals
`ENNReal.ofReal` of `pmfStructuredKLDivReal`. -/
theorem pmfStructuredKLDiv_eq_ofReal {p p' : PMF Y}
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    (hsupp : ∀ S ∈ q.support, (p.map S.part).support ⊆ (p'.map S.part).support) :
    pmfStructuredKLDiv p p' q = ENNReal.ofReal (pmfStructuredKLDivReal p p' q) := by
  rw [pmfStructuredKLDiv_def, pmfStructuredKLDivReal_def]
  have hnn : ∀ S : Finpartition (Finset.univ : Finset Y),
      0 ≤ (q S).toReal *
        discreteKLDiv (p.map S.part).toProbDist (p'.map S.part).toProbDist := fun S ↦ by
    by_cases hS : S ∈ q.support
    · exact mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_toProbDist_nonneg (hsupp S hS))
    · simp [(q.apply_eq_zero_iff S).2 hS]
  rw [ENNReal.ofReal_sum_of_nonneg fun S _ ↦ hnn S]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S ∈ q.support
  · rw [klDiv_toMeasure_eq_ofReal_discreteKLDiv (hsupp S hS)]
    conv_lhs => rw [← ENNReal.ofReal_toReal (q.apply_ne_top S)]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  · simp [(q.apply_eq_zero_iff S).2 hS]

/-- When `p.support ⊆ p'.support`, extended structured KL divergence equals `ENNReal.ofReal` of
`pmfStructuredKLDivReal`. -/
theorem pmfStructuredKLDiv_eq_ofReal_of_support_subset {p p' : PMF Y}
    (q : PMF (Finpartition (Finset.univ : Finset Y))) (hsupp : p.support ⊆ p'.support) :
    pmfStructuredKLDiv p p' q = ENNReal.ofReal (pmfStructuredKLDivReal p p' q) :=
  pmfStructuredKLDiv_eq_ofReal fun S _ ↦ support_map_subset_of_support_subset hsupp S

/-- Under block-support inclusion along `q.support`, `pmfStructuredKLDivReal` is nonnegative. -/
theorem pmfStructuredKLDivReal_nonneg {p p' : PMF Y}
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    (hsupp : ∀ S ∈ q.support, (p.map S.part).support ⊆ (p'.map S.part).support) :
    0 ≤ pmfStructuredKLDivReal p p' q := by
  rw [pmfStructuredKLDivReal_def]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  by_cases hS : S ∈ q.support
  · exact mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_toProbDist_nonneg (hsupp S hS))
  · simp [(q.apply_eq_zero_iff S).2 hS]

/-- When `p.support ⊆ p'.support`, `pmfStructuredKLDivReal` is nonnegative. -/
theorem pmfStructuredKLDivReal_nonneg_of_support_subset {p p' : PMF Y}
    (q : PMF (Finpartition (Finset.univ : Finset Y))) (hsupp : p.support ⊆ p'.support) :
    0 ≤ pmfStructuredKLDivReal p p' q :=
  pmfStructuredKLDivReal_nonneg fun S _ ↦ support_map_subset_of_support_subset hsupp S

/-- Extended structured cross-entropy `H_×,q(p, p')` in `[0, ∞]`, defined as the `q`-expectation
of the partition-pushed cross-entropies `pmfCrossEntropy (p.map S.part) (p'.map S.part)`. -/
def pmfStructuredCrossEntropy (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ≥0∞ :=
  ∑ S : Finpartition (Finset.univ : Finset Y),
    q S * pmfCrossEntropy (p.map S.part) (p'.map S.part)

/-- Definitional unfolding of `pmfStructuredCrossEntropy`. -/
lemma pmfStructuredCrossEntropy_def (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredCrossEntropy p p' q =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        q S * pmfCrossEntropy (p.map S.part) (p'.map S.part) := rfl

private lemma sum_mul_pmfShannonEntropy_part_eq_ofReal (p : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    ∑ S : Finpartition (Finset.univ : Finset Y), q S * pmfShannonEntropy (p.map S.part) =
      ENNReal.ofReal (pmfStructuredEntropy p q) := by
  rw [pmfStructuredEntropy_def, ENNReal.ofReal_sum_of_nonneg fun S _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  conv_lhs => rw [← ENNReal.ofReal_toReal (q.apply_ne_top S)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

/-- At `p' = p`, extended structured cross-entropy equals `ENNReal.ofReal` of structured entropy.
-/
@[simp, grind =]
theorem pmfStructuredCrossEntropy_self (p : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredCrossEntropy p p q = ENNReal.ofReal (pmfStructuredEntropy p q) := by
  rw [pmfStructuredCrossEntropy_def]
  simp_rw [pmfCrossEntropy_self]
  exact sum_mul_pmfShannonEntropy_part_eq_ofReal p q

/-- **Unconditional structured cross-entropy / KL duality** in `[0, ∞]`:
`H_×,q(p, p') = H_q(p) + D_q(p ‖ p')`. -/
theorem pmfStructuredCrossEntropy_eq_add_klDiv (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredCrossEntropy p p' q =
      ENNReal.ofReal (pmfStructuredEntropy p q) + pmfStructuredKLDiv p p' q := by
  rw [pmfStructuredCrossEntropy_def]
  simp_rw [pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_pmfShannonEntropy_part_eq_ofReal p q, pmfStructuredKLDiv_def]

/-- **Structured Gibbs inequality** in `[0, ∞]`: structured entropy never exceeds structured
cross-entropy. -/
theorem pmfStructuredEntropy_le_pmfStructuredCrossEntropy (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    ENNReal.ofReal (pmfStructuredEntropy p q) ≤ pmfStructuredCrossEntropy p p' q := by
  rw [pmfStructuredCrossEntropy_eq_add_klDiv]
  exact le_self_add

/-- Real-valued structured cross-entropy `H_×,q(p, p')`, defined directly from the block sums
`∑ y ∈ B, (p y).toReal` and `-log (∑ y ∈ B, (p' y).toReal)`. -/
def pmfStructuredCrossEntropyReal (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ :=
  ∑ S : Finpartition (Finset.univ : Finset Y),
    (q S).toReal * ∑ B ∈ S.parts,
      -(∑ y ∈ B, (p y).toReal) * Real.log (∑ y ∈ B, (p' y).toReal)

/-- Definitional unfolding of `pmfStructuredCrossEntropyReal`. -/
lemma pmfStructuredCrossEntropyReal_def (p p' : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredCrossEntropyReal p p' q =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        (q S).toReal * ∑ B ∈ S.parts,
          -(∑ y ∈ B, (p y).toReal) * Real.log (∑ y ∈ B, (p' y).toReal) := rfl

/-- At `p' = p`, real-valued structured cross-entropy coincides with `pmfStructuredEntropy`. -/
@[simp, grind =]
theorem pmfStructuredCrossEntropyReal_self (p : PMF Y)
    (q : PMF (Finpartition (Finset.univ : Finset Y))) :
    pmfStructuredCrossEntropyReal p p q = pmfStructuredEntropy p q := by
  rw [pmfStructuredCrossEntropyReal_def, pmfStructuredEntropy_eq_sum_parts]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1

/-- **Real-valued structured cross-entropy / KL identity** under block-support inclusion along
`q.support`: `H_×,q(p, p') = H_q(p) + D_q(p ‖ p')`. -/
theorem pmfStructuredCrossEntropyReal_eq_add_klDivReal {p p' : PMF Y}
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    (hsupp : ∀ S ∈ q.support, (p.map S.part).support ⊆ (p'.map S.part).support) :
    pmfStructuredCrossEntropyReal p p' q =
      pmfStructuredEntropy p q + pmfStructuredKLDivReal p p' q := by
  rw [pmfStructuredCrossEntropyReal_def, pmfStructuredEntropy_eq_sum_parts,
    pmfStructuredKLDivReal_eq_sum_parts, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S ∈ q.support
  · rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    set u : ℝ := ∑ y ∈ B, (p y).toReal
    set v : ℝ := ∑ y ∈ B, (p' y).toReal
    by_cases hu : u = 0
    · simp [u, hu]
    · have hu_pmf : p.map S.part B ≠ 0 := fun h0 ↦ hu <| by
        dsimp only [u]
        rw [← toReal_map_part_apply_of_mem p S hB, h0, ENNReal.toReal_zero]
      have hv_pmf : p'.map S.part B ≠ 0 := ((p'.map S.part).mem_support_iff B).1 <|
        hsupp S hS (((p.map S.part).mem_support_iff B).2 hu_pmf)
      have hv : v ≠ 0 := fun h0 ↦ hv_pmf <| by
        dsimp only [v] at h0
        rw [← toReal_map_part_apply_of_mem p' S hB] at h0
        exact ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right ((p'.map S.part).apply_ne_top B)
      rw [Real.negMulLog, Real.log_div hu hv]
      ring
  · simp [(q.apply_eq_zero_iff S).2 hS]

/-- **Real-valued structured cross-entropy / KL identity** when `p.support ⊆ p'.support`. -/
theorem pmfStructuredCrossEntropyReal_eq_add_klDivReal_of_support_subset {p p' : PMF Y}
    (q : PMF (Finpartition (Finset.univ : Finset Y))) (hsupp : p.support ⊆ p'.support) :
    pmfStructuredCrossEntropyReal p p' q =
      pmfStructuredEntropy p q + pmfStructuredKLDivReal p p' q :=
  pmfStructuredCrossEntropyReal_eq_add_klDivReal fun S _ ↦
    support_map_subset_of_support_subset hsupp S

/-- Under block-support inclusion along `q.support`, extended structured cross-entropy equals
`ENNReal.ofReal` of `pmfStructuredCrossEntropyReal`. -/
theorem pmfStructuredCrossEntropy_eq_ofReal {p p' : PMF Y}
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    (hsupp : ∀ S ∈ q.support, (p.map S.part).support ⊆ (p'.map S.part).support) :
    pmfStructuredCrossEntropy p p' q = ENNReal.ofReal (pmfStructuredCrossEntropyReal p p' q) := by
  rw [pmfStructuredCrossEntropy_eq_add_klDiv, pmfStructuredKLDiv_eq_ofReal hsupp,
    pmfStructuredCrossEntropyReal_eq_add_klDivReal hsupp,
    ENNReal.ofReal_add (pmfStructuredEntropy_nonneg p q) (pmfStructuredKLDivReal_nonneg hsupp)]

/-- When `p.support ⊆ p'.support`, extended structured cross-entropy equals `ENNReal.ofReal` of
`pmfStructuredCrossEntropyReal`. -/
theorem pmfStructuredCrossEntropy_eq_ofReal_of_support_subset {p p' : PMF Y}
    (q : PMF (Finpartition (Finset.univ : Finset Y))) (hsupp : p.support ⊆ p'.support) :
    pmfStructuredCrossEntropy p p' q = ENNReal.ofReal (pmfStructuredCrossEntropyReal p p' q) :=
  pmfStructuredCrossEntropy_eq_ofReal fun S _ ↦ support_map_subset_of_support_subset hsupp S

/-- **Real-valued structured Gibbs inequality** under block-support inclusion along `q.support`:
`pmfStructuredEntropy p q ≤ pmfStructuredCrossEntropyReal p p' q`. -/
theorem pmfStructuredEntropy_le_pmfStructuredCrossEntropyReal {p p' : PMF Y}
    {q : PMF (Finpartition (Finset.univ : Finset Y))}
    (hsupp : ∀ S ∈ q.support, (p.map S.part).support ⊆ (p'.map S.part).support) :
    pmfStructuredEntropy p q ≤ pmfStructuredCrossEntropyReal p p' q := by
  rw [pmfStructuredCrossEntropyReal_eq_add_klDivReal hsupp]
  exact le_add_of_nonneg_right (pmfStructuredKLDivReal_nonneg hsupp)

/-- **Real-valued structured Gibbs inequality** when `p.support ⊆ p'.support`. -/
theorem pmfStructuredEntropy_le_pmfStructuredCrossEntropyReal_of_support_subset {p p' : PMF Y}
    (q : PMF (Finpartition (Finset.univ : Finset Y))) (hsupp : p.support ⊆ p'.support) :
    pmfStructuredEntropy p q ≤ pmfStructuredCrossEntropyReal p p' q :=
  pmfStructuredEntropy_le_pmfStructuredCrossEntropyReal fun S _ ↦
    support_map_subset_of_support_subset hsupp S

end StructuredKLCrossEntropy

section Witness

/-- Witness on `Bool` showing that structured KL divergence relative to the indiscrete partition
vanishes even for distinct `p ≠ p'`, whereas any `q` charging `⊥` separates `p ≠ p'` strictly. -/
theorem exists_bool_pmfStructuredKLDiv_zero_and_pos :
    ∃ p p' : PMF Bool, p ≠ p' ∧
      pmfStructuredKLDiv p p' (PMF.pure (⊤ : Finpartition (Finset.univ : Finset Bool))) = 0 ∧
      ∀ q : PMF (Finpartition (Finset.univ : Finset Bool)),
        (⊥ : Finpartition (Finset.univ : Finset Bool)) ∈ q.support →
          0 < pmfStructuredKLDiv p p' q := by
  let p : PMF Bool := PMF.pure false
  let p' : PMF Bool := PMF.pure true
  have hne : p ≠ p' := fun h ↦ by
    have h0 := congrArg (fun r : PMF Bool ↦ r false) h
    simp [p, p', PMF.pure_apply] at h0
  refine ⟨p, p', hne, ?_, fun q hbot ↦ ?_⟩
  · rw [pmfStructuredKLDiv_eq_zero_iff]
    intro S hS
    rw [PMF.support_pure, Set.mem_singleton_iff] at hS
    subst hS
    have hconst : (⊤ : Finpartition (Finset.univ : Finset Bool)).part =
        Function.const Bool (Finset.univ : Finset Bool) :=
      funext fun b ↦ Finpartition.part_top (Finset.mem_univ b)
    rw [hconst, PMF.map_const, PMF.map_const]
  · exact pos_iff_ne_zero.2 ((pmfStructuredKLDiv_eq_zero_iff_eq_of_bot_mem hbot).not.2 hne)

end Witness

end Papers.arxiv_2206_07122

end
