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

public import Papers.arxiv_2206_07122.RelativeEntropy

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Structured Conditional KL Divergence and Empirical Structured Cross-Entropy Loss

Formalization of conditional structured entropy, structured conditional KL divergence, structured
conditional cross-entropy, structured conditional Gibbs duality, the structured empirical
cross-entropy loss identity, and a concrete 3-sample separation witness from Section 3.3 of
Brian Lucena, *"Loss Functions for Classification using Structured
Entropy"* (`arXiv:2206.07122v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- Structured conditional entropy, KL divergence, and cross-entropy:
  `condStructuredEntropyKernel`, `condStructuredEntropyKernel_nonneg`,
  `condStructuredEntropyKernel_eq_sum_pmfStructuredEntropy`, `condStructuredEntropyKernel_le`,
  `condStructuredKLDiv`, `condStructuredKLDiv_self`,
  `condStructuredKLDiv_eq_sum_pmfStructuredKLDiv`, `condStructuredKLDivReal`,
  `condStructuredKLDivReal_self`, `condStructuredKLDivReal_eq_sum_pmfStructuredKLDivReal`,
  `condStructuredCrossEntropy`, `condStructuredCrossEntropy_self`,
  `condStructuredCrossEntropy_eq_sum_pmfStructuredCrossEntropy`,
  `condStructuredCrossEntropyReal`, `condStructuredCrossEntropyReal_self`,
  `condStructuredCrossEntropyReal_eq_sum_pmfStructuredCrossEntropyReal`.
- Structured conditional duality and Gibbs inequalities:
  `condStructuredCrossEntropy_eq_add_klDiv`,
  `condStructuredEntropyKernel_le_condStructuredCrossEntropy`,
  `condStructuredKLDiv_eq_ofReal`, `condStructuredCrossEntropy_eq_ofReal`,
  `condStructuredKLDivReal_eq_condStructuredCrossEntropyReal_sub`,
  `condStructuredKLDivReal_nonneg`,
  `condStructuredEntropyKernel_le_condStructuredCrossEntropyReal`.
- Structured empirical cross-entropy loss and non-vacuity witness:
  `empStructuredCrossEntropy_eq`, `empStructuredCrossEntropyReal_eq`,
  `empStructuredCrossEntropyReal_eq_of_support_subset`,
  `exists_fin_three_bool_empirical_loss_witness`.

## Source correspondence

Corresponds to the second half of Section 3.3 of `arXiv:2206.07122v1`:
- Structured conditional KL / cross-entropy duality: `condStructuredEntropyKernel`,
  `condStructuredKLDiv`, `condStructuredKLDivReal`, `condStructuredCrossEntropy`,
  `condStructuredCrossEntropyReal`, `condStructuredCrossEntropy_eq_add_klDiv`,
  `condStructuredKLDivReal_eq_condStructuredCrossEntropyReal_sub`,
  `condStructuredEntropyKernel_le_condStructuredCrossEntropyReal`.
- Structured empirical cross-entropy loss formula: `empStructuredCrossEntropy_eq`,
  `empStructuredCrossEntropyReal_eq`, `empStructuredCrossEntropyReal_eq_of_support_subset`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2206_07122

section StructuredLoss

variable {X Y : Type*}

/-- Real-valued conditional structured Shannon entropy of a marginal `r : PMF X` and conditional
kernel `Pcond : X → PMF Y` relative to a random finite partition `w` on `Y`. -/
def condStructuredEntropyKernel [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond : X → PMF Y) (w : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ :=
  ∑ S : Finpartition (Finset.univ : Finset Y),
    (w S).toReal * condShannonEntropy r (fun x ↦ (Pcond x).map S.part)

/-- Definitional unfolding of `condStructuredEntropyKernel`. -/
lemma condStructuredEntropyKernel_def [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond : X → PMF Y) (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredEntropyKernel r Pcond w =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        (w S).toReal * condShannonEntropy r (fun x ↦ (Pcond x).map S.part) := rfl

/-- Conditional structured Shannon entropy of a kernel is nonnegative. -/
theorem condStructuredEntropyKernel_nonneg [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond : X → PMF Y) (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    0 ≤ condStructuredEntropyKernel r Pcond w := by
  rw [condStructuredEntropyKernel_def]
  exact Finset.sum_nonneg fun S _ ↦
    mul_nonneg ENNReal.toReal_nonneg (condShannonEntropy_nonneg _ _)

/-- Averaging `pmfStructuredEntropy (Pcond x) w` over `x ~ r` gives `condStructuredEntropyKernel`.
-/
theorem condStructuredEntropyKernel_eq_sum_pmfStructuredEntropy [Fintype X] [Fintype Y]
    [DecidableEq Y] (r : PMF X) (Pcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredEntropyKernel r Pcond w =
      ∑ x : X, (r x).toReal * pmfStructuredEntropy (Pcond x) w := by
  rw [condStructuredEntropyKernel_def]
  simp_rw [condShannonEntropy_def, pmfStructuredEntropy_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Conditional structured entropy of a kernel never exceeds unstructured conditional entropy. -/
theorem condStructuredEntropyKernel_le [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond : X → PMF Y) (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredEntropyKernel r Pcond w ≤ condShannonEntropy r Pcond := by
  rw [condStructuredEntropyKernel_eq_sum_pmfStructuredEntropy, condShannonEntropy_def]
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (pmfStructuredEntropy_le (Pcond x) w) ENNReal.toReal_nonneg

/-- Extended conditional structured Kullback–Leibler divergence in `[0, ∞]`. -/
def condStructuredKLDiv [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ≥0∞ :=
  ∑ S : Finpartition (Finset.univ : Finset Y),
    w S * condKLDiv r (fun x ↦ (Pcond x).map S.part) (fun x ↦ (Qcond x).map S.part)

/-- Definitional unfolding of `condStructuredKLDiv`. -/
lemma condStructuredKLDiv_def [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredKLDiv r Pcond Qcond w =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        w S * condKLDiv r (fun x ↦ (Pcond x).map S.part) (fun x ↦ (Qcond x).map S.part) := rfl

/-- Conditional structured KL divergence of a kernel against itself vanishes. -/
@[simp, grind =]
theorem condStructuredKLDiv_self [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond : X → PMF Y) (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredKLDiv r Pcond Pcond w = 0 := by
  rw [condStructuredKLDiv_def]
  simp

/-- Averaging `pmfStructuredKLDiv (Pcond x) (Qcond x) w` over `x ~ r` gives
`condStructuredKLDiv`. -/
theorem condStructuredKLDiv_eq_sum_pmfStructuredKLDiv [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredKLDiv r Pcond Qcond w =
      ∑ x : X, r x * pmfStructuredKLDiv (Pcond x) (Qcond x) w := by
  rw [condStructuredKLDiv_def]
  simp_rw [condKLDiv_def, pmfStructuredKLDiv_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Real-valued conditional structured Kullback–Leibler divergence. -/
def condStructuredKLDivReal [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ :=
  ∑ S : Finpartition (Finset.univ : Finset Y),
    (w S).toReal * condKLDivReal r (fun x ↦ (Pcond x).map S.part) (fun x ↦ (Qcond x).map S.part)

/-- Definitional unfolding of `condStructuredKLDivReal`. -/
lemma condStructuredKLDivReal_def [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredKLDivReal r Pcond Qcond w =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        (w S).toReal *
          condKLDivReal r (fun x ↦ (Pcond x).map S.part) (fun x ↦ (Qcond x).map S.part) := rfl

/-- Real-valued conditional structured KL divergence of a kernel against itself vanishes. -/
@[simp, grind =]
theorem condStructuredKLDivReal_self [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond : X → PMF Y) (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredKLDivReal r Pcond Pcond w = 0 := by
  rw [condStructuredKLDivReal_def]
  simp

/-- Averaging `pmfStructuredKLDivReal (Pcond x) (Qcond x) w` over `x ~ r` gives
`condStructuredKLDivReal`. -/
theorem condStructuredKLDivReal_eq_sum_pmfStructuredKLDivReal
    [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredKLDivReal r Pcond Qcond w =
      ∑ x : X, (r x).toReal * pmfStructuredKLDivReal (Pcond x) (Qcond x) w := by
  rw [condStructuredKLDivReal_def]
  simp_rw [condKLDivReal_def, pmfStructuredKLDivReal_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Extended conditional structured cross-entropy in `[0, ∞]`. -/
def condStructuredCrossEntropy [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ≥0∞ :=
  ∑ S : Finpartition (Finset.univ : Finset Y),
    w S * condCrossEntropy r (fun x ↦ (Pcond x).map S.part) (fun x ↦ (Qcond x).map S.part)

/-- Definitional unfolding of `condStructuredCrossEntropy`. -/
lemma condStructuredCrossEntropy_def [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredCrossEntropy r Pcond Qcond w =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        w S * condCrossEntropy r (fun x ↦ (Pcond x).map S.part) (fun x ↦ (Qcond x).map S.part) :=
  rfl

/-- At `Qcond = Pcond`, extended conditional structured cross-entropy equals `ENNReal.ofReal` of
`condStructuredEntropyKernel`. -/
@[simp, grind =]
theorem condStructuredCrossEntropy_self [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond : X → PMF Y) (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredCrossEntropy r Pcond Pcond w =
      ENNReal.ofReal (condStructuredEntropyKernel r Pcond w) := by
  rw [condStructuredCrossEntropy_def, condStructuredEntropyKernel_def,
    ENNReal.ofReal_sum_of_nonneg fun S _ ↦
      mul_nonneg ENNReal.toReal_nonneg (condShannonEntropy_nonneg _ _)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [condCrossEntropy_self]
  conv_lhs => rw [← ENNReal.ofReal_toReal (w.apply_ne_top S)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

/-- Averaging `pmfStructuredCrossEntropy (Pcond x) (Qcond x) w` over `x ~ r` gives
`condStructuredCrossEntropy`. -/
theorem condStructuredCrossEntropy_eq_sum_pmfStructuredCrossEntropy [Fintype X] [Fintype Y]
    [DecidableEq Y] (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredCrossEntropy r Pcond Qcond w =
      ∑ x : X, r x * pmfStructuredCrossEntropy (Pcond x) (Qcond x) w := by
  rw [condStructuredCrossEntropy_def]
  simp_rw [condCrossEntropy_def, pmfStructuredCrossEntropy_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Real-valued conditional structured cross-entropy. -/
def condStructuredCrossEntropyReal [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) : ℝ :=
  ∑ S : Finpartition (Finset.univ : Finset Y),
    (w S).toReal *
      condCrossEntropyReal r (fun x ↦ (Pcond x).map S.part) (fun x ↦ (Qcond x).map S.part)

/-- Definitional unfolding of `condStructuredCrossEntropyReal`. -/
lemma condStructuredCrossEntropyReal_def [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredCrossEntropyReal r Pcond Qcond w =
      ∑ S : Finpartition (Finset.univ : Finset Y),
        (w S).toReal *
          condCrossEntropyReal r (fun x ↦ (Pcond x).map S.part) (fun x ↦ (Qcond x).map S.part) :=
  rfl

/-- At `Qcond = Pcond`, real-valued conditional structured cross-entropy equals
`condStructuredEntropyKernel`. -/
@[simp, grind =]
theorem condStructuredCrossEntropyReal_self [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond : X → PMF Y) (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredCrossEntropyReal r Pcond Pcond w = condStructuredEntropyKernel r Pcond w := by
  rw [condStructuredCrossEntropyReal_def, condStructuredEntropyKernel_def]
  simp

/-- Averaging `pmfStructuredCrossEntropyReal (Pcond x) (Qcond x) w` over `x ~ r` gives
`condStructuredCrossEntropyReal`. -/
theorem condStructuredCrossEntropyReal_eq_sum_pmfStructuredCrossEntropyReal
    [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredCrossEntropyReal r Pcond Qcond w =
      ∑ x : X, (r x).toReal * pmfStructuredCrossEntropyReal (Pcond x) (Qcond x) w := by
  have hblocks : ∀ (x : X) (S : Finpartition (Finset.univ : Finset Y)),
      ∑ B : Finset Y, -((Pcond x).map S.part B).toReal * Real.log ((Qcond x).map S.part B).toReal =
        ∑ B ∈ S.parts, -(∑ y ∈ B, (Pcond x y).toReal) * Real.log (∑ y ∈ B, (Qcond x y).toReal) :=
    fun x S ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ S.parts) fun B _ hB ↦ by
        simp [map_part_apply_of_notMem (Pcond x) S hB]]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [map_part_apply_of_mem (Pcond x) S hB, map_part_apply_of_mem (Qcond x) S hB,
        ENNReal.toReal_sum fun j _ ↦ (Pcond x).apply_ne_top j,
        ENNReal.toReal_sum fun j _ ↦ (Qcond x).apply_ne_top j]
  rw [condStructuredCrossEntropyReal_def]
  simp_rw [condCrossEntropyReal_def, pmfStructuredCrossEntropyReal_def, hblocks, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun S _ ↦
    Finset.sum_congr rfl fun B _ ↦ ?_
  ring

/-- **Unconditional conditional structured cross-entropy / KL identity** in `[0, ∞]`. -/
theorem condStructuredCrossEntropy_eq_add_klDiv [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredCrossEntropy r Pcond Qcond w =
      ENNReal.ofReal (condStructuredEntropyKernel r Pcond w) +
        condStructuredKLDiv r Pcond Qcond w := by
  rw [condStructuredCrossEntropy_def]
  simp_rw [condCrossEntropy_eq_add_condKLDiv, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [condStructuredEntropyKernel_def, ENNReal.ofReal_sum_of_nonneg fun S _ ↦
    mul_nonneg ENNReal.toReal_nonneg (condShannonEntropy_nonneg _ _)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal (w.apply_ne_top S)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

/-- **Conditional structured Gibbs inequality** in `[0, ∞]`. -/
theorem condStructuredEntropyKernel_le_condStructuredCrossEntropy [Fintype X] [Fintype Y]
    [DecidableEq Y] (r : PMF X) (Pcond Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    ENNReal.ofReal (condStructuredEntropyKernel r Pcond w) ≤
      condStructuredCrossEntropy r Pcond Qcond w := by
  rw [condStructuredCrossEntropy_eq_add_klDiv]
  exact le_self_add

/-- Under block-support inclusion along `w.support` and `r.support`, extended conditional
structured KL divergence equals `ENNReal.ofReal` of `condStructuredKLDivReal`. -/
theorem condStructuredKLDiv_eq_ofReal [Fintype X] [Fintype Y] [DecidableEq Y]
    {r : PMF X} {Pcond Qcond : X → PMF Y}
    {w : PMF (Finpartition (Finset.univ : Finset Y))}
    (hsupp : ∀ S ∈ w.support, ∀ x ∈ r.support,
      ((Pcond x).map S.part).support ⊆ ((Qcond x).map S.part).support) :
    condStructuredKLDiv r Pcond Qcond w =
      ENNReal.ofReal (condStructuredKLDivReal r Pcond Qcond w) := by
  rw [condStructuredKLDiv_def, condStructuredKLDivReal_def]
  have hnn : ∀ S : Finpartition (Finset.univ : Finset Y),
      0 ≤ (w S).toReal *
        condKLDivReal r (fun x ↦ (Pcond x).map S.part) (fun x ↦ (Qcond x).map S.part) := fun S ↦ by
    by_cases hS : S ∈ w.support
    · exact mul_nonneg ENNReal.toReal_nonneg (condKLDivReal_nonneg (hsupp S hS))
    · simp [(w.apply_eq_zero_iff S).2 hS]
  rw [ENNReal.ofReal_sum_of_nonneg fun S _ ↦ hnn S]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S ∈ w.support
  · rw [condKLDiv_eq_ofReal (hsupp S hS)]
    conv_lhs => rw [← ENNReal.ofReal_toReal (w.apply_ne_top S)]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  · simp [(w.apply_eq_zero_iff S).2 hS]

/-- Under block-support inclusion along `w.support` and `r.support`, extended conditional
structured cross-entropy equals `ENNReal.ofReal` of `condStructuredCrossEntropyReal`. -/
theorem condStructuredCrossEntropy_eq_ofReal [Fintype X] [Fintype Y] [DecidableEq Y]
    {r : PMF X} {Pcond Qcond : X → PMF Y}
    {w : PMF (Finpartition (Finset.univ : Finset Y))}
    (hsupp : ∀ S ∈ w.support, ∀ x ∈ r.support,
      ((Pcond x).map S.part).support ⊆ ((Qcond x).map S.part).support) :
    condStructuredCrossEntropy r Pcond Qcond w =
      ENNReal.ofReal (condStructuredCrossEntropyReal r Pcond Qcond w) := by
  rw [condStructuredCrossEntropy_def, condStructuredCrossEntropyReal_def]
  have hnn : ∀ S : Finpartition (Finset.univ : Finset Y),
      0 ≤ (w S).toReal *
        condCrossEntropyReal r (fun x ↦ (Pcond x).map S.part) (fun x ↦ (Qcond x).map S.part) :=
    fun S ↦ mul_nonneg ENNReal.toReal_nonneg <| by
      rw [condCrossEntropyReal_def]
      exact Finset.sum_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg (crossEntropyReal_inner_nonneg _ _)
  rw [ENNReal.ofReal_sum_of_nonneg fun S _ ↦ hnn S]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S ∈ w.support
  · rw [condCrossEntropy_eq_ofReal (hsupp S hS)]
    conv_lhs => rw [← ENNReal.ofReal_toReal (w.apply_ne_top S)]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  · simp [(w.apply_eq_zero_iff S).2 hS]

/-- **Real-valued conditional structured cross-entropy / KL identity** under block-support
inclusion along `w.support` and `r.support`:
`D_w(P(Y | X) ‖ Q(Y | X)) = H†_w(P(Y | X), Q(Y | X)) - H(Y_w | X)`. -/
theorem condStructuredKLDivReal_eq_condStructuredCrossEntropyReal_sub
    [Fintype X] [Fintype Y] [DecidableEq Y]
    {r : PMF X} {Pcond Qcond : X → PMF Y}
    {w : PMF (Finpartition (Finset.univ : Finset Y))}
    (hsupp : ∀ S ∈ w.support, ∀ x ∈ r.support,
      ((Pcond x).map S.part).support ⊆ ((Qcond x).map S.part).support) :
    condStructuredKLDivReal r Pcond Qcond w =
      condStructuredCrossEntropyReal r Pcond Qcond w - condStructuredEntropyKernel r Pcond w := by
  rw [condStructuredKLDivReal_def, condStructuredCrossEntropyReal_def,
    condStructuredEntropyKernel_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S ∈ w.support
  · rw [← mul_sub, condKLDivReal_eq_condCrossEntropyReal_sub (hsupp S hS)]
  · simp [(w.apply_eq_zero_iff S).2 hS]

/-- Under block-support inclusion along `w.support` and `r.support`, `condStructuredKLDivReal` is
nonnegative. -/
theorem condStructuredKLDivReal_nonneg [Fintype X] [Fintype Y] [DecidableEq Y]
    {r : PMF X} {Pcond Qcond : X → PMF Y}
    {w : PMF (Finpartition (Finset.univ : Finset Y))}
    (hsupp : ∀ S ∈ w.support, ∀ x ∈ r.support,
      ((Pcond x).map S.part).support ⊆ ((Qcond x).map S.part).support) :
    0 ≤ condStructuredKLDivReal r Pcond Qcond w := by
  rw [condStructuredKLDivReal_def]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  by_cases hS : S ∈ w.support
  · exact mul_nonneg ENNReal.toReal_nonneg (condKLDivReal_nonneg (hsupp S hS))
  · simp [(w.apply_eq_zero_iff S).2 hS]

/-- **Real-valued conditional structured Gibbs inequality** under block-support inclusion along
`w.support` and `r.support`. -/
theorem condStructuredEntropyKernel_le_condStructuredCrossEntropyReal
    [Fintype X] [Fintype Y] [DecidableEq Y]
    {r : PMF X} {Pcond Qcond : X → PMF Y}
    {w : PMF (Finpartition (Finset.univ : Finset Y))}
    (hsupp : ∀ S ∈ w.support, ∀ x ∈ r.support,
      ((Pcond x).map S.part).support ⊆ ((Qcond x).map S.part).support) :
    condStructuredEntropyKernel r Pcond w ≤ condStructuredCrossEntropyReal r Pcond Qcond w := by
  linarith [condStructuredKLDivReal_eq_condStructuredCrossEntropyReal_sub hsupp,
    condStructuredKLDivReal_nonneg hsupp]

/-- **Structured empirical cross-entropy loss** in `[0, ∞]`. -/
theorem empStructuredCrossEntropy_eq [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) (Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y))) :
    condStructuredCrossEntropy (empMarginal hn x) (empCond hn x y) Qcond w =
      (n : ℝ≥0∞)⁻¹ * ∑ l : Fin n, ∑ S : Finpartition (Finset.univ : Finset Y),
        w S * (-ENNReal.log ((Qcond (x l)).map S.part (S.part (y l)))).toENNReal := by
  rw [condStructuredCrossEntropy_def]
  have hterm : ∀ S : Finpartition (Finset.univ : Finset Y),
      w S * condCrossEntropy (empMarginal hn x) (fun i ↦ (empCond hn x y i).map S.part)
          (fun i ↦ (Qcond i).map S.part) =
        (n : ℝ≥0∞)⁻¹ * ∑ l : Fin n,
          w S * (-ENNReal.log ((Qcond (x l)).map S.part (S.part (y l)))).toENNReal := fun S ↦ by
    have hmap : (fun i ↦ (empCond hn x y i).map S.part) = empCond hn x (S.part ∘ y) :=
      funext fun i ↦ map_empCond hn x y S.part i
    rw [hmap, empCrossEntropy_eq_logLoss hn x (S.part ∘ y) (fun i ↦ (Qcond i).map S.part),
      mul_left_comm (w S) (n : ℝ≥0∞)⁻¹, Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S, ← Finset.mul_sum, Finset.sum_comm]

/-- **Real-valued structured empirical cross-entropy loss**: when every observed block probability
`((Qcond (x l)).map S.part (S.part (y l)))` is nonzero for `S ∈ w.support`, structured empirical
cross-entropy equals `-n⁻¹ * ∑ l, ∑ S, (w S).toReal * log (∑ j ∈ S.part (y l), Q(j | x l))`. -/
theorem empStructuredCrossEntropyReal_eq [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) (Qcond : X → PMF Y)
    (w : PMF (Finpartition (Finset.univ : Finset Y)))
    (hQ : ∀ S ∈ w.support, ∀ l : Fin n, ((Qcond (x l)).map S.part (S.part (y l))) ≠ 0) :
    condStructuredCrossEntropyReal (empMarginal hn x) (empCond hn x y) Qcond w =
      - (n : ℝ)⁻¹ * ∑ l : Fin n, ∑ S : Finpartition (Finset.univ : Finset Y),
        (w S).toReal * Real.log (∑ j ∈ S.part (y l), (Qcond (x l) j).toReal) := by
  rw [condStructuredCrossEntropyReal_def]
  have hterm : ∀ S : Finpartition (Finset.univ : Finset Y),
      (w S).toReal * condCrossEntropyReal (empMarginal hn x)
          (fun i ↦ (empCond hn x y i).map S.part) (fun i ↦ (Qcond i).map S.part) =
        - (n : ℝ)⁻¹ * ∑ l : Fin n,
          (w S).toReal * Real.log (∑ j ∈ S.part (y l), (Qcond (x l) j).toReal) := fun S ↦ by
    by_cases hS : S ∈ w.support
    · have hmap : (fun i ↦ (empCond hn x y i).map S.part) = empCond hn x (S.part ∘ y) :=
        funext fun i ↦ map_empCond hn x y S.part i
      rw [hmap, empCrossEntropyReal_eq_logLoss hn x (S.part ∘ y) (fun i ↦ (Qcond i).map S.part)
          (hQ S hS)]
      simp_rw [Function.comp_apply, toReal_map_part_part]
      rw [mul_left_comm (w S).toReal (- (n : ℝ)⁻¹), Finset.mul_sum]
    · have hw0 : w S = 0 := (w.apply_eq_zero_iff S).2 hS
      simp [hw0]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S, ← Finset.mul_sum, Finset.sum_comm]

/-- Support-restricted structured empirical cross-entropy loss formula over a finite structure `𝕊`
containing `w.support`. -/
theorem empStructuredCrossEntropyReal_eq_of_support_subset
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (y : Fin n → Y) (Qcond : X → PMF Y)
    {w : PMF (Finpartition (Finset.univ : Finset Y))}
    {𝕊 : Finset (Finpartition (Finset.univ : Finset Y))}
    (hsupp : w.support ⊆ (𝕊 : Set (Finpartition (Finset.univ : Finset Y))))
    (hQ : ∀ S ∈ w.support, ∀ l : Fin n, ((Qcond (x l)).map S.part (S.part (y l))) ≠ 0) :
    condStructuredCrossEntropyReal (empMarginal hn x) (empCond hn x y) Qcond w =
      - (n : ℝ)⁻¹ * ∑ l : Fin n, ∑ S ∈ 𝕊,
        (w S).toReal * Real.log (∑ j ∈ S.part (y l), (Qcond (x l) j).toReal) := by
  rw [empStructuredCrossEntropyReal_eq hn x y Qcond w hQ]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine (Finset.sum_subset (Finset.subset_univ 𝕊) fun S _ hS ↦ ?_).symm
  have hw0 : w S = 0 := (w.apply_eq_zero_iff S).2 fun h ↦ hS (hsupp h)
  simp [hw0]

end StructuredLoss

section NonVacuity

/-- Concrete 3-sample empirical non-vacuity witness on `X = Bool`, `Y = Fin 3`, verifying the
support hypotheses, strict positivity of conditional structured entropy and KL divergence, strict
separation from unstructured conditional entropy and cross-entropy, and both empirical loss
identities. -/
theorem exists_fin_three_bool_empirical_loss_witness :
    ∃ (x : Fin 3 → Bool) (y : Fin 3 → Fin 3) (Qcond : Bool → PMF (Fin 3))
      (w : PMF (Finpartition (Finset.univ : Finset (Fin 3)))),
      (∀ l : Fin 3, Qcond (x l) (y l) ≠ 0) ∧
      (∀ S ∈ w.support, ∀ l : Fin 3, ((Qcond (x l)).map S.part (S.part (y l))) ≠ 0) ∧
      (∀ S ∈ w.support, ∀ i ∈ (empMarginal (by norm_num : 0 < 3) x).support,
        ((empCond (by norm_num : 0 < 3) x y i).map S.part).support ⊆
          ((Qcond i).map S.part).support) ∧
      0 < condStructuredEntropyKernel (empMarginal (by norm_num : 0 < 3) x)
        (empCond (by norm_num : 0 < 3) x y) w ∧
      condStructuredEntropyKernel (empMarginal (by norm_num : 0 < 3) x)
          (empCond (by norm_num : 0 < 3) x y) w <
        condShannonEntropy (empMarginal (by norm_num : 0 < 3) x)
          (empCond (by norm_num : 0 < 3) x y) ∧
      0 < condStructuredKLDivReal (empMarginal (by norm_num : 0 < 3) x)
        (empCond (by norm_num : 0 < 3) x y) Qcond w ∧
      condStructuredEntropyKernel (empMarginal (by norm_num : 0 < 3) x)
          (empCond (by norm_num : 0 < 3) x y) w <
        condStructuredCrossEntropyReal (empMarginal (by norm_num : 0 < 3) x)
          (empCond (by norm_num : 0 < 3) x y) Qcond w ∧
      condCrossEntropyReal (empMarginal (by norm_num : 0 < 3) x)
          (empCond (by norm_num : 0 < 3) x y) Qcond =
        - (3 : ℝ)⁻¹ * ∑ l : Fin 3, Real.log (Qcond (x l) (y l)).toReal ∧
      condStructuredCrossEntropyReal (empMarginal (by norm_num : 0 < 3) x)
          (empCond (by norm_num : 0 < 3) x y) Qcond w =
        - (3 : ℝ)⁻¹ * ∑ l : Fin 3, ∑ S : Finpartition (Finset.univ : Finset (Fin 3)),
          (w S).toReal * Real.log (∑ j ∈ S.part (y l), (Qcond (x l) j).toReal) := by
  have hn : 0 < 3 := by norm_num
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hhalf_pos : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  let x : Fin 3 → Bool := ![false, false, true]
  let y : Fin 3 → Fin 3 := ![0, 1, 2]
  let qF : PMF (Fin 3) := (PMF.pure (0 : Fin 3)).mix hhalf
    ((PMF.pure (1 : Fin 3)).mix hhalf (PMF.pure (2 : Fin 3)))
  let qT : PMF (Fin 3) := (PMF.pure (2 : Fin 3)).mix hhalf
    ((PMF.pure (1 : Fin 3)).mix hhalf (PMF.pure (0 : Fin 3)))
  let Qcond : Bool → PMF (Fin 3) := fun b ↦ if b then qT else qF
  let S₁ : Finpartition (Finset.univ : Finset (Fin 3)) := ⊥
  let B₀₁ : Finset (Fin 3) := {0, 1}
  let B₂ : Finset (Fin 3) := {2}
  let S₂ : Finpartition (Finset.univ : Finset (Fin 3)) :=
    { parts := {B₀₁, B₂}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · decide
        · decide
        · exact absurd rfl hab
      sup_parts := by decide
      bot_notMem := by decide }
  let w : PMF (Finpartition (Finset.univ : Finset (Fin 3))) :=
    (PMF.pure S₁).mix hhalf (PMF.pure S₂)
  have hS₁₂ : S₁ ≠ S₂ := fun h ↦ by
    have hp := congrArg Finpartition.parts h
    have : B₀₁ ∈ S₁.parts := hp ▸ (by simp [S₂])
    have : B₀₁ ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).parts := this
    rw [Finpartition.parts_bot] at this
    revert this
    decide
  have hw_supp : w.support = {S₁, S₂} := by
    ext S
    simp only [w, PMF.support_mix hhalf_pos hhalf_pos hhalf, PMF.support_pure, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]
  have hQ_pos : ∀ (b : Bool) (j : Fin 3), Qcond b j ≠ 0 := by
    intro b j
    cases b <;> fin_cases j <;> simp [Qcond, qF, qT, PMF.pure_apply]
  have hQ_obs : ∀ l : Fin 3, Qcond (x l) (y l) ≠ 0 := fun l ↦ hQ_pos (x l) (y l)
  have hQ_block : ∀ S ∈ w.support, ∀ l : Fin 3, ((Qcond (x l)).map S.part (S.part (y l))) ≠ 0 :=
    fun S _ l ↦ by
      rw [map_part_part]
      intro h0
      rw [Finset.sum_eq_zero_iff] at h0
      exact hQ_pos (x l) (y l) (h0 (y l) (S.mem_part (Finset.mem_univ (y l))))
  have hsupp_cond : ∀ S ∈ w.support, ∀ i ∈ (empMarginal hn x).support,
      ((empCond hn x y i).map S.part).support ⊆ ((Qcond i).map S.part).support := by
    intro S _ i _ B hB
    obtain ⟨j, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hB
    rw [PMF.mem_support_iff, map_part_part]
    intro h0
    rw [Finset.sum_eq_zero_iff] at h0
    exact hQ_pos i j (h0 j (S.mem_part (Finset.mem_univ j)))
  have hS₂_part0 : S₂.part 0 = B₀₁ :=
    Finpartition.part_eq_of_mem S₂ (by simp [S₂]) (by decide)
  have hS₂_part1 : S₂.part 1 = B₀₁ :=
    Finpartition.part_eq_of_mem S₂ (by simp [S₂]) (by decide)
  have hS₂_part2 : S₂.part 2 = B₂ :=
    Finpartition.part_eq_of_mem S₂ (by simp [S₂]) (by decide)
  have hS₁_part : ∀ b : Fin 3, S₁.part b = {b} := fun b ↦
    Finpartition.part_bot (Finset.mem_univ b)
  have hcF : (Finset.univ.filter fun l : Fin 3 ↦ x l = false).card = 2 := by decide
  have hcT : (Finset.univ.filter fun l : Fin 3 ↦ x l = true).card = 1 := by decide
  have hr_F : (empMarginal hn x false).toReal = (2 : ℝ) / 3 := by
    rw [empMarginal_toReal_apply, hcF]
    norm_num
  have hr_T : (empMarginal hn x true).toReal = (1 : ℝ) / 3 := by
    rw [empMarginal_toReal_apply, hcT]
    norm_num
  have hF_mem : false ∈ (empMarginal hn x).support :=
    (mem_support_empMarginal_iff hn x false).2 ⟨0, rfl⟩
  have hT_mem : true ∈ (empMarginal hn x).support :=
    (mem_support_empMarginal_iff hn x true).2 ⟨2, rfl⟩
  have hec_F : empCond hn x y false = (PMF.pure (0 : Fin 3)).mix hhalf (PMF.pure 1) := by
    ext j
    fin_cases j <;> rw [empCond_apply_of_mem hn x y hF_mem]
    · have hc : (Finset.univ.filter fun l : Fin 3 ↦ x l = false ∧ y l = 0).card = 1 := by decide
      simp [hc, hcF, PMF.mix_apply, PMF.pure_apply]
    · have hc : (Finset.univ.filter fun l : Fin 3 ↦ x l = false ∧ y l = 1).card = 1 := by decide
      simp [hc, hcF, PMF.mix_apply, PMF.pure_apply]
    · have hc : (Finset.univ.filter fun l : Fin 3 ↦ x l = false ∧ y l = 2).card = 0 := by decide
      simp [hc, PMF.mix_apply, PMF.pure_apply]
  have hec_T : empCond hn x y true = PMF.pure (2 : Fin 3) := by
    ext j
    fin_cases j <;> rw [empCond_apply_of_mem hn x y hT_mem]
    · have hc : (Finset.univ.filter fun l : Fin 3 ↦ x l = true ∧ y l = 0).card = 0 := by decide
      simp [hc, PMF.pure_apply]
    · have hc : (Finset.univ.filter fun l : Fin 3 ↦ x l = true ∧ y l = 1).card = 0 := by decide
      simp [hc, PMF.pure_apply]
    · have hc : (Finset.univ.filter fun l : Fin 3 ↦ x l = true ∧ y l = 2).card = 1 := by decide
      simp [hc, hcT, PMF.pure_apply]
  have hH_unstruct : condShannonEntropy (empMarginal hn x) (empCond hn x y) =
      (2 / 3 : ℝ) * Real.log 2 := by
    rw [condShannonEntropy_def, Fintype.sum_bool, hr_F, hr_T, hec_F, hec_T,
      pmfShannonEntropyReal_pure, mul_zero, zero_add, pmfShannonEntropyReal_def,
      Fin.sum_univ_three]
    simp [PMF.mix_apply, PMF.pure_apply, Real.negMulLog, Real.log_inv]
    ring
  have hH_bot : condShannonEntropy (empMarginal hn x) (fun i ↦ (empCond hn x y i).map S₁.part) =
      (2 / 3 : ℝ) * Real.log 2 := by
    have hmap_inj : ∀ i : Bool, pmfShannonEntropyReal ((empCond hn x y i).map S₁.part) =
        pmfShannonEntropyReal (empCond hn x y i) := fun i ↦
      pmfShannonEntropyReal_map_of_injective _ fun a b hab ↦
        Finset.singleton_injective (by simpa [hS₁_part] using hab)
    rw [condShannonEntropy_def]
    simp_rw [hmap_inj]
    exact hH_unstruct
  have hF_map : (empCond hn x y false).map S₂.part = PMF.pure B₀₁ := by
    rw [hec_F]
    ext B
    rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp only [PMF.mix_apply, PMF.pure_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, hS₂_part0, hS₂_part1, hS₂_part2]
    by_cases hB : B = B₀₁
    · subst hB
      simp [ENNReal.inv_two_add_inv_two]
    · simp [hB]
  have hT_map : (empCond hn x y true).map S₂.part = PMF.pure B₂ := by
    rw [hec_T]
    ext B
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (2 : Fin 3)]
    · simp [PMF.pure_apply, hS₂_part2]
    · intro j _ hj
      simp [PMF.pure_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ (2 : Fin 3)) h
  have hH_coarse : condShannonEntropy (empMarginal hn x) (fun i ↦ (empCond hn x y i).map S₂.part) =
      0 := by
    simp [condShannonEntropy_def, hF_map, hT_map]
  have hw_supp_fin : w.support ⊆ ({S₁, S₂} : Finset _) := by
    intro S hS
    rw [hw_supp] at hS
    simpa using hS
  have hw_S₁ : (w S₁).toReal = 2⁻¹ := by
    simp [w, PMF.mix_apply, PMF.pure_apply, hS₁₂]
  have hw_S₂ : (w S₂).toReal = 2⁻¹ := by
    simp [w, PMF.mix_apply, PMF.pure_apply, hS₁₂.symm]
  have hH_struct : condStructuredEntropyKernel (empMarginal hn x) (empCond hn x y) w =
      (1 / 3 : ℝ) * Real.log 2 := by
    rw [condStructuredEntropyKernel_def,
      ← Finset.sum_subset (Finset.subset_univ {S₁, S₂}) fun S _ hS ↦ by
        have hw0 : w S = 0 := (w.apply_eq_zero_iff S).2 fun h ↦ hS (hw_supp_fin h)
        simp [hw0],
      Finset.sum_pair hS₁₂, hw_S₁, hw_S₂, hH_bot, hH_coarse]
    ring
  have hKL_pos : 0 < condStructuredKLDivReal (empMarginal hn x) (empCond hn x y) Qcond w := by
    rw [condStructuredKLDivReal_def,
      ← Finset.sum_subset (Finset.subset_univ {S₁, S₂}) fun S _ hS ↦ by
        have hw0 : w S = 0 := (w.apply_eq_zero_iff S).2 fun h ↦ hS (hw_supp_fin h)
        simp [hw0],
      Finset.sum_pair hS₁₂, hw_S₁, hw_S₂]
    have hKL₁_nn : 0 ≤ condKLDivReal (empMarginal hn x) (fun i ↦ (empCond hn x y i).map S₁.part)
        (fun i ↦ (Qcond i).map S₁.part) :=
      condKLDivReal_nonneg (hsupp_cond S₁ (hw_supp.symm ▸ Set.mem_insert _ _))
    have hKL₂_pos : 0 < condKLDivReal (empMarginal hn x) (fun i ↦ (empCond hn x y i).map S₂.part)
        (fun i ↦ (Qcond i).map S₂.part) := by
      rw [condKLDivReal_def, Fintype.sum_bool, hr_F, hr_T]
      have hd_F : 0 ≤ discreteKLDiv ((empCond hn x y false).map S₂.part).toProbDist
          ((Qcond false).map S₂.part).toProbDist :=
        discreteKLDiv_toProbDist_nonneg
          (hsupp_cond S₂ (hw_supp.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
            false hF_mem)
      have hd_T_pos : 0 < discreteKLDiv ((empCond hn x y true).map S₂.part).toProbDist
          ((Qcond true).map S₂.part).toProbDist := by
        rw [hT_map, discreteKLDiv_eq_sum, Finset.sum_eq_single B₂]
        · have hQ₂ : ((Qcond true).map S₂.part B₂).toReal = 2⁻¹ := by
            rw [← hS₂_part2, toReal_map_part_part, hS₂_part2]
            simp [B₂, Qcond, qT, PMF.pure_apply]
          simp only [PMF.toProbDist_apply, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one,
            hQ₂, one_div, inv_inv, one_mul]
          exact Real.log_pos one_lt_two
        · intro B _ hB
          simp [PMF.toProbDist_apply, PMF.pure_apply, hB]
        · intro h
          exact absurd (Finset.mem_univ B₂) h
      nlinarith
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨x, y, Qcond, w, hQ_obs, hQ_block, hsupp_cond, ?_, ?_, hKL_pos, ?_, ?_, ?_⟩
  · rw [hH_struct]
    linarith
  · rw [hH_struct, hH_unstruct]
    linarith
  · linarith [condStructuredKLDivReal_eq_condStructuredCrossEntropyReal_sub hsupp_cond]
  · exact empCrossEntropyReal_eq_logLoss hn x y Qcond hQ_obs
  · exact empStructuredCrossEntropyReal_eq hn x y Qcond w hQ_block

end NonVacuity

end Papers.arxiv_2206_07122

end
