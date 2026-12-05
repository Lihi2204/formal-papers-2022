module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2210_01516.Preliminaries

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Conditional Mutual Information Functional and Kullback–Leibler Projections

This module develops, under standard Lean axioms, the conditional mutual information functional
$\mathrm{CMI}$, its bridges to `InformationTheory.condMutualInfoRVReal`,
`ProbabilityTheory.CondIndepFun`, and stratumwise `InformationTheory.mutualInfoRV`, and the
Pythagorean Kullback–Leibler projection properties of $p_{ci}$ onto $\mathcal{P}_{ci}$ for both
$p$ and linear shrinkage mixtures $p_\lambda = \lambda p_{ci} + (1 - \lambda)p$ (Lemmas 10 and 11).

## Main declarations

* `Papers.arxiv_2210_01516.cmiFunctional`,
  `Papers.arxiv_2210_01516.condMutualInfoRVReal_eq_cmiFunctional`,
  `Papers.arxiv_2210_01516.condMutualInfoRVReal_eq_sum`,
  `Papers.arxiv_2210_01516.condMutualInfoRVReal_eq_zero_iff_condIndepFun`,
  `Papers.arxiv_2210_01516.condMutualInfoRVReal_eq_zero_iff_forall_cond_mutualInfoRV`:
  conditional mutual information functional on $\mathbb{R}^{\mathcal{X} \times \mathcal{Y} \times
  \mathcal{Z}}$ and equivalences of vanishing CMI with `CondIndepFun` and stratumwise mutual
  information.
* `Papers.arxiv_2210_01516.klDiv_ciProjection_eq_ofReal_cmiFunctional`,
  `Papers.arxiv_2210_01516.klDiv_eq_add_klDiv_ciProjection`,
  `Papers.arxiv_2210_01516.klDiv_ciProjection_le`,
  `Papers.arxiv_2210_01516.klDiv_eq_klDiv_ciProjection_iff`: KL Pythagorean identity and unique
  KL-projection optimality of $p_{ci}$ over $\mathcal{P}_{ci}$ (Lemma 10).
* `Papers.arxiv_2210_01516.klDiv_shrinkagePMF_ciProjection_le`,
  `Papers.arxiv_2210_01516.klDiv_shrinkagePMF_eq_iff`: unique KL-projection optimality of
  $p_{ci}$ for linear shrinkage mixtures $p_\lambda = \lambda p_{ci} + (1 - \lambda)p$ (Lemma 11).

## Source correspondence

In `Resampling_CMI_revised.tex` (`arXiv:2210.01516v2`):
* Section 2 `\label{prelims}` and Section 4 (lines 157–180, 370–375): `cmiFunctional`,
  `condMutualInfoRVReal_eq_cmiFunctional`, `condMutualInfoRVReal_eq_sum`,
  `condMutualInfoRVReal_eq_zero_iff_condIndepFun`,
  `condMutualInfoRVReal_eq_zero_iff_forall_cond_mutualInfoRV`.
* Appendix, Lemma 10 `\label{lemma:KL_p_ci}` (lines 932–948): `klDiv_eq_add_klDiv_ciProjection`,
  `klDiv_ciProjection_le`, `klDiv_eq_klDiv_ciProjection_iff`.
* Appendix, Lemma 11 `\label{lemma:KL_p_ci_lambda}` (lines 950–966):
  `klDiv_shrinkagePMF_ciProjection_le`, `klDiv_shrinkagePMF_eq_iff`.
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_01516

/-! ### 1. Conditional Mutual Information Functional and Conditional Independence -/

section CMIFunctionalAndCI

variable {Ω 𝒳 𝒴 𝒵 : Type*}

/-- Conditional mutual information functional on $\mathbb{R}^{\mathcal{X} \times \mathcal{Y} \times
\mathcal{Z}}$:
$\mathrm{CMI}(q) = \sum_{x,y,z} q(x,y,z)\log\frac{q(x,y,z)\,q(z)}{q(x,z)\,q(y,z)}$. -/
def cmiFunctional [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) : ℝ :=
  ∑ w : 𝒳 × 𝒴 × 𝒵,
    q w * Real.log (q w * (∑ u : 𝒳 × 𝒴, q (u.1, u.2, w.2.2)) /
      ((∑ y : 𝒴, q (w.1, y, w.2.2)) * (∑ x : 𝒳, q (x, w.2.1, w.2.2))))

/-- Definitional unfolding of `cmiFunctional`. -/
theorem cmiFunctional_def [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) :
    cmiFunctional q = ∑ w : 𝒳 × 𝒴 × 𝒵,
      q w * Real.log (q w * (∑ u : 𝒳 × 𝒴, q (u.1, u.2, w.2.2)) /
        ((∑ y : 𝒴, q (w.1, y, w.2.2)) * (∑ x : 𝒳, q (x, w.2.1, w.2.2)))) := by rfl

section MeasureBridges

variable [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒵]
  [MeasurableSingletonClass 𝒵]

private lemma map_pair_real_eq_inter {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V) (a : α) (b : β) :
    (P.map fun ω ↦ (U ω, V ω)).real {(a, b)} = P.real (U ⁻¹' {a} ∩ V ⁻¹' {b}) := by
  rw [Measure.real, Measure.map_apply (hU.prodMk hV) (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Set.mk_preimage_prod, Measure.real]

private lemma map_snd_real_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} {U : Ω → α} {V : Ω → β}
    (hU : Measurable U) (hV : Measurable V) (b : β) :
    (P.map fun ω ↦ (U ω, V ω)).snd.real {b} = P.real (V ⁻¹' {b}) := by
  rw [Measure.snd_map_prodMk hU hV, Measure.real, Measure.map_apply hV (measurableSet_singleton b),
    Measure.real]

private lemma sum_inter_triple_fst [Fintype 𝒳] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {Z : Ω → 𝒵}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (y : 𝒴) (z : 𝒵) :
    ∑ x : 𝒳, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := by
  have h1 : ∀ x : 𝒳, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) =
      (P.map fun ω ↦ (X ω, (Y ω, Z ω))).real {(x, (y, z))} := fun x ↦ by
    rw [map_pair_real_eq_inter hX (hY.prodMk hZ), ← Set.singleton_prod_singleton,
      Set.mk_preimage_prod, Set.inter_assoc]
  simp_rw [h1]
  have hsnd : (P.map fun ω ↦ (X ω, (Y ω, Z ω))).snd.real {(y, z)} =
      ∑ x : 𝒳, (P.map fun ω ↦ (X ω, (Y ω, Z ω))).real {(x, (y, z))} := by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton _),
      show Prod.snd ⁻¹' ({(y, z)} : Set (𝒴 × 𝒵)) =
        ((Finset.univ ×ˢ ({(y, z)} : Finset (𝒴 × 𝒵)) : Finset (𝒳 × (𝒴 × 𝒵))) : Set _) by
        ext ⟨x', yz'⟩; simp [eq_comm],
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
      Finset.sum_product_right, Finset.sum_singleton]
    rfl
  rw [← hsnd, Measure.snd_map_prodMk hX (hY.prodMk hZ), map_pair_real_eq_inter hY hZ]

private lemma sum_inter_triple_snd [Fintype 𝒴] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {Z : Ω → 𝒵}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (x : 𝒳) (z : 𝒵) :
    ∑ y : 𝒴, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) := by
  have hswap : ∀ y : 𝒴, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) =
      P.real (Y ⁻¹' {y} ∩ X ⁻¹' {x} ∩ Z ⁻¹' {z}) := fun y ↦ by rw [Set.inter_comm (X ⁻¹' {x})]
  simp_rw [hswap]
  exact sum_inter_triple_fst hY hX hZ x z

private lemma sum_inter_pair_fst [Fintype 𝒳] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} (hX : Measurable X) (hZ : Measurable Z) (z : 𝒵) :
    ∑ x : 𝒳, P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) = P.real (Z ⁻¹' {z}) := by
  simp_rw [← map_pair_real_eq_inter hX hZ]
  rw [← map_snd_real_eq hX hZ z, Measure.real, Measure.snd_apply (measurableSet_singleton z),
    show Prod.snd ⁻¹' ({z} : Set 𝒵) =
      ((Finset.univ ×ˢ ({z} : Finset 𝒵) : Finset (𝒳 × 𝒵)) : Set (𝒳 × 𝒵)) by
      ext ⟨x', z'⟩; simp [eq_comm],
    ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
    Finset.sum_product_right, Finset.sum_singleton]
  rfl

omit [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒵]
  [MeasurableSingletonClass 𝒵] in
private lemma sum_swap_zxy [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (f : 𝒳 → 𝒴 → 𝒵 → ℝ) :
    (∑ z : 𝒵, ∑ y : 𝒴, ∑ x : 𝒳, f x y z) = ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵, f x y z := by
  calc (∑ z : 𝒵, ∑ y : 𝒴, ∑ x : 𝒳, f x y z)
    _ = ∑ y : 𝒴, ∑ z : 𝒵, ∑ x : 𝒳, f x y z := Finset.sum_comm
    _ = ∑ y : 𝒴, ∑ x : 𝒳, ∑ z : 𝒵, f x y z := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵, f x y z := Finset.sum_comm

/-- Conditional mutual information $I(Y; X \mid Z)$ equals the triple sum
$\sum_{x, y, z} p(x, y, z)\log\frac{p(x, y, z)\,p(z)}{p(x, z)\,p(y, z)}$, i.e. `cmiFunctional`
applied to the joint probability vector, without requiring strictly positive cell probabilities. -/
theorem condMutualInfoRVReal_eq_cmiFunctional [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴} {Z : Ω → 𝒵}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfoRVReal Y X Z P =
      cmiFunctional (WithLp.toLp 2 fun w : 𝒳 × 𝒴 × 𝒵 ↦
        P.real (X ⁻¹' {w.1} ∩ Y ⁻¹' {w.2.1} ∩ Z ⁻¹' {w.2.2})) := by
  rw [condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, condEntropyReal_def, condEntropyReal_def, condEntropyReal_def]
  simp_rw [map_snd_real_eq hY hZ, map_snd_real_eq hX hZ, map_snd_real_eq (hY.prodMk hX) hZ,
    map_pair_real_eq_inter hY hZ, map_pair_real_eq_inter hX hZ,
    map_pair_real_eq_inter (hY.prodMk hX) hZ]
  have hYX : ∀ (yx : 𝒴 × 𝒳) (z : 𝒵),
      P.real ((fun ω ↦ (Y ω, X ω)) ⁻¹' {yx} ∩ Z ⁻¹' {z}) =
        P.real (X ⁻¹' {yx.2} ∩ Y ⁻¹' {yx.1} ∩ Z ⁻¹' {z}) := fun ⟨y, x⟩ z ↦ by
    congr 1; ext ω; simp [and_assoc, and_left_comm]
  have hY_sum : (∑ z : 𝒵, ∑ y : 𝒴, P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
        Real.log (P.real (Z ⁻¹' {z}) / P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}))) =
      ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
        Real.log (P.real (Z ⁻¹' {z}) / P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) := by
    have h1 : (∑ z : 𝒵, ∑ y : 𝒴, P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
          Real.log (P.real (Z ⁻¹' {z}) / P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}))) =
        ∑ z : 𝒵, ∑ y : 𝒴, ∑ x : 𝒳, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
          Real.log (P.real (Z ⁻¹' {z}) / P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) :=
      Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [← sum_inter_triple_fst hX hY hZ y z, Finset.sum_mul]
    rw [h1, sum_swap_zxy]
  have hX_sum : (∑ z : 𝒵, ∑ x : 𝒳, P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) *
        Real.log (P.real (Z ⁻¹' {z}) / P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}))) =
      ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
        Real.log (P.real (Z ⁻¹' {z}) / P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z})) := by
    calc (∑ z : 𝒵, ∑ x : 𝒳, P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) *
            Real.log (P.real (Z ⁻¹' {z}) / P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z})))
      _ = ∑ z : 𝒵, ∑ x : 𝒳, ∑ y : 𝒴, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
            Real.log (P.real (Z ⁻¹' {z}) / P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z})) :=
          Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ by
            rw [← sum_inter_triple_snd hX hY hZ x z, Finset.sum_mul]
      _ = ∑ x : 𝒳, ∑ z : 𝒵, ∑ y : 𝒴, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
            Real.log (P.real (Z ⁻¹' {z}) / P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z})) := Finset.sum_comm
      _ = ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
            Real.log (P.real (Z ⁻¹' {z}) / P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z})) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hJoint_sum : (∑ z : 𝒵, ∑ yx : 𝒴 × 𝒳,
        P.real ((fun ω ↦ (Y ω, X ω)) ⁻¹' {yx} ∩ Z ⁻¹' {z}) *
          Real.log (P.real (Z ⁻¹' {z}) / P.real ((fun ω ↦ (Y ω, X ω)) ⁻¹' {yx} ∩ Z ⁻¹' {z}))) =
      ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
        Real.log (P.real (Z ⁻¹' {z}) / P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z})) := by
    simp_rw [hYX, Fintype.sum_prod_type]
    exact sum_swap_zxy _
  rw [hY_sum, hX_sum, hJoint_sum, cmiFunctional_def]
  simp_rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  have hsum_z : (∑ x' : 𝒳, ∑ y' : 𝒴, P.real (X ⁻¹' {x'} ∩ Y ⁻¹' {y'} ∩ Z ⁻¹' {z})) =
      P.real (Z ⁻¹' {z}) := by
    simp_rw [sum_inter_triple_snd hX hY hZ, sum_inter_pair_fst hX hZ]
  change P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
      Real.log (P.real (Z ⁻¹' {z}) / P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) +
    P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
      Real.log (P.real (Z ⁻¹' {z}) / P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z})) -
    P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
      Real.log (P.real (Z ⁻¹' {z}) / P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z})) =
    P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
      Real.log ((P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
        ∑ x' : 𝒳, ∑ y' : 𝒴, P.real (X ⁻¹' {x'} ∩ Y ⁻¹' {y'} ∩ Z ⁻¹' {z})) /
        ((∑ y' : 𝒴, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y'} ∩ Z ⁻¹' {z})) *
          (∑ x' : 𝒳, P.real (X ⁻¹' {x'} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}))))
  rw [hsum_z, sum_inter_triple_snd hX hY hZ x z, sum_inter_triple_fst hX hY hZ y z]
  by_cases hxyz : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = 0
  · simp [hxyz]
  · have hxyz_pos : 0 < P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hxyz)
    have hxz_pos : 0 < P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) :=
      hxyz_pos.trans_le (measureReal_mono (fun ω hω ↦ ⟨hω.1.1, hω.2⟩))
    have hyz_pos : 0 < P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) :=
      hxyz_pos.trans_le (measureReal_mono (fun ω hω ↦ ⟨hω.1.2, hω.2⟩))
    have hz_pos : 0 < P.real (Z ⁻¹' {z}) :=
      hxz_pos.trans_le (measureReal_mono Set.inter_subset_right)
    rw [Real.log_div hz_pos.ne' hyz_pos.ne', Real.log_div hz_pos.ne' hxz_pos.ne',
      Real.log_div hz_pos.ne' hxyz_pos.ne',
      Real.log_div (mul_pos hxyz_pos hz_pos).ne' (mul_pos hxz_pos hyz_pos).ne',
      Real.log_mul hxyz_pos.ne' hz_pos.ne', Real.log_mul hxz_pos.ne' hyz_pos.ne']
    ring

/-- Conditional mutual information $I(Y; X \mid Z)$ written in conditional-probability ratio form
$\sum_{x, y, z} p(x, y, z)\log\frac{p(x, y \mid z)}{p(x \mid z)\,p(y \mid z)}$, valid even when
cells or strata have zero probability. -/
theorem condMutualInfoRVReal_eq_sum [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴} {Z : Ω → 𝒵}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfoRVReal Y X Z P =
      ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
          Real.log ((P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) / P.real (Z ⁻¹' {z})) /
            ((P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) / P.real (Z ⁻¹' {z})) *
              (P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) / P.real (Z ⁻¹' {z})))) := by
  rw [condMutualInfoRVReal_eq_cmiFunctional P hX hY hZ, cmiFunctional_def]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  have hsum_z : (∑ x' : 𝒳, ∑ y' : 𝒴, P.real (X ⁻¹' {x'} ∩ Y ⁻¹' {y'} ∩ Z ⁻¹' {z})) =
      P.real (Z ⁻¹' {z}) := by
    simp_rw [sum_inter_triple_snd hX hY hZ, sum_inter_pair_fst hX hZ]
  change P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
      Real.log ((P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) *
        ∑ x' : 𝒳, ∑ y' : 𝒴, P.real (X ⁻¹' {x'} ∩ Y ⁻¹' {y'} ∩ Z ⁻¹' {z})) /
        ((∑ y' : 𝒴, P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y'} ∩ Z ⁻¹' {z})) *
          (∑ x' : 𝒳, P.real (X ⁻¹' {x'} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z})))) = _
  rw [hsum_z, sum_inter_triple_snd hX hY hZ x z, sum_inter_triple_fst hX hY hZ y z]
  by_cases hxyz : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = 0
  · simp [hxyz]
  · have hz_ne : P.real (Z ⁻¹' {z}) ≠ 0 := fun hz0 ↦ hxyz <|
      le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hz0) measureReal_nonneg
    congr 2
    field_simp [hz_ne]

/-- PMF specialization of `condMutualInfoRVReal_eq_cmiFunctional` on
$\Omega = \mathcal{X} \times \mathcal{Y} \times \mathcal{Z}$ under `p.toMeasure`. -/
theorem cmiFunctional_jointProbVec_eq_condMutualInfoRVReal [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    cmiFunctional (jointProbVec p) =
      condMutualInfoRVReal (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.1) (fun w ↦ w.1) (fun w ↦ w.2.2)
        p.toMeasure := by
  have hcm := condMutualInfoRVReal_eq_cmiFunctional p.toMeasure (X := fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.1)
    (Y := fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.1) (Z := fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2)
    measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  rw [hcm]
  congr 1
  ext ⟨x, y, z⟩
  have hset : ((fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.1) ⁻¹' {x} ∩
      (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.1) ⁻¹' {y} ∩ (fun w : 𝒳 × 𝒴 × 𝒵 ↦ w.2.2) ⁻¹' {z}) =
      {(x, y, z)} := by ext ⟨x', y', z'⟩; simp [and_assoc]
  rw [jointProbVec_apply, jointProb_def, PiLp.toLp_apply, Measure.real, hset,
    p.toMeasure_apply_singleton _ (measurableSet_singleton _)]

/-- For any discrete triple PMF `p`, `0 ≤ cmiFunctional (jointProbVec p)`. -/
theorem cmiFunctional_jointProbVec_nonneg [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    0 ≤ cmiFunctional (jointProbVec p) := by
  rw [cmiFunctional_jointProbVec_eq_condMutualInfoRVReal]
  exact condMutualInfoRVReal_nonneg (measurable_fst.comp measurable_snd).aemeasurable
    measurable_fst.aemeasurable (measurable_snd.comp measurable_snd).aemeasurable

omit [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒵]
  [MeasurableSingletonClass 𝒵] in
/-- At any conditional-independence projection vector `ciProjectionVec p`, `cmiFunctional` vanishes.
-/
@[simp]
theorem cmiFunctional_ciProjectionVec [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    cmiFunctional (ciProjectionVec p) = 0 := by
  rw [cmiFunctional_def]
  refine Finset.sum_eq_zero fun ⟨x, y, z⟩ _ ↦ ?_
  by_cases hxyz : ciProjectionVec p (x, y, z) = 0
  · rw [hxyz, zero_mul]
  · have h1 : (∑ u : 𝒳 × 𝒴, ciProjectionVec p (u.1, u.2, z)) = marginalZ p z := by
      rw [← jointProbVec_ciProjection]
      simp_rw [Fintype.sum_prod_type, jointProbVec_apply, ← marginalXZ_def,
        sum_marginalXZ_eq_marginalZ, marginalZ_ciProjection]
    have h2 : (∑ y' : 𝒴, ciProjectionVec p (x, y', z)) = marginalXZ p x z := by
      rw [← jointProbVec_ciProjection]
      simp_rw [jointProbVec_apply, ← marginalXZ_def, marginalXZ_ciProjection]
    have h3 : (∑ x' : 𝒳, ciProjectionVec p (x', y, z)) = marginalYZ p y z := by
      rw [← jointProbVec_ciProjection]
      simp_rw [jointProbVec_apply, ← marginalYZ_def, marginalYZ_ciProjection]
    rw [h1, h2, h3]
    have hz : marginalZ p z ≠ 0 := fun hz0 ↦ hxyz (by simp [ciProjectionVec_apply, hz0])
    have heq : ciProjectionVec p (x, y, z) * marginalZ p z =
        marginalXZ p x z * marginalYZ p y z := by
      rw [ciProjectionVec_apply, condProbXGivenZ_def, condProbYGivenZ_def]
      field_simp [hz]
    have hden : marginalXZ p x z * marginalYZ p y z ≠ 0 := by
      rw [← heq]; exact mul_ne_zero hxyz hz
    rw [heq, div_self hden, Real.log_one, mul_zero]

/-- Measure-space-free factorization characterization of vanishing conditional mutual information
$I(Y; X \mid Z) = 0$. -/
theorem condMutualInfoRVReal_eq_zero_iff_factorization [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴} {Z : Ω → 𝒵}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfoRVReal Y X Z P = 0 ↔
      ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
        P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) * P.real (Z ⁻¹' {z}) =
          P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) * P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := by
  rw [condMutualInfoRVReal_eq_zero_iff hY.aemeasurable hX.aemeasurable hZ.aemeasurable]
  refine ⟨fun h x y z ↦ ?_, fun h y x z ↦ ?_⟩
  · have h' := h y x z
    rwa [show Y ⁻¹' {y} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z}) = X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z} by
      ext ω; simp [and_assoc, and_left_comm], mul_comm (P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}))] at h'
  · have h' := h x y z
    rwa [show X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z} = Y ⁻¹' {y} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z}) by
      ext ω; simp [and_assoc, and_left_comm], mul_comm (P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}))] at h'

private lemma condExp_indicator_comap_discrete [Finite 𝒵] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → 𝒵} (hZ : Measurable Z) {A : Set Ω} (hA : MeasurableSet A) :
    (fun ω ↦ P.real (A ∩ Z ⁻¹' {Z ω}) / P.real (Z ⁻¹' {Z ω})) =ᵐ[P]
      P⟦A | MeasurableSpace.comap Z inferInstance⟧ := by
  classical
  have hm' : MeasurableSpace.comap Z inferInstance ≤ ‹MeasurableSpace Ω› := hZ.comap_le
  let φ : 𝒵 → ℝ := fun z ↦ P.real (A ∩ Z ⁻¹' {z}) / P.real (Z ⁻¹' {z})
  have hφ_sm : StronglyMeasurable φ := stronglyMeasurable_iff_measurable.mpr <| by
    intro s _
    let fs : Finset 𝒵 := (φ ⁻¹' s).toFinite.toFinset
    have hcoe : (fs : Set 𝒵) = φ ⁻¹' s := Set.Finite.coe_toFinset _
    rw [← hcoe]
    exact fs.measurableSet
  have hgm : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] (φ ∘ Z) :=
    hφ_sm.comp_measurable (Measurable.of_comap_le le_rfl)
  let _ : Fintype 𝒵 := Fintype.ofFinite 𝒵
  have hint : Integrable (φ ∘ Z) P :=
    Integrable.of_bound (hgm.mono hm').aestronglyMeasurable (∑ z : 𝒵, |φ z|)
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Function.comp_apply, Real.norm_eq_abs]
        exact Finset.single_le_sum (fun z _ ↦ abs_nonneg (φ z)) (Finset.mem_univ (Z ω)))
  refine ae_eq_condExp_of_forall_setIntegral_eq hm'
    ((integrable_indicator_iff hA).mpr integrableOn_const)
    (fun s _ _ ↦ hint.integrableOn) (fun s hs _ ↦ ?_) hgm.aestronglyMeasurable
  rcases hs with ⟨B, _, rfl⟩
  let fB : Finset 𝒵 := B.toFinite.toFinset
  have hB : Z ⁻¹' B = ⋃ z ∈ fB, Z ⁻¹' {z} := by ext ω; simp [fB]
  have hdisj : Set.PairwiseDisjoint (fB : Set 𝒵) (fun z ↦ Z ⁻¹' {z}) :=
    fun z₁ _ z₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas_z : ∀ z : 𝒵, MeasurableSet (Z ⁻¹' {z}) :=
    fun z ↦ hZ (measurableSet_singleton z)
  have hconst_i : ∀ z ∈ fB, ∫ x in Z ⁻¹' {z}, (φ ∘ Z) x ∂P = ∫ x in Z ⁻¹' {z}, φ z ∂P :=
    fun z _ ↦ setIntegral_congr_fun (hmeas_z z) fun ω hω ↦ by
      simp [Function.comp_apply, show Z ω = z from hω]
  change ∫ ω in Z ⁻¹' B, (φ ∘ Z) ω ∂P = ∫ ω in Z ⁻¹' B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P
  rw [hB, integral_biUnion_finset fB (fun z _ ↦ hmeas_z z) hdisj (fun z _ ↦ hint.integrableOn),
    integral_biUnion_finset fB (fun z _ ↦ hmeas_z z) hdisj
      (fun z _ ↦ ((integrable_indicator_iff hA).mpr integrableOn_const).integrableOn)]
  refine Finset.sum_congr rfl fun z hzB ↦ ?_
  rw [hconst_i z hzB, setIntegral_const, smul_eq_mul,
    setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm (Z ⁻¹' {z})]
  dsimp only [φ]
  by_cases hz : P.real (Z ⁻¹' {z}) = 0
  · have hAz : P.real (A ∩ Z ⁻¹' {z}) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hz) measureReal_nonneg
    simp [hz, hAz]
  · exact mul_div_cancel₀ _ hz

private lemma measureReal_preimage_eq_sum_singletons {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → α}
    (hU : Measurable U) (s : Set α) {C : Set Ω} (hC : MeasurableSet C) :
    P.real (U ⁻¹' s ∩ C) = ∑ a ∈ s.toFinite.toFinset, P.real (U ⁻¹' {a} ∩ C) := by
  have hU' : U ⁻¹' s ∩ C = ⋃ a ∈ s.toFinite.toFinset, U ⁻¹' {a} ∩ C := by ext ω; simp
  have hdisj : Set.PairwiseDisjoint (s.toFinite.toFinset : Set α) (fun a ↦ U ⁻¹' {a} ∩ C) :=
    fun a₁ _ a₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [hU', Measure.real, measure_biUnion_finset hdisj
      (fun a _ ↦ (hU (measurableSet_singleton a)).inter hC),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
  rfl

/-- Conditional mutual information $I(Y; X \mid Z)$ vanishes if and only if $X$ and $Y$ are
conditionally independent given $Z$ (`ProbabilityTheory.CondIndepFun`). -/
theorem condMutualInfoRVReal_eq_zero_iff_condIndepFun [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {Z : Ω → 𝒵}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfoRVReal Y X Z P = 0 ↔
      CondIndepFun (MeasurableSpace.comap Z inferInstance) hZ.comap_le X Y P := by
  classical
  rw [condMutualInfoRVReal_eq_zero_iff_factorization hX hY hZ,
    condIndepFun_iff_condExp_inter_preimage_eq_mul (μ := P) hX hY]
  refine ⟨fun hfac s t hs ht ↦ ?_, fun hci x y z ↦ ?_⟩
  · have hXY := condExp_indicator_comap_discrete (P := P) hZ
      (hs.preimage hX |>.inter (ht.preimage hY))
    have hXs := condExp_indicator_comap_discrete (P := P) hZ (hs.preimage hX)
    have hYt := condExp_indicator_comap_discrete (P := P) hZ (ht.preimage hY)
    filter_upwards [hXY.symm, hXs.symm, hYt.symm] with ω h1 h2 h3
    rw [h1, h2, h3]
    set z := Z ω
    have hz_meas : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
    rw [Set.inter_assoc,
      measureReal_preimage_eq_sum_singletons hX s ((ht.preimage hY).inter hz_meas)]
    have hlhs : (∑ x ∈ s.toFinite.toFinset, P.real (X ⁻¹' {x} ∩ (Y ⁻¹' t ∩ Z ⁻¹' {z}))) =
        ∑ x ∈ s.toFinite.toFinset, ∑ y ∈ t.toFinite.toFinset,
          P.real (Y ⁻¹' {y} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z})) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Set.inter_left_comm, measureReal_preimage_eq_sum_singletons hY t
          ((hX (measurableSet_singleton x)).inter hz_meas)]
    rw [hlhs, measureReal_preimage_eq_sum_singletons hX s hz_meas,
      measureReal_preimage_eq_sum_singletons hY t hz_meas]
    by_cases hz : P.real (Z ⁻¹' {z}) = 0
    · simp [hz]
    · have hsum : (∑ x ∈ s.toFinite.toFinset, ∑ y ∈ t.toFinite.toFinset,
          P.real (Y ⁻¹' {y} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z}))) * P.real (Z ⁻¹' {z}) =
          (∑ x ∈ s.toFinite.toFinset, P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z})) *
            (∑ y ∈ t.toFinite.toFinset, P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [show Y ⁻¹' {y} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z}) = X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z} by
          ext ω'; simp [and_assoc, and_left_comm]]
        exact hfac x y z
      field_simp [hz]
      linarith
  · by_cases hz : P.real (Z ⁻¹' {z}) = 0
    · have h1 : P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hz) measureReal_nonneg
      simp [hz, h1]
    · have hae : ∀ᵐ ω ∂P,
          P.real ((X ⁻¹' {x} ∩ Y ⁻¹' {y}) ∩ Z ⁻¹' {Z ω}) / P.real (Z ⁻¹' {Z ω}) =
            (P.real (X ⁻¹' {x} ∩ Z ⁻¹' {Z ω}) / P.real (Z ⁻¹' {Z ω})) *
              (P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {Z ω}) / P.real (Z ⁻¹' {Z ω})) := by
        have hXY := condExp_indicator_comap_discrete (P := P) hZ
          ((hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton y)))
        have hXx := condExp_indicator_comap_discrete (P := P) hZ (hX (measurableSet_singleton x))
        have hYy := condExp_indicator_comap_discrete (P := P) hZ (hY (measurableSet_singleton y))
        filter_upwards [hXY, hXx, hYy,
          hci {x} {y} (measurableSet_singleton x) (measurableSet_singleton y)]
          with ω e1 e2 e3 e4
        rw [e1, e2, e3, e4]
      have hpos : P (Z ⁻¹' {z}) ≠ 0 := fun h0 ↦ hz (by simp [Measure.real, h0])
      have hne : ((Z ⁻¹' {z}) ∩ {ω |
          P.real ((X ⁻¹' {x} ∩ Y ⁻¹' {y}) ∩ Z ⁻¹' {Z ω}) / P.real (Z ⁻¹' {Z ω}) =
            (P.real (X ⁻¹' {x} ∩ Z ⁻¹' {Z ω}) / P.real (Z ⁻¹' {Z ω})) *
              (P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {Z ω}) / P.real (Z ⁻¹' {Z ω}))}).Nonempty := by
        refine nonempty_of_measure_ne_zero (μ := P) ?_
        have hset_ae : ((Z ⁻¹' {z}) ∩ {ω |
            P.real ((X ⁻¹' {x} ∩ Y ⁻¹' {y}) ∩ Z ⁻¹' {Z ω}) / P.real (Z ⁻¹' {Z ω}) =
              (P.real (X ⁻¹' {x} ∩ Z ⁻¹' {Z ω}) / P.real (Z ⁻¹' {Z ω})) *
                (P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {Z ω}) / P.real (Z ⁻¹' {Z ω}))}) =ᵐ[P]
            Z ⁻¹' {z} := by
          filter_upwards [hae] with ω hω
          simp [hω]
        rwa [measure_congr hset_ae]
      rcases hne with ⟨ω₀, hω₀z, hω₀eq⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω₀z
      simp only [Set.mem_ofPred_eq, hω₀z] at hω₀eq
      field_simp [hz] at hω₀eq
      linarith

/-- Conditional mutual information $I(Y; X \mid Z)$ vanishes if and only if for every $z$ in the
support of $Z$ ($P(Z = z) > 0$), the conditional mutual information $I(Y; X \mid Z = z)$ under
the elementary conditional probability measure `P[|Z ⁻¹' {z}]` vanishes. -/
theorem condMutualInfoRVReal_eq_zero_iff_forall_cond_mutualInfoRV [Fintype 𝒳] [Fintype 𝒴]
    [Fintype 𝒵] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴} {Z : Ω → 𝒵}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfoRVReal Y X Z P = 0 ↔
      ∀ z : 𝒵, 0 < P.real (Z ⁻¹' {z}) → mutualInfoRV Y X (P[|Z ⁻¹' {z}]) = 0 := by
  rw [condMutualInfoRVReal_eq_zero_iff_factorization hX hY hZ]
  have hcond_real : ∀ (z : 𝒵) {A : Set Ω}, MeasurableSet A →
      (P[|Z ⁻¹' {z}]).real A = P.real (A ∩ Z ⁻¹' {z}) / P.real (Z ⁻¹' {z}) := fun z {A} _ ↦ by
    rw [Measure.real, cond_apply (hZ (measurableSet_singleton z)), ENNReal.toReal_mul,
      ENNReal.toReal_inv, Set.inter_comm, mul_comm, Measure.real, Measure.real, div_eq_mul_inv]
  have hsing : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (y : 𝒴) (x : 𝒳),
      ((μ.map fun ω ↦ (Y ω, X ω)).fst.prod (μ.map fun ω ↦ (Y ω, X ω)).snd).real {(y, x)} =
        μ.real (Y ⁻¹' {y}) * μ.real (X ⁻¹' {x}) := fun μ _ y x ↦ by
    rw [← Set.singleton_prod_singleton, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
      Measure.fst_map_prodMk hY hX, Measure.snd_map_prodMk hY hX,
      Measure.map_apply hY (measurableSet_singleton y),
      Measure.map_apply hX (measurableSet_singleton x), Measure.real, Measure.real]
  refine ⟨fun hfac z hz ↦ ?_, fun hmi x y z ↦ ?_⟩
  · have hz_ne : P (Z ⁻¹' {z}) ≠ 0 := fun h0 ↦ hz.ne' (by simp [Measure.real, h0])
    have _ : IsProbabilityMeasure (P[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure hz_ne
    rw [mutualInfoRV_def, mutualInfo_eq_zero_iff]
    set Q := (P[|Z ⁻¹' {z}]).map fun ω ↦ (Y ω, X ω)
    have hsing_eq : ∀ y x, Q.real {(y, x)} = (Q.fst.prod Q.snd).real {(y, x)} := fun y x ↦ by
      rw [hsing (P[|Z ⁻¹' {z}]) y x, map_pair_real_eq_inter hY hX,
        hcond_real z ((hY (measurableSet_singleton y)).inter (hX (measurableSet_singleton x))),
        hcond_real z (hY (measurableSet_singleton y)),
        hcond_real z (hX (measurableSet_singleton x)), Set.inter_comm (Y ⁻¹' {y})]
      have h' := hfac x y z
      field_simp [hz.ne']
      linarith
    refine Measure.ext_of_singleton fun ⟨y, x⟩ ↦ ?_
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q _)
      (measure_ne_top (Q.fst.prod Q.snd) _)).1 (hsing_eq y x)
  · rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ P.real (Z ⁻¹' {z})) with hz0 | hz
    · have h1 : P.real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hz0.symm)
          measureReal_nonneg
      simp [← hz0, h1]
    · have hz_ne : P (Z ⁻¹' {z}) ≠ 0 := fun h0 ↦ hz.ne' (by simp [Measure.real, h0])
      have _ : IsProbabilityMeasure (P[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure hz_ne
      have hmi_z := hmi z hz
      rw [mutualInfoRV_def, mutualInfo_eq_zero_iff] at hmi_z
      have heval := congrArg (fun μ : Measure (𝒴 × 𝒳) ↦ μ.real {(y, x)}) hmi_z
      rw [hsing (P[|Z ⁻¹' {z}]) y x, map_pair_real_eq_inter hY hX,
        hcond_real z ((hY (measurableSet_singleton y)).inter (hX (measurableSet_singleton x))),
        hcond_real z (hY (measurableSet_singleton y)),
        hcond_real z (hX (measurableSet_singleton x)), Set.inter_comm (Y ⁻¹' {y})] at heval
      field_simp [hz.ne'] at heval
      linarith

end MeasureBridges

end CMIFunctionalAndCI

/-! ### 2. Kullback–Leibler Projections onto the Conditional-Independence Family -/

section KLDivergenceLemmas

variable {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
  [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒴]
  [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]

private lemma pmf_toMeasure_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (r : PMF α) (a : α) :
    r.toMeasure.real {a} = (r a).toReal := by
  rw [Measure.real, r.toMeasure_apply_singleton a (measurableSet_singleton a)]

private lemma klDiv_pmf_eq_ofReal_sum {p q : PMF (𝒳 × 𝒴 × 𝒵)} (hq : ∀ w, q w ≠ 0) :
    klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb p w.1 w.2.1 w.2.2 *
          Real.log (jointProb p w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2)) := by
  have hq' : ∀ w : 𝒳 × 𝒴 × 𝒵, q.toMeasure {w} ≠ 0 := fun w ↦ by
    rw [q.toMeasure_apply_singleton w (measurableSet_singleton w)]
    exact hq w
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq', probReal_univ, probReal_univ,
    add_sub_cancel_right]
  simp_rw [pmf_toMeasure_real_singleton, jointProb_def]

/-- Under `∀ w, 0 < p w`, the Kullback–Leibler divergence $D_{\mathrm{KL}}(p \Vert p_{ci})$ equals
`ENNReal.ofReal (cmiFunctional (jointProbVec p))`. -/
theorem klDiv_ciProjection_eq_ofReal_cmiFunctional {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) :
    klDiv p.toMeasure (ciProjection p).toMeasure =
      ENNReal.ofReal (cmiFunctional (jointProbVec p)) := by
  rw [klDiv_pmf_eq_ofReal_sum (fun w ↦ (ciProjection_pos hp w).ne')]
  congr 1
  rw [cmiFunctional_def]
  refine Finset.sum_congr rfl fun ⟨x, y, z⟩ _ ↦ ?_
  have hsum_z : (∑ u : 𝒳 × 𝒴, jointProbVec p (u.1, u.2, z)) = marginalZ p z := by
    simp_rw [Fintype.sum_prod_type, jointProbVec_apply, ← marginalXZ_def,
      sum_marginalXZ_eq_marginalZ]
  have hsum_xz : (∑ y' : 𝒴, jointProbVec p (x, y', z)) = marginalXZ p x z := by
    simp_rw [jointProbVec_apply, ← marginalXZ_def]
  have hsum_yz : (∑ x' : 𝒳, jointProbVec p (x', y, z)) = marginalYZ p y z := by
    simp_rw [jointProbVec_apply, ← marginalYZ_def]
  rw [jointProbVec_apply, hsum_z, hsum_xz, hsum_yz, jointProb_ciProjection, condProbXGivenZ_def,
    condProbYGivenZ_def]
  have hz : marginalZ p z ≠ 0 := (marginalZ_pos hp z).ne'
  congr 2
  field_simp [hz]

theorem klDiv_ciProjection_ne_top {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) :
    klDiv p.toMeasure (ciProjection p).toMeasure ≠ ∞ := by
  rw [klDiv_ciProjection_eq_ofReal_cmiFunctional hp]
  exact ENNReal.ofReal_ne_top

/-- Under `∀ w, 0 < p w`, `(klDiv p.toMeasure (ciProjection p).toMeasure).toReal` equals
`cmiFunctional (jointProbVec p)`. -/
theorem toReal_klDiv_ciProjection {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) :
    (klDiv p.toMeasure (ciProjection p).toMeasure).toReal = cmiFunctional (jointProbVec p) := by
  rw [klDiv_ciProjection_eq_ofReal_cmiFunctional hp,
    ENNReal.toReal_ofReal (cmiFunctional_jointProbVec_nonneg p)]

/-- **Lemma 10 (Pythagorean decomposition of Kullback–Leibler projection onto `ciFamily`)**: under
`∀ w, 0 < p w`, for every $q \in \mathcal{P}_{ci}$,
$D_{\mathrm{KL}}(p \Vert q) = D_{\mathrm{KL}}(p \Vert p_{ci}) + D_{\mathrm{KL}}(p_{ci} \Vert q)$. -/
theorem klDiv_eq_add_klDiv_ciProjection {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    {q : PMF (𝒳 × 𝒴 × 𝒵)} (hq : q ∈ ciFamily) :
    klDiv p.toMeasure q.toMeasure =
      klDiv p.toMeasure (ciProjection p).toMeasure +
        klDiv (ciProjection p).toMeasure q.toMeasure := by
  rw [mem_ciFamily_iff] at hq
  by_cases hq_pos : ∀ w, q w ≠ 0
  · have hq_gt : ∀ w, 0 < q w := fun w ↦ pos_iff_ne_zero.mpr (hq_pos w)
    have hp_ci : ∀ w, ciProjection p w ≠ 0 := fun w ↦ (ciProjection_pos hp w).ne'
    have hsum1 := klDiv_pmf_eq_ofReal_sum (p := p) hq_pos
    have hsum2 := klDiv_pmf_eq_ofReal_sum (p := p) hp_ci
    have hsum3 := klDiv_pmf_eq_ofReal_sum (p := ciProjection p) hq_pos
    have hnn2 : 0 ≤ ∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb p w.1 w.2.1 w.2.2 *
          Real.log (jointProb p w.1 w.2.1 w.2.2 / jointProb (ciProjection p) w.1 w.2.1 w.2.2) := by
      by_contra hlt
      push Not at hlt
      have h0 : klDiv p.toMeasure (ciProjection p).toMeasure = 0 := by
        rw [hsum2, ENNReal.ofReal_eq_zero]; exact hlt.le
      have heq : p = ciProjection p := PMF.toMeasure_inj.mp (klDiv_eq_zero_iff.mp h0)
      rw [← heq] at hlt
      have hself : (∑ w : 𝒳 × 𝒴 × 𝒵, jointProb p w.1 w.2.1 w.2.2 *
          Real.log (jointProb p w.1 w.2.1 w.2.2 / jointProb p w.1 w.2.1 w.2.2)) = 0 :=
        Finset.sum_eq_zero fun ⟨x, y, z⟩ _ ↦ by simp [div_self (jointProb_pos hp x y z).ne']
      linarith
    have hnn3 : 0 ≤ ∑ w : 𝒳 × 𝒴 × 𝒵,
        jointProb (ciProjection p) w.1 w.2.1 w.2.2 *
          Real.log (jointProb (ciProjection p) w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) := by
      by_contra hlt
      push Not at hlt
      have h0 : klDiv (ciProjection p).toMeasure q.toMeasure = 0 := by
        rw [hsum3, ENNReal.ofReal_eq_zero]; exact hlt.le
      have heq : ciProjection p = q := PMF.toMeasure_inj.mp (klDiv_eq_zero_iff.mp h0)
      rw [heq] at hlt
      have hself : (∑ w : 𝒳 × 𝒴 × 𝒵, jointProb q w.1 w.2.1 w.2.2 *
          Real.log (jointProb q w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2)) = 0 :=
        Finset.sum_eq_zero fun ⟨x, y, z⟩ _ ↦ by simp [div_self (jointProb_pos hq_gt x y z).ne']
      linarith
    rw [hsum1, hsum2, hsum3, ← ENNReal.ofReal_add hnn2 hnn3]
    congr 1
    have hlog_split : ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
        jointProb p x y z * Real.log (jointProb p x y z / jointProb q x y z) -
          jointProb p x y z *
            Real.log (jointProb p x y z / jointProb (ciProjection p) x y z) =
        jointProb p x y z *
          (Real.log (marginalXZ p x z / marginalXZ q x z) +
            Real.log (marginalYZ p y z / marginalYZ q y z) -
            Real.log (marginalZ p z / marginalZ q z)) := fun x y z ↦ by
      have hp_xyz := (jointProb_pos hp x y z).ne'
      have hq_xyz := (jointProb_pos hq_gt x y z).ne'
      have hpci_xyz : jointProb (ciProjection p) x y z ≠ 0 := by
        rw [jointProb_ciProjection]
        exact (mul_pos (mul_pos (condProbXGivenZ_pos hp x z) (condProbYGivenZ_pos hp y z))
          (marginalZ_pos hp z)).ne'
      have hp_xz := (marginalXZ_pos hp x z).ne'
      have hq_xz := (marginalXZ_pos hq_gt x z).ne'
      have hp_yz := (marginalYZ_pos hp y z).ne'
      have hq_yz := (marginalYZ_pos hq_gt y z).ne'
      have hp_z := (marginalZ_pos hp z).ne'
      have hq_z := (marginalZ_pos hq_gt z).ne'
      have hpci_eq : jointProb (ciProjection p) x y z =
          marginalXZ p x z * marginalYZ p y z / marginalZ p z := by
        rw [jointProb_ciProjection, condProbXGivenZ_def, condProbYGivenZ_def]
        field_simp [hp_z]
      have hq_eq : jointProb q x y z =
          marginalXZ q x z * marginalYZ q y z / marginalZ q z := by
        rw [hq x y z, condProbXGivenZ_def, condProbYGivenZ_def]
        field_simp [hq_z]
      rw [Real.log_div hp_xyz hq_xyz, Real.log_div hp_xyz hpci_xyz, hpci_eq, hq_eq,
        Real.log_div (mul_ne_zero hp_xz hp_yz) hp_z, Real.log_mul hp_xz hp_yz,
        Real.log_div (mul_ne_zero hq_xz hq_yz) hq_z, Real.log_mul hq_xz hq_yz,
        Real.log_div hp_xz hq_xz, Real.log_div hp_yz hq_yz, Real.log_div hp_z hq_z]
      ring
    have hlog_pci : ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
        jointProb (ciProjection p) x y z *
          Real.log (jointProb (ciProjection p) x y z / jointProb q x y z) =
        jointProb (ciProjection p) x y z *
          (Real.log (marginalXZ p x z / marginalXZ q x z) +
            Real.log (marginalYZ p y z / marginalYZ q y z) -
            Real.log (marginalZ p z / marginalZ q z)) := fun x y z ↦ by
      have hp_xz := (marginalXZ_pos hp x z).ne'
      have hq_xz := (marginalXZ_pos hq_gt x z).ne'
      have hp_yz := (marginalYZ_pos hp y z).ne'
      have hq_yz := (marginalYZ_pos hq_gt y z).ne'
      have hp_z := (marginalZ_pos hp z).ne'
      have hq_z := (marginalZ_pos hq_gt z).ne'
      have hpci_eq : jointProb (ciProjection p) x y z =
          marginalXZ p x z * marginalYZ p y z / marginalZ p z := by
        rw [jointProb_ciProjection, condProbXGivenZ_def, condProbYGivenZ_def]
        field_simp [hp_z]
      have hq_eq : jointProb q x y z =
          marginalXZ q x z * marginalYZ q y z / marginalZ q z := by
        rw [hq x y z, condProbXGivenZ_def, condProbYGivenZ_def]
        field_simp [hq_z]
      congr 1
      rw [hpci_eq, hq_eq,
        Real.log_div (div_ne_zero (mul_ne_zero hp_xz hp_yz) hp_z)
          (div_ne_zero (mul_ne_zero hq_xz hq_yz) hq_z),
        Real.log_div (mul_ne_zero hp_xz hp_yz) hp_z, Real.log_mul hp_xz hp_yz,
        Real.log_div (mul_ne_zero hq_xz hq_yz) hq_z, Real.log_mul hq_xz hq_yz,
        Real.log_div hp_xz hq_xz, Real.log_div hp_yz hq_yz, Real.log_div hp_z hq_z]
      ring
    suffices hdiff : (∑ w : 𝒳 × 𝒴 × 𝒵,
          (jointProb p w.1 w.2.1 w.2.2 *
              Real.log (jointProb p w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) -
            jointProb p w.1 w.2.1 w.2.2 *
              Real.log (jointProb p w.1 w.2.1 w.2.2 /
                jointProb (ciProjection p) w.1 w.2.1 w.2.2))) =
        ∑ w : 𝒳 × 𝒴 × 𝒵,
          jointProb (ciProjection p) w.1 w.2.1 w.2.2 *
            Real.log (jointProb (ciProjection p) w.1 w.2.1 w.2.2 / jointProb q w.1 w.2.1 w.2.2) by
      rw [Finset.sum_sub_distrib] at hdiff; linarith
    simp_rw [Fintype.sum_prod_type, hlog_split, hlog_pci, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hterm1 : (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          jointProb p x y z * Real.log (marginalXZ p x z / marginalXZ q x z)) =
        ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          jointProb (ciProjection p) x y z * Real.log (marginalXZ p x z / marginalXZ q x z) := by
      have hswap (r : PMF (𝒳 × 𝒴 × 𝒵)) :
          (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
            jointProb r x y z * Real.log (marginalXZ p x z / marginalXZ q x z)) =
          ∑ x : 𝒳, ∑ z : 𝒵,
            marginalXZ r x z * Real.log (marginalXZ p x z / marginalXZ q x z) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← Finset.sum_mul, ← marginalXZ_def]
      rw [hswap p, hswap (ciProjection p)]
      simp_rw [marginalXZ_ciProjection]
    have hterm2 : (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          jointProb p x y z * Real.log (marginalYZ p y z / marginalYZ q y z)) =
        ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          jointProb (ciProjection p) x y z * Real.log (marginalYZ p y z / marginalYZ q y z) := by
      have hswap (r : PMF (𝒳 × 𝒴 × 𝒵)) :
          (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
            jointProb r x y z * Real.log (marginalYZ p y z / marginalYZ q y z)) =
          ∑ y : 𝒴, ∑ z : 𝒵,
            marginalYZ r y z * Real.log (marginalYZ p y z / marginalYZ q y z) := by
        calc (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
                jointProb r x y z * Real.log (marginalYZ p y z / marginalYZ q y z))
          _ = ∑ y : 𝒴, ∑ x : 𝒳, ∑ z : 𝒵,
                jointProb r x y z * Real.log (marginalYZ p y z / marginalYZ q y z) :=
              Finset.sum_comm
          _ = ∑ y : 𝒴, ∑ z : 𝒵, ∑ x : 𝒳,
                jointProb r x y z * Real.log (marginalYZ p y z / marginalYZ q y z) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ y : 𝒴, ∑ z : 𝒵,
                marginalYZ r y z * Real.log (marginalYZ p y z / marginalYZ q y z) :=
              Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by
                rw [← Finset.sum_mul, ← marginalYZ_def]
      rw [hswap p, hswap (ciProjection p)]
      simp_rw [marginalYZ_ciProjection]
    have hterm3 : (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          jointProb p x y z * Real.log (marginalZ p z / marginalZ q z)) =
        ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
          jointProb (ciProjection p) x y z * Real.log (marginalZ p z / marginalZ q z) := by
      have hswap (r : PMF (𝒳 × 𝒴 × 𝒵)) :
          (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
            jointProb r x y z * Real.log (marginalZ p z / marginalZ q z)) =
          ∑ z : 𝒵, marginalZ r z * Real.log (marginalZ p z / marginalZ q z) := by
        calc (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
                jointProb r x y z * Real.log (marginalZ p z / marginalZ q z))
          _ = ∑ x : 𝒳, ∑ z : 𝒵, ∑ y : 𝒴,
                jointProb r x y z * Real.log (marginalZ p z / marginalZ q z) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ z : 𝒵, ∑ x : 𝒳, ∑ y : 𝒴,
                jointProb r x y z * Real.log (marginalZ p z / marginalZ q z) := Finset.sum_comm
          _ = ∑ z : 𝒵, marginalZ r z * Real.log (marginalZ p z / marginalZ q z) :=
              Finset.sum_congr rfl fun z _ ↦ by
                simp_rw [← Finset.sum_mul, ← marginalXZ_def, sum_marginalXZ_eq_marginalZ]
      rw [hswap p, hswap (ciProjection p)]
      simp_rw [marginalZ_ciProjection]
    rw [hterm1, hterm2, hterm3]
  · push Not at hq_pos
    rcases hq_pos with ⟨w₀, hw₀⟩
    have hnot_ac1 : ¬ p.toMeasure ≪ q.toMeasure := fun hac ↦
      (hp w₀).ne' <| by
        rw [← p.toMeasure_apply_singleton w₀ (measurableSet_singleton w₀)]
        exact hac (by rw [q.toMeasure_apply_singleton w₀ (measurableSet_singleton w₀), hw₀])
    have hnot_ac2 : ¬ (ciProjection p).toMeasure ≪ q.toMeasure := fun hac ↦
      (ciProjection_pos hp w₀).ne' <| by
        rw [← (ciProjection p).toMeasure_apply_singleton w₀ (measurableSet_singleton w₀)]
        exact hac (by rw [q.toMeasure_apply_singleton w₀ (measurableSet_singleton w₀), hw₀])
    rw [klDiv_of_not_ac hnot_ac1, klDiv_of_not_ac hnot_ac2, add_top]

/-- **Lemma 10**: $p_{ci}$ minimizes $D_{\mathrm{KL}}(p \Vert q)$ over all $q \in \mathcal{P}_{ci}$.
-/
theorem klDiv_ciProjection_le {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {q : PMF (𝒳 × 𝒴 × 𝒵)}
    (hq : q ∈ ciFamily) :
    klDiv p.toMeasure (ciProjection p).toMeasure ≤ klDiv p.toMeasure q.toMeasure := by
  rw [klDiv_eq_add_klDiv_ciProjection hp hq]
  exact le_self_add

/-- **Lemma 10 (Uniqueness)**: under `∀ w, 0 < p w`, $p_{ci}$ is the unique minimizer of
$D_{\mathrm{KL}}(p \Vert q)$ over $q \in \mathcal{P}_{ci}$. -/
theorem klDiv_eq_klDiv_ciProjection_iff {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    {q : PMF (𝒳 × 𝒴 × 𝒵)} (hq : q ∈ ciFamily) :
    klDiv p.toMeasure q.toMeasure = klDiv p.toMeasure (ciProjection p).toMeasure ↔
      q = ciProjection p := by
  rw [klDiv_eq_add_klDiv_ciProjection hp hq]
  nth_rw 2 [← add_zero (klDiv p.toMeasure (ciProjection p).toMeasure)]
  rw [ENNReal.add_right_inj (klDiv_ciProjection_ne_top hp), klDiv_eq_zero_iff, PMF.toMeasure_inj,
    eq_comm]

/-- **Lemma 11**: for $\lambda \in [0, 1]$ and `∀ w, 0 < p w`, $p_{ci}$ minimizes
$D_{\mathrm{KL}}(p_\lambda \Vert q)$ over all $q \in \mathcal{P}_{ci}$. -/
theorem klDiv_shrinkagePMF_ciProjection_le {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {q : PMF (𝒳 × 𝒴 × 𝒵)} (hq : q ∈ ciFamily) :
    klDiv (shrinkagePMF p lam h0 h1).toMeasure (ciProjection p).toMeasure ≤
      klDiv (shrinkagePMF p lam h0 h1).toMeasure q.toMeasure := by
  simpa only [ciProjection_shrinkagePMF] using
    klDiv_ciProjection_le (shrinkagePMF_pos hp h0 h1) hq

/-- **Lemma 11 (Uniqueness)**: for $\lambda \in [0, 1]$ and `∀ w, 0 < p w`, $p_{ci}$ is the unique
minimizer of $D_{\mathrm{KL}}(p_\lambda \Vert q)$ over $q \in \mathcal{P}_{ci}$. -/
theorem klDiv_shrinkagePMF_eq_iff {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {q : PMF (𝒳 × 𝒴 × 𝒵)} (hq : q ∈ ciFamily) :
    klDiv (shrinkagePMF p lam h0 h1).toMeasure q.toMeasure =
        klDiv (shrinkagePMF p lam h0 h1).toMeasure (ciProjection p).toMeasure ↔
      q = ciProjection p := by
  simpa only [ciProjection_shrinkagePMF] using
    klDiv_eq_klDiv_ciProjection_iff (shrinkagePMF_pos hp h0 h1) hq

end KLDivergenceLemmas

end Papers.arxiv_2210_01516

end
