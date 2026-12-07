/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Cheng, Nan Liu, Wei Kang, "On the
   Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological Data
   Collection", arXiv:2212.05914, https://arxiv.org/abs/2212.05914, DOI:
   https://doi.org/10.3390/e25040625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Mathlib.Data.Fintype.Pi


/-!
# $q$-ary Shannon Entropy Calculus, Conditional Polymatroids, and Han's Inequality

This module develops the $q$-ary normalized Shannon entropy, conditional entropy, mutual
information, conditional mutual information, and conditional subset-entropy polymatroid calculus
on canonical `PaperLib.InformationTheory.Entropy` carriers used throughout the converse and
achievability proofs of Jiale Cheng, Nan Liu, and Wei Kang (`arXiv:2212.05914v1`).

## Main declarations

* `Papers.«arxiv-2212.05914».qaryEntropy`, `Papers.«arxiv-2212.05914».qaryCondEntropy`,
  `Papers.«arxiv-2212.05914».qaryMutualInfo`, `Papers.«arxiv-2212.05914».qaryCondMutualInfo`,
  `log_card_pos`, `log_card_ne_zero`:
  $q$-ary normalized Shannon entropy, conditional entropy, mutual information, and conditional
  mutual information with base $q = |F|$.
* `Papers.«arxiv-2212.05914».qaryCondEntropy_add_det_right`,
  `Papers.«arxiv-2212.05914».qaryCondMutualInfo_le_of_det_left`,
  `Papers.«arxiv-2212.05914».qaryCondEntropy_eq_of_indep_det`,
  `Papers.«arxiv-2212.05914».qaryCondEntropy_cond_eq_of_indep_det`,
  `Papers.«arxiv-2212.05914».map_prod_eq_prod_map_of_qaryMutualInfo_eq_zero`,
  `Papers.«arxiv-2212.05914».qaryCondEntropy_le_fano`:
  deterministic conditioning absorption, conditional data processing, independence transfer,
  product-measure independence from vanishing mutual information, and $q$-ary Fano's inequality.
* `Papers.«arxiv-2212.05914».subTuple`,
  `Papers.«arxiv-2212.05914».isPolymatroidRank_qaryCondEntropy_subTuple`,
  `Papers.«arxiv-2212.05914».han_inequality_qaryCondEntropy`,
  `Papers.«arxiv-2212.05914».card_mul_qaryCondEntropy_subTuple_ge_sum`,
  `Papers.«arxiv-2212.05914».qaryCondEntropy_subTuple_le_sum`:
  conditional entropic polymatroid structure, Han's subset-average inequality (Eq. (35)), and
  component projection / subadditivity bounds (Eq. (18)).

## Source correspondence

* Section II & Section IV (`main.tex`, lines 126–338):
  - $q$-ary entropy and mutual information normalization -> `qaryEntropy`, `qaryCondEntropy`,
    `qaryMutualInfo`, `qaryCondMutualInfo`
  - Eq. (18) (in Lemma 1) -> `card_mul_qaryCondEntropy_subTuple_ge_sum`,
    `qaryCondEntropy_subTuple_le_sum`
  - Eq. (35) (Han's inequality in Lemma 4) -> `isPolymatroidRank_qaryCondEntropy_subTuple`,
    `han_inequality_qaryCondEntropy`
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05914

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Finset

/-! ### 1. $q$-ary normalized Shannon entropy, conditional entropy, and mutual information -/

section QaryEntropyDefs

variable (F : Type*) [Fintype F]

/-- $q$-ary normalized Shannon entropy $H_q(U) = H(U) / \ln |F|$ of a discrete random variable $U$
with respect to a finite field alphabet $F$ of cardinality $q = |F|$. -/
@[expose] def qaryEntropy {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log (Fintype.card F)

/-- Definitional unfolding of `qaryEntropy`. -/
lemma qaryEntropy_def {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) :
    qaryEntropy F U P = shannonEntropyRVReal U P / Real.log (Fintype.card F) := by
  rfl

/-- $q$-ary normalized conditional Shannon entropy $H_q(U \mid V) = H(U \mid V) / \ln |F|$. -/
@[expose] def qaryCondEntropy {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log (Fintype.card F)

/-- Definitional unfolding of `qaryCondEntropy`. -/
lemma qaryCondEntropy_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    qaryCondEntropy F U V P = condEntropyRVReal U V P / Real.log (Fintype.card F) := by
  rfl

/-- $q$-ary normalized mutual information $I_q(U; V) = I(U; V) / \ln |F|$. -/
@[expose] def qaryMutualInfo {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal / Real.log (Fintype.card F)

/-- Definitional unfolding of `qaryMutualInfo`. -/
lemma qaryMutualInfo_def {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    qaryMutualInfo F U V P = (mutualInfoRV U V P).toReal / Real.log (Fintype.card F) := by
  rfl

/-- $q$-ary normalized conditional mutual information
$I_q(U; V \mid W) = I(U; V \mid W) / \ln |F|$. -/
@[expose]
def qaryCondMutualInfo {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [Fintype Z] [MeasurableSpace Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V W P / Real.log (Fintype.card F)

/-- Definitional unfolding of `qaryCondMutualInfo`. -/
lemma qaryCondMutualInfo_def {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [Fintype Z] [MeasurableSpace Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    qaryCondMutualInfo F U V W P = condMutualInfoRVReal U V W P / Real.log (Fintype.card F) := by
  rfl

lemma log_card_pos [Nontrivial F] : 0 < Real.log (Fintype.card F) :=
  Real.log_pos (by exact_mod_cast Fintype.one_lt_card)

lemma log_card_ne_zero [Nontrivial F] : Real.log (Fintype.card F) ≠ 0 :=
  (log_card_pos F).ne'

/-- Nonnegativity of $q$-ary Shannon entropy. -/
theorem qaryEntropy_nonneg {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ qaryEntropy F U P :=
  div_nonneg (shannonEntropyReal_nonneg _) (Real.log_natCast_nonneg _)

/-- Nonnegativity of $q$-ary conditional Shannon entropy. -/
theorem qaryCondEntropy_nonneg {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ qaryCondEntropy F U V P :=
  div_nonneg (condEntropyRVReal_nonneg U V P) (Real.log_natCast_nonneg _)

/-- Nonnegativity of $q$-ary mutual information. -/
theorem qaryMutualInfo_nonneg {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    0 ≤ qaryMutualInfo F U V P :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_natCast_nonneg _)

/-- Invariance of $q$-ary Shannon entropy under measurable equivalences. -/
theorem qaryEntropy_comp_equiv {Ω X Y : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (e : X ≃ᵐ Y) (U : Ω → X) (P : Measure Ω) :
    qaryEntropy F (e ∘ U) P = qaryEntropy F U P := by
  dsimp [qaryEntropy]
  rw [shannonEntropyRVReal_comp_equiv e Measurable.of_discrete.aemeasurable]

/-- Invariance of $q$-ary conditional entropy under measurable equivalences on the first
argument. -/
theorem qaryCondEntropy_comp_equiv_left {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (e : X ≃ᵐ Z) (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    qaryCondEntropy F (e ∘ U) V P = qaryCondEntropy F U V P := by
  dsimp [qaryCondEntropy]
  rw [condEntropyRVReal_comp_equiv_left e Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]

/-- Invariance of $q$-ary conditional entropy under measurable equivalences on the second
argument. -/
theorem qaryCondEntropy_comp_equiv_right {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (e : Y ≃ᵐ Z) (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    qaryCondEntropy F U (e ∘ V) P = qaryCondEntropy F U V P := by
  dsimp [qaryCondEntropy]
  rw [condEntropyRVReal_comp_equiv_right e Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]

end QaryEntropyDefs

section QaryEntropyCalculus

variable (F : Type*) [Fintype F]
variable {Ω X Y Z W₀ : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [Fintype W₀] [MeasurableSpace W₀] [MeasurableSingletonClass W₀]

/-- Nonnegativity of $q$-ary conditional mutual information (strong subadditivity). -/
theorem qaryCondMutualInfo_nonneg (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω)
    [IsProbabilityMeasure P] : 0 ≤ qaryCondMutualInfo F U V W P :=
  div_nonneg (condMutualInfoRVReal_nonneg Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
    (Real.log_natCast_nonneg _)

/-- Binary chain rule $H_q(U, V) = H_q(V) + H_q(U \mid V)$. -/
theorem qaryEntropy_prod_eq_right (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsFiniteMeasure P] :
    qaryEntropy F (fun ω ↦ (U ω, V ω)) P = qaryEntropy F V P + qaryCondEntropy F U V P := by
  dsimp [qaryEntropy, qaryCondEntropy]
  rw [← add_div, shannonEntropyRVReal_prod_eq_right Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]

/-- Binary chain rule $H_q(U, V) = H_q(U) + H_q(V \mid U)$. -/
theorem qaryEntropy_prod_eq_left (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsFiniteMeasure P] :
    qaryEntropy F (fun ω ↦ (U ω, V ω)) P = qaryEntropy F U P + qaryCondEntropy F V U P := by
  dsimp [qaryEntropy, qaryCondEntropy]
  rw [← add_div, shannonEntropyRVReal_prod_eq_left Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]

/-- Subadditivity of joint $q$-ary entropy: $H_q(U, V) \le H_q(U) + H_q(V)$. -/
theorem qaryEntropy_prod_le_add (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    qaryEntropy F (fun ω ↦ (U ω, V ω)) P ≤ qaryEntropy F U P + qaryEntropy F V P := by
  dsimp [qaryEntropy]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (shannonEntropyRVReal_prod_le_add
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
    (Real.log_natCast_nonneg _)

/-- Conditional chain rule $H_q(U, V \mid W) = H_q(V \mid W) + H_q(U \mid V, W)$. -/
theorem qaryCondEntropy_prod_left (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω)
    [IsFiniteMeasure P] :
    qaryCondEntropy F (fun ω ↦ (U ω, V ω)) W P =
      qaryCondEntropy F V W P + qaryCondEntropy F U (fun ω ↦ (V ω, W ω)) P := by
  dsimp [qaryCondEntropy]
  rw [← add_div, condEntropyRVReal_prod_left Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]

/-- Swapped conditional chain rule $H_q(U, V \mid W) = H_q(U \mid W) + H_q(V \mid U, W)$. -/
theorem qaryCondEntropy_prod_left_swap (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω)
    [IsFiniteMeasure P] :
    qaryCondEntropy F (fun ω ↦ (U ω, V ω)) W P =
      qaryCondEntropy F U W P + qaryCondEntropy F V (fun ω ↦ (U ω, W ω)) P := by
  have hcomm : qaryCondEntropy F (fun ω ↦ (U ω, V ω)) W P =
      qaryCondEntropy F (fun ω ↦ (V ω, U ω)) W P :=
    (qaryCondEntropy_comp_equiv_left F MeasurableEquiv.prodComm
      (fun ω ↦ (U ω, V ω)) W P).symm
  rw [hcomm, qaryCondEntropy_prod_left]

/-- Mutual information entropy-reduction formula $I_q(U; V) = H_q(U) - H_q(U \mid V)$. -/
theorem qaryMutualInfo_eq_sub_qaryCondEntropy (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    qaryMutualInfo F U V P = qaryEntropy F U P - qaryCondEntropy F U V P := by
  dsimp [qaryMutualInfo, qaryEntropy, qaryCondEntropy]
  rw [← sub_div, toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]

/-- Conditional mutual information identity
$I_q(U; V \mid W) = H_q(U \mid W) - H_q(U \mid V, W)$. -/
theorem qaryCondMutualInfo_eq_cond_sub (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω)
    [IsFiniteMeasure P] :
    qaryCondMutualInfo F U V W P =
      qaryCondEntropy F U W P - qaryCondEntropy F U (fun ω ↦ (V ω, W ω)) P := by
  dsimp [qaryCondMutualInfo, qaryCondEntropy]
  rw [← sub_div, condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]

/-- Symmetry of $q$-ary conditional mutual information $I_q(U; V \mid W) = I_q(V; U \mid W)$. -/
theorem qaryCondMutualInfo_comm (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    qaryCondMutualInfo F U V W P = qaryCondMutualInfo F V U W P := by
  dsimp [qaryCondMutualInfo]
  rw [condMutualInfoRVReal_comm Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]

/-- Chain rule for conditional mutual information:
$I_q((U_1, U_2); V \mid W) = I_q(U_1; V \mid W) + I_q(U_2; V \mid U_1, W)$. -/
theorem qaryCondMutualInfo_prod_left (U₁ : Ω → X) (U₂ : Ω → Y) (V : Ω → Z) (W : Ω → W₀)
    (P : Measure Ω) [IsFiniteMeasure P] :
    qaryCondMutualInfo F (fun ω ↦ (U₁ ω, U₂ ω)) V W P =
      qaryCondMutualInfo F U₁ V W P +
        qaryCondMutualInfo F U₂ V (fun ω ↦ (U₁ ω, W ω)) P := by
  have hassoc : qaryCondEntropy F U₂ (fun ω ↦ (V ω, (U₁ ω, W ω))) P =
      qaryCondEntropy F U₂ (fun ω ↦ (U₁ ω, (V ω, W ω))) P := by
    let e : Z × (X × W₀) ≃ᵐ X × (Z × W₀) :=
      (MeasurableEquiv.prodAssoc.symm.trans
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl W₀))).trans
        MeasurableEquiv.prodAssoc
    exact (qaryCondEntropy_comp_equiv_right F e U₂ (fun ω ↦ (V ω, (U₁ ω, W ω))) P).symm
  rw [qaryCondMutualInfo_eq_cond_sub, qaryCondMutualInfo_eq_cond_sub,
    qaryCondMutualInfo_eq_cond_sub, qaryCondEntropy_prod_left_swap F U₁ U₂ W P,
    qaryCondEntropy_prod_left_swap F U₁ U₂ (fun ω ↦ (V ω, W ω)) P, hassoc]
  ring

/-- Conditioning reduces $q$-ary entropy: $H_q(U \mid V) \le H_q(U)$. -/
theorem qaryCondEntropy_le_qaryEntropy (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] : qaryCondEntropy F U V P ≤ qaryEntropy F U P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
    (Real.log_natCast_nonneg _)

/-- Adding a conditioning variable cannot increase $q$-ary conditional entropy:
$H_q(U \mid V, W) \le H_q(U \mid W)$. -/
theorem qaryCondEntropy_prod_right_le (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    qaryCondEntropy F U (fun ω ↦ (V ω, W ω)) P ≤ qaryCondEntropy F U W P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_prod_right_le
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable) (Real.log_natCast_nonneg _)

/-- Adding a conditioning variable on the right cannot increase $q$-ary conditional entropy:
$H_q(U \mid W, V) \le H_q(U \mid W)$. -/
theorem qaryCondEntropy_prod_left_le (U : Ω → X) (W : Ω → Z) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    qaryCondEntropy F U (fun ω ↦ (W ω, V ω)) P ≤ qaryCondEntropy F U W P := by
  have hcomm : qaryCondEntropy F U (fun ω ↦ (W ω, V ω)) P =
      qaryCondEntropy F U (fun ω ↦ (V ω, W ω)) P :=
    (qaryCondEntropy_comp_equiv_right F MeasurableEquiv.prodComm U (fun ω ↦ (W ω, V ω)) P).symm
  rw [hcomm]
  exact qaryCondEntropy_prod_right_le F U V W P

/-- Conditional data-processing inequality on the conditioning variable:
$H_q(U \mid V) \le H_q(U \mid h \circ V)$. -/
theorem qaryCondEntropy_le_comp_right (U : Ω → X) (V : Ω → Y) (h : Y → Z) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    qaryCondEntropy F U V P ≤ qaryCondEntropy F U (h ∘ V) P :=
  div_le_div_of_nonneg_right (condEntropyRVReal_le_comp_right
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete) (Real.log_natCast_nonneg _)

/-- A deterministic function of the conditioning variable has zero $q$-ary conditional entropy:
$H_q(g \circ V \mid V) = 0$. -/
@[simp]
theorem qaryCondEntropy_comp_self (g : Y → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] : qaryCondEntropy F (g ∘ V) V P = 0 := by
  simp [qaryCondEntropy, condEntropyRVReal_comp_self Measurable.of_discrete
    Measurable.of_discrete.aemeasurable]

/-- Applying a deterministic function to the target variable cannot increase conditional entropy:
$H_q(g \circ U \mid V) \le H_q(U \mid V)$. -/
theorem qaryCondEntropy_comp_left_le (g : X → Z) (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    qaryCondEntropy F (g ∘ U) V P ≤ qaryCondEntropy F U V P := by
  have h1 := qaryCondEntropy_prod_left F (g ∘ U) U V P
  have h2 := qaryCondEntropy_prod_left_swap F (g ∘ U) U V P
  have hdet : qaryCondEntropy F (g ∘ U) (fun ω ↦ (U ω, V ω)) P = 0 := by
    change qaryCondEntropy F ((g ∘ Prod.fst) ∘ fun ω ↦ (U ω, V ω)) (fun ω ↦ (U ω, V ω)) P = 0
    exact qaryCondEntropy_comp_self F (g ∘ Prod.fst) (fun ω ↦ (U ω, V ω)) P
  have hnn : 0 ≤ qaryCondEntropy F U (fun ω ↦ ((g ∘ U) ω, V ω)) P :=
    qaryCondEntropy_nonneg F U (fun ω ↦ ((g ∘ U) ω, V ω)) P
  linarith

/-- If $H_q(T \mid V) = 0$, then adjoining $T$ to the conditioning variable $V$ leaves any
conditional entropy $H_q(U \mid T, V) = H_q(U \mid V)$ unchanged. -/
theorem qaryCondEntropy_add_det_right {U : Ω → X} {T : Ω → Y} {V : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : qaryCondEntropy F T V P = 0) :
    qaryCondEntropy F U (fun ω ↦ (T ω, V ω)) P = qaryCondEntropy F U V P := by
  have h1 := qaryCondEntropy_prod_left F U T V P
  have h2 := qaryCondEntropy_prod_left_swap F U T V P
  have hle : qaryCondEntropy F T (fun ω ↦ (U ω, V ω)) P ≤ qaryCondEntropy F T V P :=
    qaryCondEntropy_prod_right_le F T U V P
  have hnn : 0 ≤ qaryCondEntropy F T (fun ω ↦ (U ω, V ω)) P :=
    qaryCondEntropy_nonneg F T (fun ω ↦ (U ω, V ω)) P
  linarith

/-- If $H_q(U \mid T) = 0$ and $H_q(T \mid V) = 0$, then $H_q(U \mid V) = 0$. -/
theorem qaryCondEntropy_trans_eq_zero {U : Ω → X} {T : Ω → Y} {V : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hUT : qaryCondEntropy F U T P = 0)
    (hTV : qaryCondEntropy F T V P = 0) :
    qaryCondEntropy F U V P = 0 := by
  rw [← qaryCondEntropy_add_det_right F hTV]
  have hle := qaryCondEntropy_prod_left_le F U T V P
  have hnn := qaryCondEntropy_nonneg F U (fun ω ↦ (T ω, V ω)) P
  linarith

/-- If $H_q(U \mid W) = 0$, then $I_q(U; V \mid W) = 0$ for any $V$. -/
theorem qaryCondMutualInfo_eq_zero_of_det_left {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : qaryCondEntropy F U W P = 0) :
    qaryCondMutualInfo F U V W P = 0 := by
  have hsub := qaryCondMutualInfo_eq_cond_sub F U V W P
  have hnn := qaryCondMutualInfo_nonneg F U V W P
  have hcond_nn := qaryCondEntropy_nonneg F U (fun ω ↦ (V ω, W ω)) P
  linarith

/-- Data processing for conditional mutual information under conditional determinism: if
$H_q(U \mid T, W) = 0$, then $I_q(U; V \mid W) \le I_q(T; V \mid W)$. -/
theorem qaryCondMutualInfo_le_of_det_left {U : Ω → X} {T : Ω → Y} {V : Ω → Z} {W : Ω → W₀}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hUT : qaryCondEntropy F U (fun ω ↦ (T ω, W ω)) P = 0) :
    qaryCondMutualInfo F U V W P ≤ qaryCondMutualInfo F T V W P := by
  have h1 := qaryCondMutualInfo_prod_left F T U V W P
  have h2 : qaryCondMutualInfo F (fun ω ↦ (T ω, U ω)) V W P =
      qaryCondMutualInfo F (fun ω ↦ (U ω, T ω)) V W P := by
    rw [qaryCondMutualInfo_def, qaryCondMutualInfo_def, condMutualInfoRVReal_def,
      condMutualInfoRVReal_def]
    have heq : condEntropyRVReal (fun ω ↦ ((T ω, U ω), V ω)) W P =
        condEntropyRVReal (fun ω ↦ ((U ω, T ω), V ω)) W P := by
      let e : (Y × X) × Z ≃ᵐ (X × Y) × Z :=
        MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Z)
      exact (condEntropyRVReal_comp_equiv_left e Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).symm
    have heq2 : condEntropyRVReal (fun ω ↦ (T ω, U ω)) W P =
        condEntropyRVReal (fun ω ↦ (U ω, T ω)) W P :=
      (condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).symm
    rw [heq, heq2]
  have h3 := qaryCondMutualInfo_prod_left F U T V W P
  have hzero : qaryCondMutualInfo F U V (fun ω ↦ (T ω, W ω)) P = 0 :=
    qaryCondMutualInfo_eq_zero_of_det_left F hUT
  have hnn : 0 ≤ qaryCondMutualInfo F T V (fun ω ↦ (U ω, W ω)) P :=
    qaryCondMutualInfo_nonneg F T V (fun ω ↦ (U ω, W ω)) P
  linarith

/-- If $I_q(U; V) = 0$, $H_q(A \mid U) = 0$, and $H_q(C \mid V) = 0$, then $H_q(A \mid C) = H_q(A)$
and $I_q(A; C) = 0$. -/
theorem qaryCondEntropy_eq_of_indep_det {U : Ω → X} {V : Ω → Y} {A : Ω → Z} {C : Ω → W₀}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hUV : qaryMutualInfo F U V P = 0)
    (hAU : qaryCondEntropy F A U P = 0)
    (hCV : qaryCondEntropy F C V P = 0) :
    qaryCondEntropy F A C P = qaryEntropy F A P := by
  have hU_eq : qaryCondEntropy F U V P = qaryEntropy F U P := by
    have := qaryMutualInfo_eq_sub_qaryCondEntropy F U V P
    linarith
  have hAU_V : qaryCondEntropy F A (fun ω ↦ (U ω, V ω)) P = 0 := by
    have hle := qaryCondEntropy_prod_left_le F A U V P
    have hnn := qaryCondEntropy_nonneg F A (fun ω ↦ (U ω, V ω)) P
    linarith
  have h1 : qaryEntropy F (fun ω ↦ (U ω, A ω)) P = qaryEntropy F U P := by
    rw [qaryEntropy_prod_eq_left, hAU, add_zero]
  have h2 : qaryEntropy F (fun ω ↦ (U ω, A ω)) P =
      qaryEntropy F A P + qaryCondEntropy F U A P :=
    qaryEntropy_prod_eq_right F U A P
  have h3 : qaryCondEntropy F (fun ω ↦ (U ω, A ω)) V P = qaryCondEntropy F U V P := by
    rw [qaryCondEntropy_prod_left_swap, hAU_V, add_zero]
  have h4 : qaryCondEntropy F (fun ω ↦ (U ω, A ω)) V P =
      qaryCondEntropy F A V P + qaryCondEntropy F U (fun ω ↦ (A ω, V ω)) P :=
    qaryCondEntropy_prod_left F U A V P
  have hAV_le : qaryCondEntropy F A V P ≤ qaryCondEntropy F A C P := by
    rw [← qaryCondEntropy_add_det_right F hCV]
    exact qaryCondEntropy_prod_left_le F A C V P
  have hAC_le : qaryCondEntropy F A C P ≤ qaryEntropy F A P :=
    qaryCondEntropy_le_qaryEntropy F A C P
  have hU_AV_le : qaryCondEntropy F U (fun ω ↦ (A ω, V ω)) P ≤ qaryCondEntropy F U A P :=
    qaryCondEntropy_prod_left_le F U A V P
  linarith

/-- If $I_q(U; V) = 0$, $H_q(A \mid U) = 0$, $H_q(B \mid U) = 0$, and $H_q(C \mid V) = 0$, then
$H_q(A \mid B, C) = H_q(A \mid B)$ and $I_q(A; C \mid B) = 0$. -/
theorem qaryCondEntropy_cond_eq_of_indep_det {B₀ : Type*} [Fintype B₀] [MeasurableSpace B₀]
    [MeasurableSingletonClass B₀] {U : Ω → X} {V : Ω → Y} {A : Ω → Z} {B : Ω → B₀} {C : Ω → W₀}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hUV : qaryMutualInfo F U V P = 0)
    (hAU : qaryCondEntropy F A U P = 0)
    (hBU : qaryCondEntropy F B U P = 0)
    (hCV : qaryCondEntropy F C V P = 0) :
    qaryCondEntropy F A (fun ω ↦ (B ω, C ω)) P = qaryCondEntropy F A B P := by
  have hAB_U : qaryCondEntropy F (fun ω ↦ (A ω, B ω)) U P = 0 := by
    rw [qaryCondEntropy_prod_left]
    have hle := qaryCondEntropy_prod_right_le F A B U P
    have hnn := qaryCondEntropy_nonneg F A (fun ω ↦ (B ω, U ω)) P
    linarith
  have hAB_C := qaryCondEntropy_eq_of_indep_det F hUV hAB_U hCV
  have hB_C := qaryCondEntropy_eq_of_indep_det F hUV hBU hCV
  have hchain1 := qaryCondEntropy_prod_left F A B C P
  have hchain2 := qaryEntropy_prod_eq_right F A B P
  linarith

/-- **$q$-ary Fano's inequality**: for any estimator $\hat{g} : Y \to X$ on an alphabet $X$ with
$|X| \ge 2$ and nontrivial finite alphabet $F$,
$$H_q(U \mid V) \le \frac{h_{\mathrm{bin}}(p_e)}{\ln |F|} + p_e \cdot \frac{\ln |X|}{\ln |F|},$$
where $p_e = P\{\hat{g}(V) \ne U\}$. -/
theorem qaryCondEntropy_le_fano [Nontrivial F] (hcard : 2 ≤ Fintype.card X)
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (gHat : Y → X) :
    qaryCondEntropy F U V P ≤
      Real.binEntropy (P.real {ω | gHat (V ω) ≠ U ω}) / Real.log (Fintype.card F) +
        P.real {ω | gHat (V ω) ≠ U ω} *
          (Real.log (Fintype.card X) / Real.log (Fintype.card F)) := by
  have hlogF : 0 < Real.log (Fintype.card F) := log_card_pos F
  have hfano := condEntropyRVReal_le_binEntropy_add_mul_log hcard
    (U := U) (V := V) (P := P) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable (gHat := gHat) Measurable.of_discrete
  have hlogX : Real.log ((Fintype.card X : ℝ) - 1) ≤ Real.log (Fintype.card X) := by
    refine Real.log_le_log ?_ (by linarith)
    have h2 : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hcard
    linarith
  have hmul : P.real {ω | gHat (V ω) ≠ U ω} * Real.log ((Fintype.card X : ℝ) - 1) ≤
      P.real {ω | gHat (V ω) ≠ U ω} * Real.log (Fintype.card X) :=
    mul_le_mul_of_nonneg_left hlogX measureReal_nonneg
  rw [qaryCondEntropy_def, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hfano.trans (add_le_add le_rfl hmul)) hlogF.le

end QaryEntropyCalculus

/-- If $I_q(U; V) = 0$ over a nontrivial finite field $F$, then the joint pushforward law of
$(U, V)$ equals the product of the marginal laws of $U$ and $V$. -/
theorem map_prod_eq_prod_map_of_qaryMutualInfo_eq_zero (F : Type*) [Fintype F] [Nontrivial F]
    {Ω X Y : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hUV : qaryMutualInfo F U V P = 0) :
    P.map (fun ω ↦ (U ω, V ω)) = (P.map U).prod (P.map V) := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  have htoReal : (mutualInfoRV U V P).toReal = 0 := by
    rw [qaryMutualInfo_def, div_eq_zero_iff] at hUV
    exact hUV.resolve_right (log_card_ne_zero F)
  have hneTop : mutualInfoRV U V P ≠ ⊤ := mutualInfoRV_ne_top_of_fintype U V P
  have hmi : mutualInfoRV U V P = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp htoReal).resolve_right hneTop
  have hindep := (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mp hmi
  exact (indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mp hindep

/-! ### 2. Conditional Subset Entropy Polymatroid and Han's Inequality -/

section SubsetPolymatroid

variable (F : Type*) [Fintype F]
variable {Ω α Z : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- Sub-tuple random variable $A_S(\omega) = (A_n(\omega))_{n \in S}$ restricted to a finite subset
$S \subseteq \{0, \dots, N-1\}$. -/
@[expose] def subTuple {N : ℕ} (A : Fin N → Ω → α) (S : Finset (Fin N)) (ω : Ω) : ↥S → α :=
  fun i ↦ A i.1 ω

/-- Empty-subset conditional entropy vanishes: $H_q(A_\emptyset \mid C) = 0$. -/
@[simp]
theorem qaryCondEntropy_subTuple_empty {N : ℕ} (A : Fin N → Ω → α) (C : Ω → Z) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    qaryCondEntropy F (subTuple A ∅) C P = 0 := by
  have : subTuple A ∅ = (fun _ : Z ↦ (default : ↥(∅ : Finset (Fin N)) → α)) ∘ C := by
    funext ω
    exact Subsingleton.elim _ _
  rw [this, qaryCondEntropy_comp_self]

/-- Subset monotonicity of conditional tuple entropy: $S \subseteq T \implies
H_q(A_S \mid C) \le H_q(A_T \mid C)$. -/
theorem qaryCondEntropy_subTuple_mono {N : ℕ} (A : Fin N → Ω → α) (C : Ω → Z) (P : Measure Ω)
    [IsProbabilityMeasure P] {S T : Finset (Fin N)} (hST : S ⊆ T) :
    qaryCondEntropy F (subTuple A S) C P ≤ qaryCondEntropy F (subTuple A T) C P := by
  let proj : (↥T → α) → (↥S → α) := fun f i ↦ f ⟨i.1, hST i.2⟩
  change qaryCondEntropy F (proj ∘ subTuple A T) C P ≤ qaryCondEntropy F (subTuple A T) C P
  exact qaryCondEntropy_comp_left_le F proj (subTuple A T) C P

/-- If a family of variables $B : \iota \to \Omega \to \beta$ is pointwise determined by $V$,
then the joint tuple $\omega \mapsto (i \mapsto B_i(\omega))$ has zero conditional entropy given
$V$. -/
theorem qaryCondEntropy_pi_eq_zero {ι β Y : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {B : ι → Ω → β} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : ∀ i : ι, qaryCondEntropy F (B i) V P = 0) :
    qaryCondEntropy F (fun ω (i : ι) ↦ B i ω) V P = 0 := by
  have hS : ∀ s : Finset ι, qaryCondEntropy F (fun ω (i : ↥s) ↦ B i.1 ω) V P = 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have : (fun ω (i : ↥(∅ : Finset ι)) ↦ B i.1 ω) =
          (fun _ : Y ↦ (default : ↥(∅ : Finset ι) → β)) ∘ V := by
        funext ω; exact Subsingleton.elim _ _
      rw [this, qaryCondEntropy_comp_self]
    | insert a s ha ih =>
      let g : β × (↥s → β) → (↥(insert a s) → β) :=
        fun p i ↦ if h : i.1 = a then p.1 else p.2 ⟨i.1, Finset.mem_of_mem_insert_of_ne i.2 h⟩
      have hcomp : (fun ω (i : ↥(insert a s)) ↦ B i.1 ω) =
          g ∘ fun ω ↦ (B a ω, fun i : ↥s ↦ B i.1 ω) := by
        funext ω i
        dsimp [g]
        split_ifs with h
        · rw [h]
        · rfl
      have hpair : qaryCondEntropy F (fun ω ↦ (B a ω, fun i : ↥s ↦ B i.1 ω)) V P = 0 := by
        rw [qaryCondEntropy_prod_left, ih, zero_add]
        have hle := qaryCondEntropy_prod_right_le F (B a) (fun ω (i : ↥s) ↦ B i.1 ω) V P
        have hnn := qaryCondEntropy_nonneg F (B a) (fun ω ↦ (fun i : ↥s ↦ B i.1 ω, V ω)) P
        linarith [hB a]
      have hle := qaryCondEntropy_comp_left_le F g (fun ω ↦ (B a ω, fun i : ↥s ↦ B i.1 ω)) V P
      have hnn := qaryCondEntropy_nonneg F (fun ω (i : ↥(insert a s)) ↦ B i.1 ω) V P
      rw [← hcomp, hpair] at hle
      linarith
  let proj : (↥(Finset.univ : Finset ι) → β) → (ι → β) := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
  have hcomp : (fun ω (i : ι) ↦ B i ω) = proj ∘ (fun ω (i : ↥(Finset.univ : Finset ι)) ↦ B i.1 ω) :=
    rfl
  have hle := qaryCondEntropy_comp_left_le F proj
    (fun ω (i : ↥(Finset.univ : Finset ι)) ↦ B i.1 ω) V P
  have hnn := qaryCondEntropy_nonneg F (fun ω (i : ι) ↦ B i ω) V P
  have huniv := hS Finset.univ
  rw [← hcomp, huniv] at hle
  linarith

/-- Submodularity of conditional tuple entropy:
$H_q(A_{S \cup T} \mid C) + H_q(A_{S \cap T} \mid C) \le H_q(A_S \mid C) + H_q(A_T \mid C)$. -/
theorem qaryCondEntropy_subTuple_submodular {N : ℕ} (A : Fin N → Ω → α) (C : Ω → Z) (P : Measure Ω)
    [IsProbabilityMeasure P] (S T : Finset (Fin N)) :
    qaryCondEntropy F (subTuple A (S ∪ T)) C P + qaryCondEntropy F (subTuple A (S ∩ T)) C P ≤
      qaryCondEntropy F (subTuple A S) C P + qaryCondEntropy F (subTuple A T) C P := by
  let pSI : (↥S → α) → (↥(S ∩ T) → α) :=
    fun f i ↦ f ⟨i.1, (Finset.mem_inter.mp i.2).1⟩
  let pTI : (↥T → α) → (↥(S ∩ T) → α) :=
    fun f i ↦ f ⟨i.1, (Finset.mem_inter.mp i.2).2⟩
  let mST : (↥S → α) × (↥T → α) → (↥(S ∪ T) → α) :=
    fun p i ↦ if hS : i.1 ∈ S then p.1 ⟨i.1, hS⟩
      else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hS⟩
  have hmST : subTuple A (S ∪ T) = mST ∘ fun ω ↦ (subTuple A S ω, subTuple A T ω) := by
    funext ω i; dsimp [mST, subTuple]; split_ifs <;> rfl
  have hU_le : qaryCondEntropy F (subTuple A (S ∪ T)) C P ≤
      qaryCondEntropy F (fun ω ↦ (subTuple A S ω, subTuple A T ω)) C P := by
    rw [hmST]
    exact qaryCondEntropy_comp_left_le F mST (fun ω ↦ (subTuple A S ω, subTuple A T ω)) C P
  have hSI_det : qaryCondEntropy F (subTuple A (S ∩ T)) (fun ω ↦ (subTuple A S ω, C ω)) P = 0 := by
    change qaryCondEntropy F ((pSI ∘ Prod.fst) ∘ fun ω ↦ (subTuple A S ω, C ω))
      (fun ω ↦ (subTuple A S ω, C ω)) P = 0
    exact qaryCondEntropy_comp_self F (pSI ∘ Prod.fst) (fun ω ↦ (subTuple A S ω, C ω)) P
  have hS_decomp : qaryCondEntropy F (subTuple A S) C P =
      qaryCondEntropy F (subTuple A (S ∩ T)) C P +
        qaryCondEntropy F (subTuple A S) (fun ω ↦ (subTuple A (S ∩ T) ω, C ω)) P := by
    have h1 := qaryCondEntropy_prod_left F (subTuple A S) (subTuple A (S ∩ T)) C P
    have h2 := qaryCondEntropy_prod_left_swap F (subTuple A S) (subTuple A (S ∩ T)) C P
    linarith
  have hST_decomp := qaryCondEntropy_prod_left F (subTuple A S) (subTuple A T) C P
  have hssa : qaryCondEntropy F (subTuple A S) (fun ω ↦ (subTuple A T ω, C ω)) P ≤
      qaryCondEntropy F (subTuple A S) (fun ω ↦ (subTuple A (S ∩ T) ω, C ω)) P := by
    let g : (↥T → α) × Z → (↥(S ∩ T) → α) × Z := fun p ↦ (pTI p.1, p.2)
    exact qaryCondEntropy_le_comp_right F (subTuple A S) (fun ω ↦ (subTuple A T ω, C ω)) g P
  linarith

/-- The set function $S \mapsto H_q(A_S \mid C)$ is a polymatroid rank function on
$\mathrm{Finset}(\mathrm{Fin}\;N)$. -/
theorem isPolymatroidRank_qaryCondEntropy_subTuple {N : ℕ} (A : Fin N → Ω → α) (C : Ω → Z)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsPolymatroidRank (fun S : Finset (Fin N) ↦ qaryCondEntropy F (subTuple A S) C P) :=
  ⟨qaryCondEntropy_subTuple_empty F A C P,
    fun _ _ hST ↦ qaryCondEntropy_subTuple_mono F A C P hST,
    qaryCondEntropy_subTuple_submodular F A C P⟩

/-- Full-tuple equivalence $H_q(A_{\mathrm{univ}} \mid C) = H_q(A \mid C)$. -/
theorem qaryCondEntropy_subTuple_univ {N : ℕ} (A : Fin N → Ω → α) (C : Ω → Z) (P : Measure Ω) :
    qaryCondEntropy F (subTuple A Finset.univ) C P =
      qaryCondEntropy F (fun ω n ↦ A n ω) C P := by
  let e : (↥(Finset.univ : Finset (Fin N)) → α) ≃ᵐ (Fin N → α) :=
    ⟨⟨fun f n ↦ f ⟨n, Finset.mem_univ n⟩, fun g i ↦ g i.1, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Measurable.of_discrete, Measurable.of_discrete⟩
  exact (qaryCondEntropy_comp_equiv_left F e (subTuple A Finset.univ) C P).symm

/-- **Conditional Han's inequality** (Eq. (35) in Lemma 4): for any $1 \le E \le N$,
$$\sum_{\mathcal{E} \subseteq [1:N],\, |\mathcal{E}| = E} H_q(A_{\mathcal{E}} \mid C)
  \ge \frac{E}{N} \binom{N}{E} H_q(A_{[1:N]} \mid C).$$ -/
theorem han_inequality_qaryCondEntropy {N E : ℕ} (hE : 1 ≤ E) (hEN : E ≤ N)
    (A : Fin N → Ω → α) (C : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P] :
    ((E : ℝ) / (N : ℝ)) * (Nat.choose N E : ℝ) *
        qaryCondEntropy F (fun ω n ↦ A n ω) C P ≤
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard E,
        qaryCondEntropy F (subTuple A S) C P := by
  have hN_pos : 0 < N := lt_of_lt_of_le hE hEN
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hN_pos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hchoose_pos : (0 : ℝ) < (Nat.choose N E : ℝ) := by
    exact_mod_cast Nat.choose_pos hEN
  have hpoly := isPolymatroidRank_qaryCondEntropy_subTuple F A C P
  have hanti := hpoly.polymatroidSubsetAvg_anti hE (by simpa using hEN) le_rfl
  rw [polymatroidSubsetAvg_card, Fintype.card_fin, qaryCondEntropy_subTuple_univ] at hanti
  rw [polymatroidSubsetAvg_def] at hanti
  rw [Fintype.card_fin, ← Finset.sum_div, div_div] at hanti
  have h2 := (div_le_div_iff₀ hN_pos' (mul_pos hE_pos hchoose_pos)).mp hanti
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hN_pos']
  linarith

/-- Component projection lower bound (Eq. (18) in Lemma 1):
$|S| \cdot H_q(A_S \mid C) \ge \sum_{n \in S} H_q(A_n \mid C)$. -/
theorem card_mul_qaryCondEntropy_subTuple_ge_sum {N : ℕ} (A : Fin N → Ω → α) (C : Ω → Z)
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Finset (Fin N)) :
    (∑ n ∈ S, qaryCondEntropy F (A n) C P) ≤
      (S.card : ℝ) * qaryCondEntropy F (subTuple A S) C P := by
  have hle : ∀ n ∈ S, qaryCondEntropy F (A n) C P ≤ qaryCondEntropy F (subTuple A S) C P := by
    intro n hn
    let proj : (↥S → α) → α := fun f ↦ f ⟨n, hn⟩
    change qaryCondEntropy F (proj ∘ subTuple A S) C P ≤ qaryCondEntropy F (subTuple A S) C P
    exact qaryCondEntropy_comp_left_le F proj (subTuple A S) C P
  calc
    (∑ n ∈ S, qaryCondEntropy F (A n) C P)
      ≤ ∑ _n ∈ S, qaryCondEntropy F (subTuple A S) C P := Finset.sum_le_sum hle
    _ = (S.card : ℝ) * qaryCondEntropy F (subTuple A S) C P := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- Subadditivity of conditional tuple entropy across components:
$H_q(A_S \mid C) \le \sum_{n \in S} H_q(A_n \mid C)$. -/
theorem qaryCondEntropy_subTuple_le_sum {N : ℕ} (A : Fin N → Ω → α) (C : Ω → Z)
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Finset (Fin N)) :
    qaryCondEntropy F (subTuple A S) C P ≤ ∑ n ∈ S, qaryCondEntropy F (A n) C P := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    let g : α × (↥s → α) → (↥(insert a s) → α) :=
      fun p i ↦ if h : i.1 = a then p.1 else p.2 ⟨i.1, Finset.mem_of_mem_insert_of_ne i.2 h⟩
    have hcomp : subTuple A (insert a s) = g ∘ fun ω ↦ (A a ω, subTuple A s ω) := by
      funext ω i; dsimp [g, subTuple]; split_ifs with h
      · rw [h]
      · rfl
    have h1 : qaryCondEntropy F (subTuple A (insert a s)) C P ≤
        qaryCondEntropy F (fun ω ↦ (A a ω, subTuple A s ω)) C P := by
      rw [hcomp]
      exact qaryCondEntropy_comp_left_le F g (fun ω ↦ (A a ω, subTuple A s ω)) C P
    have h2 := qaryCondEntropy_prod_left F (A a) (subTuple A s) C P
    have h3 := qaryCondEntropy_prod_right_le F (A a) (subTuple A s) C P
    linarith

end SubsetPolymatroid

end Papers.arxiv_2212_05914
