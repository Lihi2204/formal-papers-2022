module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Simon Lacoste-Julien,
   Nicolas Loizou, "Dynamics of SGD with Stochastic Polyak Stepsizes: Truly Adaptive Variants
   and Convergence to Exact Solution", arXiv:2205.04583, https://arxiv.org/abs/2205.04583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.PolyakStepsize
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Optimization.FirstOrder.Katyusha
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Finite-Sum Objectives, Mini-Batch Discrepancy Measures, and Product Space Preliminaries

This module defines the finite-sum optimization objective, mini-batch averages, interpolation
discrepancy measures, smoothness/strong-convexity self-bounding lemmas, and the canonical infinite
product probability space for independent uniform mini-batch sampling used throughout the
formalization of `arXiv:2205.04583`.

## Main declarations

* `Papers.arxiv_2205_04583.batchObj`, `Papers.arxiv_2205_04583.batchGrad`,
  `Papers.arxiv_2205_04583.fullObj`, `Papers.arxiv_2205_04583.fullGrad`,
  `Papers.arxiv_2205_04583.batchFinset`: mini-batch and full-batch empirical objectives and
  gradients over `Fin n`.
* `Papers.arxiv_2205_04583.sigmaSq`, `Papers.arxiv_2205_04583.sigmaHatSq`,
  `Papers.arxiv_2205_04583.sigmaHatMaxSq`: mini-batch interpolation discrepancy measures and
  antitonicity in the batch size (`Papers.arxiv_2205_04583.sigmaSq_antitone`).
* `Papers.arxiv_2205_04583.sub_iInf_bounds_of_strongConvexOn_of_hasLipschitzGrad`,
  `Papers.arxiv_2205_04583.sub_iInf_div_norm_sq_bounds`: gradient self-bounding and strong
  convexity lower/upper bounds for smooth objectives.
* `Papers.arxiv_2205_04583.uniformBatchMeasure`, `Papers.arxiv_2205_04583.iidBatchMeasure`,
  `Papers.arxiv_2205_04583.dependsOnlyBefore`,
  `Papers.arxiv_2205_04583.integral_iidBatchMeasure_step`: infinite product measure for
  independent uniform mini-batch sequences and one-step tower expectation identity.

## Source correspondence

* , , , ,
  ,  in
  `neurips_2022.tex` (`arXiv:2205.04583v1`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2205_04583

/-! ### Finite-sum and mini-batch objectives and gradients -/

section BatchObjDefs

variable {H : Type*} {n : ℕ}

/-- Mini-batch empirical objective `f_S(x) = |S|⁻¹ ∑_{i ∈ S} f_i(x)`. -/
noncomputable def batchObj (f : Fin n → H → ℝ) (S : Finset (Fin n)) (x : H) : ℝ :=
  (#S : ℝ)⁻¹ * ∑ i ∈ S, f i x

/-- Defining formula for `Papers.arxiv_2205_04583.batchObj`. -/
theorem batchObj_def (f : Fin n → H → ℝ) (S : Finset (Fin n)) (x : H) :
    batchObj f S x = (#S : ℝ)⁻¹ * ∑ i ∈ S, f i x := rfl

@[simp, grind =]
theorem batchObj_empty (f : Fin n → H → ℝ) (x : H) :
    batchObj f ∅ x = 0 := by
  simp [batchObj_def]

@[simp, grind =]
theorem batchObj_singleton (f : Fin n → H → ℝ) (i : Fin n) (x : H) :
    batchObj f {i} x = f i x := by
  simp [batchObj_def]

/-- Full-batch finite-sum objective `f(x) = n⁻¹ ∑_{i=1}^n f_i(x)`. -/
noncomputable def fullObj (f : Fin n → H → ℝ) (x : H) : ℝ :=
  batchObj f Finset.univ x

/-- Defining formula for `Papers.arxiv_2205_04583.fullObj`. -/
theorem fullObj_def (f : Fin n → H → ℝ) (x : H) :
    fullObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := by
  rw [fullObj, batchObj_def, Finset.card_univ, Fintype.card_fin]

@[simp, grind =]
theorem batchObj_univ (f : Fin n → H → ℝ) (x : H) :
    batchObj f Finset.univ x = fullObj f x := rfl

/-- Collection of all `B`-element subsets of `Fin n`. -/
def batchFinset (n B : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard B

/-- Defining formula for `Papers.arxiv_2205_04583.batchFinset`. -/
theorem batchFinset_def (n B : ℕ) :
    batchFinset n B = (Finset.univ : Finset (Fin n)).powersetCard B := rfl

@[simp, grind =]
theorem mem_batchFinset {n B : ℕ} {S : Finset (Fin n)} :
    S ∈ batchFinset n B ↔ S.card = B := by
  simp [batchFinset]

/-- Cardinality of `batchFinset n B` equals `Nat.choose n B`. -/
@[simp, grind =]
theorem card_batchFinset (n B : ℕ) :
    (batchFinset n B).card = Nat.choose n B := by
  simp [batchFinset]

/-- Nonemptiness of `batchFinset n B` whenever `B ≤ n`. -/
theorem nonempty_batchFinset {n B : ℕ} (hB : B ≤ n) :
    (batchFinset n B).Nonempty := by
  rw [← Finset.card_pos, card_batchFinset]
  exact Nat.choose_pos hB

/-- Every element of `batchFinset n B` is nonempty when `1 ≤ B`. -/
theorem nonempty_of_mem_batchFinset {n B : ℕ} (hB : 1 ≤ B) {S : Finset (Fin n)}
    (hS : S ∈ batchFinset n B) : S.Nonempty :=
  Finset.card_pos.mp (by rw [mem_batchFinset.mp hS]; omega)

/-- Unbiasedness of uniform without-replacement mini-batch objective evaluation. -/
theorem batchObj_powersetCard_eq (f : Fin n → H → ℝ) {B : ℕ} (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (x : H) :
    (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, batchObj f S x = fullObj f x := by
  have h := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin n))) (b := B) hB1 (by simpa using hBn)
    (fun i ↦ f i x)
  have hL : ∀ S : Finset (Fin n),
      ProbabilityTheory.miniBatchAvg (fun i ↦ f i x) S = batchObj f S x := fun S ↦ by
    rw [ProbabilityTheory.miniBatchAvg_def, smul_eq_mul, batchObj_def]
  have hR : batchObj f Finset.univ x = fullObj f x := batchObj_univ f x
  simpa only [batchFinset_def, smul_eq_mul, hL, hR, Finset.card_univ, Fintype.card_fin] using h

end BatchObjDefs

section BatchGradDefs

variable {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}

/-- Mini-batch empirical gradient `∇f_S(x) = |S|⁻¹ ∑_{i ∈ S} ∇f_i(x)`. -/
noncomputable def batchGrad (g : Fin n → H → H) (S : Finset (Fin n)) (x : H) : H :=
  ProbabilityTheory.miniBatchAvg (fun i ↦ g i x) S

/-- Defining formula for `Papers.arxiv_2205_04583.batchGrad`. -/
theorem batchGrad_def (g : Fin n → H → H) (S : Finset (Fin n)) (x : H) :
    batchGrad g S x = (#S : ℝ)⁻¹ • ∑ i ∈ S, g i x := by
  rw [batchGrad, ProbabilityTheory.miniBatchAvg_def]

@[simp, grind =]
theorem batchGrad_empty (g : Fin n → H → H) (x : H) :
    batchGrad g ∅ x = 0 := by
  simp [batchGrad]

@[simp, grind =]
theorem batchGrad_singleton (g : Fin n → H → H) (i : Fin n) (x : H) :
    batchGrad g {i} x = g i x := by
  simp [batchGrad]

/-- Full-batch finite-sum gradient `∇f(x) = n⁻¹ ∑_{i=1}^n ∇f_i(x)`. -/
noncomputable def fullGrad (g : Fin n → H → H) (x : H) : H :=
  batchGrad g Finset.univ x

/-- Defining formula for `Papers.arxiv_2205_04583.fullGrad`. -/
theorem fullGrad_def (g : Fin n → H → H) (x : H) :
    fullGrad g x = (n : ℝ)⁻¹ • ∑ i : Fin n, g i x := by
  rw [fullGrad, batchGrad_def, Finset.card_univ, Fintype.card_fin]

@[simp, grind =]
theorem batchGrad_univ (g : Fin n → H → H) (x : H) :
    batchGrad g Finset.univ x = fullGrad g x := rfl

/-- Unbiasedness of uniform without-replacement mini-batch gradient evaluation. -/
theorem batchGrad_powersetCard_eq (g : Fin n → H → H) {B : ℕ} (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (x : H) :
    (Nat.choose n B : ℝ)⁻¹ • ∑ S ∈ batchFinset n B, batchGrad g S x = fullGrad g x := by
  have h := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin n))) (b := B) hB1 (by simpa using hBn)
    (fun i ↦ g i x)
  simpa [batchGrad, fullGrad, batchFinset] using h

end BatchGradDefs

section BatchInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- Unbiasedness of inner products against uniform without-replacement mini-batch gradients. -/
theorem inner_batchGrad_powersetCard_eq (g : Fin n → H → H) {B : ℕ} (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (x y : H) :
    (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, ⟪batchGrad g S x, y⟫_ℝ =
      ⟪fullGrad g x, y⟫_ℝ := by
  rw [← sum_inner, ← real_inner_smul_left, batchGrad_powersetCard_eq g hB1 hBn x]

end BatchInner

/-! ### Mini-batch interpolation discrepancy measures and antitonicity -/

section DiscrepancyMeasures

variable {H : Type*} {n : ℕ}

/-- Exact mini-batch interpolation discrepancy `σ_B^2 = E_S[f_S(x^*) - inf_x f_S(x)]`. -/
noncomputable def sigmaSq (f : Fin n → H → ℝ) (xStar : H) (B : ℕ) : ℝ :=
  (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, (batchObj f S xStar - iInf (batchObj f S))

/-- Defining formula for `Papers.arxiv_2205_04583.sigmaSq`. -/
theorem sigmaSq_def (f : Fin n → H → ℝ) (xStar : H) (B : ℕ) :
    sigmaSq f xStar B =
      (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, (batchObj f S xStar - iInf (batchObj f S)) :=
  rfl

/-- Equivalent form `σ_B^2 = f(x^*) - E_S[inf_x f_S(x)]` for `1 ≤ B ≤ n`. -/
theorem sigmaSq_eq_sub (f : Fin n → H → ℝ) (xStar : H) {B : ℕ} (hB1 : 1 ≤ B) (hBn : B ≤ n) :
    sigmaSq f xStar B =
      fullObj f xStar - (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, iInf (batchObj f S) := by
  rw [sigmaSq_def, Finset.sum_sub_distrib, mul_sub, batchObj_powersetCard_eq f hB1 hBn xStar]

/-- Nonnegativity of `σ_B^2` when every mini-batch objective is bounded below. -/
theorem sigmaSq_nonneg (f : Fin n → H → ℝ) (xStar : H) (B : ℕ)
    (hbdd : ∀ S ∈ batchFinset n B, BddBelow (Set.range (batchObj f S))) :
    0 ≤ sigmaSq f xStar B := by
  rw [sigmaSq_def]
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun S hS ↦ ?_)
  exact sub_nonneg.2 (ciInf_le (hbdd S hS) xStar)

/-- Under interpolation (`∀ S, IsMinOn (batchObj f S) univ xStar`), `σ_B^2 = 0`. -/
theorem sigmaSq_eq_zero_of_interpolated [Nonempty H] (f : Fin n → H → ℝ) (xStar : H) (B : ℕ)
    (hint : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar) :
    sigmaSq f xStar B = 0 := by
  rw [sigmaSq_def]
  have hzero : ∀ S ∈ batchFinset n B, batchObj f S xStar - iInf (batchObj f S) = 0 := by
    intro S hS
    have hbdd : BddBelow (Set.range (batchObj f S)) :=
      ⟨batchObj f S xStar, Set.forall_mem_range.2 fun y ↦ hint S hS (mem_univ y)⟩
    have heq : iInf (batchObj f S) = batchObj f S xStar :=
      le_antisymm (ciInf_le hbdd xStar) (le_ciInf fun y ↦ hint S hS (mem_univ y))
    rw [heq, sub_self]
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma sum_subset_powersetCard_eq {α : Type*}
    (S : Finset α) {B : ℕ} (hBS : B + 1 ≤ S.card) (v : Finset α → ℝ) :
    ∑ T ∈ S.powersetCard B, v T =
      ((S.card - B : ℕ) : ℝ)⁻¹ *
        ∑ U ∈ S.powersetCard (B + 1), ∑ T ∈ U.powersetCard B, v T := by
  classical
  have hsub : ∀ U ∈ S.powersetCard (B + 1),
      ∑ T ∈ U.powersetCard B, v T = ∑ T ∈ S.powersetCard B, if T ⊆ U then v T else 0 := by
    intro U hU
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    have hUS := (Finset.mem_powersetCard.1 hU).1
    exact ⟨fun ⟨hTU, hTB⟩ ↦ ⟨⟨hTU.trans hUS, hTB⟩, hTU⟩, fun ⟨⟨_, hTB⟩, hTU⟩ ↦ ⟨hTU, hTB⟩⟩
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hTS := (Finset.mem_powersetCard.1 hT).1
  have hTB := (Finset.mem_powersetCard.1 hT).2
  have hfilt : ((S.powersetCard (B + 1)).filter (T ⊆ ·)).card = S.card - B := by
    rw [Finset.card_filter_powersetCard_subset T S (B + 1) hTS (by omega), hTB,
      show B + 1 - B = 1 by omega, Nat.choose_one_right]
  rw [hfilt]
  have hne : ((S.card - B : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

private lemma batchObj_eq_avg_powersetCard (f : Fin n → H → ℝ) {U : Finset (Fin n)} {B : ℕ}
    (hB1 : 1 ≤ B) (hBU : B ≤ U.card) (x : H) :
    batchObj f U x =
      (Nat.choose U.card B : ℝ)⁻¹ * ∑ T ∈ U.powersetCard B, batchObj f T x := by
  have h := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := U) (b := B) hB1 hBU (fun i ↦ f i x)
  have hL : ∀ T : Finset (Fin n),
      ProbabilityTheory.miniBatchAvg (fun i ↦ f i x) T = batchObj f T x := fun T ↦ by
    rw [ProbabilityTheory.miniBatchAvg_def, smul_eq_mul, batchObj_def]
  simpa only [smul_eq_mul, hL] using h.symm

/-- One-step antitonicity `σ_{B+1}^2 ≤ σ_B^2` for `1 ≤ B` and `B + 1 ≤ n`. -/
theorem sigmaSq_antitone_succ [Nonempty H] (f : Fin n → H → ℝ) (xStar : H) {B : ℕ} (hB1 : 1 ≤ B)
    (hBn : B + 1 ≤ n)
    (hbdd : ∀ T ∈ batchFinset n B, BddBelow (Set.range (batchObj f T))) :
    sigmaSq f xStar (B + 1) ≤ sigmaSq f xStar B := by
  have hinf_le : ∀ U ∈ batchFinset n (B + 1),
      ((B + 1 : ℕ) : ℝ)⁻¹ * ∑ T ∈ U.powersetCard B, iInf (batchObj f T) ≤
        iInf (batchObj f U) := by
    intro U hU
    have hUcard : U.card = B + 1 := mem_batchFinset.1 hU
    refine le_ciInf fun x ↦ ?_
    rw [batchObj_eq_avg_powersetCard f hB1 (by omega) x, hUcard, Nat.choose_succ_self_right,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    have hTS : T ∈ batchFinset n B :=
      mem_batchFinset.2 (Finset.mem_powersetCard.1 hT).2
    exact mul_le_mul_of_nonneg_left (ciInf_le (hbdd T hTS) x)
      (inv_nonneg.2 (Nat.cast_nonneg _))
  have hsum_inf : (Nat.choose n B : ℝ)⁻¹ * ∑ T ∈ batchFinset n B, iInf (batchObj f T) ≤
      (Nat.choose n (B + 1) : ℝ)⁻¹ * ∑ U ∈ batchFinset n (B + 1), iInf (batchObj f U) := by
    have hdecomp := sum_subset_powersetCard_eq
      (Finset.univ : Finset (Fin n)) (by simpa using hBn) (fun T ↦ iInf (batchObj f T))
    simp only [Finset.card_univ, Fintype.card_fin] at hdecomp
    rw [← batchFinset_def, ← batchFinset_def] at hdecomp
    have hchoose : (Nat.choose n B : ℝ) * ((n - B : ℕ) : ℝ) =
        (Nat.choose n (B + 1) : ℝ) * ((B + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.choose_succ_right_eq n B).symm
    have hch_pos : (0 : ℝ) < (Nat.choose n (B + 1) : ℝ) :=
      Nat.cast_pos.2 (Nat.choose_pos hBn)
    have hpre : (Nat.choose n B : ℝ)⁻¹ * ∑ T ∈ batchFinset n B, iInf (batchObj f T) =
        (Nat.choose n (B + 1) : ℝ)⁻¹ * ∑ U ∈ batchFinset n (B + 1),
          ((B + 1 : ℕ) : ℝ)⁻¹ * ∑ T ∈ U.powersetCard B, iInf (batchObj f T) := by
      rw [hdecomp, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [← mul_inv, hchoose, mul_inv, mul_comm ((Nat.choose n (B + 1) : ℝ)⁻¹)]
    rw [hpre]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinf_le) (inv_nonneg.2 hch_pos.le)
  rw [sigmaSq_eq_sub f xStar hB1 (by omega), sigmaSq_eq_sub f xStar (by omega) hBn]
  exact sub_le_sub_left hsum_inf (fullObj f xStar)

/-- Antitonicity of `σ_B^2` in the batch size: if `1 ≤ B₁ ≤ B₂ ≤ n`, then `σ_{B₂}^2 ≤ σ_{B₁}^2`. -/
theorem sigmaSq_antitone [Nonempty H] (f : Fin n → H → ℝ) (xStar : H) {B₁ B₂ : ℕ} (hB1 : 1 ≤ B₁)
    (hB12 : B₁ ≤ B₂) (hB2n : B₂ ≤ n)
    (hbdd : ∀ B, 1 ≤ B → B ≤ n → ∀ S ∈ batchFinset n B, BddBelow (Set.range (batchObj f S))) :
    sigmaSq f xStar B₂ ≤ sigmaSq f xStar B₁ := by
  induction B₂, hB12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (sigmaSq_antitone_succ f xStar (by omega) hB2n
      (hbdd k (by omega) (by omega))).trans (ih (by omega))

/-- Lower-bound interpolation discrepancy `σ̂_B^2 = E_S[f_S(x^*) - ℓ_S^*]`. -/
noncomputable def sigmaHatSq (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (xStar : H)
    (B : ℕ) : ℝ :=
  (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, (batchObj f S xStar - lStar S)

/-- Defining formula for `Papers.arxiv_2205_04583.sigmaHatSq`. -/
theorem sigmaHatSq_def (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (xStar : H) (B : ℕ) :
    sigmaHatSq f lStar xStar B =
      (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, (batchObj f S xStar - lStar S) :=
  rfl

/-- Equivalent form `σ̂_B^2 = f(x^*) - E_S[ℓ_S^*]` for `1 ≤ B ≤ n`. -/
theorem sigmaHatSq_eq_sub (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (xStar : H)
    {B : ℕ} (hB1 : 1 ≤ B) (hBn : B ≤ n) :
    sigmaHatSq f lStar xStar B =
      fullObj f xStar - (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, lStar S := by
  rw [sigmaHatSq_def, Finset.sum_sub_distrib, mul_sub, batchObj_powersetCard_eq f hB1 hBn xStar]

/-- Nonnegativity of `σ̂_B^2` whenever `ℓ_S^* ≤ f_S(x^*)` on all `B`-batches. -/
theorem sigmaHatSq_nonneg (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (xStar : H) (B : ℕ)
    (hl : ∀ S ∈ batchFinset n B, lStar S ≤ batchObj f S xStar) :
    0 ≤ sigmaHatSq f lStar xStar B := by
  rw [sigmaHatSq_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun S hS ↦ sub_nonneg.2 (hl S hS))

/-- When `ℓ_S^* = 0` for all `S` and `1 ≤ B ≤ n`, `σ̂_B^2 = f(x^*)`. -/
@[simp, grind =]
theorem sigmaHatSq_zero_lStar (f : Fin n → H → ℝ) (xStar : H) {B : ℕ}
    (hB1 : 1 ≤ B) (hBn : B ≤ n) :
    sigmaHatSq f (fun _ ↦ 0) xStar B = fullObj f xStar := by
  rw [sigmaHatSq_eq_sub f _ xStar hB1 hBn]
  simp

/-- Comparison `σ_B^2 ≤ σ̂_B^2` whenever `ℓ_S^* ≤ inf_x f_S(x)` on all `B`-batches. -/
theorem sigmaSq_le_sigmaHatSq (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (xStar : H)
    (B : ℕ) (hl : ∀ S ∈ batchFinset n B, lStar S ≤ iInf (batchObj f S)) :
    sigmaSq f xStar B ≤ sigmaHatSq f lStar xStar B := by
  rw [sigmaSq_def, sigmaHatSq_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS ↦ ?_)
    (inv_nonneg.2 (Nat.cast_nonneg _))
  linarith [hl S hS]

/-- Worst-case mini-batch suboptimality gap `σ̂_{B,max}^2 = max_{|S|=B} (f_S(x^*) - ℓ_S^*)`. -/
noncomputable def sigmaHatMaxSq (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (xStar : H)
    (B : ℕ) : ℝ :=
  if h : (batchFinset n B).Nonempty then
    (batchFinset n B).sup' h (fun S ↦ batchObj f S xStar - lStar S)
  else 0

/-- Defining formula for `Papers.arxiv_2205_04583.sigmaHatMaxSq`. -/
theorem sigmaHatMaxSq_def (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (xStar : H)
    {B : ℕ} (hB : B ≤ n) :
    sigmaHatMaxSq f lStar xStar B =
      (batchFinset n B).sup' (nonempty_batchFinset hB) (fun S ↦ batchObj f S xStar - lStar S) := by
  rw [sigmaHatMaxSq, dite_eq_left (nonempty_batchFinset hB)]

/-- Every `B`-batch gap `f_S(x^*) - ℓ_S^*` is bounded above by `σ̂_{B,max}^2`. -/
theorem sub_le_sigmaHatMaxSq (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (xStar : H)
    {B : ℕ} (hB : B ≤ n) {S : Finset (Fin n)} (hS : S ∈ batchFinset n B) :
    batchObj f S xStar - lStar S ≤ sigmaHatMaxSq f lStar xStar B := by
  rw [sigmaHatMaxSq_def f lStar xStar hB]
  exact Finset.le_sup' (fun T ↦ batchObj f T xStar - lStar T) hS

/-- Nonnegativity of `σ̂_{B,max}^2` when `B ≤ n` and `ℓ_S^* ≤ f_S(x^*)`. -/
theorem sigmaHatMaxSq_nonneg (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ) (xStar : H)
    {B : ℕ} (hB : B ≤ n) (hl : ∀ S ∈ batchFinset n B, lStar S ≤ batchObj f S xStar) :
    0 ≤ sigmaHatMaxSq f lStar xStar B := by
  obtain ⟨S, hS⟩ := nonempty_batchFinset hB
  exact (sub_nonneg.2 (hl S hS)).trans (sub_le_sigmaHatMaxSq f lStar xStar hB hS)

/-- Average-to-maximum inequality `σ̂_B^2 ≤ σ̂_{B,max}^2` for `B ≤ n`. -/
theorem sigmaHatSq_le_sigmaHatMaxSq (f : Fin n → H → ℝ) (lStar : Finset (Fin n) → ℝ)
    (xStar : H) {B : ℕ} (hB : B ≤ n) :
    sigmaHatSq f lStar xStar B ≤ sigmaHatMaxSq f lStar xStar B := by
  rw [sigmaHatSq_def]
  have hpos : (0 : ℝ) < (Nat.choose n B : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hB)
  rw [inv_mul_le_iff₀ hpos]
  have hsum : ∑ S ∈ batchFinset n B, (batchObj f S xStar - lStar S) ≤
      ∑ _ ∈ batchFinset n B, sigmaHatMaxSq f lStar xStar B :=
    Finset.sum_le_sum fun S hS ↦ sub_le_sigmaHatMaxSq f lStar xStar hB hS
  refine hsum.trans_eq ?_
  rw [Finset.sum_const, card_batchFinset, nsmul_eq_mul]

end DiscrepancyMeasures

/-! ### Convexity, smoothness, and Appendix B gradient bounds -/

section SmoothAndConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- Any mini-batch average of convex functions is convex on `Set.univ`. -/
theorem convexOn_univ_batchObj (f : Fin n → H → ℝ) (S : Finset (Fin n))
    (hf : ∀ i ∈ S, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (batchObj f S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [batchObj_def, smul_eq_mul]
  have hinv : (0 : ℝ) ≤ (#S : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hsum : ∑ i ∈ S, f i (a • x + b • y) ≤
      ∑ i ∈ S, (a * f i x + b * f i y) :=
    Finset.sum_le_sum fun i hi ↦ (hf i hi).2 (mem_univ x) (mem_univ y) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hsum hinv
  refine hmul.trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The full finite-sum objective `fullObj f` is convex on `Set.univ` when all `f_i` are convex. -/
theorem convexOn_univ_fullObj (f : Fin n → H → ℝ) (hf : ∀ i : Fin n, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fullObj f) :=
  convexOn_univ_batchObj f Finset.univ fun i _ ↦ hf i

/-- Any nonempty mini-batch average of `μ`-strongly convex functions is `μ`-strongly convex. -/
theorem strongConvexOn_univ_batchObj (f : Fin n → H → ℝ) {S : Finset (Fin n)} (hS : S.Nonempty)
    {μ : ℝ} (hf : ∀ i ∈ S, StrongConvexOn univ μ (f i)) :
    StrongConvexOn univ μ (batchObj f S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [batchObj_def, smul_eq_mul]
  have hinv : (0 : ℝ) ≤ (#S : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hcard : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.card_ne_zero
  have hsum : ∑ i ∈ S, f i (a • x + b • y) ≤
      ∑ i ∈ S, (a * f i x + b * f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) :=
    Finset.sum_le_sum fun i hi ↦ (hf i hi).2 (mem_univ x) (mem_univ y) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hsum hinv
  refine hmul.trans_eq ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  field_simp

/-- The full finite-sum objective `fullObj f` is `μ`-strongly convex when `0 < n`. -/
theorem strongConvexOn_univ_fullObj (hn : 0 < n) (f : Fin n → H → ℝ) {μ : ℝ}
    (hf : ∀ i : Fin n, StrongConvexOn univ μ (f i)) :
    StrongConvexOn univ μ (fullObj f) :=
  strongConvexOn_univ_batchObj f
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ ↦ hf i)

/-- Fréchet differentiability of `batchObj f S` with gradient `batchGrad g S`. -/
theorem hasFDerivAt_batchObj (f : Fin n → H → ℝ) (g : Fin n → H → H) (S : Finset (Fin n))
    (x : H) (hf : ∀ i ∈ S, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) :
    HasFDerivAt (batchObj f S) (innerSL ℝ (batchGrad g S x)) x := by
  have hsum := HasFDerivAt.sum fun i (hi : i ∈ S) ↦ hf i hi
  refine ((hsum.const_smul (#S : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ by simp [batchObj_def])
  ext v
  simp [batchGrad_def]

/-- Any nonempty mini-batch average of `L`-smooth functions is `L`-smooth. -/
theorem hasLipschitzGrad_batchObj (f : Fin n → H → ℝ) (g : Fin n → H → H)
    {S : Finset (Fin n)} (hS : S.Nonempty) {L : ℝ}
    (hsmooth : ∀ i ∈ S, TauCeti.HasLipschitzGrad L (f i) (g i)) :
    TauCeti.HasLipschitzGrad L (batchObj f S) (batchGrad g S) := by
  obtain ⟨i₀, hi₀⟩ := hS
  have hcard : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.2 (Finset.Nonempty.card_pos ⟨i₀, hi₀⟩)
  refine ⟨(hsmooth i₀ hi₀).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact hasFDerivAt_batchObj f g S x fun i hi ↦ (hsmooth i hi).hasFDerivAt x
  · rw [batchGrad_def, batchGrad_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hcard.le)]
    have hsum : ‖∑ i ∈ S, (g i x - g i y)‖ ≤ (#S : ℝ) * (L * ‖x - y‖) :=
      (norm_sum_le S _).trans ((Finset.sum_le_sum fun i hi ↦
        (hsmooth i hi).lipschitz x y).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard.le)).trans_eq
      (by field_simp [hcard.ne'])

/-- The full finite-sum objective `fullObj f` is `L`-smooth when `0 < n`. -/
theorem hasLipschitzGrad_fullObj (hn : 0 < n) (f : Fin n → H → ℝ) (g : Fin n → H → H)
    {L : ℝ} (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) :
    TauCeti.HasLipschitzGrad L (fullObj f) (fullGrad g) :=
  hasLipschitzGrad_batchObj f g ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ ↦ hsmooth i)

variable [CompleteSpace H]

/-- Existence and uniqueness of the global minimizer of a `μ`-strongly convex (`0 < μ`),
`L`-smooth function on any complete real inner product space `H`. -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad {g : H → ℝ} {gradG : H → H}
    {μ L : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn univ μ g)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradG) :
    ∃! xMin : H, IsMinOn g univ xMin := by
  let f1 : Fin 1 → H → ℝ := fun _ ↦ g
  let g1 : Fin 1 → H → H := fun _ ↦ gradG
  have hobj_eq : TauCeti.finiteSumObj f1 = g := by
    ext x; simp [TauCeti.finiteSumObj_def, f1]
  have hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f1) := by
    simpa [hobj_eq] using hstrong
  obtain ⟨xMin, hxMin, huniq⟩ := TauCeti.existsUnique_isMinOn_finiteSumObj_of_strongConvexOn
    (n := 1) one_pos (f := f1) (g := g1) hμ (fun _ ↦ hsmooth) hf_sc
  rw [hobj_eq] at hxMin huniq
  exact ⟨xMin, hxMin, huniq⟩

/-- Gradient self-bounding and strong-convexity sandwich:
if `g : H → ℝ` is `μ`-strongly convex (`0 < μ`) and `L`-smooth (`0 < L`), then
`(1 / (2 * L)) * ‖∇g(x)‖^2 ≤ g(x) - inf_y g(y) ≤ (1 / (2 * μ)) * ‖∇g(x)‖^2`. -/
theorem sub_iInf_bounds_of_strongConvexOn_of_hasLipschitzGrad {g : H → ℝ} {gradG : H → H}
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hstrong : StrongConvexOn univ μ g)
    (hsmooth : TauCeti.HasLipschitzGrad L g gradG) (x : H) :
    (1 / (2 * L)) * ‖gradG x‖ ^ 2 ≤ g x - iInf g ∧
      g x - iInf g ≤ (1 / (2 * μ)) * ‖gradG x‖ ^ 2 := by
  obtain ⟨xMin, hxMin, _⟩ := existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad
    hμ hstrong hsmooth
  have hbdd : BddBelow (Set.range g) :=
    ⟨g xMin, Set.forall_mem_range.2 fun y ↦ hxMin (mem_univ y)⟩
  have hinf : iInf g = g xMin :=
    le_antisymm (ciInf_le hbdd xMin) (le_ciInf fun y ↦ hxMin (mem_univ y))
  rw [hinf]
  have hself := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hxMin x
  have hpl := TauCeti.sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn hμ hstrong
    hsmooth.hasFDerivAt x xMin
  constructor
  · rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  · rw [one_div_mul_eq_div]
    exact hpl

/-- Componentwise Polyak ratio bounds: for `μ_i`-strongly
convex and `L_i`-smooth components (`0 < μ_min ≤ μ_i`, `0 < L_i ≤ L_max`), whenever `∇f_i(x) ≠ 0`,
`1/(2 L_max) ≤ 1/(2 L_i) ≤ (f_i(x) - f_i^*) / ‖∇f_i(x)‖^2 ≤ 1/(2 μ_i) ≤ 1/(2 μ_min)`. -/
theorem sub_iInf_div_norm_sq_bounds (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (μ L : Fin n → ℝ) {μ_min L_max : ℝ} (hμ_pos : 0 < μ_min)
    (hμ_min : ∀ i, μ_min ≤ μ i) (hL_pos : ∀ i, 0 < L i) (hL_max : ∀ i, L i ≤ L_max)
    (hstrong : ∀ i, StrongConvexOn univ (μ i) (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (i : Fin n) (x : H) (hgx : g i x ≠ 0) :
    1 / (2 * L_max) ≤ 1 / (2 * L i) ∧
      1 / (2 * L i) ≤ (f i x - iInf (f i)) / ‖g i x‖ ^ 2 ∧
      (f i x - iInf (f i)) / ‖g i x‖ ^ 2 ≤ 1 / (2 * μ i) ∧
      1 / (2 * μ i) ≤ 1 / (2 * μ_min) := by
  have hμi : 0 < μ i := hμ_pos.trans_le (hμ_min i)
  have hLi : 0 < L i := hL_pos i
  obtain ⟨hlow, hupp⟩ := sub_iInf_bounds_of_strongConvexOn_of_hasLipschitzGrad
    hμi hLi (hstrong i) (hsmooth i) x
  have hgn : 0 < ‖g i x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hgx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (by linarith [hL_max i])
  · rw [le_div_iff₀ hgn]
    linarith
  · rw [div_le_iff₀ hgn]
    linarith
  · exact one_div_le_one_div_of_le (by positivity) (by linarith [hμ_min i])

/-- Every nonempty mini-batch average of `μ`-strongly convex (`0 < μ`) smooth functions is bounded
below on `H`. -/
theorem bddBelow_range_batchObj_of_strongConvexOn (f : Fin n → H → ℝ) (g : Fin n → H → H)
    {S : Finset (Fin n)} (hS : S.Nonempty) {μ L : ℝ} (hμ : 0 < μ)
    (hstrong : ∀ i ∈ S, StrongConvexOn univ μ (f i))
    (hsmooth : ∀ i ∈ S, TauCeti.HasLipschitzGrad L (f i) (g i)) :
    BddBelow (Set.range (batchObj f S)) := by
  obtain ⟨xMin, hxMin, _⟩ := existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad hμ
    (strongConvexOn_univ_batchObj f hS hstrong) (hasLipschitzGrad_batchObj f g hS hsmooth)
  exact ⟨batchObj f S xMin, Set.forall_mem_range.2 fun y ↦ hxMin (mem_univ y)⟩

end SmoothAndConvex

/-! ### Canonical infinite product space for independent uniform mini-batch sequences -/

section ProductSpace

private lemma measurableSingletonClass_finset_fin (n : ℕ) :
    MeasurableSingletonClass (Finset (Fin n)) where
  measurableSet_singleton s₀ := by
    have heq : ({s₀} : Set (Finset (Fin n))) =
        ⋂ i : Fin n, (if i ∈ s₀ then {s | i ∈ s} else {s | i ∉ s}) := by
      ext s
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Finset.ext_iff]
      refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
      · split_ifs with hi
        · exact (h i).2 hi
        · exact fun his ↦ hi ((h i).1 his)
      · have hi := h i
        split_ifs at hi with his₀
        · exact ⟨fun _ ↦ his₀, fun _ ↦ hi⟩
        · exact ⟨fun his ↦ False.elim (hi his), fun his₀' ↦ False.elim (his₀ his₀')⟩
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    split_ifs
    · exact measurableSet_mem_finset i
    · exact measurableSet_setOfPred.2 (measurable_finset_notMem i)

/-- Uniform probability measure over all `B`-element mini-batches of `Fin n`. -/
noncomputable def uniformBatchMeasure (n B : ℕ) : Measure (Finset (Fin n)) :=
  Measure.uniformOfFinset (batchFinset n B)

/-- Defining formula for `Papers.arxiv_2205_04583.uniformBatchMeasure`. -/
theorem uniformBatchMeasure_def (n B : ℕ) :
    uniformBatchMeasure n B = Measure.uniformOfFinset (batchFinset n B) := rfl

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- When `B ≤ n`, `uniformBatchMeasure n B` is a probability measure. -/
theorem isProbabilityMeasure_uniformBatchMeasure {n B : ℕ} (hB : B ≤ n) :
    IsProbabilityMeasure (uniformBatchMeasure n B) := by
  refine ⟨?_⟩
  rw [uniformBatchMeasure_def, Measure.uniformOfFinset, finset_sum_measure_apply]
  have hterm : ∀ S ∈ batchFinset n B,
      (((#(batchFinset n B) : ℝ≥0∞)⁻¹ • Measure.dirac S) Set.univ) = (Nat.choose n B : ℝ≥0∞)⁻¹ :=
    fun S _ ↦ by
      rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ S), smul_eq_mul, mul_one,
        card_batchFinset]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_batchFinset, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (Nat.choose_pos hB).ne')
    (ENNReal.natCast_ne_top _)

/-- Canonical infinite product probability measure on `ℕ → Finset (Fin n)` modeling an i.i.d.
sequence `(S_k)_{k ∈ ℕ}` of uniform `B`-element mini-batches. -/
noncomputable def iidBatchMeasure (n B : ℕ) : Measure (ℕ → Finset (Fin n)) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformBatchMeasure n B)

/-- Defining formula for `Papers.arxiv_2205_04583.iidBatchMeasure`. -/
theorem iidBatchMeasure_def (n B : ℕ) :
    iidBatchMeasure n B = Measure.infinitePi (fun _ : ℕ ↦ uniformBatchMeasure n B) := rfl

/-- When `B ≤ n`, `iidBatchMeasure n B` is a probability measure. -/
theorem isProbabilityMeasure_iidBatchMeasure {n B : ℕ} (hB : B ≤ n) :
    IsProbabilityMeasure (iidBatchMeasure n B) := by
  have := isProbabilityMeasure_uniformBatchMeasure hB
  rw [iidBatchMeasure_def]
  infer_instance

/-- Predicate stating that a path functional `X : (ℕ → Ω₀) → α` depends only on coordinates
strictly before time `k` (`∀ j < k, ω₁ j = ω₂ j`). -/
def dependsOnlyBefore {Ω₀ α : Type*} (k : ℕ) (X : (ℕ → Ω₀) → α) : Prop :=
  ∀ ω₁ ω₂ : ℕ → Ω₀, (∀ j < k, ω₁ j = ω₂ j) → X ω₁ = X ω₂

/-- Defining condition for `Papers.arxiv_2205_04583.dependsOnlyBefore`. -/
theorem dependsOnlyBefore_def {Ω₀ α : Type*} (k : ℕ) (X : (ℕ → Ω₀) → α) :
    dependsOnlyBefore k X ↔ ∀ ω₁ ω₂ : ℕ → Ω₀, (∀ j < k, ω₁ j = ω₂ j) → X ω₁ = X ω₂ :=
  Iff.rfl

/-- Constant functions depend on zero coordinates (`dependsOnlyBefore 0`). -/
theorem dependsOnlyBefore_const {Ω₀ α : Type*} (a : α) :
    dependsOnlyBefore (Ω₀ := Ω₀) 0 (fun _ ↦ a) :=
  fun _ _ _ ↦ rfl

/-- Monotonicity of `dependsOnlyBefore` in the horizon `k₁ ≤ k₂`. -/
theorem dependsOnlyBefore.mono {Ω₀ α : Type*} {k₁ k₂ : ℕ} {X : (ℕ → Ω₀) → α}
    (hk : k₁ ≤ k₂) (hX : dependsOnlyBefore k₁ X) : dependsOnlyBefore k₂ X :=
  fun ω₁ ω₂ h ↦ hX ω₁ ω₂ fun j hj ↦ h j (hj.trans_le hk)

/-- Post-composition preserves `dependsOnlyBefore`. -/
theorem dependsOnlyBefore.comp {Ω₀ α β : Type*} {k : ℕ} {X : (ℕ → Ω₀) → α}
    (hX : dependsOnlyBefore k X) (f : α → β) : dependsOnlyBefore k (fun ω ↦ f (X ω)) :=
  fun ω₁ ω₂ h ↦ congrArg f (hX ω₁ ω₂ h)

/-- One-step recursion `X (k + 1) ω = step (X k ω) (ω k)` advances `dependsOnlyBefore` from `k`
to `k + 1`. -/
theorem dependsOnlyBefore_step {Ω₀ α : Type*} {k : ℕ} {X : (ℕ → Ω₀) → α}
    (hX : dependsOnlyBefore k X) (step : α → Ω₀ → α) :
    dependsOnlyBefore (k + 1) (fun ω ↦ step (X ω) (ω k)) := by
  intro ω₁ ω₂ h
  dsimp only
  rw [hX ω₁ ω₂ fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)]

private noncomputable def finPiEquivRange {Ω₀ : Type*} (k : ℕ) :
    (Fin k → Ω₀) ≃ (Π _ : Finset.range k, Ω₀) where
  toFun u j := u ⟨j.1, Finset.mem_range.1 j.2⟩
  invFun v j := v ⟨j.1, Finset.mem_range.2 j.2⟩
  left_inv u := by ext j; rfl
  right_inv v := by ext j; rfl

private lemma integral_finset_pi_eq_sum {Ω₀ : Type*} [Fintype Ω₀] [MeasurableSpace Ω₀]
    [MeasurableSingletonClass Ω₀] (μ : Measure Ω₀) [IsFiniteMeasure μ] (s : Finset ℕ)
    (G : (Π _ : s, Ω₀) → ℝ) :
    ∫ u, G u ∂(Measure.pi (fun _ : s ↦ μ)) =
      ∑ u : (Π _ : s, Ω₀), (∏ j : s, (μ {u j}).toReal) * G u := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hset : ({u} : Set (Π _ : s, Ω₀)) = Set.univ.pi (fun j : s ↦ {u j}) := by
    ext v
    simp [funext_iff]
  rw [measureReal_def, hset, Measure.pi_pi, ENNReal.toReal_prod, smul_eq_mul]

/-- Any real-valued functional depending only on finitely many coordinates of `iidBatchMeasure n B`
is integrable. -/
theorem integrable_of_dependsOnlyBefore {n B k : ℕ} (hB : B ≤ n)
    {g : (ℕ → Finset (Fin n)) → ℝ} (hg : dependsOnlyBefore k g) :
    Integrable g (iidBatchMeasure n B) := by
  have := measurableSingletonClass_finset_fin n
  have := isProbabilityMeasure_uniformBatchMeasure hB
  let s : Finset ℕ := Finset.range k
  let G : (Π _ : s, Finset (Fin n)) → ℝ :=
    fun u ↦ g (fun j ↦ if hj : j ∈ s then u ⟨j, hj⟩ else ∅)
  have hGs : Measurable G := measurable_of_finite G
  have hcomp : g = G ∘ s.restrict := by
    ext ω
    refine hg ω _ fun j hj ↦ ?_
    have hjs : j ∈ s := Finset.mem_range.2 hj
    simp [s, hjs]
  rw [iidBatchMeasure_def, hcomp, ← integrable_map_measure hGs.aestronglyMeasurable
    (Finset.measurable_restrict s).aemeasurable, Measure.infinitePi_map_restrict]
  exact Integrable.of_finite

private lemma uniformBatchMeasure_singleton_toReal (n B : ℕ) (S : Finset (Fin n)) :
    ((uniformBatchMeasure n B {S}).toReal) =
      if S ∈ batchFinset n B then (Nat.choose n B : ℝ)⁻¹ else 0 := by
  have := measurableSingletonClass_finset_fin n
  rw [uniformBatchMeasure_def, Measure.uniformOfFinset_apply_singleton, card_batchFinset]
  split_ifs
  · simp
  · simp

/-- **One-step tower expectation identity on `iidBatchMeasure n B`:** if `X` depends only on
batches `0, ..., k - 1`, then for any `Φ : α → Finset (Fin n) → ℝ`,
`E[Φ(X(ω), ω(k))] = E[|batchFinset n B|⁻¹ ∑_{S ∈ batchFinset n B} Φ(X(ω), S)]`. -/
theorem integral_iidBatchMeasure_step {n B k : ℕ} (hB : B ≤ n) {α : Type*}
    {X : (ℕ → Finset (Fin n)) → α} (hX : dependsOnlyBefore k X)
    (Φ : α → Finset (Fin n) → ℝ) :
    ∫ ω, Φ (X ω) (ω k) ∂(iidBatchMeasure n B) =
      ∫ ω, ((Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, Φ (X ω) S)
        ∂(iidBatchMeasure n B) := by
  classical
  have := measurableSingletonClass_finset_fin n
  have := isProbabilityMeasure_uniformBatchMeasure hB
  let s : Finset ℕ := Finset.range (k + 1)
  let lift : (Π _ : s, Finset (Fin n)) → (ℕ → Finset (Fin n)) :=
    fun u j ↦ if hj : j ∈ s then u ⟨j, hj⟩ else ∅
  have hlift_eq : ∀ (u : Π _ : s, Finset (Fin n)) (j : ℕ) (hj : j ∈ s),
      lift u j = u ⟨j, hj⟩ :=
    fun u j hj ↦ dite_eq_left hj
  let G : (Π _ : s, Finset (Fin n)) → ℝ :=
    fun u ↦ Φ (X (lift u)) (u ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩)
  let H_fn : (Π _ : s, Finset (Fin n)) → ℝ :=
    fun u ↦ (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, Φ (X (lift u)) S
  have hG_eq : ∀ ω : ℕ → Finset (Fin n), Φ (X ω) (ω k) = G (s.restrict ω) := fun ω ↦ by
    have hk_mem : k ∈ s := Finset.mem_range.2 (Nat.lt_succ_self k)
    have hX_eq : X ω = X (lift (s.restrict ω)) :=
      hX ω (lift (s.restrict ω)) fun j hj ↦ by
        rw [hlift_eq _ j (Finset.mem_range.2 (Nat.lt_succ_of_lt hj))]
        rfl
    change Φ (X ω) (ω k) = Φ (X (lift (s.restrict ω))) (s.restrict ω ⟨k, hk_mem⟩)
    rw [hX_eq]
    rfl
  have hH_eq : ∀ ω : ℕ → Finset (Fin n),
      ((Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, Φ (X ω) S) = H_fn (s.restrict ω) :=
    fun ω ↦ by
      have hX_eq : X ω = X (lift (s.restrict ω)) :=
        hX ω (lift (s.restrict ω)) fun j hj ↦ by
          rw [hlift_eq _ j (Finset.mem_range.2 (Nat.lt_succ_of_lt hj))]
          rfl
      change _ = (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, Φ (X (lift (s.restrict ω))) S
      rw [hX_eq]
  rw [iidBatchMeasure_def, integral_congr_ae (ae_of_all _ hG_eq),
    integral_congr_ae (ae_of_all _ hH_eq),
    MeasureTheory.integral_restrict_infinitePi (fun _ : ℕ ↦ uniformBatchMeasure n B)
      (measurable_of_finite G).aestronglyMeasurable,
    MeasureTheory.integral_restrict_infinitePi (fun _ : ℕ ↦ uniformBatchMeasure n B)
      (measurable_of_finite H_fn).aestronglyMeasurable,
    integral_finset_pi_eq_sum (uniformBatchMeasure n B) s G,
    integral_finset_pi_eq_sum (uniformBatchMeasure n B) s H_fn]
  let eIdx : Fin (k + 1) ≃ s :=
    { toFun := fun j ↦ ⟨j.1, Finset.mem_range.2 j.2⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_range.1 j.2⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  let e : (Fin (k + 1) → Finset (Fin n)) ≃ (Π _ : s, Finset (Fin n)) :=
    finPiEquivRange (k + 1)
  rw [← e.sum_comp, ← e.sum_comp]
  have hprod_split : ∀ v : Fin (k + 1) → Finset (Fin n),
      (∏ j : s, (uniformBatchMeasure n B {e v j}).toReal) =
        (∏ j : Fin k, (uniformBatchMeasure n B {v j.castSucc}).toReal) *
          (uniformBatchMeasure n B {v (Fin.last k)}).toReal := by
    intro v
    have hprod_fin : (∏ j : s, (uniformBatchMeasure n B {e v j}).toReal) =
        ∏ j : Fin (k + 1), (uniformBatchMeasure n B {v j}).toReal :=
      Fintype.prod_equiv eIdx.symm
        (fun j : s ↦ (uniformBatchMeasure n B {e v j}).toReal)
        (fun j : Fin (k + 1) ↦ (uniformBatchMeasure n B {v j}).toReal)
        fun _ ↦ rfl
    rw [hprod_fin, Fin.prod_univ_castSucc]
  simp_rw [hprod_split]
  let snocFin : (Fin k → Finset (Fin n)) → Finset (Fin n) → (Fin (k + 1) → Finset (Fin n)) :=
    fun w S ↦ Fin.snoc (α := fun _ ↦ Finset (Fin n)) w S
  let eSplit : (Fin k → Finset (Fin n)) × Finset (Fin n) ≃
      (Fin (k + 1) → Finset (Fin n)) :=
    { toFun := fun p ↦ snocFin p.1 p.2
      invFun := fun v ↦ (fun j ↦ v j.castSucc, v (Fin.last k))
      left_inv := fun _ ↦ Prod.ext (funext fun _ ↦ by simp [snocFin]) (by simp [snocFin])
      right_inv := fun _ ↦ funext (Fin.lastCases (by simp [snocFin]) (fun _ ↦ by simp [snocFin])) }
  rw [← eSplit.sum_comp, ← eSplit.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  let q : Finset (Fin n) → ℝ := fun S ↦ (uniformBatchMeasure n B {S}).toReal
  have hsum_q : ∀ ψ : Finset (Fin n) → ℝ,
      ∑ S : Finset (Fin n), q S * ψ S =
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B, ψ S := by
    intro ψ
    simp_rw [q, uniformBatchMeasure_singleton_toReal, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (· ∈ batchFinset n B) =
        batchFinset n B := by
      ext S; simp
    rw [hfilt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsnoc_cast : ∀ (S : Finset (Fin n)) (j : Fin k), snocFin w S j.castSucc = w j :=
    fun _ _ ↦ by simp [snocFin]
  have hsnoc_last : ∀ S : Finset (Fin n), snocFin w S (Fin.last k) = S :=
    fun _ ↦ by simp [snocFin]
  have hX_snoc : ∀ S₁ S₂ : Finset (Fin n),
      X (lift (e (snocFin w S₁))) = X (lift (e (snocFin w S₂))) :=
    fun S₁ S₂ ↦ hX _ _ fun j hj ↦ by
      have hjs : j ∈ s := Finset.mem_range.2 (Nat.lt_succ_of_lt hj)
      rw [hlift_eq _ j hjs, hlift_eq _ j hjs]
      change snocFin w S₁ ⟨j, Nat.lt_succ_of_lt hj⟩ =
        snocFin w S₂ ⟨j, Nat.lt_succ_of_lt hj⟩
      have hcast : (⟨j, Nat.lt_succ_of_lt hj⟩ : Fin (k + 1)) = (⟨j, hj⟩ : Fin k).castSucc := rfl
      rw [hcast, hsnoc_cast, hsnoc_cast]
  obtain ⟨S₀, _⟩ := nonempty_batchFinset hB
  let x_w := X (lift (e (snocFin w S₀)))
  have hG_snoc : ∀ S : Finset (Fin n), G (e (snocFin w S)) = Φ x_w S := fun S ↦ by
    have hk_lt : k < k + 1 := Nat.lt_succ_self k
    have hk_mem : k ∈ s := Finset.mem_range.2 hk_lt
    change Φ (X (lift (e (snocFin w S)))) (e (snocFin w S) ⟨k, hk_mem⟩) = Φ x_w S
    rw [hX_snoc S S₀]
    congr 1
    change snocFin w S ⟨k, hk_lt⟩ = S
    have hlast : (⟨k, hk_lt⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hlast, hsnoc_last]
  have hH_snoc : ∀ S : Finset (Fin n),
      H_fn (e (snocFin w S)) = (Nat.choose n B : ℝ)⁻¹ * ∑ T ∈ batchFinset n B, Φ x_w T :=
    fun S ↦ by
      change (Nat.choose n B : ℝ)⁻¹ * ∑ T ∈ batchFinset n B,
        Φ (X (lift (e (snocFin w S)))) T = _
      rw [hX_snoc S S₀]
  simp_rw [eSplit, Equiv.coe_fn_mk, hsnoc_cast, hsnoc_last, hG_snoc, hH_snoc]
  change ∑ S : Finset (Fin n), ((∏ j : Fin k, q (w j)) * q S) * Φ x_w S =
    ∑ S : Finset (Fin n), ((∏ j : Fin k, q (w j)) * q S) *
      ((Nat.choose n B : ℝ)⁻¹ * ∑ T ∈ batchFinset n B, Φ x_w T)
  let pProd : ℝ := ∏ j : Fin k, q (w j)
  let C : ℝ := (Nat.choose n B : ℝ)⁻¹ * ∑ T ∈ batchFinset n B, Φ x_w T
  have h_lhs : ∑ S : Finset (Fin n), (pProd * q S) * Φ x_w S = pProd * C := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hsum_q (Φ x_w)]
    rfl
  have h_rhs : ∑ S : Finset (Fin n), (pProd * q S) * C = pProd * C := by
    have hrew : ∀ S : Finset (Fin n), (pProd * q S) * C = (pProd * C) * (q S * 1) := by
      intro S; ring
    simp_rw [hrew, ← Finset.mul_sum, hsum_q (fun _ ↦ 1), Finset.sum_const, card_batchFinset,
      nsmul_eq_mul, mul_one]
    have hpos : (Nat.choose n B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hB).ne'
    field_simp
  rw [h_lhs, h_rhs]

/-- Linear recursion `x (k + 1) ω = step k (x k ω) (ω k)` starting from `x₀` satisfies
`dependsOnlyBefore k (x k)` for every `k : ℕ`. -/
theorem dependsOnlyBefore_iterate {Ω₀ α : Type*} (x₀ : α) (step : ℕ → α → Ω₀ → α) :
    ∀ k : ℕ, dependsOnlyBefore k
      (Nat.rec (motive := fun _ ↦ (ℕ → Ω₀) → α) (fun _ ↦ x₀)
        (fun j prev ω ↦ step j (prev ω) (ω j)) k) := by
  intro k
  induction k with
  | zero => exact dependsOnlyBefore_const x₀
  | succ k ih => exact dependsOnlyBefore_step ih (step k)

end ProductSpace

end Papers.arxiv_2205_04583

end
