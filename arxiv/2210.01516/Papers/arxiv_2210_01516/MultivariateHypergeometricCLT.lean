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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2210_01516.ConditionalWeakLimit
public import Papers.arxiv_2210_01516.HypergeometricCLT1D
public import Papers.arxiv_2210_01516.SimplexCovariance
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.MultivariateHypergeometric.Marginal

/-!
# Multivariate Hypergeometric Central Limit Theorem

This module proves, under standard Lean axioms, the multivariate hypergeometric central limit
theorem with asymptotic covariance `(α * (1 - α)) • multinomialCenteredCov β`, by induction on the
dimension using the univariate hypergeometric central limit theorem (`HypergeometricCLT1D`),
the discrete-fiber conditional weak-limit criterion (`ConditionalWeakLimit`), and the rectangular
matrix Slutsky theorem (`MatrixSlutsky`).

## Main declarations

* `Papers.arxiv_2210_01516.tendstoInDistribution_multivariateHypergeometric`: multivariate
  hypergeometric central limit theorem on an arbitrary finite index type `ι` with
  `β ∈ openSimplex ι`.
* `Papers.arxiv_2210_01516.tendstoInDistribution_multivariateHypergeometric_fin`: specialization
  to `Fin d`.
* `Papers.arxiv_2210_01516.tendstoInDistribution_multivariateHypergeometric_of_mem_posSimplex`:
  variant for `β ∈ posSimplex ι` when `2 ≤ Fintype.card ι`.
* `Papers.arxiv_2210_01516.tendsto_probabilityMeasure_map_multivariateHypergeometric`:
  `ProbabilityMeasure (EuclideanSpace ℝ ι)` weak-convergence formulation.
* `Papers.arxiv_2210_01516.tendstoInDistribution_of_hasLaw_multivariateHypergeometric`:
  `HasLaw` formulation for sequences of random vectors distributed as
  `multivariateHypergeometricMeasure (m r) (n r)`.

## Source correspondence

* Appendix Lemma 8 (`\label{lem1}`, `Resampling_CMI_revised.tex`, `arXiv:2210.01516v2`,
  lines 726–742):
  `tendstoInDistribution_multivariateHypergeometric_fin`,
  `tendstoInDistribution_multivariateHypergeometric`,
  `tendstoInDistribution_multivariateHypergeometric_of_mem_posSimplex`,
  `tendsto_probabilityMeasure_map_multivariateHypergeometric`,
  `tendstoInDistribution_of_hasLaw_multivariateHypergeometric`.
-/

public section

noncomputable section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_01516

/-! ### 1. Gaussian Covariance and Product Measure Helpers -/

private theorem posSemidef_smul_multinomialCenteredCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} {β : ι → ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ openSimplex ι) :
    ((α * (1 - α)) • multinomialCenteredCov β).PosSemidef := by
  have hc : 0 ≤ α * (1 - α) := mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)
  have hβ' := mem_openSimplex_iff.mp hβ
  exact (posSemidef_multinomialCenteredCov (fun i ↦ (hβ'.1 i).1.le) hβ'.2).smul hc

private theorem posSemidef_fin1_const {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Fin 1 ↦ v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; rfl, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one]
  exact mul_nonneg (sq_nonneg (x 0)) hv |> fun h ↦ by linarith

private theorem posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h₁ h₂ ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h₁.1.eq, h₂.1.eq,
      Matrix.conjTranspose_zero]
  · simp only [star_trivial] at h₁ h₂ ⊢
    have hsum : x ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ x) =
        (x ∘ Sum.inl) ⬝ᵥ (S₁ *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (S₂ *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
    rw [hsum]
    exact add_nonneg (h₁.2 _) (h₂.2 _)

private theorem map_toLp_fin1_gaussianReal (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) =
      multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 ↦ (v : ℝ)) := by
  have hS : (Matrix.of fun _ _ : Fin 1 ↦ (v : ℝ)).PosSemidef :=
    posSemidef_fin1_const v.coe_nonneg
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_multivariateGaussian hS u]
  rw [MeasureTheory.charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hinner (t : ℝ) : ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ t), u⟫ = t * u 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  simp_rw [hinner]
  have hcf : ∫ t : ℝ, Complex.exp ((t * u 0 : ℝ) * Complex.I) ∂gaussianReal 0 v =
      charFun (gaussianReal 0 v) (u 0) := by
    rw [charFun_apply_real]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [mul_comm]
  rw [hcf, charFun_gaussianReal]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, dotProduct,
    Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one]
  push_cast
  ring

private theorem map_sumEquivProd_symm_prod_multivariateGaussian {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    ((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)).map
        (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm =
      multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂) := by
  have hB : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := posSemidef_fromBlocks_diag h₁ h₂
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_multivariateGaussian hB u]
  rw [MeasureTheory.charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  set u₁ : EuclideanSpace ℝ ι := (EuclideanSpace.sumEquivProd u).1
  set u₂ : EuclideanSpace ℝ κ := (EuclideanSpace.sumEquivProd u).2
  have hinner (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
      ⟪(EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm p, u⟫ =
        ⟪p.1, u₁⟫ + ⟪p.2, u₂⟫ := by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type]
    rfl
  have hfactor (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
      Complex.exp ((⟪(EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm p, u⟫ : ℝ) *
          Complex.I) =
        Complex.exp ((⟪p.1, u₁⟫ : ℝ) * Complex.I) *
          Complex.exp ((⟪p.2, u₂⟫ : ℝ) * Complex.I) := by
    rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [hfactor]
  rw [integral_prod_mul (f := fun x ↦ Complex.exp ((⟪x, u₁⟫ : ℝ) * Complex.I))
    (g := fun y ↦ Complex.exp ((⟪y, u₂⟫ : ℝ) * Complex.I))]
  have hcf₁ : ∫ x, Complex.exp ((⟪x, u₁⟫ : ℝ) * Complex.I) ∂multivariateGaussian 0 S₁ =
      charFun (multivariateGaussian 0 S₁) u₁ :=
    (MeasureTheory.charFun_apply u₁).symm
  have hcf₂ : ∫ y, Complex.exp ((⟪y, u₂⟫ : ℝ) * Complex.I) ∂multivariateGaussian 0 S₂ =
      charFun (multivariateGaussian 0 S₂) u₂ :=
    (MeasureTheory.charFun_apply u₂).symm
  rw [hcf₁, hcf₂, charFun_multivariateGaussian h₁ u₁, charFun_multivariateGaussian h₂ u₂,
    ← Complex.exp_add]
  congr 1
  have hq : u.ofLp ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ u.ofLp) =
      u₁.ofLp ⬝ᵥ (S₁ *ᵥ u₁.ofLp) + u₂.ofLp ⬝ᵥ (S₂ *ᵥ u₂.ofLp) := by
    have hinl (i : ι) : u₁.ofLp i = u.ofLp (Sum.inl i) := rfl
    have hinr (j : κ) : u₂.ofLp j = u.ofLp (Sum.inr j) := rfl
    simp [hinl, hinr, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hq]
  push_cast
  ring

private theorem map_fin2_gaussianReal {α : ℝ} {β : Fin 2 → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ openSimplex (Fin 2)) :
    (gaussianReal 0 (NNReal.mk (α * (1 - α) * β 0 * (1 - β 0))
      (mul_nonneg (mul_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le))
        ((mem_openSimplex_iff.mp hβ).1 0).1.le)
        (sub_nonneg.mpr ((mem_openSimplex_iff.mp hβ).1 0).2.le)))).map
        (fun t : ℝ ↦ WithLp.toLp 2 ![t, -t]) =
      multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β) := by
  have hβ' := mem_openSimplex_iff.mp hβ
  have hS : ((α * (1 - α)) • multinomialCenteredCov β).PosSemidef :=
    posSemidef_smul_multinomialCenteredCov hα hβ
  have hβ1 : β 1 = 1 - β 0 := by
    have hsum : β 0 + β 1 = 1 := by simpa [Fin.sum_univ_two] using hβ'.2
    linarith
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_multivariateGaussian hS u, MeasureTheory.charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  have hinner (t : ℝ) : ⟪WithLp.toLp 2 ![t, -t], u⟫ = t * (u 0 - u 1) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  simp_rw [hinner]
  have hcf : ∫ t : ℝ, Complex.exp ((t * (u 0 - u 1) : ℝ) * Complex.I) ∂gaussianReal 0
      (NNReal.mk (α * (1 - α) * β 0 * (1 - β 0))
        (mul_nonneg (mul_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le))
          (hβ'.1 0).1.le) (sub_nonneg.mpr (hβ'.1 0).2.le))) =
      charFun (gaussianReal 0 (NNReal.mk (α * (1 - α) * β 0 * (1 - β 0))
        (mul_nonneg (mul_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le))
          (hβ'.1 0).1.le) (sub_nonneg.mpr (hβ'.1 0).2.le)))) (u 0 - u 1) := by
    rw [charFun_apply_real]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [mul_comm]
  rw [hcf, charFun_gaussianReal]
  congr 1
  have hq : u.ofLp ⬝ᵥ (((α * (1 - α)) • multinomialCenteredCov β) *ᵥ u.ofLp) =
      α * (1 - α) * β 0 * (1 - β 0) * (u 0 - u 1) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_multinomialCenteredCov hβ'.2]
    simp only [Fin.sum_univ_two, hβ1]
    ring
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hq, NNReal.coe_mk]
  push_cast
  ring

/-! ### 2. Conditional Tail Law and Equiv Reindexing of Multivariate Hypergeometric Measures -/

private theorem map_tail_cond_multivariateHypergeometricMeasure {d : ℕ}
    (m : Fin (d + 1) → ℕ) (n u : ℕ)
    (hpos : (multivariateHypergeometricMeasure m n) {k | k 0 = u} ≠ 0) :
    ((multivariateHypergeometricMeasure m n)[| {k | k 0 = u}]).map
        (fun k (j : Fin d) ↦ k j.succ) =
      multivariateHypergeometricMeasure (fun j : Fin d ↦ m j.succ) (n - u) := by
  set N := ∑ i : Fin (d + 1), m i
  set K₀ := m 0
  set mTail : Fin d → ℕ := fun j ↦ m j.succ
  set MTail := ∑ j : Fin d, mTail j
  have hN_eq : N = K₀ + MTail := Fin.sum_univ_succ m
  have hK₀_le : K₀ ≤ N := by omega
  have hMTail_eq : N - K₀ = MTail := by omega
  have heval : (multivariateHypergeometricMeasure m n) {k | k 0 = u} =
      hypergeometricMeasure N K₀ n {u} := by
    have hmap := map_eval_multivariateHypergeometricMeasure m n 0
    have h1 := congrArg (fun μ : Measure ℕ ↦ μ {u}) hmap
    rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton u)] at h1
    exact h1
  have hpos_hyp : hypergeometricMeasure N K₀ n {u} ≠ 0 := by rwa [← heval]
  have hsupp : u ≤ K₀ ∧ u ≤ n ∧ n - u ≤ N - K₀ :=
    (hypergeometricMeasure_singleton_ne_zero_iff hK₀_le u).mp hpos_hyp
  have hu_le_K₀ : u ≤ K₀ := hsupp.1
  have hu_le_n : u ≤ n := hsupp.2.1
  have hnu_le_M : n - u ≤ MTail := hMTail_eq ▸ hsupp.2.2
  have hn_le_N : n ≤ N := by omega
  apply Measure.ext_of_singleton
  intro l
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton l),
    ProbabilityTheory.cond_apply (by measurability)]
  have hinter : ({k : Fin (d + 1) → ℕ | k 0 = u} ∩
      (fun k (j : Fin d) ↦ k j.succ) ⁻¹' {l}) = {Fin.cons u l} := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, htail⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · simpa using h0
      · intro j; simpa using congrFun htail j
    · rintro rfl
      exact ⟨by simp, funext fun j ↦ by simp⟩
  rw [hinter, heval, multivariateHypergeometricMeasure_singleton,
    multivariateHypergeometricMeasure_singleton, hypergeometricMeasure_singleton hK₀_le u,
    hypergeometricWeight_of_le hu_le_n]
  have hsum_iff : ∑ i : Fin (d + 1), Fin.cons u l i = n ↔ ∑ j : Fin d, l j = n - u := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  by_cases hl : ∑ j : Fin d, l j = n - u
  · have hcons_sum : ∑ i : Fin (d + 1), Fin.cons u l i = n := hsum_iff.mpr hl
    rw [ite_eq_left_iff.mpr fun nh ↦ absurd hcons_sum nh,
      ite_eq_left_iff.mpr fun nh ↦ absurd hl nh, multivariateHypergeometricWeight_def,
      multivariateHypergeometricWeight_def, hcons_sum, hl, hMTail_eq]
    have hprod : ∏ i : Fin (d + 1), ((m i).choose ((Fin.cons u l : Fin (d + 1) → ℕ) i) : ℝ≥0∞) =
        (K₀.choose u : ℝ≥0∞) * ∏ j : Fin d, ((mTail j).choose (l j) : ℝ≥0∞) := by
      rw [Fin.prod_univ_succ]
      simp [K₀, mTail]
    rw [hprod]
    have hA_ne0 : (K₀.choose u : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hu_le_K₀).ne'
    have hB_ne0 : (MTail.choose (n - u) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hnu_le_M).ne'
    have hC_ne0 : (N.choose n : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hn_le_N).ne'
    have hA_top : (K₀.choose u : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hB_top : (MTail.choose (n - u) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hC_top : (N.choose n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    change ((K₀.choose u : ℝ≥0∞) * (MTail.choose (n - u) : ℝ≥0∞) / (N.choose n : ℝ≥0∞))⁻¹ *
        ((K₀.choose u : ℝ≥0∞) * (∏ j : Fin d, ((mTail j).choose (l j) : ℝ≥0∞)) /
          (N.choose n : ℝ≥0∞)) =
      (∏ j : Fin d, ((mTail j).choose (l j) : ℝ≥0∞)) / (MTail.choose (n - u) : ℝ≥0∞)
    rw [ENNReal.inv_div (Or.inl hC_top) (Or.inl hC_ne0)]
    simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl hA_ne0) (Or.inl hA_top)]
    calc
      (N.choose n : ℝ≥0∞) * ((K₀.choose u : ℝ≥0∞)⁻¹ * (MTail.choose (n - u) : ℝ≥0∞)⁻¹) *
          ((K₀.choose u : ℝ≥0∞) * (∏ j : Fin d, ((mTail j).choose (l j) : ℝ≥0∞)) *
            (N.choose n : ℝ≥0∞)⁻¹)
          = ((N.choose n : ℝ≥0∞) * (N.choose n : ℝ≥0∞)⁻¹) *
              ((K₀.choose u : ℝ≥0∞)⁻¹ * (K₀.choose u : ℝ≥0∞)) *
              ((∏ j : Fin d, ((mTail j).choose (l j) : ℝ≥0∞)) *
                (MTail.choose (n - u) : ℝ≥0∞)⁻¹) := by ring
      _ = 1 * 1 * ((∏ j : Fin d, ((mTail j).choose (l j) : ℝ≥0∞)) *
            (MTail.choose (n - u) : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hC_ne0 hC_top, ENNReal.inv_mul_cancel hA_ne0 hA_top]
      _ = (∏ j : Fin d, ((mTail j).choose (l j) : ℝ≥0∞)) *
            (MTail.choose (n - u) : ℝ≥0∞)⁻¹ := by
          simp
  · have hcons_ne : ∑ i : Fin (d + 1), Fin.cons u l i ≠ n := mt hsum_iff.mp hl
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcons_ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hl, mul_zero]

private theorem map_comp_equiv_multivariateHypergeometricMeasure {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (m : ι → ℕ) (n : ℕ) :
    (multivariateHypergeometricMeasure m n).map (fun k j ↦ k (e.symm j)) =
      multivariateHypergeometricMeasure (fun j ↦ m (e.symm j)) n := by
  classical
  apply Measure.ext_of_singleton
  intro l
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton l)]
  have hpre : (fun (k : ι → ℕ) (j : κ) ↦ k (e.symm j)) ⁻¹' {l} = {fun i ↦ l (e i)} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hk
      ext i
      simpa using congrFun hk (e i)
    · rintro rfl
      ext j
      simp
  rw [hpre, multivariateHypergeometricMeasure_singleton,
    multivariateHypergeometricMeasure_singleton]
  have hsum_l : ∑ i : ι, l (e i) = ∑ j : κ, l j := Equiv.sum_comp e l
  have hsum_m : ∑ j : κ, m (e.symm j) = ∑ i : ι, m i := Equiv.sum_comp e.symm m
  by_cases hl : ∑ j : κ, l j = n
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd (hsum_l.trans hl) nh,
      ite_eq_left_iff.mpr fun nh ↦ absurd hl nh, multivariateHypergeometricWeight_def,
      multivariateHypergeometricWeight_def, hsum_l, hsum_m]
    congr 1
    exact (Equiv.prod_comp e.symm (fun i ↦ ((m i).choose (l (e i)) : ℝ≥0∞))).symm.trans
      (Finset.prod_congr rfl fun j _ ↦ by simp)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hsum_l.symm.trans h) hl,
      ite_eq_right_iff.mpr fun h ↦ absurd h hl]

/-! ### 3. Inductive-Step Matrix Algebra -/

private def stepMatrix {d : ℕ} (s : ℝ) (v : Fin (d + 2) → ℝ) :
    Matrix (Fin (d + 3)) (Fin (d + 2) ⊕ Fin 1) ℝ :=
  Matrix.of fun i c ↦
    Fin.cases
      (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) c)
      (fun j ↦ Sum.elim (fun l ↦ if j = l then s else 0) (fun _ ↦ -v j) c)
      i

private theorem stepMatrix_toEuclideanLin_eq {d : ℕ}
    {m : Fin (d + 3) → ℕ} {n : ℕ} {k : Fin (d + 3) → ℕ}
    (hN_pos : 0 < ∑ i, m i) (hM_pos : 0 < ∑ j : Fin (d + 2), m j.succ) (hk0 : k 0 ≤ n) :
    let N : ℝ := ((∑ i, m i : ℕ) : ℝ)
    let MTail : ℝ := ((∑ j : Fin (d + 2), m j.succ : ℕ) : ℝ)
    let x : EuclideanSpace ℝ (Fin (d + 2)) := WithLp.toLp 2 fun j ↦
      ((k j.succ : ℝ) - (((n - k 0 : ℕ) : ℝ) / MTail) * (m j.succ : ℝ)) / Real.sqrt MTail
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦
      ((k 0 : ℝ) - ((n : ℝ) / N) * (m 0 : ℝ)) / Real.sqrt N
    (stepMatrix (Real.sqrt (MTail / N)) (fun j ↦ (m j.succ : ℝ) / MTail)).toEuclideanLin
      ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2)) (κ := Fin 1)).symm (x, y)) =
      WithLp.toLp 2 fun i ↦ ((k i : ℝ) - ((n : ℝ) / N) * (m i : ℝ)) / Real.sqrt N := by
  intro N MTail x y
  have hN_rpos : 0 < N := Nat.cast_pos.mpr hN_pos
  have hM_rpos : 0 < MTail := Nat.cast_pos.mpr hM_pos
  have hN_sum : N = (m 0 : ℝ) + MTail := by
    dsimp [N, MTail]
    exact_mod_cast Fin.sum_univ_succ m
  have hsub : ((n - k 0 : ℕ) : ℝ) = (n : ℝ) - (k 0 : ℝ) := Nat.cast_sub hk0
  rw [Matrix.toLpLin_apply 2 2]
  ext i
  have hinl (l : Fin (d + 2)) :
      ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2)) (κ := Fin 1)).symm (x, y)).ofLp
        (Sum.inl l) = x.ofLp l := rfl
  have hinr (u : Fin 1) :
      ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2)) (κ := Fin 1)).symm (x, y)).ofLp
        (Sum.inr u) = y.ofLp u := rfl
  refine Fin.cases ?_ ?_ i
  · simp [stepMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y]
  · intro j
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hinl, hinr, stepMatrix,
      Matrix.of_apply, Fin.cases_succ, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change Real.sqrt (MTail / N) * x.ofLp j + -((m j.succ : ℝ) / MTail) * y.ofLp 0 =
      ((k j.succ : ℝ) - ((n : ℝ) / N) * (m j.succ : ℝ)) / Real.sqrt N
    simp only [x, y, hsub]
    rw [Real.sqrt_div hM_rpos.le]
    have hsqM : Real.sqrt MTail ≠ 0 := (Real.sqrt_pos.mpr hM_rpos).ne'
    have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_rpos).ne'
    have hM_ne : MTail ≠ 0 := hM_rpos.ne'
    have hN_ne : N ≠ 0 := hN_rpos.ne'
    field_simp [hsqM, hsqN, hM_ne, hN_ne]
    rw [hN_sum]
    ring

private theorem stepMatrix_cov_eq {d : ℕ} {α : ℝ} {β : Fin (d + 3) → ℝ}
    (hβ : β ∈ openSimplex (Fin (d + 3))) :
    let βTail : Fin (d + 2) → ℝ := fun j ↦ β j.succ / (1 - β 0)
    let A₀ := stepMatrix (Real.sqrt (1 - β 0)) βTail
    let S₁ := (α * (1 - α)) • multinomialCenteredCov βTail
    let S₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ α * (1 - α) * β 0 * (1 - β 0)
    A₀ * Matrix.fromBlocks S₁ 0 0 S₂ * A₀.transpose =
      (α * (1 - α)) • multinomialCenteredCov β := by
  intro βTail A₀ S₁ S₂
  have h1mβ0_pos : 0 < 1 - β 0 := sub_pos.mpr ((mem_openSimplex_iff.mp hβ).1 0).2
  have h1mβ0_ne : 1 - β 0 ≠ 0 := h1mβ0_pos.ne'
  have hsq : Real.sqrt (1 - β 0) * Real.sqrt (1 - β 0) = 1 - β 0 :=
    Real.mul_self_sqrt h1mβ0_pos.le
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, add_zero, zero_add,
    Finset.sum_const_zero, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
    multinomialCenteredCov_apply]
  refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂
  · simp [A₀, stepMatrix, S₂]
    ring
  · simp only [A₀, stepMatrix, S₂, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Sum.elim_inl,
      Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, one_mul,
      (Fin.succ_ne_zero j₂).symm, ↓reduceIte, zero_sub, βTail]
    field_simp [h1mβ0_ne]
  · simp only [A₀, stepMatrix, S₂, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Sum.elim_inl,
      Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, mul_one, Fin.succ_ne_zero,
      ↓reduceIte, zero_sub, βTail]
    field_simp [h1mβ0_ne]
  · simp only [A₀, stepMatrix, S₁, S₂, Matrix.of_apply, Fin.cases_succ, Sum.elim_inl,
      Sum.elim_inr, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Matrix.smul_apply, smul_eq_mul, multinomialCenteredCov_apply, Fin.succ_inj,
      βTail]
    have hmul : Real.sqrt (1 - β 0) *
        (α * (1 - α) * (β j₁.succ / (1 - β 0) * ((if j₁ = j₂ then 1 else 0) -
          β j₂.succ / (1 - β 0)))) * Real.sqrt (1 - β 0) =
        (Real.sqrt (1 - β 0) * Real.sqrt (1 - β 0)) *
          (α * (1 - α) * (β j₁.succ / (1 - β 0) * ((if j₁ = j₂ then 1 else 0) -
            β j₂.succ / (1 - β 0)))) := by ring
    rw [hmul, hsq]
    split_ifs <;> (field_simp [h1mβ0_ne]; ring)

/-! ### 4. Base Case (`Fin 2`) and Induction on `Fin (d + 2)` -/

private theorem tendstoInDistribution_multivariateHypergeometric_fin2
    {m : ℕ → Fin 2 → ℕ} {n : ℕ → ℕ} {α : ℝ} {β : Fin 2 → ℝ}
    (hn_le : ∀ r, n r ≤ ∑ i, m r i)
    (hm_top : Tendsto (fun r ↦ ((∑ i, m r i : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1) (hβ_mem : β ∈ openSimplex (Fin 2))
    (hα : Tendsto (fun r ↦ (n r : ℝ) / ((∑ i, m r i : ℕ) : ℝ)) atTop (𝓝 α))
    (hβ : ∀ i, Tendsto (fun r ↦ (m r i : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) atTop (𝓝 (β i))) :
    let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
      fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
    TendstoInDistribution
      (fun r (k : Fin 2 → ℕ) ↦ WithLp.toLp 2 fun i ↦
        ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
          Real.sqrt ((∑ j, m r j : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x)
      (fun r ↦ multivariateHypergeometricMeasure (m r) (n r))
      (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β)) := by
  let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
    fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
  set N : ℕ → ℕ := fun r ↦ ∑ i : Fin 2, m r i
  set K : ℕ → ℕ := fun r ↦ m r 0
  have hK_le : ∀ r, K r ≤ N r := fun r ↦ by simp [N, K, Fin.sum_univ_two]
  have hLaw0 : ∀ r, HasLaw (fun k : Fin 2 → ℕ ↦ k 0) (hypergeometricMeasure (N r) (K r) (n r))
      (multivariateHypergeometricMeasure (m r) (n r)) := fun r ↦
    { aemeasurable := (measurable_pi_apply 0).aemeasurable
      map_eq := map_eval_multivariateHypergeometricMeasure (m r) (n r) 0 }
  have h1d := tendstoInDistribution_of_hasLaw_hypergeometric hLaw0 hK_le hn_le hm_top
    hα_mem ((mem_openSimplex_iff.mp hβ_mem).1 0) hα (hβ 0)
  set g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, -t]
  have hg_cont : Continuous g := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      Fin.cases (by fun_prop) (fun j ↦ ?_) i)
    rw [Subsingleton.elim j 0, show (0 : Fin 1).succ = (1 : Fin 2) from rfl]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop
  have hcomp := h1d.continuous_comp hg_cont
  have hmap_lim : (gaussianReal 0 (NNReal.mk (α * (1 - α) * β 0 * (1 - β 0))
      (mul_nonneg (mul_nonneg (mul_nonneg hα_mem.1.le (sub_nonneg.mpr hα_mem.2.le))
        ((mem_openSimplex_iff.mp hβ_mem).1 0).1.le)
        (sub_nonneg.mpr ((mem_openSimplex_iff.mp hβ_mem).1 0).2.le)))).map g =
      multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β) :=
    map_fin2_gaussianReal hα_mem hβ_mem
  have hZ_meas : ∀ r, AEMeasurable (fun k : Fin 2 → ℕ ↦ WithLp.toLp 2 fun i ↦
      ((k i : ℝ) - ((n r : ℝ) / ((N r : ℕ) : ℝ)) * (m r i : ℝ)) / Real.sqrt (N r : ℝ))
      (multivariateHypergeometricMeasure (m r) (n r)) := fun r ↦
    ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop)).aemeasurable
  have hae : ∀ᶠ r in atTop, (fun k : Fin 2 → ℕ ↦ g (((k 0 : ℝ) - (n r : ℝ) *
      ((K r : ℝ) / (N r : ℝ))) / Real.sqrt (N r : ℝ))) =ᵐ[multivariateHypergeometricMeasure
      (m r) (n r)] (fun k : Fin 2 → ℕ ↦ WithLp.toLp 2 fun i ↦
      ((k i : ℝ) - ((n r : ℝ) / (N r : ℝ)) * (m r i : ℝ)) / Real.sqrt (N r : ℝ)) := by
    filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with r hr
    have hNr_ne : (N r : ℝ) ≠ 0 := by linarith
    have hN_sum : (N r : ℝ) = (m r 0 : ℝ) + (m r 1 : ℝ) := by
      dsimp [N]; exact_mod_cast Fin.sum_univ_two (m r)
    filter_upwards [ae_multivariateHypergeometricMeasure (m r) (n r)] with k hk
    have hk_sum : (k 0 : ℝ) + (k 1 : ℝ) = (n r : ℝ) := by
      exact_mod_cast (Fin.sum_univ_two k).symm.trans hk.1
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [g, K, Matrix.cons_val_zero]
      ring
    · rw [Subsingleton.elim j 0, show (0 : Fin 1).succ = (1 : Fin 2) from rfl]
      simp only [g, K, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hk1 : (k 1 : ℝ) = (n r : ℝ) - (k 0 : ℝ) := by linarith
      have hm1 : (m r 1 : ℝ) = (N r : ℝ) - (m r 0 : ℝ) := by linarith
      rw [hk1, hm1]
      field_simp [hNr_ne]
      ring
  have hcongr := hcomp.congr' hZ_meas hae Filter.EventuallyEq.rfl
  exact
    { forall_aemeasurable := hZ_meas
      aemeasurable_limit := aemeasurable_id
      tendsto := (hcongr.tendsto.congr fun _ ↦ Subtype.ext rfl).mono_right
        (le_of_eq (congrArg 𝓝 (Subtype.ext (by
          dsimp only
          rw [show g ∘ (fun x ↦ x) = g from rfl, Measure.map_id', hmap_lim])))) }

private theorem tendstoInDistribution_multivariateHypergeometric_fin_succ_of_pos {d : ℕ}
    (ih : ∀ {m : ℕ → Fin (d + 2) → ℕ} {n : ℕ → ℕ} {α : ℝ} {β : Fin (d + 2) → ℝ}
      (hn_le_ih : ∀ r, n r ≤ ∑ i, m r i),
      Tendsto (fun r ↦ ((∑ i, m r i : ℕ) : ℝ)) atTop atTop →
      α ∈ Set.Ioo 0 1 → β ∈ openSimplex (Fin (d + 2)) →
      Tendsto (fun r ↦ (n r : ℝ) / ((∑ i, m r i : ℕ) : ℝ)) atTop (𝓝 α) →
      (∀ i, Tendsto (fun r ↦ (m r i : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) atTop (𝓝 (β i))) →
      let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
        fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le_ih r)
      TendstoInDistribution
        (fun r (k : Fin (d + 2) → ℕ) ↦ WithLp.toLp 2 fun i ↦
          ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
            Real.sqrt ((∑ j, m r j : ℕ) : ℝ))
        atTop (fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦ x)
        (fun r ↦ multivariateHypergeometricMeasure (m r) (n r))
        (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β)))
    {m : ℕ → Fin (d + 3) → ℕ} {n : ℕ → ℕ} {α : ℝ} {β : Fin (d + 3) → ℝ}
    (hn_le : ∀ r, n r ≤ ∑ i, m r i)
    (hN_pos : ∀ r, 0 < ∑ i, m r i) (hM_pos : ∀ r, 0 < ∑ j : Fin (d + 2), m r j.succ)
    (hm_top : Tendsto (fun r ↦ ((∑ i, m r i : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1) (hβ_mem : β ∈ openSimplex (Fin (d + 3)))
    (hα : Tendsto (fun r ↦ (n r : ℝ) / ((∑ i, m r i : ℕ) : ℝ)) atTop (𝓝 α))
    (hβ : ∀ i, Tendsto (fun r ↦ (m r i : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) atTop (𝓝 (β i))) :
    let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
      fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
    TendstoInDistribution
      (fun r (k : Fin (d + 3) → ℕ) ↦ WithLp.toLp 2 fun i ↦
        ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
          Real.sqrt ((∑ j, m r j : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ (Fin (d + 3)) ↦ x)
      (fun r ↦ multivariateHypergeometricMeasure (m r) (n r))
      (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β)) := by
  let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
    fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
  set N : ℕ → ℕ := fun r ↦ ∑ i : Fin (d + 3), m r i
  set K₀ : ℕ → ℕ := fun r ↦ m r 0
  set mTail : ℕ → Fin (d + 2) → ℕ := fun r j ↦ m r j.succ
  set MTail : ℕ → ℕ := fun r ↦ ∑ j : Fin (d + 2), mTail r j
  set P : ℕ → Measure (Fin (d + 3) → ℕ) := fun r ↦ multivariateHypergeometricMeasure (m r) (n r)
  have hN_split (r : ℕ) : N r = K₀ r + MTail r := Fin.sum_univ_succ (m r)
  have hK₀_le (r : ℕ) : K₀ r ≤ N r := by have := hN_split r; omega
  have hβ' := mem_openSimplex_iff.mp hβ_mem
  have h1mβ0_pos : 0 < 1 - β 0 := sub_pos.mpr (hβ'.1 0).2
  set βTail : Fin (d + 2) → ℝ := fun j ↦ β j.succ / (1 - β 0)
  have hβTail_mem : βTail ∈ openSimplex (Fin (d + 2)) := by
    rw [openSimplex_eq_posSimplex (by simp), mem_posSimplex_iff]
    refine ⟨fun j ↦ div_pos (hβ'.1 j.succ).1 h1mβ0_pos, ?_⟩
    rw [← Finset.sum_div]
    have hsum : ∑ j : Fin (d + 2), β j.succ = 1 - β 0 := by
      have h := hβ'.2; rw [Fin.sum_univ_succ] at h; linarith
    rw [hsum, div_self h1mβ0_pos.ne']
  have hMTail_ratio : Tendsto (fun r ↦ (MTail r : ℝ) / (N r : ℝ)) atTop (𝓝 (1 - β 0)) := by
    have hsub : (fun r ↦ (MTail r : ℝ) / (N r : ℝ)) =
        fun r ↦ 1 - (K₀ r : ℝ) / (N r : ℝ) := by
      ext r
      have hNr : (N r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos r)).ne'
      have hsp : (N r : ℝ) = (K₀ r : ℝ) + (MTail r : ℝ) := by exact_mod_cast hN_split r
      field_simp [hNr]; linarith
    rw [hsub]
    exact tendsto_const_nhds.sub (hβ 0)
  have hMTail_top : Tendsto (fun r ↦ (MTail r : ℝ)) atTop atTop := by
    have heq : (fun r ↦ (MTail r : ℝ)) = fun r ↦ ((MTail r : ℝ) / (N r : ℝ)) * (N r : ℝ) := by
      ext r
      have hNr : (N r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos r)).ne'
      field_simp [hNr]
    rw [heq]
    exact Filter.Tendsto.pos_mul_atTop h1mβ0_pos hMTail_ratio hm_top
  have hβTail_lim (j : Fin (d + 2)) :
      Tendsto (fun r ↦ (mTail r j : ℝ) / (MTail r : ℝ)) atTop (𝓝 (βTail j)) := by
    have heq : (fun r ↦ (mTail r j : ℝ) / (MTail r : ℝ)) =
        fun r ↦ ((m r j.succ : ℝ) / (N r : ℝ)) / ((MTail r : ℝ) / (N r : ℝ)) := by
      ext r
      have hNr : (N r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos r)).ne'
      dsimp only [mTail]
      field_simp [hNr]
    rw [heq]
    exact (hβ j.succ).div hMTail_ratio h1mβ0_pos.ne'
  set S₁ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
    (α * (1 - α)) • multinomialCenteredCov βTail
  set v₀ : ℝ≥0 := NNReal.mk (α * (1 - α) * β 0 * (1 - β 0))
    (mul_nonneg (mul_nonneg (mul_nonneg hα_mem.1.le (sub_nonneg.mpr hα_mem.2.le))
      (hβ'.1 0).1.le) (sub_nonneg.mpr (hβ'.1 0).2.le))
  set S₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (v₀ : ℝ)
  have hS₁ : S₁.PosSemidef := posSemidef_smul_multinomialCenteredCov hα_mem hβTail_mem
  have hS₂ : S₂.PosSemidef := posSemidef_fin1_const v₀.coe_nonneg
  set P' : Measure (EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (Fin 1)) :=
    (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)
  set yVal : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) := fun r u ↦
    WithLp.toLp 2 fun _ ↦ ((u : ℝ) - ((n r : ℝ) / (N r : ℝ)) * (K₀ r : ℝ)) / Real.sqrt (N r : ℝ)
  set Y_seq : (r : ℕ) → (Fin (d + 3) → ℕ) → EuclideanSpace ℝ (Fin 1) :=
    fun r k ↦ yVal r (k 0)
  set X_seq : (r : ℕ) → (Fin (d + 3) → ℕ) → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun r k ↦ WithLp.toLp 2 fun j ↦
      ((k j.succ : ℝ) - (((n r - k 0 : ℕ) : ℝ) / (MTail r : ℝ)) * (mTail r j : ℝ)) /
        Real.sqrt (MTail r : ℝ)
  have hyVal_inj (r : ℕ) : Function.Injective (yVal r) := by
    intro u₁ u₂ hu
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hu
    simp only [yVal] at h0
    have hsq : Real.sqrt (N r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hN_pos r))).ne'
    have h1 : (u₁ : ℝ) = (u₂ : ℝ) := by
      have := (div_left_inj₀ hsq).mp h0
      linarith
    exact Nat.cast_injective h1
  set S : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun r ↦ yVal r '' Set.Iic (n r)
  have hS_count (r : ℕ) : (S r).Countable := ((Set.finite_Iic (n r)).image (yVal r)).countable
  have hS_supp (r : ℕ) : ∀ᵐ k ∂(P r), Y_seq r k ∈ S r := by
    filter_upwards [ae_multivariateHypergeometricMeasure (m r) (n r)] with k hk
    refine ⟨k 0, ?_, rfl⟩
    have hle : k 0 ≤ ∑ i, k i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    exact hk.1 ▸ hle
  have hY_conv : TendstoInDistribution Y_seq atTop Prod.snd P P' := by
    have hLaw0 : ∀ r, HasLaw (fun k : Fin (d + 3) → ℕ ↦ k 0)
        (hypergeometricMeasure (N r) (K₀ r) (n r)) (P r) := fun r ↦
      { aemeasurable := (measurable_pi_apply 0).aemeasurable
        map_eq := map_eval_multivariateHypergeometricMeasure (m r) (n r) 0 }
    have h1d := tendstoInDistribution_of_hasLaw_hypergeometric hLaw0 hK₀_le hn_le hm_top
      hα_mem (hβ'.1 0) hα (hβ 0)
    set emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ t
    have hemb : Continuous emb :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
    have hcomp := h1d.continuous_comp hemb
    have hY_eq (r : ℕ) : Y_seq r = fun k ↦ emb (((k 0 : ℝ) - (n r : ℝ) *
        ((K₀ r : ℝ) / (N r : ℝ))) / Real.sqrt (N r : ℝ)) := by
      ext k i
      simp only [Y_seq, yVal, emb]
      ring
    exact
      { forall_aemeasurable := fun r ↦ by
          rw [hY_eq r]; exact hcomp.forall_aemeasurable r
        aemeasurable_limit := measurable_snd.aemeasurable
        tendsto := by
          refine (hcomp.tendsto.congr fun r ↦ Subtype.ext ?_).mono_right
            (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
          · rw [hY_eq r]; rfl
          · dsimp only
            rw [show emb ∘ (fun x ↦ x) = emb from rfl]
            simp only [P', Measure.map_snd_prod, measure_univ, one_smul]
            exact map_toLp_fin1_gaussianReal v₀ }
  have hXY_indep : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin (d + 2)) ×
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (d + 2))) Prod.snd P' :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hcond : ∀ᵐ y ∂(P'.map Prod.snd), ∀ (ys : ℕ → EuclideanSpace ℝ (Fin 1)),
      (∀ r, ys r ∈ S r) → (∀ hpos : ∀ r, (P r) (Y_seq r ⁻¹' {ys r}) ≠ 0,
      Tendsto ys atTop (𝓝 y) →
      Tendsto (fun r : ℕ ↦
        (let _ : IsProbabilityMeasure ((P r)[|Y_seq r ← ys r]) :=
          ProbabilityTheory.cond_isProbabilityMeasure (hpos r)
        (((P r)[|Y_seq r ← ys r]).map (X_seq r)).toProbabilityMeasure))
        atTop (𝓝 (P'.map Prod.fst).toProbabilityMeasure)) := by
    refine Filter.Eventually.of_forall fun y ys hys hpos hys_lim ↦ ?_
    choose u hu_le hu_eq using hys
    have hpre (r : ℕ) : Y_seq r ⁻¹' {ys r} = {k : Fin (d + 3) → ℕ | k 0 = u r} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Y_seq, ← hu_eq r]
      exact (hyVal_inj r).eq_iff
    have hpos' (r : ℕ) : (P r) {k | k 0 = u r} ≠ 0 := by rw [← hpre r]; exact hpos r
    have hnu_le (r : ℕ) : n r - u r ≤ MTail r := by
      have heval : (P r) {k | k 0 = u r} = hypergeometricMeasure (N r) (K₀ r) (n r) {u r} := by
        have h1 := congrArg (fun μ : Measure ℕ ↦ μ {u r})
          (map_eval_multivariateHypergeometricMeasure (m r) (n r) 0)
        rwa [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton (u r))] at h1
      have hsupp := (hypergeometricMeasure_singleton_ne_zero_iff (hK₀_le r) (u r)).mp
        (heval ▸ hpos' r)
      have hMT : N r - K₀ r = MTail r := by have := hN_split r; omega
      exact hMT ▸ hsupp.2.2
    have hα_cond : Tendsto (fun r ↦ ((n r - u r : ℕ) : ℝ) / (MTail r : ℝ)) atTop (𝓝 α) := by
      have hrewrite : (fun r ↦ ((n r - u r : ℕ) : ℝ) / (MTail r : ℝ)) =
          fun r ↦ (n r : ℝ) / (N r : ℝ) -
            (ys r 0) / (Real.sqrt (N r : ℝ) * ((MTail r : ℝ) / (N r : ℝ))) := by
        ext r
        have hNr_pos : (0 : ℝ) < N r := Nat.cast_pos.mpr (hN_pos r)
        have hMr_pos : (0 : ℝ) < MTail r := Nat.cast_pos.mpr (hM_pos r)
        have hsqN_ne : Real.sqrt (N r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr_pos).ne'
        have hN_sp : (N r : ℝ) = (K₀ r : ℝ) + (MTail r : ℝ) := by exact_mod_cast hN_split r
        have hu_sub : ((n r - u r : ℕ) : ℝ) = (n r : ℝ) - (u r : ℝ) := Nat.cast_sub (hu_le r)
        have hys0 : ys r 0 =
            ((u r : ℝ) - ((n r : ℝ) / (N r : ℝ)) * (K₀ r : ℝ)) / Real.sqrt (N r : ℝ) := by
          rw [← hu_eq r]
        rw [hu_sub, hys0]
        field_simp [hNr_pos.ne', hMr_pos.ne', hsqN_ne]
        rw [Real.sq_sqrt hNr_pos.le, hN_sp]
        ring
      rw [hrewrite]
      have hys0_lim : Tendsto (fun r ↦ ys r 0) atTop (𝓝 (y 0)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto y).comp hys_lim
      have hdenom : Tendsto (fun r ↦ Real.sqrt (N r : ℝ) * ((MTail r : ℝ) / (N r : ℝ)))
          atTop atTop :=
        Filter.Tendsto.atTop_mul_pos h1mβ0_pos
          (Real.tendsto_sqrt_atTop.comp hm_top) hMTail_ratio
      have herr : Tendsto (fun r ↦ (ys r 0) /
          (Real.sqrt (N r : ℝ) * ((MTail r : ℝ) / (N r : ℝ)))) atTop (𝓝 0) :=
        hys0_lim.div_atTop hdenom
      simpa [N] using hα.sub herr
    let _ : ∀ r, IsProbabilityMeasure
        (multivariateHypergeometricMeasure (mTail r) (n r - u r)) :=
      fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (mTail r) (hnu_le r)
    have hIH := ih hnu_le hMTail_top hα_mem hβTail_mem hα_cond hβTail_lim
    set ZTail : ℕ → (Fin (d + 2) → ℕ) → EuclideanSpace ℝ (Fin (d + 2)) :=
      fun r l ↦ WithLp.toLp 2 fun j ↦
        ((l j : ℝ) - (((n r - u r : ℕ) : ℝ) / (MTail r : ℝ)) * (mTail r j : ℝ)) /
          Real.sqrt (MTail r : ℝ)
    have hmap_eq (r : ℕ) : ((P r)[|Y_seq r ← ys r]).map (X_seq r) =
        (multivariateHypergeometricMeasure (mTail r) (n r - u r)).map (ZTail r) := by
      rw [hpre r]
      have hae_k : X_seq r =ᵐ[(P r)[|{k | k 0 = u r}]]
          fun k ↦ ZTail r (fun j ↦ k j.succ) := by
        have hmem : ∀ᵐ k ∂(P r)[|{k | k 0 = u r}], k ∈ {k : Fin (d + 3) → ℕ | k 0 = u r} :=
          ProbabilityTheory.ae_cond_mem (by measurability)
        filter_upwards [hmem] with k hk
        change k 0 = u r at hk
        simp [X_seq, ZTail, hk]
      have hZTail_meas : Measurable (ZTail r) :=
        (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
      have htail_meas : Measurable (fun (k : Fin (d + 3) → ℕ) (j : Fin (d + 2)) ↦ k j.succ) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ
      rw [Measure.map_congr hae_k,
        show (fun (k : Fin (d + 3) → ℕ) ↦ ZTail r fun j ↦ k j.succ) =
          ZTail r ∘ (fun k j ↦ k j.succ) from rfl,
        ← Measure.map_map hZTail_meas htail_meas,
        map_tail_cond_multivariateHypergeometricMeasure (m r) (n r) (u r) (hpos' r)]
    refine (hIH.tendsto.congr fun r ↦ Subtype.ext (hmap_eq r).symm).mono_right
      (le_of_eq (congrArg 𝓝
        (Subtype.ext (by simp [P', Measure.map_fst_prod, Measure.map_id', S₁]))))
  have hJoint := tendstoInDistribution_prod_of_discrete_cond
    (fun r ↦ (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop))
    (fun r ↦ (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop))
    measurable_fst measurable_snd hS_count hS_supp hXY_indep hY_conv hcond
  set A : ℕ → Matrix (Fin (d + 3)) (Fin (d + 2) ⊕ Fin 1) ℝ := fun r ↦
    stepMatrix (Real.sqrt ((MTail r : ℝ) / (N r : ℝ))) (fun j ↦ (mTail r j : ℝ) / (MTail r : ℝ))
  set A₀ : Matrix (Fin (d + 3)) (Fin (d + 2) ⊕ Fin 1) ℝ :=
    stepMatrix (Real.sqrt (1 - β 0)) βTail
  have hA_lim (a : Fin (d + 3)) (b : Fin (d + 2) ⊕ Fin 1) :
      Tendsto (fun r ↦ A r a b) atTop (𝓝 (A₀ a b)) := by
    refine Fin.cases ?_ ?_ a
    · cases b <;> simp [A, A₀, stepMatrix]
    · intro j
      cases b with
      | inl l =>
        by_cases hjl : j = l
        · subst hjl
          simp only [A, A₀, stepMatrix, Matrix.of_apply, Fin.cases_succ, Sum.elim_inl, ↓reduceIte]
          exact (Real.continuous_sqrt.tendsto _).comp hMTail_ratio
        · simp [A, A₀, stepMatrix, hjl]
      | inr _ =>
        simpa [A, A₀, stepMatrix] using (hβTail_lim j).neg
  have hSlutsky := hJoint.matrix_toEuclideanLin_of_tendsto_measure_entrywise
    (A := fun r (_ : Fin (d + 3) → ℕ) ↦ A r) (A₀ := A₀)
    (fun _ ↦ aemeasurable_const)
    (fun a b ε hε ↦ by
      have hev : ∀ᶠ r in atTop, |A r a b - A₀ a b| < ε := by
        simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hA_lim a b)) ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with r hr
      have hemp : {k : Fin (d + 3) → ℕ | ε ≤ |A r a b - A₀ a b|} = ∅ := by
        ext k; simp [not_le.mpr hr]
      simp [hemp])
  have hZ_meas : ∀ r, AEMeasurable (fun k : Fin (d + 3) → ℕ ↦ WithLp.toLp 2 fun i ↦
      ((k i : ℝ) - ((n r : ℝ) / (N r : ℝ)) * (m r i : ℝ)) / Real.sqrt (N r : ℝ)) (P r) :=
    fun r ↦ ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop)).aemeasurable
  have hae_Z : ∀ r, (fun k : Fin (d + 3) → ℕ ↦ (A r).toEuclideanLin
      ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2)) (κ := Fin 1)).symm (X_seq r k, Y_seq r k)))
      =ᵐ[P r] (fun k : Fin (d + 3) → ℕ ↦ WithLp.toLp 2 fun i ↦
        ((k i : ℝ) - ((n r : ℝ) / (N r : ℝ)) * (m r i : ℝ)) / Real.sqrt (N r : ℝ)) := fun r ↦ by
    filter_upwards [ae_multivariateHypergeometricMeasure (m r) (n r)] with k hk
    have hk0 : k 0 ≤ n r :=
      hk.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    exact stepMatrix_toEuclideanLin_eq (hN_pos r) (hM_pos r) hk0
  have hcongr :=
    hSlutsky.congr' hZ_meas (Filter.Eventually.of_forall hae_Z) Filter.EventuallyEq.rfl
  have hlim_map : P'.map (fun p ↦ A₀.toEuclideanLin
      ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2)) (κ := Fin 1)).symm (p.1, p.2))) =
      multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β) := by
    have hcomp_map : P'.map (fun p ↦ A₀.toEuclideanLin
        ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2)) (κ := Fin 1)).symm p)) =
        (P'.map (EuclideanSpace.sumEquivProd (ι := Fin (d + 2)) (κ := Fin 1)).symm).map
          (fun x ↦ A₀.toEuclideanLin x + 0) := by
      rw [Measure.map_map (by fun_prop : Measurable fun x ↦ A₀.toEuclideanLin x + 0)
        (EuclideanSpace.sumEquivProd (ι := Fin (d + 2)) (κ := Fin 1)).symm.continuous.measurable]
      congr 1; ext p; simp
    rw [hcomp_map, map_sumEquivProd_symm_prod_multivariateGaussian hS₁ hS₂,
      map_affine_multivariateGaussian 0 (posSemidef_fromBlocks_diag hS₁ hS₂) A₀ 0,
      map_zero, add_zero]
    exact congrArg (multivariateGaussian 0) (stepMatrix_cov_eq hβ_mem)
  exact
    { forall_aemeasurable := hZ_meas
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        refine (hcongr.tendsto.congr fun _ ↦ Subtype.ext rfl).mono_right
          (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
        change Measure.map (fun p ↦ A₀.toEuclideanLin
            ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2)) (κ := Fin 1)).symm
              (p.1, p.2))) P' =
          Measure.map (fun x : EuclideanSpace ℝ (Fin (d + 3)) ↦ x)
            (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β))
        rw [Measure.map_id', hlim_map] }

private theorem tendstoInDistribution_multivariateHypergeometric_fin_add_two :
    ∀ (d : ℕ) {m : ℕ → Fin (d + 2) → ℕ} {n : ℕ → ℕ} {α : ℝ} {β : Fin (d + 2) → ℝ}
      (hn_le : ∀ r, n r ≤ ∑ i, m r i)
      (_hm_top : Tendsto (fun r ↦ ((∑ i, m r i : ℕ) : ℝ)) atTop atTop)
      (_hα_mem : α ∈ Set.Ioo 0 1) (_hβ_mem : β ∈ openSimplex (Fin (d + 2)))
      (_hα : Tendsto (fun r ↦ (n r : ℝ) / ((∑ i, m r i : ℕ) : ℝ)) atTop (𝓝 α))
      (_hβ : ∀ i, Tendsto (fun r ↦ (m r i : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) atTop (𝓝 (β i))),
      let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
        fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
      TendstoInDistribution
        (fun r (k : Fin (d + 2) → ℕ) ↦ WithLp.toLp 2 fun i ↦
          ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
            Real.sqrt ((∑ j, m r j : ℕ) : ℝ))
        atTop
        (fun x : EuclideanSpace ℝ (Fin (d + 2)) ↦ x)
        (fun r ↦ multivariateHypergeometricMeasure (m r) (n r))
        (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β)) := by
  intro d
  induction d with
  | zero =>
    intro m n α β hn_le hm_top hα_mem hβ_mem hα hβ
    exact tendstoInDistribution_multivariateHypergeometric_fin2
      hn_le hm_top hα_mem hβ_mem hα hβ
  | succ d ih =>
    intro m n α β hn_le hm_top hα_mem hβ_mem hα hβ
    let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
      fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
    have hev : ∀ᶠ r in atTop,
        0 < ∑ i, m r i ∧ 0 < ∑ j : Fin (d + 2), m r j.succ := by
      have hβ0_lt : β 0 < 1 := ((mem_openSimplex_iff.mp hβ_mem).1 0).2
      filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
        (hβ 0).eventually (Iio_mem_nhds hβ0_lt)] with r hrN hrβ0
      have hNr : 0 < ∑ i, m r i := by
        have : (1 : ℝ) ≤ ((∑ i, m r i : ℕ) : ℝ) := hrN
        exact_mod_cast (by linarith : (0 : ℝ) < ((∑ i, m r i : ℕ) : ℝ))
      have hNr_pos : (0 : ℝ) < ((∑ i, m r i : ℕ) : ℝ) := Nat.cast_pos.mpr hNr
      have hm0_lt : m r 0 < ∑ i, m r i := by
        exact_mod_cast (div_lt_one hNr_pos).mp hrβ0
      have hsp : ∑ i, m r i = m r 0 + ∑ j : Fin (d + 2), m r j.succ := Fin.sum_univ_succ (m r)
      exact ⟨hNr, by omega⟩
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
    have hR₀' (k : ℕ) := hR₀ (k + R₀) (Nat.le_add_left R₀ k)
    have hshift := tendstoInDistribution_multivariateHypergeometric_fin_succ_of_pos
      (ih := ih)
      (m := fun k ↦ m (k + R₀)) (n := fun k ↦ n (k + R₀))
      (fun k ↦ hn_le (k + R₀)) (fun k ↦ (hR₀' k).1) (fun k ↦ (hR₀' k).2)
      ((Filter.tendsto_add_atTop_iff_nat R₀).mpr hm_top) hα_mem hβ_mem
      ((Filter.tendsto_add_atTop_iff_nat R₀).mpr hα)
      (fun i ↦ (Filter.tendsto_add_atTop_iff_nat R₀).mpr (hβ i))
    exact
      { forall_aemeasurable := fun r ↦
          ((PiLp.continuous_toLp 2 _).measurable.comp
            (measurable_pi_iff.mpr fun _ ↦ by fun_prop)).aemeasurable
        aemeasurable_limit := aemeasurable_id
        tendsto := (Filter.tendsto_add_atTop_iff_nat R₀).mp hshift.tendsto }

/-! ### 5. General Finite-Index Multivariate Hypergeometric CLT and Variants -/

private theorem two_le_card_of_mem_openSimplex {ι : Type*} [Fintype ι] {β : ι → ℝ}
    (hβ : β ∈ openSimplex ι) : 2 ≤ Fintype.card ι := by
  by_contra hlt
  have hle1 : Fintype.card ι ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have hsum : ∑ i : ι, β i = 0 := by simp
    linarith [(mem_openSimplex_iff.mp hβ).2]
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
    have huniv : (Finset.univ : Finset ι) = {i₀} := by
      ext i; simp [hi₀ i]
    have hsum : ∑ i : ι, β i = β i₀ := by rw [huniv, Finset.sum_singleton]
    linarith [((mem_openSimplex_iff.mp hβ).1 i₀).2, (mem_openSimplex_iff.mp hβ).2]

/-- **Multivariate hypergeometric central limit theorem** (general finite index type `ι`): if
`∑ i, m r i → ∞`, `n r / ∑ i, m r i → α ∈ (0, 1)`, and `m r i / ∑ j, m r j → β i` with
`β ∈ openSimplex ι`, then the centered and `√(∑ j, m r j)`-scaled multivariate hypergeometric
vectors converge in distribution to
`multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β)`. -/
theorem tendstoInDistribution_multivariateHypergeometric
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ → ι → ℕ} {n : ℕ → ℕ} {α : ℝ} {β : ι → ℝ}
    (hn_le : ∀ r, n r ≤ ∑ i, m r i)
    (hm_top : Tendsto (fun r ↦ ((∑ i, m r i : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1)
    (hβ_mem : β ∈ openSimplex ι)
    (hα : Tendsto (fun r ↦ (n r : ℝ) / ((∑ i, m r i : ℕ) : ℝ)) atTop (𝓝 α))
    (hβ : ∀ i, Tendsto (fun r ↦ (m r i : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) atTop (𝓝 (β i))) :
    let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
      fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
    TendstoInDistribution
      (fun r (k : ι → ℕ) ↦ WithLp.toLp 2 fun i ↦
        ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
          Real.sqrt ((∑ j, m r j : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ ι ↦ x)
      (fun r ↦ multivariateHypergeometricMeasure (m r) (n r))
      (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β)) := by
  let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
    fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
  have hcard : 2 ≤ Fintype.card ι := two_le_card_of_mem_openSimplex hβ_mem
  set d := Fintype.card ι - 2
  have hd : Fintype.card ι = d + 2 := by omega
  let e : ι ≃ Fin (d + 2) := (Fintype.equivFin ι).trans (finCongr hd)
  set m' : ℕ → Fin (d + 2) → ℕ := fun r j ↦ m r (e.symm j)
  set β' : Fin (d + 2) → ℝ := fun j ↦ β (e.symm j)
  have hsum_m (r : ℕ) : ∑ j : Fin (d + 2), m' r j = ∑ i : ι, m r i :=
    Equiv.sum_comp e.symm (m r)
  have hβ'_mem : β' ∈ openSimplex (Fin (d + 2)) :=
    mem_openSimplex_iff.mpr
      ⟨fun j ↦ (mem_openSimplex_iff.mp hβ_mem).1 (e.symm j),
        (Equiv.sum_comp e.symm β).trans (mem_openSimplex_iff.mp hβ_mem).2⟩
  let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m' r) (n r)) :=
    fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m' r)
      ((hsum_m r).symm ▸ hn_le r)
  have hfin := tendstoInDistribution_multivariateHypergeometric_fin_add_two d
    (m := m') (n := n) (α := α) (β := β')
    (fun r ↦ (hsum_m r).symm ▸ hn_le r)
    (by simpa only [hsum_m] using hm_top)
    hα_mem hβ'_mem
    (by simpa only [hsum_m] using hα)
    (fun j ↦ by simpa only [m', β', hsum_m] using hβ (e.symm j))
  set reidx : EuclideanSpace ℝ (Fin (d + 2)) → EuclideanSpace ℝ ι :=
    fun x ↦ WithLp.toLp 2 fun i ↦ x (e i)
  have hreidx_cont : Continuous reidx :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      PiLp.continuous_apply 2 (fun _ : Fin (d + 2) ↦ ℝ) (e i))
  have hcomp := hfin.continuous_comp hreidx_cont
  have hS' : ((α * (1 - α)) • multinomialCenteredCov β').PosSemidef :=
    posSemidef_smul_multinomialCenteredCov hα_mem hβ'_mem
  have hlim_map : (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β')).map reidx =
      multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β) := by
    rw [map_comp_multivariateGaussian 0 hS' e]
    congr 1
    ext i j
    simp [Matrix.submatrix_apply, multinomialCenteredCov_apply, β', e.injective.eq_iff]
  set Z : ℕ → (ι → ℕ) → EuclideanSpace ℝ ι := fun r k ↦ WithLp.toLp 2 fun i ↦
    ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
      Real.sqrt ((∑ j, m r j : ℕ) : ℝ)
  set Z' : ℕ → (Fin (d + 2) → ℕ) → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun r l ↦ WithLp.toLp 2 fun j ↦
      ((l j : ℝ) - ((n r : ℝ) / ((∑ u, m' r u : ℕ) : ℝ)) * (m' r j : ℝ)) /
        Real.sqrt ((∑ u, m' r u : ℕ) : ℝ)
  have hZ'_meas (r : ℕ) : Measurable (Z' r) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have hZ_meas (r : ℕ) : Measurable (Z r) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have hmap_eq (r : ℕ) : (multivariateHypergeometricMeasure (m r) (n r)).map (Z r) =
      (multivariateHypergeometricMeasure (m' r) (n r)).map (reidx ∘ Z' r) := by
    have he_meas : Measurable (fun (k : ι → ℕ) (j : Fin (d + 2)) ↦ k (e.symm j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e.symm j)
    rw [← map_comp_equiv_multivariateHypergeometricMeasure e (m r) (n r),
      Measure.map_map (hreidx_cont.measurable.comp (hZ'_meas r)) he_meas]
    congr 1
    ext k i
    simp [Z, Z', reidx, m', hsum_m]
  exact
    { forall_aemeasurable := fun r ↦ (hZ_meas r).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        refine (hcomp.tendsto.congr fun r ↦ Subtype.ext ?_).mono_right
          (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
        · exact (hmap_eq r).symm
        · dsimp only
          rw [show reidx ∘ (fun x ↦ x) = reidx from rfl, Measure.map_id', hlim_map] }

/-- **Multivariate hypergeometric central limit theorem** specialized to `Fin d`. -/
theorem tendstoInDistribution_multivariateHypergeometric_fin
    {d : ℕ} {m : ℕ → Fin d → ℕ} {n : ℕ → ℕ} {α : ℝ} {β : Fin d → ℝ}
    (hn_le : ∀ r, n r ≤ ∑ i, m r i)
    (hm_top : Tendsto (fun r ↦ ((∑ i, m r i : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1)
    (hβ_mem : β ∈ openSimplex (Fin d))
    (hα : Tendsto (fun r ↦ (n r : ℝ) / ((∑ i, m r i : ℕ) : ℝ)) atTop (𝓝 α))
    (hβ : ∀ i, Tendsto (fun r ↦ (m r i : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) atTop (𝓝 (β i))) :
    let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
      fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
    TendstoInDistribution
      (fun r (k : Fin d → ℕ) ↦ WithLp.toLp 2 fun i ↦
        ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
          Real.sqrt ((∑ j, m r j : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x)
      (fun r ↦ multivariateHypergeometricMeasure (m r) (n r))
      (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β)) :=
  tendstoInDistribution_multivariateHypergeometric hn_le hm_top hα_mem hβ_mem hα hβ

/-- **Multivariate hypergeometric central limit theorem** stated with `β ∈ posSimplex ι` when
`2 ≤ Fintype.card ι`. -/
theorem tendstoInDistribution_multivariateHypergeometric_of_mem_posSimplex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ → ι → ℕ} {n : ℕ → ℕ} {α : ℝ} {β : ι → ℝ}
    (hcard : 2 ≤ Fintype.card ι)
    (hn_le : ∀ r, n r ≤ ∑ i, m r i)
    (hm_top : Tendsto (fun r ↦ ((∑ i, m r i : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1)
    (hβ_mem : β ∈ posSimplex ι)
    (hα : Tendsto (fun r ↦ (n r : ℝ) / ((∑ i, m r i : ℕ) : ℝ)) atTop (𝓝 α))
    (hβ : ∀ i, Tendsto (fun r ↦ (m r i : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) atTop (𝓝 (β i))) :
    let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
      fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
    TendstoInDistribution
      (fun r (k : ι → ℕ) ↦ WithLp.toLp 2 fun i ↦
        ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
          Real.sqrt ((∑ j, m r j : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ ι ↦ x)
      (fun r ↦ multivariateHypergeometricMeasure (m r) (n r))
      (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β)) :=
  tendstoInDistribution_multivariateHypergeometric hn_le hm_top hα_mem
    ((openSimplex_eq_posSimplex hcard).symm ▸ hβ_mem) hα hβ

/-- `ProbabilityMeasure (EuclideanSpace ℝ ι)` weak-convergence formulation of the multivariate
hypergeometric central limit theorem. -/
theorem tendsto_probabilityMeasure_map_multivariateHypergeometric
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ → ι → ℕ} {n : ℕ → ℕ} {α : ℝ} {β : ι → ℝ}
    (hn_le : ∀ r, n r ≤ ∑ i, m r i)
    (hm_top : Tendsto (fun r ↦ ((∑ i, m r i : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1)
    (hβ_mem : β ∈ openSimplex ι)
    (hα : Tendsto (fun r ↦ (n r : ℝ) / ((∑ i, m r i : ℕ) : ℝ)) atTop (𝓝 α))
    (hβ : ∀ i, Tendsto (fun r ↦ (m r i : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) atTop (𝓝 (β i))) :
    let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
      fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
    let _ : ∀ r, IsProbabilityMeasure
        ((multivariateHypergeometricMeasure (m r) (n r)).map
          (fun k : ι → ℕ ↦ WithLp.toLp 2 fun i ↦
            ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
              Real.sqrt ((∑ j, m r j : ℕ) : ℝ))) :=
      fun r ↦ (Measure.isProbabilityMeasure_map_iff
        ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun _ ↦ by fun_prop)).aemeasurable).mpr
        (isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r))
    Tendsto
      (fun r ↦ ((multivariateHypergeometricMeasure (m r) (n r)).map
        (fun k : ι → ℕ ↦ WithLp.toLp 2 fun i ↦
          ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
            Real.sqrt ((∑ j, m r j : ℕ) : ℝ))).toProbabilityMeasure)
      atTop
      (𝓝 (multivariateGaussian 0
        ((α * (1 - α)) • multinomialCenteredCov β)).toProbabilityMeasure) := by
  let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
    fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
  have h := (tendstoInDistribution_multivariateHypergeometric
    hn_le hm_top hα_mem hβ_mem hα hβ).tendsto
  refine (h.congr fun _ ↦ Subtype.ext rfl).mono_right
    (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
  exact Measure.map_id'

/-- `HasLaw` formulation of the multivariate hypergeometric central limit theorem for random
vectors `X r` distributed as `multivariateHypergeometricMeasure (m r) (n r)`. -/
theorem tendstoInDistribution_of_hasLaw_multivariateHypergeometric
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} {mΩ : ∀ r, MeasurableSpace (Ω r)}
    {P : (r : ℕ) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {X : (r : ℕ) → Ω r → ι → ℕ} {m : ℕ → ι → ℕ} {n : ℕ → ℕ} {α : ℝ} {β : ι → ℝ}
    (hX : ∀ r, HasLaw (X r) (multivariateHypergeometricMeasure (m r) (n r)) (P r))
    (hn_le : ∀ r, n r ≤ ∑ i, m r i)
    (hm_top : Tendsto (fun r ↦ ((∑ i, m r i : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1)
    (hβ_mem : β ∈ openSimplex ι)
    (hα : Tendsto (fun r ↦ (n r : ℝ) / ((∑ i, m r i : ℕ) : ℝ)) atTop (𝓝 α))
    (hβ : ∀ i, Tendsto (fun r ↦ (m r i : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) atTop (𝓝 (β i))) :
    TendstoInDistribution
      (fun r ω ↦ WithLp.toLp 2 fun i ↦
        ((X r ω i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
          Real.sqrt ((∑ j, m r j : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ ι ↦ x)
      P
      (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β)) := by
  let _ : ∀ r, IsProbabilityMeasure (multivariateHypergeometricMeasure (m r) (n r)) :=
    fun r ↦ isProbabilityMeasure_multivariateHypergeometricMeasure (m r) (hn_le r)
  set Z : ℕ → (ι → ℕ) → EuclideanSpace ℝ ι := fun r k ↦ WithLp.toLp 2 fun i ↦
    ((k i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
      Real.sqrt ((∑ j, m r j : ℕ) : ℝ)
  have hZ_meas (r : ℕ) : Measurable (Z r) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have hbase := tendstoInDistribution_multivariateHypergeometric hn_le hm_top hα_mem hβ_mem hα hβ
  exact
    { forall_aemeasurable := fun r ↦ (hZ_meas r).comp_aemeasurable (hX r).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        refine (hbase.tendsto.congr fun r ↦ Subtype.ext ?_).mono_right
          (le_of_eq (congrArg 𝓝 (Subtype.ext rfl)))
        change (multivariateHypergeometricMeasure (m r) (n r)).map (Z r) =
          (P r).map (fun ω ↦ Z r (X r ω))
        rw [← (hX r).map_eq,
          AEMeasurable.map_map_of_aemeasurable (hZ_meas r).aemeasurable (hX r).aemeasurable]
        rfl }

/-- `HasLaw` formulation of the multivariate hypergeometric central limit theorem stated with
`β ∈ posSimplex ι` when `2 ≤ Fintype.card ι`. -/
theorem tendstoInDistribution_of_hasLaw_multivariateHypergeometric_of_mem_posSimplex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} {mΩ : ∀ r, MeasurableSpace (Ω r)}
    {P : (r : ℕ) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {X : (r : ℕ) → Ω r → ι → ℕ} {m : ℕ → ι → ℕ} {n : ℕ → ℕ} {α : ℝ} {β : ι → ℝ}
    (hcard : 2 ≤ Fintype.card ι)
    (hX : ∀ r, HasLaw (X r) (multivariateHypergeometricMeasure (m r) (n r)) (P r))
    (hn_le : ∀ r, n r ≤ ∑ i, m r i)
    (hm_top : Tendsto (fun r ↦ ((∑ i, m r i : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ Set.Ioo 0 1)
    (hβ_mem : β ∈ posSimplex ι)
    (hα : Tendsto (fun r ↦ (n r : ℝ) / ((∑ i, m r i : ℕ) : ℝ)) atTop (𝓝 α))
    (hβ : ∀ i, Tendsto (fun r ↦ (m r i : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) atTop (𝓝 (β i))) :
    TendstoInDistribution
      (fun r ω ↦ WithLp.toLp 2 fun i ↦
        ((X r ω i : ℝ) - ((n r : ℝ) / ((∑ j, m r j : ℕ) : ℝ)) * (m r i : ℝ)) /
          Real.sqrt ((∑ j, m r j : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ ι ↦ x)
      P
      (multivariateGaussian 0 ((α * (1 - α)) • multinomialCenteredCov β)) :=
  tendstoInDistribution_of_hasLaw_multivariateHypergeometric hX hn_le hm_top hα_mem
    ((openSimplex_eq_posSimplex hcard).symm ▸ hβ_mem) hα hβ

end Papers.arxiv_2210_01516
